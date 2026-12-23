/-
Necks of sewn models under the turns of the torus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReadNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TorusTurns
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TripleNeck

/-!
# Necks under sewn diffeomorphisms

A diffeomorphism of a surface that is a rotation by a sign in the coordinate of a disc is sewn to a
turn of the torus.  The sewn diffeomorphism of the model carries its short necks to short necks,
with the structure of the torus turned.

## Main results

* `FurtherProofs.FloerNaturality.IsShortNeck.turned`: a short neck at the turned disc.
* `FurtherProofs.FloerNaturality.IsNeckOver.turned`: short necks under sewn diffeomorphisms.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FloerAnalysis.PairBlend
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Turn

variable {σ : ℂ} {T : AngleTorus → AngleTorus} (hT : IsTorusTurn T σ)
include hT

omit hT in
/-- The metric of data carried back along a holomorphic map. -/
theorem inner_pulledData_of_mdifferentiable {D : PointedDiagram} {Z : MarkedSurface D.Surface}
    (hZ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Z.map) (A : AnalyticData (markedDiagram D Z))
    (x : D.Surface) (v w : ℂ) : (pulledData Z A).metric.inner x v w =
      A.metric.inner (Z.map x) (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z.map x v)
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z.map x w) := by
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z.map x
  have h1 : metricAt A.metric (Z.map x) (Complex.I * L (-(Complex.I * v))) (L w) =
      metricAt (pulledData Z A).metric x (Complex.I * -(Complex.I * v)) w :=
    inner_metric_pulledData Z A x _ w
  have h2 : L (Complex.I * v) = Complex.I * L v := ModuliTransport.mfderiv_real_smul_I (hZ x) v
  have h3 : ∀ u : ℂ, Complex.I * -(Complex.I * u) = u := fun u => by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  rw [map_neg, h2, h3, h3] at h1
  exact h1.symm

variable {D : PointedDiagram} {N₀ N : NeckPlace D} {c c₀ : BoundaryCoordinates D.Surface 1} {l : ℝ}
  {A : AnalyticData D} {J : D.target.Path D.d} {U : Set AngleTorus} {K : ℝ≥0} {b : ℝ}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {X : MarkedSurface (ModelSurface c₀)}

/-- **Data of the turned model** from those of the model. -/
private theorem exists_turnedData (h : IsTurnedCoordinate c c₀ σ)
    {hc₀ : IsShrunkCoordinate c₀ N₀.coord l} (hc : IsShrunkCoordinate c N.coord l)
    (A₀ : AnalyticData (N₀.model hc₀))
    {G : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c₀}
    (hG : IsOrientationPreservingOn G univ)
    (hGo : ∀ x ∈ (oldMap c).source, G (oldMap c x) = oldMap c₀ x)
    (hGn : ∀ y ∈ (newMap c).source, G (newMap c y) = newMap c₀ (T y)) :
    ∃ A' : AnalyticData (markedDiagram (N.model hc) ⟨ModelSurface c₀, G, hG⟩),
      A'.nearDiagonal = A₀.nearDiagonal ∧ A'.metric = A₀.metric := by
  set M := markedDiagram (N.model hc) ⟨ModelSurface c₀, G, hG⟩
  have hoff := notMem_coord_source D c (disjoint_source_of_shrunk hc N.disjoint)
  have key : ∀ {γ : Fin D.d → Circle → D.Surface}, (∀ i t, γ i t ∉ (c.coord 0).source) →
      ∀ {δ : Circle → AngleTorus}, (∀ t, δ t ∉ (torusCoordinates.coord 0).source) →
      (δ = torusLower ∨ δ = torusUpper) → ∀ i, range (G ∘ modelCircles D c γ δ i) =
        range (modelCircles D c₀ γ δ i) := fun {γ} hγ δ hδ hδ' i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [modelCircles, Fin.snoc_last]
      rw [range_comp (newMap c₀), ← hT.range_comp hδ', ← range_comp]
      refine congrArg range (funext fun t => hGn _ ?_)
      rw [newMap_source c h.target]
      exact notMem_small_disc torusCoordinates (hδ t)
    · simp only [modelCircles, Fin.snoc_castSucc]
      refine congrArg range (funext fun t => hGo _ ?_)
      rw [oldMap_source]
      exact notMem_small_disc c (hγ i t)
  have hl : (range ∘ M.lower) = range ∘ (N₀.model hc₀).lower :=
    funext (key hoff.1 (fun t => (mk_notMem_torusCoord_source t).1) (.inl rfl))
  have hu : (range ∘ M.upper) = range ∘ (N₀.model hc₀).upper :=
    funext (key hoff.2.1 (fun t => (mk_notMem_torusCoord_source t).2) (.inr rfl))
  have hw : M.w = (N₀.model hc₀).w := funext fun m => hGo _ (by
    rw [oldMap_source]
    exact notMem_small_disc c (hoff.2.2 m))
  exact ⟨{
    marked := A₀.marked
    nearDiagonal := A₀.nearDiagonal
    metric := A₀.metric
    isData := by
      rw [hl, hu]
      exact A₀.isData
    meetsEveryRegion := by
      rw [hl, hu]
      exact A₀.meetsEveryRegion
    disjoint_closure := by
      rw [hl, hu]
      exact A₀.disjoint_closure
    w_mem := fun m => by
      rw [hw]
      exact A₀.w_mem m }, rfl, rfl⟩

omit hT in
/-- A metric at equal points and vectors. -/
private theorem inner_congr {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    {p q : S} (h : p = q) {v v' w w' : ℂ} (hv : v = v') (hw : w = w') :
    g.inner p v w = g.inner q v' w' := by
  subst h hv hw
  rfl

omit hT in
/-- The derivative of a map that agrees with another one, on vectors. -/
private theorem mfderiv_congr_vector {R S : Type*} [TopologicalSpace R] [ChartedSpace ℂ R]
    [TopologicalSpace S] [ChartedSpace ℂ S] {f g : R → S} {x : R} (h : f =ᶠ[𝓝 x] g) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x v) :=
  congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h.mfderiv_eq

omit hT in
/-- The derivative of a composite of the surfaces, on vectors. -/
private theorem mfderiv_comp_vector {R S S' : Type*} [TopologicalSpace R] [ChartedSpace ℂ R]
    [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S'] [ChartedSpace ℂ S'] {f : R → S}
    {g : S → S'} {k : R → S'} {x : R} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x)) (h : g ∘ f =ᶠ[𝓝 x] k) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v)) =
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k x v) :=
  (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (mfderiv_comp x hg hf)).symm.trans
    (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h.mfderiv_eq)

/-- **A short neck at the turned disc.** -/
theorem IsShortNeck.turned (hN : IsTurnedCoordinate N.coord N₀.coord σ)
    (h : IsTurnedCoordinate c c₀ σ) {hc₀ : IsShrunkCoordinate c₀ N₀.coord l}
    (hc : IsShrunkCoordinate c N.coord l) {A₀ : AnalyticData (N₀.model hc₀)}
    {Q : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace X.Carrier (D.d + 1))}
    (hs : IsShortNeck N₀ hc₀ A J U K b P X A₀ Q)
    {G : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c₀}
    (hG : IsOrientationPreservingOn G univ)
    (hGo : ∀ x ∈ (oldMap c).source, G (oldMap c x) = oldMap c₀ x)
    (hGn : ∀ y ∈ (newMap c).source, G (newMap c y) = newMap c₀ (T y)) {U' : Set AngleTorus}
    (hU : ∀ y ∈ U', T y ∈ U ∧ y ∈ (newMap c).source) :
    ∃ A', IsShortNeck N hc A J U' K b (fun y => P (T y))
      (markedThrough ⟨ModelSurface c₀, G, hG⟩ X) A' Q := by
  obtain ⟨A₁, hV, hg⟩ := exists_turnedData hT h hc A₀ hG hGo hGn
  set Z : MarkedSurface (ModelSurface c) := ⟨ModelSurface c₀, G, hG⟩
  have hGc := h.mdifferentiable hT hGo hGn
  have hso := h.oldMap_source_eq hT
  have hsn := h.mem_newMap_source_iff hT
  -- the two sides of a circle
  have hin : ∀ ρ q, G q ∈ innerSide c₀ N₀.coord ρ ↔ q ∈ innerSide c N.coord ρ := fun ρ q => by
    constructor
    · rintro (hq | ⟨x, ⟨hx, hx₀, hxρ⟩, hxq⟩)
      · have hy := (newMap c₀).map_target hq
        have hy' : T ((newMap c₀).symm (G q)) ∈ (newMap c).source := by
          rwa [hsn, hT.apply_apply]
        refine Or.inl ?_
        rw [← G.injective ((hGn _ hy').trans ((congrArg _ (hT.apply_apply _)).trans
          ((newMap c₀).right_inv hq)))]
        exact (newMap c).map_source hy'
      · refine Or.inr ⟨x, ⟨hso ▸ hx, hN.source ▸ hx₀, ?_⟩,
          G.injective ((hGo x (hso ▸ hx)).trans hxq)⟩
        rw [mem_preimage, mem_ball_zero_iff, hN.norm_eq hT hx₀]
        exact mem_ball_zero_iff.1 hxρ
    · rintro (hq | ⟨x, ⟨hx, hx₀, hxρ⟩, rfl⟩)
      · have hy := (newMap c).map_target hq
        rw [← (newMap c).right_inv hq, hGn _ hy]
        exact Or.inl ((newMap c₀).map_source ((hsn _).1 hy))
      · rw [hGo x hx]
        refine Or.inr ⟨x, ⟨hso ▸ hx, hN.source ▸ hx₀, ?_⟩, rfl⟩
        rw [mem_preimage, mem_ball_zero_iff, ← hN.norm_eq hT (hN.source ▸ hx₀)]
        exact mem_ball_zero_iff.1 hxρ
  refine ⟨pulledData (D := N.model hc) Z A₁, ⟨⟨fun x hx u => ?_, fun y hy u => ?_⟩,
    ⟨hasAreaBound_pulledData (D := N.model hc) Z A₁ (hg ▸ hs.hasAreaBound), fun x hx hxi v w => ?_,
      fun e hes hen hed y hy v => ?_⟩, ?_, ?_, ?_⟩⟩
  · have hev : (markedThrough Z X).map ∘ oldMap c =ᶠ[𝓝 x] X.map ∘ oldMap c₀ :=
      eventually_of_mem ((oldMap c).open_source.mem_nhds hx) fun z hz => congrArg X.map (hGo z hz)
    exact (mfderiv_congr_vector hev _).trans ((hs.old x (hso ▸ hx) u).trans
      (congrArg (Complex.I * ·) (mfderiv_congr_vector hev u).symm))
  · have hy' := (hsn y).1 hy
    have hTd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) T y :=
      hT.diffeomorph.mdifferentiable (by simp) y
    have hXd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ newMap c₀) (T y) :=
      (X.map.mdifferentiable (by simp) _).comp (T y) (mdifferentiableAt_and_det_pos _
        (contMDiffOn_newMap c₀) hy').1
    have hev : (X.map ∘ newMap c₀) ∘ T =ᶠ[𝓝 y] (markedThrough Z X).map ∘ newMap c :=
      eventually_of_mem ((newMap c).open_source.mem_nhds hy) fun z hz =>
        congrArg X.map (hGn z hz).symm
    have key : ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((markedThrough Z X).map ∘ newMap c)
        y v) = (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ newMap c₀) (T y) (σ * v : ℂ)) :=
      fun v => (mfderiv_comp_vector hTd hXd hev v).symm.trans (congrArg _ (hT.mfderiv_apply y v))
    refine (key _).trans (Eq.trans ?_ (congrArg (Complex.I * ·) (key u).symm))
    exact (congrArg (fun v : ℂ => (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ newMap c₀) (T y) v))
      (hT.map_mul (P (T y)) u).symm).trans (hs.new (T y) hy' (σ * u))
  · have hxd := (mdifferentiableAt_and_det_pos _ (contMDiffOn_oldMap c) hx).1
    have hv : ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (oldMap c x)
        (Stab.planeDeriv (oldMap c) x v)) = Stab.planeDeriv (oldMap c₀) x v := fun v =>
      mfderiv_comp_vector hxd (G.mdifferentiable (by simp) _)
        (eventually_of_mem ((oldMap c).open_source.mem_nhds hx) hGo) v
    refine (inner_pulledData_of_mdifferentiable (D := N.model hc) (Z := Z) hGc A₁ _ _ _).trans ?_
    rw [hg]
    refine (inner_congr _ (hGo x hx) (hv v) (hv w)).trans (hs.metric_old x (hso ▸ hx) (fun h' =>
      hxi ((hin _ _).1 ?_)) v w)
    rwa [hGo x hx]
  · set e₀ : OpenPartialHomeomorph AngleTorus (ModelSurface c₀) :=
      hT.diffeomorph.toHomeomorph.toOpenPartialHomeomorph ≫ₕ e ≫ₕ
        G.toHomeomorph.toOpenPartialHomeomorph
    have he₀ : ∀ z, e₀ (T z) = G (e z) := fun z => congrArg (fun z => G (e z)) (hT.apply_apply z)
    have hes₀ : e₀.source = {y | l / 4 < ‖centredLift y‖} := Set.ext fun z => by
      have h1 : z ∈ e₀.source ↔ T z ∈ e.source :=
        ⟨fun h => h.2.1, fun h => ⟨mem_univ _, h, mem_univ _⟩⟩
      rw [h1, hes]
      exact hT.lt_norm_centredLift_iff (by linarith [hc.le_one]) z
    have hy₀ : T y ∈ e₀.source := by
      rw [hes₀]
      rw [hes] at hy
      exact (hT.lt_norm_centredLift_iff (by linarith [hc.le_one]) y).2 hy
    have hen₀ : EqOn e₀ (newMap c₀) (newMap c₀).source := fun z hz => by
      have hz' : T z ∈ (newMap c).source := by rwa [hsn, hT.apply_apply]
      show G (e (T z)) = newMap c₀ z
      rw [hen hz', hGn _ hz', hT.apply_apply]
    have hed₀ : ∀ ζ : ℂ, l < ‖ζ‖ → ‖ζ‖ < 1 → e₀ (centredProj (((l / 4 : ℝ) : ℂ) / ζ)) =
        oldMap c₀ ((N₀.coord.coord 0).symm ζ) := fun ζ h1 h2 => by
      have hζ : ζ ∈ (N₀.coord.coord 0).target := N₀.target ▸ mem_ball_zero_iff.2 (by linarith)
      have hx := (N₀.coord.coord 0).map_target hζ
      have hn : ‖σ * ζ‖ = ‖ζ‖ := hT.norm_mul_eq ζ
      have hval : (N.coord.coord 0).symm (σ * ζ) = (N₀.coord.coord 0).symm ζ := by
        have hx' : (N₀.coord.coord 0).symm ζ ∈ (N.coord.coord 0).source := hN.source ▸ hx
        rw [← (N.coord.coord 0).left_inv hx', hN.coord_eq _ hx, (N₀.coord.coord 0).right_inv hζ]
      have h3 := hed (σ * ζ) (by rwa [hn]) (by rwa [hn])
      have h4 : σ * (((l / 4 : ℝ) : ℂ) / ζ) = ((l / 4 : ℝ) : ℂ) / (σ * ζ) := by
        rw [div_mul_eq_div_div_swap, div_eq_mul_inv _ σ,
          inv_eq_of_mul_eq_one_left hT.mul_self, mul_comm]
      show G (e (T _)) = _
      rw [hT.apply_centredProj, h4, h3, hval]
      exact hGo _ (hso ▸ (hc₀.symm_mem_oldMap_source h1 (by linarith)).1)
    have key := hs.norm_le e₀ hes₀ hen₀ hed₀ (T y) hy₀
    have hd₀ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₀ (T y) := by
      by_contra hd
      have h1 : Stab.planeDeriv e₀ (T y) 1 = 0 :=
        congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (mfderiv_zero_of_not_mdifferentiableAt hd)
      have h2 : metricAt A₀.metric (e₀ (T y)) 0 0 = 0 := map_zero _
      have h3 := (key 1).trans_eq (congrArg ((K : ℝ) * ·) ((inner_congr _ rfl h1 h1).trans h2))
      norm_num at h3
    have hTd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) T y :=
      hT.diffeomorph.mdifferentiable (by simp) y
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y := by
      refine ((G.symm.mdifferentiable (by simp) _).comp y (hd₀.comp y hTd)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      exact ((congrArg G.symm (he₀ z)).trans (G.symm_apply_apply _)).symm
    have hv : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (e y) (Stab.planeDeriv e y v)) =
        Stab.planeDeriv e₀ (T y) (σ * v : ℂ) :=
      (mfderiv_comp_vector hd (G.mdifferentiable (by simp) _) (k := e₀ ∘ T)
        (Eventually.of_forall fun z => (he₀ z).symm) v).trans
        ((mfderiv_comp_vector hTd hd₀ .rfl v).symm.trans
          (congrArg (Stab.planeDeriv e₀ (T y)) (hT.mfderiv_apply y v)))
    rw [← hT.norm_mul_eq v]
    refine (key (σ * v)).trans_eq (congrArg ((K : ℝ) * ·) ?_)
    refine Eq.trans ?_ (inner_pulledData_of_mdifferentiable (D := N.model hc) (Z := Z) hGc A₁ _ _
      _).symm
    rw [hg]
    exact inner_congr _ (he₀ y) hv.symm hv.symm
  · refine (isPath_pulledData_iff (P := N.model hc) Z A₁ X).2 ?_
    have h1 : (markedData (D := markedDiagram (N.model hc) Z) X A₁).nearDiagonal =
        (markedData (D := N₀.model hc₀) X A₀).nearDiagonal :=
      (nearDiagonal_markedData (D := markedDiagram (N.model hc) Z) X A₁).trans
        ((congrArg _ hV).trans (nearDiagonal_markedData (D := N₀.model hc₀) X A₀).symm)
    have h2 := eq_metric_markedData (D := markedDiagram (N.model hc) Z) (Y := X) (A := A₁)
      (g := (markedData (D := N₀.model hc₀) X A₀).metric) fun x v w =>
        (metric_markedData (D := N₀.model hc₀) X A₀ x v w).trans (by rw [hg]; rfl)
    exact (iff_of_eq (congrArg₂ (fun V g => IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Q)
      h1 h2.symm)).2 hs.isPath
  · rintro s hs' y ⟨a, ha, _, ⟨x, ⟨hx, hx₀, hx1, hx2⟩, rfl⟩, rfl⟩ v
    refine hs.eq_I s hs' y ⟨_, ha, G (oldMap c x), ⟨x, ⟨hso ▸ hx, hN.source ▸ hx₀, ?_⟩,
      (hGo x hx).symm⟩, rfl⟩ v
    have hn := hN.norm_eq hT (hN.source ▸ hx₀)
    exact ⟨hn ▸ hx1, hn ▸ hx2⟩
  · intro s hs' p hp
    have hρ : √b / 2 ≤ 2 * √b := by linarith [Real.sqrt_nonneg b]
    obtain ⟨hp1, q, hq, hqp⟩ := (mem_splitChart_source _ _ _).1 hp
    have hout : ∀ a ∈ points p.1,
        a ∈ (neckOuter N₀.coord X.map.toHomeomorph (2 * √b)).source := fun a ha => by
      have ha := hp1 a ha
      have ha' : a ∈ (oldMap c₀).source := hso.subset ha.1.1
      refine ⟨⟨ha', fun h' => ha.1.2 ?_⟩, mem_univ _⟩
      have hpre : G.toHomeomorph ⁻¹' innerSide c₀ N₀.coord (2 * √b) =
          innerSide c N.coord (2 * √b) := Set.ext fun q => hin _ q
      rw [← hpre, ← G.toHomeomorph.preimage_closure]
      show G (oldMap c a) ∈ closure (innerSide c₀ N₀.coord (2 * √b))
      rw [hGo a ha.1.1]
      exact h'
    have hp₀ : p ∈ (splitChart (d := D.d) (neckOuter N₀.coord X.map.toHomeomorph (2 * √b))
        (isOpen_neckInner X.map.toHomeomorph (√b / 2))
        (disjoint_neckOuter_neckInner X.map.toHomeomorph hρ)).source :=
      (mem_splitChart_source _ _ _).2 ⟨hout, G q, (hin _ _).2 hq, hqp⟩
    obtain ⟨L, hL, hLJ, hLs⟩ := hs.split s hs' p hp₀
    refine ⟨L, hL, ?_, fun ξ τ => ?_⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, hup⟩
      exact hLJ ⟨_, ⟨T u, (hU u hu).1, (hGn u (hU u hu).2).symm⟩, hup⟩
    · have hfix : ∀ a ∈ (neckOuter N.coord (markedThrough Z X).map.toHomeomorph (2 * √b)).source,
          neckOuter N.coord (markedThrough Z X).map.toHomeomorph (2 * √b) a =
            neckOuter N₀.coord X.map.toHomeomorph (2 * √b) a := fun a ha =>
        congrArg X.map (hGo a ha.1.1)
      have hmap := map_eq_map_of_eqOn fun a ha => hfix a (hp1 a ha)
      have hder := splitDeriv_congr (isOpen_neckInner (markedThrough Z X).map.toHomeomorph (√b / 2))
        (isOpen_neckInner X.map.toHomeomorph (√b / 2))
        (disjoint_neckOuter_neckInner (markedThrough Z X).map.toHomeomorph hρ)
        (disjoint_neckOuter_neckInner X.map.toHomeomorph hρ) hfix hp
      rw [hder, hmap]
      exact hLs ξ τ

end Turn

section Motion

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
  {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {ha' : N.Misses a} {hb' : N.Misses b}
  {X : SurfaceMotion E} {X' : SurfaceMotion (N.model hc)} {σ : ℂ} {T : AngleTorus → AngleTorus}
  (hT : IsTorusTurn T σ)
  (hX : ∀ x ∈ (N.coord.coord 0).source, X.map x ∈ (N.coord.coord 0).source ∧
    N.coord.coord 0 (X.map x) = σ * N.coord.coord 0 x)

include hT hX in
/-- The points outside the disc are carried to such points. -/
theorem SurfaceMotion.notMem_source {x : E.Surface} (hx : x ∉ (N.coord.coord 0).source) :
    X.map x ∉ (N.coord.coord 0).source := fun h => by
  have ht : σ * N.coord.coord 0 (X.map x) ∈ (N.coord.coord 0).target := by
    have := (N.coord.coord 0).map_source h
    rw [N.target, mem_ball_zero_iff] at this ⊢
    rwa [hT.norm_mul_eq]
  have hz := (N.coord.coord 0).map_target ht
  obtain ⟨h1, h2⟩ := hX _ hz
  rw [(N.coord.coord 0).right_inv ht, ← mul_assoc, hT.mul_self, one_mul] at h2
  exact hx (X.map.injective ((N.coord.coord 0).injOn h1 h h2) ▸ hz)

include hT hX in
/-- The stretch of the disc commutes with the turn. -/
private theorem discStretch_turn (t : ℝ) (x : E.Surface) :
    discStretch N.coord N.target t (X.map x) = X.map (discStretch N.coord N.target t x) := by
  have hs := (exists_stretchFlow N.coord N.target (a := 2) (b := 3) two_pos (by norm_num)
    (by norm_num)).choose_spec.choose_spec
  by_cases hxs : x ∈ (N.coord.coord 0).source
  · obtain ⟨h1, h2⟩ := hX x hxs
    obtain ⟨h3, h4⟩ := hs.2.2.2.2.1 t x hxs
    obtain ⟨h5, h6⟩ := hs.2.2.2.2.1 t _ h1
    obtain ⟨h7, h8⟩ := hX _ h3
    refine (N.coord.coord 0).injOn h5 h7 (h6.trans (Eq.trans ?_ h8.symm))
    rw [h4, h2, hT.norm_mul_eq]
    ring
  · exact (hs.2.2.1 t _ (.inl (SurfaceMotion.notMem_source hT hX hxs))).trans
      (congrArg X.map (hs.2.2.1 t x (.inl hxs)).symm)

/-- The circles moved first or with the marking. -/
private theorem markedDiagram_marked (Y : MarkedSurface E.Surface) :
    markedDiagram (withCircles (X.isDiagramFamily ha) (X.isDiagramFamily hb)
      (X.crosses ha hb hx)) Y = markedDiagram (withCircles ha hb hx) (X.marked Y) := by
  have hw : Y.map ∘ E.w = (X.marked Y).map ∘ E.w :=
    funext fun m => congrArg Y.map (congrFun X.comp_w m).symm
  simp only [markedDiagram, PointedDiagram.pushforward]
  congr 1

include hT hX in
/-- **Necks under sewn diffeomorphisms**: a diffeomorphism of the model that is the identity or the
half turn on the torus carries short necks to short necks. -/
theorem IsNeckOver.turned
    (hX' : ∀ x ∈ (oldMap c).source, X'.map (oldMap c x) = oldMap c (X.map x))
    (hX'' : ∀ y ∈ (newMap c).source, X'.map (newMap c y) = newMap c (T y))
    {h₁ : N.Misses (X.family a)} {h₂ : N.Misses (X.family b)} {Y : MarkedSurface E.Surface}
    {A : AnalyticData (withCircles ha hb hx)}
    {A₁ : AnalyticData (withCircles (X.isDiagramFamily ha) (X.isDiagramFamily hb)
      (X.crosses ha hb hx))}
    (hA : (markedData (D := withCircles ha hb hx) (X.marked Y) A).nearDiagonal =
      (markedData (D := withCircles (X.isDiagramFamily ha) (X.isDiagramFamily hb)
        (X.crosses ha hb hx)) Y A₁).nearDiagonal)
    (hA' : (markedData (D := withCircles ha hb hx) (X.marked Y) A).metric =
      (markedData (D := withCircles (X.isDiagramFamily ha) (X.isDiagramFamily hb)
        (X.crosses ha hb hx)) Y A₁).metric)
    {J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace Y.Carrier E.d)}
    {U : Set AngleTorus} {K : ℝ≥0} {r l : ℝ} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
    {W : MarkedSurface (N.model hc).Surface}
    {Q : EndomorphismPath 𝓘(ℝ, Fin (E.d + 1) → ℂ) (SymmetricProductSpace W.Carrier (E.d + 1))}
    (h : IsNeckOver (Z := Y) (N.ofCircles (X.isDiagramFamily ha) (X.isDiagramFamily hb)
      (X.crosses ha hb hx) h₁ h₂) hc A₁ J U K r P l W Q) :
    IsNeckOver (Z := X.marked Y) (N.ofCircles ha hb hx ha' hb') hc A J
      (T ⁻¹' U ∩ (newMap c).source) K r (fun y => P (T y)) l (X'.marked W) Q := by
  revert h
  suffices key : ∀ (W : MarkedSurface (ModelSurface c))
      (Q : EndomorphismPath 𝓘(ℝ, Fin (E.d + 1) → ℂ) (SymmetricProductSpace W.Carrier (E.d + 1))),
      IsNeckOver (Z := Y) (N.ofCircles (X.isDiagramFamily ha) (X.isDiagramFamily hb)
        (X.crosses ha hb hx) h₁ h₂) hc A₁ J U K r P l W Q →
      IsNeckOver (Z := X.marked Y) (N.ofCircles ha hb hx ha' hb') hc A J
        (T ⁻¹' U ∩ (newMap c).source) K r (fun y => P (T y)) l (X'.marked W) Q from key W Q
  rintro _ _ ⟨N', hN, t, ht, hl, hc', N₁, hr, hc₁, V, A', Q, hs⟩
  clear X
  have e := markedDiagram_marked (X := X) (ha := ha) (hb := hb) (hx := hx) Y
  -- the same neck for the marking with the diffeomorphism
  let N₂ : NeckPlace (markedDiagram (withCircles ha hb hx) (X.marked Y)) :=
    ⟨N₁.coord, N₁.target, N₁.disjoint_of_eq e HEq.rfl⟩
  obtain ⟨A₂, hs₂⟩ := hs.exists_of_eq (N₂ := N₂) hc₁
    (A₂ := markedData (D := withCircles ha hb hx) (X.marked Y) A) (J₂ := J) (X₂ := V) (Q₂ := Q) e
    HEq.rfl HEq.rfl (heq_of_eq hA.symm) (heq_of_eq hA'.symm) HEq.rfl HEq.rfl HEq.rfl
  -- the turned disc
  obtain ⟨n', hn'⟩ := exists_isTurnedCoordinate hT N'.coord N'.target
  obtain ⟨n₁, hn₁⟩ := exists_isTurnedCoordinate hT N₁.coord N₁.target
  obtain ⟨c'', hc''⟩ := exists_isTurnedCoordinate hT _ hc'.target
  let M' : NeckPlace (markedDiagram (withCircles ha hb hx) (X.marked Y)) :=
    ⟨n', hn'.target, by rw [hn'.source]; exact N'.disjoint_of_eq e HEq.rfl⟩
  let M₁ : NeckPlace (markedDiagram (withCircles ha hb hx) (X.marked Y)) :=
    ⟨n₁, hn₁.target, by rw [hn₁.source]; exact N₁.disjoint_of_eq e HEq.rfl⟩
  have hM : IsMatched N.coord M'.coord (X.marked Y).map :=
    { target := N.target
      target' := hn'.target
      mem_source := fun x hx => hn'.source ▸ hN.mem_source _ (hX x hx).1
      coord_eq := fun x hx => by
        obtain ⟨h1, h2⟩ := hX x hx
        refine (hn'.coord_eq _ (hN.mem_source _ h1)).trans ?_
        rw [hN.coord_eq _ h1]
        exact (congrArg (σ * ·) h2).trans (by rw [← mul_assoc, hT.mul_self, one_mul]) }
  have hsrc : (newMap c'').source = (newMap c).source :=
    (newMap_source c'' hc''.target).trans (newMap_source c hc.target).symm
  obtain ⟨G, hG, hGo, hGn⟩ := hc''.exists_diffeomorph hT
  obtain ⟨A₃, hs₃⟩ := hs₂.turned hT (N := M₁) hn₁ hc'' (hc''.isShrunkCoordinate hT hn₁ hc₁) hG hGo
    hGn (U' := T ⁻¹' U ∩ (newMap c).source) fun y hy => ⟨hy.1, hsrc.superset hy.2⟩
  let V' : MarkedSurface (ModelSurface c'') := markedThrough ⟨_, G, hG⟩ V
  have hneck := IsNeckOver.mk (N := N.ofCircles ha hb hx ha' hb') (hc := hc) (Z := X.marked Y)
    (A := A) (J := J) (U := T ⁻¹' U ∩ (newMap c).source) (K := K) (r := r) (P := fun y => P (T y))
    (b := l) M' hM t ht hl (hc''.isShrunkCoordinate hT hn' hc') M₁
    (hn₁.isShrunkCoordinate hT hn' hr) (hc''.isShrunkCoordinate hT hn₁ hc₁)
    V' A₃ Q hs₃
  refine hneck.of_eq (markedSurface_ext _ _ fun q => congrArg V.map ?_) HEq.rfl
  have hc₂ := hc''.isShrunkCoordinate hT hn' hc'
  have h₁ := hM.stretched hc ht hc₂
  have h₂ := hN.stretched hc ht hc'
  obtain ⟨k, hk⟩ := exists_isTurnedCoordinate hT c hc.target
  rcases mem_oldMap_target_or c q with hq | hq
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (oldMap c).source, oldMap c x = q :=
      ⟨_, (oldMap c).map_target hq, (oldMap c).right_inv hq⟩
    have hXx : X.map x ∈ (oldMap c).source := by
      obtain ⟨n, hn⟩ := exists_isTurnedCoordinate hT N.coord N.target
      have hm : IsMatched n N.coord X.map := ⟨hn.target, N.target, fun x hx =>
        (hX x (hn.source ▸ hx)).1, fun x hx => (hX x (hn.source ▸ hx)).2.trans
          (hn.coord_eq x (hn.source ▸ hx)).symm⟩
      exact (hm.shrunk (hk.isShrunkCoordinate hT hn hc) hc).mem_oldMap_source
        ((hk.oldMap_source_eq hT).superset hx)
    exact (congrArg G (sewnDiffeomorph_oldMap h₁ hx)).trans ((hGo _ (h₁.mem_oldMap_source hx)).trans
      ((congrArg (fun x => oldMap _ (Y.map x)) (discStretch_turn hT hX t x).symm).trans
        ((sewnDiffeomorph_oldMap h₂ hXx).symm.trans
          (congrArg (sewnDiffeomorph h₂) (hX' x hx).symm))))
  · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (newMap c).source, newMap c y = q :=
      ⟨_, (newMap c).map_target hq, (newMap c).right_inv hq⟩
    have hTy : T y ∈ (newMap c).source := by
      refine (hk.mem_newMap_source_iff hT _).1 ?_
      rwa [newMap_source k hk.target, ← newMap_source c hc.target]
    exact (congrArg G (sewnDiffeomorph_newMap h₁ hy)).trans ((hGn _ (hsrc.superset hy)).trans
      ((sewnDiffeomorph_newMap h₂ hTy).symm.trans (congrArg (sewnDiffeomorph h₂) (hX'' y hy).symm)))

end Motion

end FurtherProofs.FloerNaturality
