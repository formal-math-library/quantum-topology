/-
One choice of data for plain paths over all marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlacesOver
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.SameAreaBound

/-!
# Data for plain paths

When the tuples with a point in the disc of a neck are in the open set of the data, one choice of
data on the surface of the neck serves the plain paths over all marked surfaces and of all small
sizes. Short necks over these surfaces have data with one constant.

## Main definitions

* `FurtherProofs.FloerNaturality.torusComplexStructure`: the complex structure of the torus.

## Main results

* `FurtherProofs.FloerNaturality.NeckPlace.IsQuiet.isNearlySymmetricPathFor_plainPath`: plain
  paths are nearly symmetric for all metrics that are the old one off the disc.
* `FurtherProofs.FloerNaturality.NeckPlace.IsQuiet.exists_plainData`: the data for plain paths.
* `FurtherProofs.FloerNaturality.NeckPlace.IsQuiet.exists_isNeckData_marked`: the data of short
  necks.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FloerAnalysis.PairBlend FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Split

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] [Nonempty S'] {d : ℕ}

/-- The tuples off the open set of a split path. -/
theorem compl_splitNearDiagonal (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W)
    (hd : Disjoint f.target W) {K₀ : Set S} {K₁ : Set S'} {V : Set (SymmetricProductSpace S d)}
    (hK₀ : K₀ ⊆ f.source) (hK₁ : K₁ ⊆ W) (hV : ∀ x, (∃ a ∈ points x, a ∉ K₀) → x ∈ V) :
    (splitNearDiagonal f hW hd K₀ K₁ V)ᶜ =
      (fun p => appendPoint (SymmetricProductSpace.map f p.1, p.2)) '' (Vᶜ ×ˢ K₁) := by
  ext y
  simp only [splitNearDiagonal, mem_compl_iff, mem_union, not_or, not_not]
  constructor
  · rintro ⟨⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩, h⟩
    exact ⟨(x, e), ⟨fun hxV => h ⟨(x, e), ⟨⟨hxV, mem_univ _⟩, (mem_splitChart_source _ _ _).2
      ⟨fun a ha => hK₀ (hx a ha), hK₁ he⟩⟩, rfl⟩, he⟩, rfl⟩
  · rintro ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩
    have hxK : ∀ a ∈ points x, a ∈ K₀ := fun a ha => by_contra fun h => hx (hV x ⟨a, ha, h⟩)
    refine ⟨⟨(x, e), ⟨hxK, he⟩, rfl⟩, ?_⟩
    rintro ⟨⟨x', e'⟩, ⟨⟨hV', -⟩, hs⟩, h⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj ((splitChart f hW hd).injOn hs ((mem_splitChart_source _ _ _).2
      ⟨fun a ha => hK₀ (hxK a ha), hK₁ he⟩) h)
    exact hx hV'

end Split

section Plain

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D}
  {c : BoundaryCoordinates D.Surface 1} {l : ℝ} (hc : IsShrunkCoordinate c N.coord l)

/-- The complex structure of the torus. -/
def torusComplexStructure : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus :=
  fun _ => (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

/-- The model itself is a marked neck. -/
theorem isNeckMarking_refl (c : BoundaryCoordinates D.Surface 1) :
    IsNeckMarking c torusComplexStructure (.refl (ModelSurface c)) where
  old _ hx u := mfderiv_mul_I (oldMap c) (contMDiffOn_oldMap c).1 hx u
  new _ hy u := mfderiv_mul_I (newMap c) (contMDiffOn_newMap c).1 hy u

include hc

/-- The tuples off the open set of quiet data on a neck. -/
theorem NeckPlace.IsQuiet.compl_neckNearDiagonal (hA : N.IsQuiet A) :
    (neckNearDiagonal c A.nearDiagonal)ᶜ =
      (fun p => appendPoint (SymmetricProductSpace.map (oldMap c) p.1, p.2)) ''
        (A.nearDiagonalᶜ ×ˢ torusCore c) :=
  compl_splitNearDiagonal _ _ _ (wideCore_subset c) (torusCore_subset_band c hc.target)
    fun x ⟨a, ha, hac⟩ => by
      obtain ⟨v, hv, rfl⟩ := not_not.1 hac
      exact hA x ⟨_, ha, ((hc.mem_source _).1 ((c.coord 0).map_target
        (hc.target ▸ ball_subset_ball (by norm_num) hv))).1⟩

/-- **Plain paths of quiet data** are nearly symmetric for every metric that is the old one off the
disc. -/
theorem NeckPlace.IsQuiet.isNearlySymmetricPathFor_plainPath (hA : N.IsQuiet A)
    {J : D.target.Path D.d} (hJ : A.IsPath J) (hl : 16 * l ≤ 1) {U : Set AngleTorus}
    {χ : AngleTorus → ℝ} (hχ : IsCrossingCutoff U χ)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p} (hg : IsInvariantI g)
    (hgA : ∀ x, ¬ (x ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 x‖ < 7 / 2) → ∀ v w : ℂ,
      g.inner (oldMap c x) (Stab.planeDeriv (oldMap c) x v) (Stab.planeDeriv (oldMap c) x w) =
        A.metric.inner x v w) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (neckNearDiagonal c A.nearDiagonal) g
      (show EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (SymmetricProductSpace (ModelSurface c) (D.d + 1)) from
          N.plainPath χ J (.refl (ModelSurface c))) := by
  have hl0 := hc.pos
  obtain ⟨hf, hf'⟩ := (isNeckMarking_refl c).contMDiffOn_neckOuter N.coord (1 / 2)
  have hgA' := A.isInvariantI_metric
  set K₀ : Set D.Surface := ((N.coord.coord 0).symm '' ball 0 (7 / 2))ᶜ with hK₀
  have hb1 : ball (0 : ℂ) (7 / 2) ⊆ (N.coord.coord 0).target := by
    rw [N.target]; exact ball_subset_ball (by norm_num)
  have hK₀m : ∀ a, a ∉ K₀ ↔ a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ < 7 / 2 := by
    refine fun a => ⟨fun ha => ?_, fun ha => not_not.2
      ⟨_, mem_ball_zero_iff.2 ha.2, (N.coord.coord 0).left_inv ha.1⟩⟩
    obtain ⟨w, hw, rfl⟩ := not_not.1 ha
    exact ⟨(N.coord.coord 0).map_target (hb1 hw), by
      rw [(N.coord.coord 0).right_inv (hb1 hw)]; exact mem_ball_zero_iff.1 hw⟩
  have hK₀c : IsCompact K₀ := ((N.coord.coord 0).symm.isOpen_image_of_subset_source isOpen_ball
    hb1).isClosed_compl.isCompact
  have hK₀f : K₀ ⊆ (neckOuter N.coord (MarkedSurface.refl (ModelSurface c)).map.toHomeomorph
      (1 / 2)).source := fun a ha =>
    (mem_neckOuter_source hc (by linarith) (by norm_num) _).2 fun h =>
      (hK₀m a).2 ⟨h.1, by linarith [h.2]⟩ ha
  obtain ⟨hχs, hχ0⟩ := contMDiff_torusFunction (c := c) hc.target hχ.contMDiff (fun e he => by
    by_contra h0
    obtain ⟨w, hw, rfl⟩ := he
    exact (hχ.mem_of_ne_zero _ h0).2 ((torusCoordinates.coord 0).map_target
      (torusCoordinates_target ▸ ball_subset_ball (by norm_num) hw)))
  have hχI : ∀ z, torusFunction c χ z ∈ Icc (0 : ℝ) 1 := fun z => by
    rw [torusFunction]
    split_ifs
    exacts [hχ.mem_Icc _, ⟨le_rfl, zero_le_one⟩]
  have hcore : torusCore c ⊆ innerSide c N.coord (1 / 2) := by
    rintro _ ⟨e, he, rfl⟩
    refine Or.inl ((newMap c).map_source ?_)
    rw [newMap_source c hc.target]
    exact fun h => he (image_mono (closedBall_subset_ball (by norm_num)) h)
  have hVK : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ K₀) →
      x ∈ A.nearDiagonal := fun x ⟨a, ha, ha0⟩ => hA x ⟨a, ha, ((hK₀m a).1 ha0).1⟩
  have hW : torusCore c ⊆ neckInner N.coord
      (MarkedSurface.refl (ModelSurface c)).map.toHomeomorph (1 / 2) :=
    hcore.trans (image_id _).superset
  have hsplit := isNearlySymmetricPathFor_splitPath _
    (isOpen_neckInner (c₀ := N.coord) (MarkedSurface.refl (ModelSurface c)).map.toHomeomorph
      (1 / 2)) (disjoint_neckOuter_neckInner _ le_rfl) hf hf' (K₀ := K₀) (K₁ := torusCore c)
    (V := A.nearDiagonal) (g := A.metric) hK₀c hK₀f (isCompact_torusCore c hc.target) hW
    A.diagonal_subset hVK hgA' hJ hχs (fun e => hχI _)
    (fun e he => hχ0 _ he) hg fun x hx v w => hgA x (fun h => (hK₀m x).2 h hx) v w
  have hV := (compl_splitNearDiagonal (neckOuter N.coord
    (MarkedSurface.refl (ModelSurface c)).map.toHomeomorph (1 / 2)) (isOpen_neckInner _ (1 / 2))
    (disjoint_neckOuter_neckInner _ le_rfl) hK₀f hW hVK).trans (hA.compl_neckNearDiagonal hc).symm
  exact compl_injective hV ▸ hsplit

end Plain

/-- The areas of data on a marked surface, along holomorphic maps that match. -/
theorem metricAt_markedData_of_eventuallyEq {D : PointedDiagram} {X : MarkedSurface D.Surface}
    {B : AnalyticData D} {T T' : Type*} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
    [TopologicalSpace T'] [ChartedSpace ℂ T'] [RiemannSurface T'] {φ : T → T'}
    {e : T → D.Surface} {e' : T' → X.Carrier} {x : T} (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e x)
    (he' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e' (φ x)) (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x)
    (h : X.map ∘ e =ᶠ[𝓝 x] e' ∘ φ) (a b : ℂ) :
    metricAt (markedData X B).metric (e' (φ x))
        (Stab.planeDeriv e' (φ x) (Complex.I * Stab.planeDeriv φ x a))
        (Stab.planeDeriv e' (φ x) (Stab.planeDeriv φ x b)) =
      metricAt B.metric (e x) (Stab.planeDeriv e x (Complex.I * a)) (Stab.planeDeriv e x b) := by
  have hcomp : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map (e x) : ℂ →L[ℝ] ℂ).comp (Stab.planeDeriv e x) =
      (Stab.planeDeriv e' (φ x)).comp (Stab.planeDeriv φ x) :=
    (mfderiv_comp x (X.map.mdifferentiable (by simp) _)
      (mdifferentiableAt_real_of_complex he)).symm.trans
      (h.mfderiv_eq.trans (mfderiv_comp x (mdifferentiableAt_real_of_complex he') hφ))
  have h1 := metric_markedData X B (e x) (Stab.planeDeriv e x a) (Stab.planeDeriv e x b)
  rw [show Stab.planeDeriv e x (Complex.I * a) = Complex.I * Stab.planeDeriv e x a from
      ModuliTransport.mfderiv_real_smul_I he a,
    show Stab.planeDeriv e' (φ x) (Complex.I * Stab.planeDeriv φ x a) =
      Complex.I * Stab.planeDeriv e' (φ x) (Stab.planeDeriv φ x a) from
        ModuliTransport.mfderiv_real_smul_I he' _]
  refine Eq.trans ?_ h1
  rw [← show X.map (e x) = e' (φ x) from h.self_of_nhds]
  exact congrArg₂ (fun u v : ℂ => metricAt (markedData X B).metric (X.map (e x)) (Complex.I * u) v)
    (DFunLike.congr_fun hcomp a).symm (DFunLike.congr_fun hcomp b).symm

/-- Data on two surfaces whose metrics match along a holomorphic map have this property on marked
surfaces too. -/
theorem metric_markedData_of_eventuallyEq {D D' : PointedDiagram} {Z : MarkedSurface D.Surface}
    {A : AnalyticData D} {X : MarkedSurface D'.Surface} {B : AnalyticData D'}
    {e : D.Surface → D'.Surface} {e' : Z.Carrier → X.Carrier} {x : D.Surface}
    (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e x) (he' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e' (Z.map x))
    (h : X.map ∘ e =ᶠ[𝓝 x] e' ∘ Z.map) (hB : ∀ v w : ℂ, B.metric.inner (e x)
      (Stab.planeDeriv e x v) (Stab.planeDeriv e x w) = A.metric.inner x v w) (v w : ℂ) :
    (markedData X B).metric.inner (e' (Z.map x)) (Stab.planeDeriv e' (Z.map x) v)
      (Stab.planeDeriv e' (Z.map x) w) = (markedData Z A).metric.inner (Z.map x) v w := by
  have hL : Surjective (Stab.planeDeriv Z.map x) :=
    (Z.map.mfderivToContinuousLinearEquiv (by simp) x).surjective
  obtain ⟨a, ha⟩ := hL (-(Complex.I * v))
  obtain ⟨b, rfl⟩ := hL w
  obtain rfl : v = Complex.I * Stab.planeDeriv Z.map x a := by
    rw [ha, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  exact (metricAt_markedData_of_eventuallyEq he he' (Z.map.mdifferentiable (by simp) x) h a b).trans
    ((hB _ _).trans (metric_markedData Z A x a b).symm)

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D}

/-- **One choice of data** for the plain paths over all marked surfaces and all small sizes. -/
theorem NeckPlace.IsQuiet.exists_plainData (hA : N.IsQuiet A) {c : BoundaryCoordinates D.Surface 1}
    (hc : IsShrunkCoordinate c N.coord (1 / 2)) :
    ∃ B : AnalyticData (N.model hc), ∀ (Z : MarkedSurface D.Surface) (M : PlaceOver N Z)
      (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)),
      (markedData Z A).IsPath J → 8 * Real.exp (-M.length) ≤ 1 → ∀ U χ, IsCrossingCutoff U χ →
        (markedData (D := N.model hc) (M.surface hc) B).IsPath (M.plainPath χ J) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : CompactSpace (ModelSurface c) := compactSpace_modelSurface c hc.target
  obtain ⟨g, hg, hgA⟩ := exists_hermitianMetric_agreeing (oldPiece c) (contMDiffOn_oldPiece c).1
    (contMDiffOn_oldPiece c).2 A.metric A.isInvariantI_metric (isCompact_wideCore hc.target)
    (wideCore_subset c)
  obtain ⟨B, -, hB, rfl⟩ := exists_modelData_metric hc.target
    (disjoint_source_of_shrunk hc N.disjoint)
    (fun x ⟨a, ha, hac⟩ => hA x ⟨a, ha, ((hc.mem_source a).1 hac).1⟩) hg
  refine ⟨B, fun Z ⟨N', hN, t, ht, c', hc'⟩ J hJ hl U χ hχ => ?_⟩
  set h := hN.stretched hc ht hc'
  set X := sewnMarking (stretchedSurface N.coord N.target Z t) h
  have hkey : ∀ x ∉ A.nearDiagonal, ∀ y ∉ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2),
      symmetricHomeomorph X.map
          (appendPoint (SymmetricProductSpace.map (oldMap c) x, newMap c y)) =
        appendPoint (SymmetricProductSpace.map (oldMap c') (symmetricHomeomorph Z.map x),
          newMap c' y) := fun x hx y hy => by
    obtain ⟨p, rfl⟩ := mk_surjective x
    have hp : ∀ k, p k ∉ (N.coord.coord 0).source := fun k hk =>
      hx (hA _ ⟨_, mem_points_mk.2 ⟨k, rfl⟩, hk⟩)
    rw [map_mk, appendPoint_mk, show symmetricHomeomorph Z.map (SymmetricProductSpace.mk p) =
      SymmetricProductSpace.mk (Z.map ∘ p) from symmetricMap_mk _ _, map_mk, appendPoint_mk]
    refine (symmetricMap_mk X.map _).trans
      (congrArg SymmetricProductSpace.mk (funext fun i => Fin.cases ?_ (fun k => ?_) i))
    · refine sewnDiffeomorph_newMap h ?_
      rw [newMap_source c hc.target]
      exact fun h => hy (image_mono (closedBall_subset_ball (by norm_num)) h)
    · exact (sewnDiffeomorph_oldMap h (hc.mem_oldMap_source fun h => hp k h.1)).trans
        (congrArg (oldMap c') (stretchedSurface_map Z t (.inl (hp k))))
  have hV : (markedData (D := N.model hc) X B).nearDiagonal =
      neckNearDiagonal c' (markedData Z A).nearDiagonal := by
    refine ((nearDiagonal_markedData (D := N.model hc) X B).trans (congrArg _ hB)).trans
      (compl_injective ((image_compl_eq (symmetricHomeomorph X.map).bijective).symm.trans
        ((congrArg _ (hA.compl_neckNearDiagonal hc)).trans
          (Eq.trans ?_ ((hA.marked hN).compl_neckNearDiagonal hc').symm))))
    ext q
    constructor
    · rintro ⟨_, ⟨⟨x, _⟩, ⟨hx, ⟨y, hy, rfl⟩⟩, rfl⟩, rfl⟩
      refine ⟨(symmetricHomeomorph Z.map x, newMap c' y), ⟨fun hm => hx ?_, ⟨y, hy, rfl⟩⟩,
        (hkey x hx y hy).symm⟩
      obtain ⟨x', hx', e⟩ := (nearDiagonal_markedData Z A).le hm
      exact (symmetricHomeomorph Z.map).injective e ▸ hx'
    · rintro ⟨⟨x', _⟩, ⟨hx', ⟨y, hy, rfl⟩⟩, rfl⟩
      obtain ⟨x, rfl⟩ := (symmetricHomeomorph Z.map).surjective x'
      have hx : x ∉ A.nearDiagonal := fun hx =>
        hx' ((nearDiagonal_markedData Z A).ge (mem_image_of_mem _ hx))
      exact ⟨_, ⟨(x, newMap c y), ⟨hx, ⟨y, hy, rfl⟩⟩, rfl⟩, hkey x hx y hy⟩
  have key := (hA.marked hN).isNearlySymmetricPathFor_plainPath hc' hJ (by linarith) hχ
    (markedData (D := N.model hc) X B).isInvariantI_metric fun x hx v w => by
      obtain ⟨x, rfl⟩ : ∃ a, Z.map a = x := Z.map.surjective x
      have hx' : ¬ (x ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 x‖ < 7 / 2) := fun h' =>
        hx ⟨hN.mem_source x h'.1, by rw [hN.coord_eq x h'.1]; exact h'.2⟩
      have h1 : x ∈ (oldMap c).source :=
        hc.mem_oldMap_source fun h' => hx' ⟨h'.1, by linarith [h'.2]⟩
      have h2 : Z.map x ∈ (oldMap c').source :=
        hc'.mem_oldMap_source fun h' => hx ⟨h'.1, by linarith [h'.2]⟩
      refine metric_markedData_of_eventuallyEq (D' := N.model hc)
        (((contMDiffOn_oldMap c).1.mdifferentiableOn (by simp)).mdifferentiableAt
          ((oldMap c).open_source.mem_nhds h1))
        (((contMDiffOn_oldMap c').1.mdifferentiableOn (by simp)).mdifferentiableAt
          ((oldMap c').open_source.mem_nhds h2)) ?_ (hgA x ?_) v w
      · have hcl : IsClosed ((N.coord.coord 0).symm '' closedBall 0 3) :=
          ((isCompact_closedBall _ _).image_of_continuousOn
            ((N.coord.coord 0).continuousOn_symm.mono
              (N.target ▸ closedBall_subset_ball (by norm_num)))).isClosed
        filter_upwards [(oldMap c).open_source.mem_nhds h1, hcl.isOpen_compl.mem_nhds (x := x) (by
          rintro ⟨u, hu, rfl⟩
          have hu' : u ∈ (N.coord.coord 0).target :=
            N.target ▸ closedBall_subset_ball (by norm_num) hu
          refine hx' ⟨(N.coord.coord 0).map_target hu', ?_⟩
          rw [(N.coord.coord 0).right_inv hu']
          linarith [mem_closedBall_zero_iff.1 hu])] with a ha ha'
        refine (sewnDiffeomorph_oldMap h ha).trans
          (congrArg (oldMap c') (stretchedSurface_map Z t ?_))
        by_contra! h'
        exact ha' ⟨_, mem_closedBall_zero_iff.2 h'.2.le, (N.coord.coord 0).left_inv h'.1⟩
      · rintro ⟨u, hu, rfl⟩
        have hu' : u ∈ (c.coord 0).target := hc.target ▸ ball_subset_ball (by norm_num) hu
        obtain ⟨h3, h4⟩ := (hc.mem_source _).1 ((c.coord 0).map_target hu')
        exact hx' ⟨h3, by linarith⟩
  rw [← hV] at key
  exact key

/-- **Data of short necks with one constant** over all marked surfaces. -/
theorem NeckPlace.IsQuiet.exists_isNeckData_marked {D : PointedDiagram} {N : NeckPlace D}
    {A : AnalyticData D} (hA : N.IsQuiet A) : ∃ K : ℝ≥0, ∀ (Z : MarkedSurface D.Surface)
      (N' : NeckPlace (markedDiagram D Z)), IsMatched N.coord N'.coord Z.map →
      ∀ (l : ℝ) (c' : BoundaryCoordinates Z.Carrier 1) (hc' : IsShrunkCoordinate c' N'.coord l),
        64 * l ≤ 1 → ∃ B : AnalyticData (N'.model hc'),
          B.nearDiagonal = neckNearDiagonal c' (markedData Z A).nearDiagonal ∧
            IsNeckData N' hc' (markedData Z A) K B := by
  obtain ⟨K, hK⟩ := exists_isNeckData N A hA
  refine ⟨K, fun Z N' hN l c' hc' hl => ?_⟩
  obtain ⟨c, hc, -⟩ := exists_isShrunkCoordinate N.coord N.target hc'.pos hc'.le_one
  obtain ⟨A₀, -, -, hA₀⟩ := hK l c hc hl
  set h := hN.shrunk hc hc'
  set X := sewnMarking Z h with hX
  obtain ⟨B, -, hB, hg⟩ := exists_modelData_metric (D := markedDiagram D Z) (A := markedData Z A)
    hc'.target (disjoint_source_of_shrunk hc' N'.disjoint)
    (fun x ⟨a, ha, hac⟩ => hA.marked hN x ⟨a, ha, ((hc'.mem_source a).1 hac).1⟩)
    (markedData (D := N.model hc) X A₀).isInvariantI_metric
  have hl4 : 4 * l ≤ 2 * √l := by
    have h0 : √l ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    nlinarith [Real.sq_sqrt hc.pos.le, Real.sqrt_nonneg l]
  refine ⟨B, hB, ?_, ?_, ?_⟩
  · rw [hg]
    exact hasAreaBound_of_diffeomorph A₀.isInvariantI_metric
      (markedData (D := N.model hc) X A₀).isInvariantI_metric X.map
      (metric_markedData (D := N.model hc) X A₀) hA₀.hasAreaBound
  · intro x hx hxi v w
    obtain ⟨a, rfl⟩ : ∃ a, Z.map a = x := Z.map.surjective x
    have ha : a ∈ (oldMap c).source := by
      have := h.symm.mem_oldMap_source hx
      rwa [Z.map.symm_apply_apply] at this
    rw [hg]
    refine metric_markedData_of_eventuallyEq (D' := N.model hc) (X := X) (e' := oldMap c')
      (((contMDiffOn_oldMap c).1.mdifferentiableOn (by simp)).mdifferentiableAt
        ((oldMap c).open_source.mem_nhds ha))
      (((contMDiffOn_oldMap c').1.mdifferentiableOn (by simp)).mdifferentiableAt
        ((oldMap c').open_source.mem_nhds hx))
      (eventually_of_mem ((oldMap c).open_source.mem_nhds ha) fun _ => sewnDiffeomorph_oldMap h)
      (hA₀.metric_old a ha fun hi => hxi ?_) v w
    obtain ⟨h1, h2⟩ := (hc.oldMap_mem_innerSide_iff hl4 ha).1 hi
    exact (hc'.oldMap_mem_innerSide_iff hl4 hx).2
      ⟨hN.mem_source a h1, by rwa [hN.coord_eq a h1]⟩
  · intro e hes hen hed y hy v
    obtain ⟨e₀, hes₀, -, he₀, -, hen₀, hed₀⟩ := hc.exists_innerChart (by linarith)
    obtain ⟨e₁, hes₁, -, he₁, -, hen₁, hed₁⟩ := hc'.exists_innerChart (by linarith)
    have heq : EqOn e (X.map ∘ e₀) {y | l / 4 < ‖centredLift y‖} := by
      refine eqOn_innerChart hc' hen (fun z hz => ?_) hed fun ζ h1 h2 => ?_
      · rw [newMap_source c' hc'.target, ← newMap_source c hc.target] at hz
        exact (congrArg X.map (hen₀ hz)).trans (sewnDiffeomorph_newMap h hz)
      · obtain ⟨hx, hx₀, hxv⟩ := hc.symm_mem_oldMap_source h1 (by linarith)
        refine (congrArg X.map (hed₀ ζ h1 h2)).trans ((sewnDiffeomorph_oldMap h hx).trans
          (congrArg (oldMap c') ?_))
        rw [← (N'.coord.coord 0).left_inv (hN.mem_source _ hx₀), hN.coord_eq _ hx₀, hxv]
    have hy' : l / 4 < ‖centredLift y‖ := by rwa [hes] at hy
    have hnhds := e.open_source.mem_nhds hy
    rw [hes] at hnhds
    have hd₀ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e₀ y :=
      (he₀.mdifferentiableOn (by simp)).mdifferentiableAt (e₀.open_source.mem_nhds (hes₀ ▸ hy'))
    have hd₁ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e y :=
      ((he₁.mdifferentiableOn (by simp)).mdifferentiableAt
        (e₁.open_source.mem_nhds (hes₁ ▸ hy'))).congr_of_eventuallyEq
          ((eqOn_innerChart hc' hen hen₁ hed hed₁).eventuallyEq_of_mem hnhds)
    refine (hA₀.norm_le e₀ hes₀ hen₀ hed₀ y (hes₀ ▸ hy') v).trans_eq (congrArg ((K : ℝ) * ·) ?_)
    rw [hg]
    have h1 := metricAt_markedData_of_eventuallyEq (D := N.model hc) (X := X) (B := A₀) (φ := id)
      (e' := e) hd₀ hd₁ mdifferentiableAt_id (heq.eventuallyEq_of_mem hnhds).symm
        (-(Complex.I * v)) v
    have h2 : ∀ u, Stab.planeDeriv (id : AngleTorus → AngleTorus) y u = u := fun u => by
      rw [Stab.planeDeriv, mfderiv_id]
      rfl
    have h3 : Complex.I * -(Complex.I * v) = v := by
      rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
    rw [h2, h2, h3] at h1
    exact h1.symm

end FurtherProofs.FloerNaturality

end
