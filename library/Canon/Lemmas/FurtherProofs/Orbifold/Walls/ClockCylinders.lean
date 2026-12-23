/-
Cylinders in an orbifold for another time.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Clocks
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Products

/-!
# Cylinders for other clocks

Part of an orbifold is a cylinder with the time `t`.  If another time `θ` grows with `t`, then this
part is a cylinder with the time `θ` as well, for the metric of this clock.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsClock.exists_isIdentification`: the cylinder.
* `FurtherProofs.Orbifold.MetricFrame.IsClock.exists_isIdentification_of_mem`: cylinders near a
  point.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {n : ℕ} {T : MetricFrame I M (n + 1)} {S : MetricFrame J N n}
  {G : T.Stretch} {θ : M → ℝ} {y : M}

/-- At `y` the frames are changed in the direction of the first one.  Then the first of them is the
only one along which the time `θ` changes, with speed one. -/
private structure IsClockAt (G : T.Stretch) (θ : M → ℝ) (y : M) : Prop where
  exists_toFun_eq : ∃ g, G.toFun y = 1 + Matrix.vecMulVec g (Pi.single 0 1)
  frameDeriv_eq (i : Fin (n + 1)) :
    frameDeriv (T.stretch G).frame i θ y = (Pi.single 0 1 : Fin (n + 1) → ℝ) i

/-- Combinations with the matrices of a clock. -/
private theorem sum_toFun_smul {g : Fin (n + 1) → ℝ}
    (hg : G.toFun y = 1 + Matrix.vecMulVec g (Pi.single 0 1)) {X : Type*} [AddCommGroup X]
    [Module ℝ X] (v : Fin (n + 1) → X) (i : Fin (n + 1)) :
    ∑ l, G.toFun y i l • v l = v i + g i • v 0 := by
  rw [hg]
  simp [Matrix.one_apply, Matrix.vecMulVec_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply]

/-- The frames of the clock are those of the cylinder. -/
private theorem IsClockAt.mfderiv_frame (h : IsClockAt G θ y) {e κ : M → ℝ × N}
    (hκ : κ =ᶠ[𝓝 y] fun z => (θ z, (e z).2)) (hθ : MDifferentiableAt I 𝓘(ℝ, ℝ) θ y)
    (he : MDifferentiableAt I (𝓘(ℝ, ℝ).prod J) e y)
    (hf : ∀ i, mfderiv I (𝓘(ℝ, ℝ).prod J) e y (T.frame i y) = S.cylinder.frame i (e y))
    (i : Fin (n + 1)) :
    mfderiv I (𝓘(ℝ, ℝ).prod J) κ y ((T.stretch G).frame i y) = S.cylinder.frame i (κ y) := by
  obtain ⟨g, hg⟩ := h.exists_toFun_eq
  let f (i : Fin (n + 1)) : ℝ × E' := cylinderFrame S.frame i (e y)
  have h1 := (hθ.hasMFDerivAt.prodMk ((hasMFDerivAt_snd (e y)).comp y he.hasMFDerivAt)).mfderiv
  have h2 : (mfderiv I (𝓘(ℝ, ℝ).prod J) e y ((T.stretch G).frame i y) : ℝ × E') =
      f i + g i • f 0 :=
    ((map_sum (mfderiv I (𝓘(ℝ, ℝ).prod J) e y) (fun l => G.toFun y i l • T.frame l y)
      Finset.univ).trans (Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
        (congrArg (G.toFun y i l • ·) (hf l)))).trans (sum_toFun_smul hg f i)
  have h3 : (mfderiv I (𝓘(ℝ, ℝ).prod J) κ y ((T.stretch G).frame i y) : ℝ × E') =
      ((Pi.single 0 1 : Fin (n + 1) → ℝ) i, (f i).2) := by
    refine (congrArg (fun L : E →L[ℝ] ℝ × E' => L ((T.stretch G).frame i y))
      (hκ.mfderiv_eq.trans h1)).trans (Prod.ext (h.frameDeriv_eq i) ?_)
    refine (congrArg Prod.snd h2).trans ?_
    show (f i).2 + g i • (0 : E') = _
    rw [smul_zero, add_zero]
  refine h3.trans ?_
  rw [hκ.self_of_nhds]
  exact Fin.cases rfl (fun i => rfl) i

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {P : MetricBundle S V} {e κ : OpenPartialHomeomorph M (ℝ × N)}

/-- The fibres are turned as before. -/
private theorem transition_eventuallyEq_of_clock (hκ : ∀ y ∈ κ.source, κ y = (θ y, (e y).2))
    (k : S.Index) (l : T.Index) (hy : y ∈ κ.source) :
    (F.stretch G).transition P.cylinder κ k l =ᶠ[𝓝 y] F.transition P.cylinder e k l := by
  filter_upwards [κ.open_source.mem_nhds hy] with z hz
  have h1 : (κ z).2 = (e z).2 := (Prod.ext_iff.1 (hκ z hz)).2
  exact congrArg (fun x : N => ((F.turn l z).symm.trans
    (P.turn k x)).toContinuousLinearEquiv.toContinuousLinearMap) h1

/-- **Bundles over a cylinder** for another clock. -/
private theorem isIdentification_of_clock (h : F.IsIdentification P.cylinder e)
    (hs : κ.source ⊆ e.source) (hκ : ∀ y ∈ κ.source, κ y = (θ y, (e y).2))
    (hκ₁ : ContMDiffOn I (𝓘(ℝ, ℝ).prod J) ∞ κ κ.source)
    (hκ₂ : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ κ.symm κ.target) (hθ : ContMDiff I 𝓘(ℝ, ℝ) ∞ θ)
    (hG : ∀ y ∈ κ.source, IsClockAt G θ y) : (F.stretch G).IsIdentification P.cylinder κ := by
  have h1 {k : S.Index} {y : M} (hy : y ∈ κ.source) (hk : κ y ∈ S.cylinder.source k) :
      e y ∈ S.cylinder.source k := by
    rw [hκ y hy] at hk
    exact hk
  have h2 (k : S.Index) (l : T.Index) {y : M} (hy : y ∈ κ.source) :
      (F.stretch G).transition P.cylinder κ k l =ᶠ[𝓝 y] F.transition P.cylinder e k l :=
    transition_eventuallyEq_of_clock hκ k l hy
  refine ⟨⟨hκ₁, hκ₂, fun i y hy => ?_⟩, fun {k l y} hy hk hl => ?_, fun {k l y} i p hy hk hl => ?_⟩
  · exact (hG y hy).mfderiv_frame (Filter.eventually_of_mem (κ.open_source.mem_nhds hy) hκ)
      (hθ.mdifferentiable (by simp) y) ((h.contMDiffAt (hs hy)).mdifferentiableAt (by simp))
      (fun i => h.mfderiv_frame i y (hs hy)) i
  · exact (h.contMDiffAt_transition (hs hy) (h1 hy hk) hl).congr_of_eventuallyEq (h2 k l hy)
  · obtain ⟨g, hg⟩ := (hG y hy).exists_toFun_eq
    have h3 : frameDeriv (T.stretch G).frame i ((F.stretch G).transition P.cylinder κ k l) y =
        ∑ m, G.toFun y i m • frameDeriv T.frame m (F.transition P.cylinder e k l) y :=
      (congrArg (fun L : TangentSpace I y →L[ℝ] V →L[ℝ] V => L ((T.stretch G).frame i y))
        (h2 k l hy).mfderiv_eq).trans ((map_sum (mfderiv I 𝓘(ℝ, V →L[ℝ] V)
          (F.transition P.cylinder e k l) y) (fun m => G.toFun y i m • T.frame m y)
            Finset.univ).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _))
    have h4 : P.cylinder.form k i (κ y) = ∑ m, G.toFun y i m • P.cylinder.form k m (e y) := by
      have h5 : P.cylinder.form k 0 (e y) = 0 := rfl
      rw [sum_toFun_smul hg, hκ y hy, h5, smul_zero, add_zero]
      exact Fin.cases rfl (fun i => rfl) i
    rw [(h2 k l hy).self_of_nhds, h3, h4]
    change F.transition P.cylinder e k l y ((∑ m, G.toFun y i m • F.form l m y) p) = _
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_apply, smul_apply, map_sum, map_smul,
      ← Finset.sum_add_distrib, ← smul_add, h.transition_form _ p (hs hy) (h1 hy hk) hl]

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (IsClockAt)

/-- A linear map which changes the first coordinate. -/
private theorem bijective_of_ne_zero {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (A : X →ₗ[ℝ] ℝ) (B : X ≃ₗ[ℝ] ℝ × Y) {u : X} (hu : B u = (1, 0)) (hA : A u ≠ 0) :
    Function.Bijective fun v => (A v, (B v).2) := by
  refine ⟨(injective_iff_map_eq_zero (A.prod (.snd ℝ ℝ Y ∘ₗ B.toLinearMap))).2 fun v hv => ?_,
    fun p => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    have h3 : v = (B v).1 • u := B.injective (by
      rw [map_smul, hu]
      exact Prod.ext (by simp) (by simpa using h2))
    have h4 : (B v).1 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hA
      rw [← smul_eq_mul, ← map_smul, ← h3]
      exact h1
    rw [h3, h4, zero_smul]
  · refine ⟨B.symm (0, p.2) + ((p.1 - A (B.symm (0, p.2))) / A u) • u, Prod.ext ?_ ?_⟩
    · simp [hA]
    · simp [hu]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] {U : Set M}

/-- Injective maps which lift to partial homeomorphisms are partial homeomorphisms. -/
private theorem exists_openPartialHomeomorph [Nonempty M] {f : M → N} (hU : IsOpen U)
    (hinj : InjOn f U) (hf : ContinuousOn f U)
    (h : ∀ x ∈ U, ∃ κ : OpenPartialHomeomorph (Cover I M) (Cover J N),
      lift x ∈ κ.source ∧ ∀ y ∈ κ.source, proj (κ y) = f (proj y)) :
    ∃ j : OpenPartialHomeomorph M N, j.source = U ∧ ⇑j = f := by
  have h1 : IsOpenMap (U.domRestrict f) := by
    intro V hV
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨x, hx⟩, hxV, rfl⟩
    obtain ⟨κ, h1, h2⟩ := h x hx
    have h3 := h2 _ h1
    rw [proj_lift] at h3
    have h4 := (isOpenMap_proj (I := J) (X := N)).image_mem_nhds (κ.image_mem_nhds h1
      (Filter.inter_mem (κ.open_source.mem_nhds h1) (continuous_proj.continuousAt.preimage_mem_nhds
        (t := Subtype.val '' V) (by
          rw [proj_lift]
          exact (hU.isOpenMap_subtype_val V hV).mem_nhds ⟨_, hxV, rfl⟩))))
    rw [h3] at h4
    refine Filter.mem_of_superset h4 ?_
    rintro _ ⟨_, ⟨y, ⟨hy, z, hz, hzy⟩, rfl⟩, rfl⟩
    exact ⟨z, hz, (congrArg f hzy).trans (h2 y hy).symm⟩
  exact ⟨.ofContinuousOpenRestrict hinj.toPartialEquiv hf h1 hU, rfl, rfl⟩

variable [I.Boundaryless] {n : ℕ} {T : MetricFrame I M (n + 1)} {G : T.Stretch} {t θ : M → ℝ}
  {S : MetricFrame J N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : MetricBundle S V} {F : MetricBundle T V}

section Lift

variable (hθ : IsSmoothFunction I θ)
include hθ

/-- The metric of a clock on a cylinder. -/
private theorem MetricFrame.IsClock.isClockAt (h : T.IsClock t θ G U) {y : Cover I M}
    (hy : proj y ∈ U) (ht : ∀ i, T.frameDeriv i t (proj y) = (Pi.single 0 1 : Fin (n + 1) → ℝ) i) :
    T.frameDeriv 0 θ (proj y) ≠ 0 ∧ IsClockAt G.cover (θ ∘ proj) y := by
  have h1 : ∑ i, T.frameDeriv i t (proj y) * T.frameDeriv i θ (proj y) =
      T.frameDeriv 0 θ (proj y) := by simp [ht, Pi.single_apply]
  have h2 : T.frameDeriv 0 θ (proj y) ≠ 0 := by
    rcases h.eq_or_pos hy with h3 | h3
    · simp [h3, ht]
    · exact (h1 ▸ h3).ne'
  have h3 := h.toFun_eq hy
  rw [h1, funext ht, ← Matrix.smul_vecMulVec] at h3
  refine ⟨h2, ⟨_, h3⟩, fun i => ?_⟩
  refine ((hθ.isDiffFunctionAt _).frameDeriv_proj (T := T.stretch G) i).trans ?_
  rw [frameDeriv_stretch, h3]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [ht, Pi.single_apply]
  field_simp
  ring

variable (hU : IsOpen U) {c : OpenPartialHomeomorph M (ℝ × N)} {x : M} (hx : x ∈ U)
  {e : OpenPartialHomeomorph (Cover I M) (ℝ × Cover J N)}
include hU hx

/-- The coordinates of the clock on the manifolds over the orbifolds. -/
private theorem exists_lift (h0 : T.frameDeriv 0 θ x ≠ 0) (he : T.IsLift S.cylinder c x e) :
    ∃ κ : OpenPartialHomeomorph (Cover I M) (ℝ × Cover J N), lift x ∈ κ.source ∧
      κ.source ⊆ e.source ∩ proj ⁻¹' U ∧ (∀ y ∈ κ.source, κ y = (θ (proj y), (e y).2)) ∧
        ContMDiffOn I (𝓘(ℝ, ℝ).prod J) ∞ κ κ.source ∧
          ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ κ.symm κ.target := by
  have h1 : e.MDifferentiable I (𝓘(ℝ, ℝ).prod J) :=
    ⟨he.contMDiffOn.mdifferentiableOn (by simp), he.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have h2 := ((ContMDiff.mdifferentiable hθ (by simp) (lift x)).hasMFDerivAt.prodMk
    ((hasMFDerivAt_snd (e (lift x))).comp (lift x)
      (h1.mdifferentiableAt he.lift_mem_source).hasMFDerivAt)).mfderiv
  obtain ⟨Φ, h3, h4⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv
    (f := fun y => (θ (proj y), (e y).2)) (by simp) BoundarylessManifold.isInteriorPoint
    (Filter.eventually_of_mem (e.open_source.mem_nhds he.lift_mem_source) fun y hy =>
      (ContMDiff.contMDiffAt hθ).prodMk (he.toIsLift.contMDiffAt hy).snd)
    ((congrArg (fun L : E →L[ℝ] ℝ × E' => Function.Bijective L) h2).mpr
      (bijective_of_ne_zero (Y := E') (mfderiv I 𝓘(ℝ, ℝ) (θ ∘ proj) (lift x)).toLinearMap
        (h1.mfderiv he.lift_mem_source).toLinearEquiv
        (he.mfderiv_frame 0 he.lift_mem_source (mem_insert _ _)) h0))
  have h5 : proj (lift x : Cover I M) ∈ U := by rwa [proj_lift]
  exact ⟨Φ.toOpenPartialHomeomorph.restrOpen _ (e.open_source.inter (hU.preimage continuous_proj)),
    ⟨h3, he.lift_mem_source, h5⟩, inter_subset_right, fun y hy => (h4 hy.1).symm,
    Φ.contMDiffOn_toFun.mono inter_subset_left, Φ.contMDiffOn_invFun.mono inter_subset_left⟩

/-- The coordinates of the clock lift to the bundles over the manifolds. -/
private theorem exists_isLift (hG : ∀ y : Cover I M, proj y ∈ U →
      T.frameDeriv 0 θ (proj y) ≠ 0 ∧ IsClockAt G.cover (θ ∘ proj) y)
    (he : F.IsLift P.cylinder c x e) :
    ∃ κ : OpenPartialHomeomorph (Cover I M) (ℝ × Cover J N), (lift x ∈ κ.source ∧
      ∀ y ∈ κ.source, Prod.map id proj (κ y) = (θ (proj y), (c (proj y)).2)) ∧
        ∀ j : OpenPartialHomeomorph M (ℝ × N), j.source = U → ⇑j = (fun x => (θ x, (c x).2)) →
          (F.stretch G).IsLift P.cylinder j x κ := by
  have h := (hG (lift x) (by rwa [proj_lift])).1
  rw [proj_lift] at h
  obtain ⟨κ, h0, h1, h2, h3, h4⟩ := exists_lift hθ hU hx h he.toFrameLift
  have h5 (y : Cover I M) (hy : y ∈ κ.source) :
      Prod.map id proj (κ y) = (θ (proj y), (c (proj y)).2) := by
    rw [h2 y hy, ← he.proj_apply (h1 hy).1]
    rfl
  refine ⟨κ, ⟨h0, h5⟩, fun j hj hjf => ?_⟩
  have h6 : OrbifoldSpace.IsLift (I' := I) (I := 𝓘(ℝ, ℝ).prod J) j x κ :=
    { contMDiffOn := h3
      contMDiffOn_symm := h4
      lift_mem_source := h0
      apply_lift := by
        rw [h2 _ h0, hjf, he.apply_lift, proj_lift]
        rfl
      proj_mem_source hy := hj ▸ (h1 hy).2
      proj_apply hy := (h5 _ hy).trans (congrFun hjf _).symm
      mem_regular_iff {y} hy := by
        rw [← he.mem_regular_iff (h1 hy).1, h2 y hy]
        exact Iff.rfl }
  refine ⟨⟨h6, fun i y hy hy' => ?_⟩, ?_, ?_⟩
  · exact (hG y (h1 hy).2).2.mfderiv_frame (S := S.cover)
      (Filter.eventually_of_mem (κ.open_source.mem_nhds hy) h2)
      (ContMDiff.mdifferentiable hθ (by simp) y)
      ((he.toIsLift.contMDiffAt (h1 hy).1).mdifferentiableAt (by simp))
      (fun i => he.mfderiv_frame i (h1 hy).1 hy') i
  · exact InstantonKnot.isIdentification_of_clock (G := G.cover) he.isIdentification
      (fun y hy => ⟨(h1 hy.1).1, hy.2⟩) (fun y hy => h2 y hy.1) (h3.mono inter_subset_left)
      (h4.mono inter_subset_left) hθ fun y hy => (hG y (h1 hy.1).2).2
  · have h7 : lift (c x) ∈ S.cylinder.cover.source (S.cylinder.cover.index (lift (j x))) := by
      have h7 := S.cylinder.cover.mem_source_index (lift (j x))
      rw [hjf] at h7 ⊢
      exact h7
    obtain ⟨A, hA, hA'⟩ := he.exists_transition h7 (T.cover.mem_source_index (lift x))
    exact ⟨A, hA, ((InstantonKnot.transition_eventuallyEq_of_clock h2 _ _ h0).filter_mono
      nhdsWithin_le_nhds).trans hA'⟩

end Lift

omit [I.Boundaryless] in
/-- The time of a cylinder grows along the first frame alone. -/
private theorem frameDeriv_time [J.Boundaryless] {c : OpenPartialHomeomorph (ℝ × N) M}
    (hc : P.cylinder.IsIdentification F c) (htc : ∀ p ∈ c.source, t (c p) = p.1) {x : M}
    (hx : x ∈ c.target) (i : Fin (n + 1)) :
    T.frameDeriv i t x = (Pi.single 0 1 : Fin (n + 1) → ℝ) i := by
  have hc' : F.IsIdentification P.cylinder c.symm := hc.symm
  have h1 : t =ᶠ[𝓝 x] Prod.fst ∘ c.symm := by
    filter_upwards [c.open_target.mem_nhds hx] with z hz
    rw [Function.comp_apply, ← htc _ (c.map_target hz), c.right_inv hz]
  have h2 : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) (Prod.fst : ℝ × N → ℝ) := contMDiff_fst
  rw [T.frameDeriv_congr i h1, hc'.toIsIdentification.frameDeriv_comp hx i
    (h2.isDiffFunctionAt _), S.frameDeriv_fst, Pi.single_apply]

/-- **Cylinders for other clocks.**  Where the orbifold is a cylinder over `N` with the time `t`, it
is a cylinder with the time `θ` for the metric of this clock. -/
theorem MetricFrame.IsClock.exists_isIdentification [J.Boundaryless] (h : T.IsClock t θ G U)
    (hU : IsOpen U) (hθ : IsSmoothFunction I θ) {c : OpenPartialHomeomorph (ℝ × N) M}
    (hc : P.cylinder.IsIdentification F c)
    (htc : ∀ p ∈ c.source, t (c p) = p.1) (hUc : U ⊆ c.target)
    (hθc : ∀ s s' y, (s, y) ∈ c.source → (s', y) ∈ c.source → c (s, y) ∈ U → c (s', y) ∈ U →
      s < s' → θ (c (s, y)) < θ (c (s', y))) :
    ∃ e : OpenPartialHomeomorph (ℝ × N) M, e.target = U ∧
      (∀ x ∈ U, e.symm x = (θ x, (c.symm x).2)) ∧ P.cylinder.IsIdentification (F.stretch G) e := by
  have hc' : F.IsIdentification P.cylinder c.symm := hc.symm
  cases isEmpty_or_nonempty M
  · exact ⟨c, Subsingleton.elim _ _, fun x => isEmptyElim x, fun x => isEmptyElim (c x)⟩
  have h1 : InjOn (fun x => (θ x, (c.symm x).2)) U := fun x hx x' hx' e => by
    obtain ⟨⟨s, y⟩, hp, rfl⟩ : ∃ p ∈ c.source, c p = x :=
      ⟨_, c.map_target (hUc hx), c.right_inv (hUc hx)⟩
    obtain ⟨⟨s', y'⟩, hp', rfl⟩ : ∃ p ∈ c.source, c p = x' :=
      ⟨_, c.map_target (hUc hx'), c.right_inv (hUc hx')⟩
    simp only [c.left_inv hp, c.left_inv hp', Prod.mk.injEq] at e
    obtain ⟨e, rfl⟩ := e
    obtain h1 | rfl | h1 := lt_trichotomy s s'
    · exact absurd e (hθc _ _ _ hp hp' hx hx' h1).ne
    · rfl
    · exact absurd e (hθc _ _ _ hp' hp hx' hx h1).ne'
  have h2 (x : M) (hx : x ∈ U) := exists_isLift hθ hU hx
    (fun y hy => h.isClockAt hθ hy (frameDeriv_time hc htc (hUc hy))) (hc' x (hUc hx)).choose_spec
  obtain ⟨j, hj, hjf⟩ := exists_openPartialHomeomorph (I := I) (J := 𝓘(ℝ, ℝ).prod J) hU h1
    (hθ.continuous.continuousOn.prodMk (continuous_snd.comp_continuousOn
      (c.continuousOn_symm.mono hUc))) fun x hx => (h2 x hx).imp fun κ h => h.1
  refine ⟨j.symm, hj, fun x _ => congrFun hjf x, MetricBundle.IsIdentification.symm fun x hx => ?_⟩
  obtain ⟨κ, -, h3⟩ := h2 x (hj ▸ hx)
  exact ⟨κ, h3 j hj hjf⟩

variable [J.Boundaryless] (h : T.IsClock t θ G U) (hθ : IsSmoothFunction I θ)
  {c : OpenPartialHomeomorph (ℝ × N) M} (hc : P.cylinder.IsIdentification F c)
  (htc : ∀ p ∈ c.source, t (c p) = p.1)
include h hθ hc htc

omit [I.Boundaryless] in
/-- On a cylinder the time of another clock grows with that of the cylinder. -/
theorem MetricFrame.IsClock.deriv_pos {z : ℝ × N} (hz : z ∈ c.source) (hzU : c z ∈ U) :
    0 < deriv (fun s => θ (c (s, z.2))) z.1 := by
  have h1 := hc.toIsIdentification.frameDeriv_comp hz 0 (hθ.isDiffFunctionAt _)
  rw [S.frameDeriv_cylinder_zero (((hc.toIsIdentification.isSmoothFunctionAt_comp_iff hz).2
    (hθ.isSmoothFunctionAt _)).of_le (by simp))] at h1
  refine lt_of_lt_of_eq ?_ h1.symm
  have h2 (i) := frameDeriv_time hc htc (c.map_source hz) i
  rcases h.eq_or_pos hzU with h3 | h3
  · simp [h3, h2]
  · simpa [h2, Pi.single_apply] using h3

/-- **Cylinders for other clocks** near a point. -/
theorem MetricFrame.IsClock.exists_isIdentification_of_mem (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hxc : x ∈ c.target) :
    ∃ e : OpenPartialHomeomorph (ℝ × N) M, x ∈ e.target ∧ e.target ⊆ U ∩ c.target ∧
      (∀ y ∈ e.target, e.symm y = (θ y, (c.symm y).2)) ∧
        P.cylinder.IsIdentification (F.stretch G) e := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1
    ((c.isOpen_inter_preimage hU).mem_nhds (show c.symm x ∈ c.source ∩ c ⁻¹' U from
      ⟨c.map_target hxc, by rwa [mem_preimage, c.right_inv hxc]⟩))
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨v', hv', hvo, hxv⟩ := mem_nhds_iff.1 hv
  have h1 : Metric.ball (c.symm x).1 δ ×ˢ v' ⊆ c.source ∩ c ⁻¹' U :=
    (prod_mono hδu hv').trans huv
  have h2 {s : ℝ} {y : N} (hs : (s, y) ∈ c.source)
      (h3 : c (s, y) ∈ c '' (Metric.ball (c.symm x).1 δ ×ˢ v')) :
      s ∈ Metric.ball (c.symm x).1 δ ∧ y ∈ v' := by
    obtain ⟨z, hz, hzs⟩ := h3
    obtain rfl := c.injOn (h1 hz).1 hs hzs
    exact hz
  obtain ⟨e, he, hes, hei⟩ := MetricFrame.IsClock.exists_isIdentification (P := P) (F := F) (G := G)
    (U := c '' (Metric.ball (c.symm x).1 δ ×ˢ v'))
    ⟨fun {y} hy => h.toFun_eq (by
      obtain ⟨z, hz, rfl⟩ := hy
      exact (h1 hz).2), fun {y} hy => h.eq_or_pos (by
      obtain ⟨z, hz, rfl⟩ := hy
      exact (h1 hz).2)⟩
    (c.isOpen_image_of_subset_source (Metric.isOpen_ball.prod hvo) fun z hz => (h1 hz).1) hθ hc htc
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact c.map_source (h1 hz).1) fun s s' y hs hs' hsU hsU' hss => by
    have h3 := strictMonoOn_of_deriv_pos (f := fun s => θ (c (s, y))) (convex_ball (c.symm x).1 δ)
      (fun s hs => ?_) fun s hs => ?_
    · exact h3 (h2 hs hsU).1 (h2 hs' hsU').1 hss
    · have h4 : (s, y) ∈ c.source := (h1 ⟨hs, (h2 hs' hsU').2⟩).1
      exact (hθ.continuous.continuousAt.comp (ContinuousAt.comp (f := fun s : ℝ => (s, y))
        (c.continuousAt h4) (by fun_prop))).continuousWithinAt
    · have h4 := h1 (show (s, y) ∈ _ from ⟨interior_subset hs, (h2 hs' hsU').2⟩)
      exact h.deriv_pos hθ hc htc h4.1 h4.2
  refine ⟨e, he ▸ ⟨c.symm x, ⟨Metric.mem_ball_self hδ, hxv⟩, c.right_inv hxc⟩, ?_,
    fun y hy => hes y (he ▸ hy), hei⟩
  rw [he]
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(h1 hz).2, c.map_source (h1 hz).1⟩

end FurtherProofs.Orbifold
