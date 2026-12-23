/-
Covariant derivatives of sections over orbifolds which are carried by linear maps.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LiftMatrix

/-!
# Covariant derivatives and linear maps between the fibres over orbifolds

Smooth linear maps between the fibres of two bundles over orbifolds carry sections to sections whose
covariant derivatives are bounded near each point by the sections and their covariant derivatives.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsFibreMap.exists_norm_gradient_le`
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix
open Set Manifold Filter Module

namespace FurtherProofs

section Cover

open InstantonKnot InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F : MetricBundle T V} {F' : MetricBundle T' V'}

/-- A smooth section and its covariant derivative are bounded near a point. -/
private theorem exists_eventually_norm_le [CompleteSpace E] {s : M → V} {x : M}
    (hs : F.IsSmoothAt s x) : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ‖s y‖ ≤ c ∧ ∀ i, ‖F.deriv i s y‖ ≤ c := by
  refine ⟨max (‖s x‖ + 1) (‖F.gradient s x‖ + 1), ?_⟩
  filter_upwards [hs.continuousAt_norm.eventually_le_const (lt_add_one _),
    hs.gradient.continuousAt_norm.eventually_le_const (lt_add_one _)] with y h1 h2
  exact ⟨h1.trans (le_max_left _ _), fun i => (PiLp.norm_apply_le (F.gradient s y) i).trans
    (h2.trans (le_max_right _ _))⟩

/-- The covariant derivative of a section on a manifold which is carried by linear maps. -/
private theorem exists_norm_gradient_le [CompleteSpace E] [CompleteSpace E'] {e : N → M} {x : N}
    {Q L : N → V →L[ℝ] V'} {k : T.Index} {l : T'.Index} {D : ℝ} (hk : e x ∈ T.source k)
    (hl : x ∈ T'.source l) (he : ∀ᶠ y in 𝓝 x, MDifferentiableAt I' I e y)
    (hL : ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V') ∞ L x)
    (hQ : ∀ᶠ y in 𝓝 x, ∀ v, F'.turn l y (Q y v) = L y (F.turn k (e y) v))
    (hD : ∀ᶠ y in 𝓝 x, ∀ i m, |T'.derivMatrix T e y i m| ≤ D) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ u : M → V, F.IsDiffAt u (e y) →
      ‖F'.gradient (fun z => Q z (u (e z))) y‖ ≤ C * (‖F.gradient u (e y)‖ + ‖u (e y)‖) := by
  set b := stdOrthonormalBasis ℝ V
  -- smooth sections which are an orthonormal basis, and their images
  let σ (p : Fin (finrank ℝ V)) (z : M) : V := (F.turn k z).symm (b p)
  let τ (p : Fin (finrank ℝ V)) (y : N) : V' := Q y (σ p (e y))
  have hσ (p) : F.IsSmoothAt (σ p) (e x) := (isSmoothAt_iff hk).2
    ((contMDiffAt_const (c := b p)).congr_of_eventuallyEq
      (.of_forall fun z => (F.turn k z).apply_symm_apply _))
  have hτ (p) : F'.IsSmoothAt (τ p) x := (isSmoothAt_iff hl).2
    ((hL.clm_apply (contMDiffAt_const (c := b p))).congr_of_eventuallyEq (hQ.mono fun y hy =>
      (hy _).trans (congrArg (L y) ((F.turn k (e y)).apply_symm_apply _))))
  choose c hc using fun p => exists_eventually_norm_le (hσ p)
  choose c' hc' using fun p => exists_eventually_norm_le (hτ p)
  have hσ1 (p z) : ‖σ p z‖ = 1 := by rw [LinearIsometryEquiv.norm_map, b.norm_eq_one]
  have hu (u : M → V) (z : M) : ∑ p, ⟪σ p z, u z⟫ • σ p z = u z := by
    refine (F.turn k z).injective ((map_sum _ _ _).trans (.trans ?_ (b.sum_repr' _)))
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, ← (F.turn k z).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
  have he' := he.self_of_nhds.continuousAt
  refine ⟨√n * ∑ p, (n * |D| * (|c p| + 1) * |c' p| + |c' p|), ?_⟩
  filter_upwards [he, hD, eventually_all.2 hc', he'.eventually (eventually_all.2 hc),
    eventually_all.2 fun p => (hτ p).eventually_isDiffAt,
    he'.eventually (eventually_all.2 fun p => (hσ p).eventually_isDiffAt)]
    with y h1 h2 h3 h4 h5 h6 u hy
  let f (p : Fin (finrank ℝ V)) (z : M) : ℝ := ⟪σ p z, u z⟫
  have hf (p) : MDifferentiableAt I 𝓘(ℝ) (f p) (e y) :=
    F.isParallelPairing_inner.isDiffAt (h6 p) hy
  have hfe (p) : MDifferentiableAt I' 𝓘(ℝ) (fun z => f p (e z)) y := (hf p).comp y h1
  have h7 : (fun z => Q z (u (e z))) = fun z => ∑ p, f p (e z) • τ p z := funext fun z => by
    conv_lhs => rw [← hu u (e z), map_sum]
    exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
  have h8 (p i) : |frameDeriv T'.frame i (fun z => f p (e z)) y| ≤
      n * |D| * (|c p| + 1) * (‖F.gradient u (e y)‖ + ‖u (e y)‖) := by
    have h9 : frameDeriv T'.frame i (fun z => f p (e z)) y =
        ∑ m, T'.derivMatrix T e y i m * frameDeriv T.frame m (f p) (e y) :=
      (congrArg (fun L : TangentSpace I' y →L[ℝ] ℝ => L (T'.frame i y))
        (mfderiv_comp y (hf p) h1)).trans ((congrArg (mfderiv I 𝓘(ℝ) (f p) (e y))
          (T'.mfderiv_frame_eq_sum T e y i)).trans ((map_sum _ _ _).trans
            (Finset.sum_congr rfl fun m _ => map_smul _ _ _)))
    have h10 (m) : |frameDeriv T.frame m (f p) (e y)| ≤
        (|c p| + 1) * (‖F.gradient u (e y)‖ + ‖u (e y)‖) := by
      rw [frameDeriv_inner (h6 p) hy]
      have h11 := (norm_inner_le_norm (𝕜 := ℝ) (F.deriv m (σ p) (e y)) (u (e y))).trans
        (mul_le_mul_of_nonneg_right (((h4 p).2 m).trans (le_abs_self _)) (norm_nonneg _))
      have h12 := norm_inner_le_norm (𝕜 := ℝ) (σ p (e y)) (F.deriv m u (e y))
      rw [hσ1, one_mul] at h12
      have h13 := PiLp.norm_apply_le (F.gradient u (e y)) m
      rw [gradient_apply] at h13
      rw [Real.norm_eq_abs] at h11 h12
      refine (abs_add_le _ _).trans ?_
      nlinarith [mul_nonneg (abs_nonneg (c p)) (norm_nonneg (F.gradient u (e y))),
        norm_nonneg (u (e y))]
    rw [h9]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (|D| * ((|c p| + 1) * (‖F.gradient u (e y)‖ + ‖u (e y)‖))) fun m _ => ?_).trans_eq ?_)
    · rw [abs_mul]
      exact mul_le_mul ((h2 i m).trans (le_abs_self D)) (h10 m) (abs_nonneg _) (abs_nonneg _)
    · rw [Finset.card_fin, nsmul_eq_mul]
      ring
  rw [mul_assoc]
  refine norm_le_of_forall (by positivity) fun i => ?_
  rw [gradient_apply, h7, (deriv_finsetSum _ fun p _ => (h5 p).smul (hfe p)).2, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [deriv_smul (hfe p) (h5 p)]
  have h9 : |f p (e y)| ≤ ‖F.gradient u (e y)‖ + ‖u (e y)‖ := by
    have h10 := norm_inner_le_norm (𝕜 := ℝ) (σ p (e y)) (u (e y))
    rw [hσ1, one_mul, Real.norm_eq_abs] at h10
    exact h10.trans (le_add_of_nonneg_left (norm_nonneg _))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, mul_right_comm,
    mul_comm |c' p|]
  exact add_le_add (mul_le_mul (h8 p i) ((h3 p).1.trans (le_abs_self _)) (norm_nonneg _)
    (by positivity)) (mul_le_mul h9 (((h3 p).2 i).trans (le_abs_self _)) (norm_nonneg _)
      (by positivity))

end Cover

namespace Orbifold.MetricBundle.IsFibreMap

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [FiniteDimensional ℝ V'] {F' : MetricBundle T' V'} {F : MetricBundle T V}
  {j : OpenPartialHomeomorph X' X} {P : X' → V →L[ℝ] V'} {x : X'}

/-- **The covariant derivative of a section which is carried by linear maps**, at the regular points
near a given one. -/
theorem exists_norm_gradient_le [I'.Boundaryless] [I.Boundaryless] (h : F'.IsFibreMap F j P)
    (hx : x ∈ j.source) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, lift y ∈ (regular : Set (Cover I' X')) → ∀ s : X → V,
      F.IsDiffAt s (j y) → ‖F'.gradient (fun z => P z (s (j z))) y‖ ≤
        C * (‖F.gradient s (j y)‖ + ‖s (j y)‖) := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ E'
  obtain ⟨e, Q, he⟩ := h x hx
  obtain ⟨L, hL, hL'⟩ := he.exists_read
  have hk : e (lift x) ∈ T.cover.source (T.cover.index (lift (j x))) :=
    he.apply_lift ▸ T.cover.mem_source_index _
  have hl := T'.cover.mem_source_index (lift x)
  set k := T.cover.index (lift (j x))
  set l := T'.cover.index (lift x)
  have hes := e.open_source.mem_nhds he.lift_mem_source
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ᶠ y in 𝓝 (lift x), ∀ i m,
      |T'.cover.derivMatrix T.cover e y i m| ≤ D := by
    have h1 (a b : Fin n) := (he.contMDiffAt_pushMatrix he.lift_mem_source hk hl a b).continuousAt
    refine ⟨∑ a, ∑ b, (|T'.cover.pushMatrix T.cover e k l (e (lift x)) a b| + 1), ?_⟩
    filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b =>
      (h1 a b).abs.eventually_le_const (lt_add_one _), (e.isOpen_inter_preimage
        (T.cover.isOpen_source k)).mem_nhds ⟨he.lift_mem_source, hk⟩] with y h2 hy i m
    have h3 : T'.cover.derivMatrix T.cover e y = (T'.cover.turn l y)ᵀ *
        (T'.cover.pushMatrix T.cover e k l (e y) * T.cover.turn k (e y)) := by
      rw [InstantonKnot.MetricFrame.pushMatrix_eq l hy.2 fun i =>
        (InstantonKnot.push_apply (T'.cover.frame i) hy.1).trans
          (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e y i), e.left_inv hy.1,
        Matrix.mul_assoc, T.cover.transpose_mul_turn, mul_one, ← Matrix.mul_assoc,
        T'.cover.transpose_mul_turn, one_mul]
    have h4 {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
        (hR : R ∈ Matrix.specialOrthogonalGroup (Fin p) ℝ) (a b) : |R a b| ≤ 1 :=
      entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1 a b
    rw [h3, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, Matrix.mul_apply, Matrix.transpose_apply]
    refine (mul_le_of_le_one_left (abs_nonneg _) (h4 (T'.cover.turn_mem l y) a i)).trans
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h4 (T.cover.turn_mem k _) b m)).trans (h2 a b)
  obtain ⟨C, hC⟩ := FurtherProofs.exists_norm_gradient_le (F := F.cover) (F' := F'.cover) hk hl
    (by filter_upwards [hes] with y hy using (he.contMDiffAt hy).mdifferentiableAt (by simp))
    hL hL' hD
  refine ⟨C, ?_⟩
  have h1 := (isOpenMap_proj (I := I')).image_mem_nhds (inter_mem hes hC)
  rw [proj_lift] at h1
  filter_upwards [h1]
  rintro _ ⟨y, ⟨hy, hyC⟩, rfl⟩ hr s hs
  have h2 : (fun z => P z (s (j z))) ∘ proj =ᶠ[𝓝 y] fun z => Q z ((s ∘ proj) (e z)) := by
    filter_upwards [e.open_source.mem_nhds hy, isOpen_regular.mem_nhds (lift_mem_regular_iff.1 hr)]
      with z hz hz'
    rw [he.apply_eq hz (.inr hz'), Function.comp_apply, Function.comp_apply, he.proj_apply hz]
  have h3 : F'.gradient (fun z => P z (s (j z))) (proj y) =
      F'.cover.gradient (fun z => Q z ((s ∘ proj) (e z))) y := PiLp.ext fun i =>
    ((h.isDiffAt (he.proj_mem_source hy) hs).deriv_proj i).symm.trans
      (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h2 i)
  rw [← he.proj_apply hy] at hs ⊢
  have h4 : F.gradient s (proj (e y)) = F.cover.gradient (s ∘ proj) (e y) :=
    PiLp.ext fun i => (hs.deriv_proj i).symm
  rw [h3, h4]
  exact hyC _ hs.cover

end Orbifold.MetricBundle.IsFibreMap

end FurtherProofs
