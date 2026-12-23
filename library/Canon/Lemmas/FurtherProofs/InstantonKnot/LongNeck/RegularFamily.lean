/-
Maps with Lipschitz inverses, and families of zeros.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Lipschitz inverses and families of zeros

A map of class `C¹` between Banach spaces which does not shrink distances by more than a constant
and is onto a ball has an inverse of class `C¹` there.  The zeros near a regular zero, if they are
parametrised by a space of finite dimension, have linear coordinates.

## Main definitions

* `FurtherProofs.InstantonKnot.IsRegularFamily S j a`: the map `j` parametrises the zeros of `S`.
* `FurtherProofs.InstantonKnot.addValues S K`: the map `S` with further linear values.

## Main results

* `FurtherProofs.InstantonKnot.exists_contDiffAt_inverse`: the inverse.
* `FurtherProofs.InstantonKnot.IsRegularFamily.exists_coordinates`: the coordinates.
* `FurtherProofs.InstantonKnot.IsRegularFamily.exists_isOpen`: the parameters near a given one.
-/

open Filter Topology Metric Set Function
open scoped ContDiff NNReal

namespace FurtherProofs.InstantonKnot

section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {f : X → Y} {D : X →L[ℝ] Y} {x : X} {c : ℝ}

/-- The derivative of a map does not shrink vectors if the map does not shrink distances. -/
theorem norm_le_of_hasFDerivAt (hf : HasFDerivAt f D x)
    (h : ∀ᶠ y in 𝓝 x, ‖y - x‖ ≤ c * ‖f y - f x‖) (v : X) : ‖v‖ ≤ c * ‖D v‖ := by
  have h1 : HasDerivAt (fun t : ℝ => f (x + t • v)) (D v) 0 := hf.hasLineDerivAt v
  refine ge_of_tendsto (h1.tendsto_slope_zero.norm.const_mul c) ?_
  have h3 : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) :=
    ((by fun_prop : Continuous fun t : ℝ => x + t • v).tendsto' 0 x (by simp)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [h3.eventually h, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
  rw [add_sub_cancel_left, norm_smul] at ht
  rw [zero_add, zero_smul, add_zero, norm_smul, norm_inv, mul_left_comm,
    le_inv_mul_iff₀ (norm_pos_iff.2 ht0)]
  exact ht

/-- The derivative of a map with a Lipschitz inverse is invertible. -/
theorem isInvertible_of_hasFDerivAt [CompleteSpace X] [CompleteSpace Y] (hc : 0 ≤ c)
    (hf : HasFDerivAt f D x) (h : ∀ᶠ y in 𝓝 x, ‖y - x‖ ≤ c * ‖f y - f x‖)
    (hs : 𝓝 (f x) ≤ map f (𝓝 x)) : D.IsInvertible := by
  have h1 : AntilipschitzWith ⟨c, hc⟩ D :=
    AddMonoidHomClass.antilipschitz_of_bound D (norm_le_of_hasFDerivAt hf h)
  refine ⟨.ofBijective D (LinearMap.ker_eq_bot.2 h1.injective) (LinearMap.range_eq_top.2
    fun w => ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  have h2 : w ∈ closure (range D) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have h3 := h.and (hf.isLittleO.def (c := ε / (c * ‖w‖ + 1)) (by positivity))
    have h4 : Tendsto (fun t : ℝ => f x + t • w) (𝓝[≠] 0) (𝓝 (f x)) :=
      ((by fun_prop : Continuous fun t : ℝ => f x + t • w).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨t, ⟨y, ⟨hy1, hy2⟩, hy⟩, ht⟩ :=
      ((h4.eventually (hs (image_mem_map h3))).and self_mem_nhdsWithin).exists
    replace ht : t ≠ 0 := ht
    rw [hy, add_sub_cancel_left] at hy1 hy2
    refine ⟨_, mem_range_self (t⁻¹ • (y - x)), ?_⟩
    rw [dist_eq_norm, map_smul, ← inv_smul_smul₀ ht w, ← smul_sub, norm_smul, norm_inv,
      inv_mul_lt_iff₀ (norm_pos_iff.2 ht)]
    refine (hy2.trans (mul_le_mul_of_nonneg_left hy1 (by positivity))).trans_lt ?_
    rw [norm_smul, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_pos_iff.2 ht, mul_pos (norm_pos_iff.2 ht) hε]
  rwa [(h1.isClosed_range D.uniformContinuous).closure_eq] at h2

/-- **The inverse of a map** of class `C¹` which is Lipschitz. -/
theorem exists_contDiffAt_inverse [CompleteSpace X] [CompleteSpace Y] {ρ : ℝ} (hc : 0 < c)
    (hf : ContDiff ℝ 1 f) (h1 : ∀ x y : X, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖x - y‖ ≤ c * ‖f x - f y‖)
    (h2 : closedBall (f 0) (ρ / c) ⊆ f '' closedBall 0 ρ) :
    ∃ g : Y → X, ∀ w ∈ ball (f 0) (ρ / c), ContDiffAt ℝ 1 g w ∧ ‖g w‖ < ρ ∧ f (g w) = w := by
  have h3 (w : Y) : ∃ x, w ∈ ball (f 0) (ρ / c) → ‖x‖ < ρ ∧ f x = w := by
    by_cases hw : w ∈ ball (f 0) (ρ / c)
    · obtain ⟨x, hx, rfl⟩ := h2 (ball_subset_closedBall hw)
      have hx' := mem_closedBall_zero_iff.1 hx
      refine ⟨x, fun _ => ⟨?_, rfl⟩⟩
      have h4 := h1 x 0 hx' (norm_zero.trans_le ((norm_nonneg x).trans hx'))
      rw [mem_ball, dist_eq_norm, lt_div_iff₀' hc] at hw
      simpa using h4.trans_lt hw
    · exact ⟨0, fun h => (hw h).elim⟩
  choose g hg using h3
  refine ⟨g, fun w hw => ⟨?_, hg w hw⟩⟩
  obtain ⟨h4, h5⟩ := hg w hw
  have h6 {u : Y} {x : X} (hu : u ∈ ball (f 0) (ρ / c)) (hx : ‖x‖ ≤ ρ) (hxu : f x = u) :
      g u = x := by
    have h := h1 _ x (hg u hu).1.le hx
    rw [(hg u hu).2, hxu, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  have h7 : ∀ᶠ x in 𝓝 (g w), ‖x‖ ≤ ρ := (continuous_norm.continuousAt.eventually_lt_const h4).mono
    fun _ => le_of_lt
  have h8 : ∀ᶠ u in 𝓝 w, u ∈ ball (f 0) (ρ / c) := isOpen_ball.mem_nhds hw
  have h9 : Tendsto g (𝓝 w) (𝓝 (g w)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (h8.mono fun u hu => h1 _ _ (hg u hu).1.le h4.le) ?_)
    have h : Tendsto (fun u => c * ‖u - w‖) (𝓝 w) (𝓝 (c * ‖w - w‖)) :=
      ((tendsto_id.sub_const w).norm).const_mul c
    rw [sub_self, norm_zero, mul_zero] at h
    refine h.congr' (h8.mono fun u hu => ?_)
    dsimp only
    rw [(hg u hu).2, h5]
  obtain ⟨e, he⟩ := isInvertible_of_hasFDerivAt hc.le
    (hf.differentiable one_ne_zero (g w)).hasFDerivAt (h7.mono fun x hx => h1 _ _ hx h4.le) <| by
      rw [h5]
      refine fun s hs => ?_
      filter_upwards [h9 hs, h8] with u hu hu'
      rw [← (hg u hu').2]
      exact hu
  have h10 := (hf.differentiable one_ne_zero (g w)).hasFDerivAt
  rw [← he] at h10
  have h11 := hf.contDiffAt.hasStrictFDerivAt' h10 one_ne_zero
  have h12 := hf.contDiffAt.to_localInverse h10 one_ne_zero
  have h13 := h11.localInverse_continuousAt
  have h14 := h11.eventually_right_inverse
  rw [ContinuousAt, h11.localInverse_apply_image] at h13
  rw [h5] at h12 h13 h14
  refine h12.congr_of_eventuallyEq ?_
  filter_upwards [h8, h14, h13.eventually h7] with u hu hu' hu''
  exact h6 hu hu'' hu'

end

/-- The map `j` parametrises the zeros of `S` near the regular zero `0`, which has the parameter
`a`. -/
structure IsRegularFamily {Θ X Y : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : X → Y)
    (j : Θ → X) (a : Θ) : Prop where
  contDiffAt : ContDiffAt ℝ 1 j a
  apply_eq_zero : j a = 0
  eventually_eq_zero : ∀ᶠ p in 𝓝 a, S (j p) = 0
  injective_fderiv : Injective (fderiv ℝ j a)
  surjective_fderiv : Surjective (fderiv ℝ S 0)
  mem_range_fderiv : ∀ v, fderiv ℝ S 0 v = 0 → v ∈ range (fderiv ℝ j a)

/-- The derivatives of a family of zeros. -/
theorem fderiv_apply_fderiv_eq_zero {Θ X Y : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : X → Y}
    {j : Θ → X} {p : Θ} (hS : DifferentiableAt ℝ S (j p)) (hj : DifferentiableAt ℝ j p)
    (h : ∀ᶠ q in 𝓝 p, S (j q) = 0) (v : Θ) : fderiv ℝ S (j p) (fderiv ℝ j p v) = 0 := by
  have h1 := (hS.hasFDerivAt.comp p hj.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : Y) p).congr_of_eventuallyEq h)
  exact DFunLike.congr_fun h1 v

/-- The map `S` with the further linear values `K`. -/
def addValues {X Y Φ Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (S : X → Y × Φ) (K : X →L[ℝ] Θ) (x : X) : Y × (Φ × Θ) :=
  ((S x).1, (S x).2, K x)

section

variable {Θ X Y Φ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {S : X → Y × Φ}

/-- The derivative of a map with further linear values. -/
theorem hasStrictFDerivAt_addValues {D : X →L[ℝ] Y × Φ} {x : X} (h : HasStrictFDerivAt S D x)
    (K : X →L[ℝ] Θ) : HasStrictFDerivAt (addValues S K)
      ((ContinuousLinearEquiv.prodAssoc ℝ Y Φ Θ).toContinuousLinearMap ∘L D.prod K) x :=
  ((ContinuousLinearEquiv.prodAssoc ℝ Y Φ Θ).toContinuousLinearMap.hasStrictFDerivAt
    (x := (S x, K x))).comp x (h.prodMk K.hasStrictFDerivAt)

omit [NormedSpace ℝ Y] [NormedSpace ℝ Φ] in
theorem addValues_of_eq_zero {x : X} (h : S x = 0) (K : X →L[ℝ] Θ) :
    addValues S K x = (0, 0, K x) := by
  rw [addValues, h]
  rfl

theorem fderiv_addValues (h : ContDiff ℝ 1 S) (K : X →L[ℝ] Θ) (x v : X) :
    fderiv ℝ (addValues S K) x v = ((fderiv ℝ S x v).1, (fderiv ℝ S x v).2, K v) :=
  DFunLike.congr_fun (hasStrictFDerivAt_addValues (h.contDiffAt.hasStrictFDerivAt one_ne_zero)
    K).hasFDerivAt.fderiv v

theorem fderiv_addValues_apply (h : ContDiff ℝ 1 S) (K : X →L[ℝ] Θ) {Θ' : Type*}
    [NormedAddCommGroup Θ'] [NormedSpace ℝ Θ'] {j : Θ' → X} {p : Θ'} (hj : ContDiffAt ℝ 1 j p)
    (h0 : ∀ᶠ q in 𝓝 p, S (j q) = 0) (v : Θ') :
    fderiv ℝ (addValues S K) (j p) (fderiv ℝ j p v) = (0, 0, K (fderiv ℝ j p v)) := by
  rw [fderiv_addValues h, fderiv_apply_fderiv_eq_zero (h.differentiable one_ne_zero _)
    (hj.differentiableAt one_ne_zero) h0]
  rfl

theorem contDiff_addValues {m : ℕ∞ω} (h : ContDiff ℝ m S) (K : X →L[ℝ] Θ) :
    ContDiff ℝ m (addValues S K) :=
  (contDiff_fst.comp h).prodMk ((contDiff_snd.comp h).prodMk K.contDiff)

/-- The linear values of two families. -/
def pairValue {Θ' X' : Type*} [NormedAddCommGroup Θ'] [NormedSpace ℝ Θ'] [NormedAddCommGroup X']
    [NormedSpace ℝ X'] (K : X →L[ℝ] Θ) (K' : X' →L[ℝ] Θ') (j : Θ → X) (j' : Θ' → X')
    (p : Θ × Θ') : Θ × Θ' := (K (j p.1), K' (j' p.2))

section

variable {Θ' X' : Type*} [NormedAddCommGroup Θ'] [NormedSpace ℝ Θ'] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] {K : X →L[ℝ] Θ} {K' : X' →L[ℝ] Θ'} {j : Θ → X} {j' : Θ' → X'} {p : Θ × Θ'}
  (h : ContDiffAt ℝ 1 j p.1) (h' : ContDiffAt ℝ 1 j' p.2)
include h h'

theorem contDiffAt_pairValue : ContDiffAt ℝ 1 (pairValue K K' j j') p :=
  (K.contDiff.contDiffAt.comp p (h.comp p contDiffAt_fst)).prodMk
    (K'.contDiff.contDiffAt.comp p (h'.comp p contDiffAt_snd))

theorem fderiv_pairValue (v : Θ × Θ') : fderiv ℝ (pairValue K K' j j') p v =
    (K (fderiv ℝ j p.1 v.1), K' (fderiv ℝ j' p.2 v.2)) :=
  DFunLike.congr_fun ((K.hasFDerivAt.comp p ((h.differentiableAt one_ne_zero).hasFDerivAt.comp p
    hasFDerivAt_fst)).prodMk (K'.hasFDerivAt.comp p
      ((h'.differentiableAt one_ne_zero).hasFDerivAt.comp p hasFDerivAt_snd))).fderiv v

end

/-- Linear coordinates of the zeros near a regular zero. -/
theorem IsRegularFamily.exists_coordinates [FiniteDimensional ℝ Θ] [CompleteSpace X]
    [CompleteSpace Y] [CompleteSpace Φ] {j : Θ → X} {a : Θ} (h : IsRegularFamily S j a)
    (hS : DifferentiableAt ℝ S 0) : ∃ K : X →L[ℝ] Θ, (∀ v, K (fderiv ℝ j a v) = v) ∧
      ((ContinuousLinearEquiv.prodAssoc ℝ Y Φ Θ).toContinuousLinearMap ∘L
        (fderiv ℝ S 0).prod K).IsInvertible := by
  have := FiniteDimensional.complete ℝ Θ
  have h1 : FiniteDimensional ℝ (fderiv ℝ j a).range := inferInstance
  have h2 : (fderiv ℝ j a).HasLeftInverse :=
    .of_injective_of_isClosed_range_of_closedComplement_range h.injective_fderiv
      (Submodule.closed_of_finiteDimensional (fderiv ℝ j a).range) (.of_finiteDimensional _)
  obtain ⟨K, hK⟩ := h2
  refine ⟨K, hK, .comp ContinuousLinearMap.isInvertible_equiv ⟨.ofBijective
    ((fderiv ℝ S 0).prod K) ?_ ?_, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩⟩
  · refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    obtain ⟨w, rfl⟩ := h.mem_range_fderiv v (congrArg Prod.fst hv)
    have h2 : K (fderiv ℝ j a w) = 0 := congrArg Prod.snd hv
    rw [hK] at h2
    rw [h2, map_zero]
  · refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨v, hv⟩ := h.surjective_fderiv y.1
    have h2 (w : Θ) : fderiv ℝ S 0 (fderiv ℝ j a w) = 0 := by
      rw [← h.apply_eq_zero]
      exact fderiv_apply_fderiv_eq_zero (h.apply_eq_zero ▸ hS)
        (h.contDiffAt.differentiableAt one_ne_zero) h.eventually_eq_zero w
    refine ⟨v + fderiv ℝ j a (y.2 - K v), Prod.ext ?_ ?_⟩
    · exact (map_add (fderiv ℝ S 0) _ _).trans (by rw [hv, h2, add_zero])
    · exact (map_add K _ _).trans (by rw [hK, add_sub_cancel])

end

/-- The parameters near that of a regular zero. -/
theorem IsRegularFamily.exists_isOpen {Θ X Y : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [CompleteSpace Θ] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {S : X → Y} {j : Θ → X} {a : Θ} (h : IsRegularFamily S j a)
    {K : X →L[ℝ] Θ} (hK : ∀ v, K (fderiv ℝ j a v) = v) {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ a ∈ U ∧ InjOn (fun p => K (j p)) U ∧
      (∀ p ∈ U, ContDiffAt ℝ 1 j p ∧ (∀ᶠ q in 𝓝 p, S (j q) = 0) ∧ ‖K (j p)‖ < ε ∧ ‖j p‖ < ε) ∧
        ∀ N ∈ 𝓝 a, ∀ᶠ w in 𝓝 0, ∃ p ∈ N ∩ U, K (j p) = w := by
  have h1 : HasStrictFDerivAt (fun p => K (j p)) (ContinuousLinearEquiv.refl ℝ Θ : Θ →L[ℝ] Θ) a :=
    (K.hasStrictFDerivAt.comp a (h.contDiffAt.hasStrictFDerivAt one_ne_zero)).congr_fderiv
      (ContinuousLinearMap.ext hK)
  have h0 : K (j a) = 0 := by rw [h.apply_eq_zero, map_zero]
  have h2 : ∀ᶠ p in 𝓝 a, ContDiffAt ℝ 1 j p ∧ S (j p) = 0 ∧ ‖K (j p)‖ < ε ∧ ‖j p‖ < ε := by
    refine (h.contDiffAt.eventually (by simp)).and (h.eventually_eq_zero.and (.and ?_ ?_))
    · exact h1.continuousAt.norm.eventually_lt_const
        (((congrArg norm h0).trans norm_zero).trans_lt hε)
    · exact h.contDiffAt.continuousAt.norm.eventually_lt_const
        (((congrArg norm h.apply_eq_zero).trans norm_zero).trans_lt hε)
  let f := h1.toOpenPartialHomeomorph fun p => K (j p)
  have h3 : f.source ∈ 𝓝 a := f.open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source
  refine ⟨f.source ∩ interior {p | ContDiffAt ℝ 1 j p ∧ S (j p) = 0 ∧ ‖K (j p)‖ < ε ∧ ‖j p‖ < ε},
    f.open_source.inter isOpen_interior, ⟨mem_of_mem_nhds h3, mem_interior_iff_mem_nhds.2 h2⟩,
      f.injOn.mono inter_subset_left, fun p hp => ?_, fun N hN => ?_⟩
  · have h4 := mem_interior_iff_mem_nhds.1 hp.2
    obtain ⟨h5, -, h6⟩ := mem_of_mem_nhds h4
    exact ⟨h5, mem_of_superset h4 fun q hq => hq.2.1, h6⟩
  · have h4 := h1.map_nhds_eq_of_equiv
    rw [h0] at h4
    rw [← h4]
    exact mem_of_superset (image_mem_map (inter_mem hN (inter_mem h3 (interior_mem_nhds.2 h2))))
      fun w ⟨p, hp, hw⟩ => ⟨p, hp, hw⟩

end FurtherProofs.InstantonKnot
