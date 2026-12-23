import Canon.Lemmas.FurtherTheory.Faithful.Relator.Lowering
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The second derivative of a commutator at a critical point

Let `p` and `q` be isometries of a Euclidean space `W` that commute with a skew map `J`.  The second
derivative of the height at a critical point restricts on the variations of one handle to a
quadratic form of pairs in `W`.  On the pairs that keep the commutator to first order it is a
quadratic form of trace zero, so that it is not positive definite.  Two handles together give a
space of three parameters on which the second derivative is negative.

## Main definitions

* `FurtherTheory.Faithful.Relator.defect`: the first variation of a commutator.
* `FurtherTheory.Faithful.Relator.handleForm`: the quadratic form of a handle.

## Main results

* `FurtherTheory.Faithful.Relator.exists_neg_family_of_handles`: the negative space.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherTheory.Faithful.Relator

/-- A quadratic form that is nonpositive on a family, no member of which is in its radical, is
negative on a nearby family. -/
theorem exists_neg_family {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (H : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (e : Parameters →ₗ[ℝ] U) (he : ∀ v, H (e v) (e v) ≤ 0)
    (hr : ∀ v ≠ 0, ∃ u, H (e v) u + H u (e v) ≠ 0) :
    ∃ ι : Parameters →ₗ[ℝ] U, ∀ v ≠ 0, H (ι v) (ι v) < 0 := by
  let b := finBasis ℝ U
  let A : Parameters →ₗ[ℝ] Fin (finrank ℝ U) → ℝ :=
    LinearMap.pi fun i => (H.flip (b i) + H (b i)) ∘ₗ e
  let T : Parameters →ₗ[ℝ] U := (Fintype.linearCombination ℝ b) ∘ₗ A
  have hA : ∀ v i, A v i = H (e v) (b i) + H (b i) (e v) := fun v i => rfl
  have hT : ∀ v, T v = ∑ i, A v i • b i := fun v => rfl
  set C : ℝ := ∑ i, ∑ j, |H (b i) (b j)| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have h1 : ∀ v, H (e v) (T v) + H (T v) (e v) = ∑ i, A v i ^ 2 := fun v => by
    simp only [hT, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hA]; ring
  have h2 : ∀ v, H (T v) (T v) ≤ C * ∑ i, A v i ^ 2 := fun v => by
    have hS : ∀ i, A v i ^ 2 ≤ ∑ i, A v i ^ 2 := fun i =>
      Finset.single_le_sum (fun i _ => sq_nonneg (A v i)) (Finset.mem_univ i)
    have h3 : H (T v) (T v) = ∑ i, ∑ j, A v i * A v j * H (b i) (b j) := by
      simp only [hT, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h3, hC, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
    · nlinarith [hS i, hS j, sq_nonneg (A v i + A v j)]
    · nlinarith [hS i, hS j, sq_nonneg (A v i - A v j)]
  obtain ⟨c, hc, hcC⟩ : ∃ c > 0, c * C < 1 :=
    ⟨(C + 1)⁻¹, by positivity, by rw [inv_mul_lt_one₀ (by positivity)]; linarith⟩
  refine ⟨e - c • T, fun v hv => ?_⟩
  have h3 : 0 < ∑ i, A v i ^ 2 := by
    refine (Finset.sum_nonneg fun i _ => sq_nonneg _).lt_of_ne fun h0 => ?_
    obtain ⟨u, hu⟩ := hr v hv
    have h4 : ∀ i, A v i = 0 := fun i => (pow_eq_zero_iff two_ne_zero).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h0.symm i (Finset.mem_univ i))
    have h5 : H (e v) + H.flip (e v) = 0 := b.ext fun i => h4 i
    exact hu (LinearMap.congr_fun h5 u)
  have h4 : H ((e - c • T) v) ((e - c • T) v) =
      H (e v) (e v) - c * (H (e v) (T v) + H (T v) (e v)) + c * (c * H (T v) (T v)) := by
    simp
    ring
  rw [h4, h1]
  nlinarith [he v, mul_le_mul_of_nonneg_left (h2 v) hc.le, mul_lt_mul_of_pos_right hcC h3,
    mul_pos hc (mul_pos (sub_pos.2 hcC) h3)]

/-- The first variation of a commutator along a pair. -/
def defect {W : Type*} [AddCommGroup W] [Module ℝ W] (p q : W →ₗ[ℝ] W) (u : W × W) : W :=
  q u.1 + u.2 - u.1 - p u.2

section Handle

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The quadratic form of a handle: the sum of `⟪mₗ, J mₖ⟫` over `k < l` for the four variations
`q α`, `β`, `-α`, `-p β` of the letters of the commutator. -/
def handleForm (J p q : W →ₗ[ℝ] W) (u : W × W) : ℝ :=
  ⟪u.2, J (q u.1)⟫ + ⟪-u.1, J (q u.1 + u.2)⟫ + ⟪-p u.2, J (q u.1 + u.2 - u.1)⟫

/-- A map is an isometry that commutes with `J`. -/
structure IsUnitary (J p : W →ₗ[ℝ] W) : Prop where
  inner : ∀ x y, ⟪p x, p y⟫ = ⟪x, y⟫
  comm : ∀ x, J (p x) = p (J x)

variable {J p q : W →ₗ[ℝ] W}

/-- The Cayley transform of an isometry without fixed vectors. -/
theorem exists_cayley [FiniteDimensional ℝ W] (hp : IsUnitary J p) (h : ∀ x, p x = x → x = 0) :
    ∃ S : W →ₗ[ℝ] W, (∀ x, p (S x - x) = S x + x) ∧ (∀ x, J (S x) = S (J x)) ∧
      ∀ x y, ⟪S x, y⟫ = -⟪x, S y⟫ := by
  have hi : Function.Injective (p - 1 : End ℝ W) := (injective_iff_map_eq_zero _).2 fun x hx =>
    h x (sub_eq_zero.1 hx)
  let e := LinearEquiv.ofInjectiveEndo (p - 1 : End ℝ W) hi
  have he : ∀ x, p (e.symm x) = x + e.symm x := fun x =>
    sub_eq_iff_eq_add.1 (e.apply_symm_apply x)
  have h1 : ∀ x, p ((2 • e.symm.toLinearMap + 1 : End ℝ W) x - x) =
      (2 • e.symm.toLinearMap + 1 : End ℝ W) x + x := fun x => by
    simp [he]
    module
  refine ⟨2 • e.symm.toLinearMap + 1, h1, fun x => ?_, fun x y => ?_⟩
  · have h2 : J (e.symm x) = e.symm (J x) := by
      rw [LinearEquiv.eq_symm_apply]
      show p (J (e.symm x)) - J (e.symm x) = J x
      rw [← hp.comm, he, map_add, add_sub_cancel_right]
    simp [h2]
  · have h2 := hp.inner ((2 • e.symm.toLinearMap + 1 : End ℝ W) x - x)
      ((2 • e.symm.toLinearMap + 1 : End ℝ W) y - y)
    rw [h1, h1] at h2
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at h2
    linarith

/-- A pair that keeps the commutator to first order and on which the form is not positive. -/
theorem exists_handle_pair [FiniteDimensional ℝ W] [Nontrivial W] (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫)
    (hp : IsUnitary J p) (hq : IsUnitary J q) :
    ∃ u ≠ 0, defect p q u = 0 ∧ handleForm J p q u ≤ 0 := by
  have hJ0 : ∀ x, ⟪x, J x⟫ = 0 := fun x => by
    have h := hJ x x
    rw [real_inner_comm] at h
    linarith
  by_cases h1 : ∀ x, q x = x → x = 0
  · by_cases h2 : ∀ x, p x = x → x = 0
    · obtain ⟨S, hS, hSJ, hSs⟩ := exists_cayley hq h1
      obtain ⟨R, hR, hRJ, hRs⟩ := exists_cayley hp h2
      have hJc : ∀ x y, ⟪x, J y⟫ = -⟪y, J x⟫ := fun x y => by rw [real_inner_comm, hJ]
      have key : ∀ x, handleForm J p q (S x - x, R x - x) = 2 * ⟪R x, J (S x)⟫ := fun x => by
        have h3 : S x + x + (R x - x) = S x + R x := by abel
        have h4 : S x + R x - (S x - x) = R x + x := by abel
        simp only [handleForm, hS, hR, h3, h4]
        rw [inner_neg_left, inner_neg_left, hJ0]
        simp only [map_add, inner_add_right, inner_sub_left, hJ0, hJc (S x) (R x), hJc x (R x)]
        ring
      let b := stdOrthonormalBasis ℝ W
      have hsum : ∑ i, ⟪R (b i), J (S (b i))⟫ = 0 := by
        have h3 : ∑ i, ⟪R (b i), J (S (b i))⟫ = -LinearMap.trace ℝ W (R * (J * S)) := by
          rw [LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => hRs _ _
        have h4 : ∑ i, ⟪R (b i), J (S (b i))⟫ = LinearMap.trace ℝ W (S * (J * R)) := by
          rw [LinearMap.trace_eq_sum_inner _ b]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hJc, hSs, neg_neg]
          rfl
        have h5 : J * R = R * J := LinearMap.ext hRJ
        rw [LinearMap.trace_mul_comm, h5, mul_assoc] at h4
        linarith
      obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (g := fun _ => (0 : ℝ))
        (have := finrank_pos (R := ℝ) (M := W); ⟨⟨0, this⟩, Finset.mem_univ _⟩)
        (hsum.le.trans (by simp))
      refine ⟨(S (b i) - b i, R (b i) - b i), fun h0 => b.orthonormal.ne_zero i ?_, ?_, ?_⟩
      · have h3 := hS (b i)
        have h4 : S (b i) = b i := sub_eq_zero.1 (congrArg Prod.fst h0)
        rw [h4, sub_self, map_zero, ← two_smul ℝ] at h3
        exact (smul_eq_zero.1 h3.symm).resolve_left two_ne_zero
      · simp only [defect, hS, hR]
        abel
      · rw [key]
        linarith
    · push Not at h2
      obtain ⟨x, hx, hx0⟩ := h2
      exact ⟨(0, x), by simpa using hx0, by simp [defect, hx], by simp [handleForm, hx, hJ0]⟩
  · push Not at h1
    obtain ⟨x, hx, hx0⟩ := h1
    exact ⟨(x, 0), by simpa using hx0, by simp [defect, hx], by simp [handleForm, hx, hJ0]⟩

/-- No pair that keeps the commutator to first order is in the radical of the form. -/
theorem exists_handleForm_add_ne (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫) (hJi : ∀ x, J x = 0 → x = 0)
    (hp : IsUnitary J p) (hq : IsUnitary J q) {u : W × W} (hu : u ≠ 0) (h0 : defect p q u = 0) :
    ∃ u', handleForm J p q (u + u') - handleForm J p q u - handleForm J p q u' ≠ 0 := by
  have hJ0 : ∀ x, ⟪x, J x⟫ = 0 := fun x => by
    have h := hJ x x
    rw [real_inner_comm] at h
    linarith
  have hJc : ∀ x y, ⟪x, J y⟫ = -⟪y, J x⟫ := fun x y => by rw [real_inner_comm, hJ]
  obtain ⟨x, y⟩ := u
  have hd : p y = q x + y - x := (sub_eq_zero.1 h0).symm
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun h => hu (by rw [h]; rfl)
    have hy' : p y = y := by simpa using hd
    refine ⟨(J y, 0), ?_⟩
    have h1 : handleForm J p q ((0, y) + (J y, 0)) - handleForm J p q (0, y) -
        handleForm J p q (J y, 0) = -2 * ⟪J y, J y⟫ := by
      simp only [handleForm, Prod.mk_add_mk, zero_add, add_zero, map_zero, hy', map_add, map_sub,
        inner_add_right, inner_sub_right, inner_neg_left, inner_zero_left, inner_zero_right,
        sub_zero, hJ0, hJc y (J y)]
      ring
    rw [h1]
    exact mul_ne_zero (by norm_num) fun h => hy (hJi y (inner_self_eq_zero.1 h))
  · refine ⟨(0, J (q x)), ?_⟩
    have h1 : ∀ z, handleForm J p q ((x, y) + (0, z)) - handleForm J p q (x, y) -
        handleForm J p q (0, z) = 2 * ⟪z, J (q x)⟫ := fun z => by
      have h2 : q x + (y + z) - x = p y + z := by rw [hd]; abel
      have h3 : x = q x + y - p y := by rw [hd]; abel
      have h4 : ⟪x, J z⟫ = ⟪q x, J z⟫ + ⟪y, J z⟫ - ⟪p y, J z⟫ := by
        conv_lhs => rw [h3]
        rw [inner_sub_left, inner_add_left]
      have h5 : ⟪p z, J (p y)⟫ = ⟪z, J y⟫ := by rw [hp.comm, hp.inner]
      simp only [handleForm, Prod.mk_add_mk, zero_add, add_zero, map_zero, ← hd, h2, map_add,
        inner_add_left, inner_add_right, inner_neg_left, inner_zero_left, inner_zero_right,
        sub_zero, neg_zero, h4, h5, hJ0, hJc (q x) z, hJc y z]
      ring
    rw [h1]
    refine mul_ne_zero two_ne_zero fun h => hx ?_
    have h2 := hJi _ (inner_self_eq_zero.1 h)
    have h3 := hq.inner x x
    rw [h2, inner_zero_left] at h3
    exact inner_self_eq_zero.1 h3.symm

/-- The form and the first variation on a pair moved by a conformal map. -/
theorem handleForm_map {N : W →ₗ[ℝ] W} (hJ : ∀ x, J (N x) = N (J x)) (hp : ∀ x, p (N x) = N (p x))
    (hq : ∀ x, q (N x) = N (q x)) {k : ℝ} (hN : ∀ x y, ⟪N x, N y⟫ = k * ⟪x, y⟫) (u : W × W) :
    handleForm J p q (N.prodMap N u) = k * handleForm J p q u ∧
      defect p q (N.prodMap N u) = N (defect p q u) := by
  constructor
  · simp only [handleForm, LinearMap.prodMap_apply, hp, hq, ← map_add, ← map_sub, ← map_neg, hJ, hN]
    ring
  · simp only [defect, LinearMap.prodMap_apply, hp, hq, map_add, map_sub]

/-- **Two handles give a negative space of three parameters.** A quadratic form on the pairs of two
handles that is the sum of the forms of the handles, up to a form of the first variations, is
negative on a family with three parameters. -/
theorem exists_neg_family_of_handles [FiniteDimensional ℝ W] [Nontrivial W]
    (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫) {c : ℝ} (hc : 0 < c) (hJJ : ∀ x, J (J x) = -(c • x))
    {p q p' q' : W →ₗ[ℝ] W} (hp : IsUnitary J p) (hq : IsUnitary J q) (hp' : IsUnitary J p')
    (hq' : IsUnitary J q') (H : (W × W) × (W × W) →ₗ[ℝ] (W × W) × (W × W) →ₗ[ℝ] ℝ) (A : W × W → ℝ)
    (hH : ∀ u, H u u = A (defect p q u.1, defect p' q' u.2) + handleForm J p q u.1 +
      handleForm J p' q' u.2) :
    ∃ ι : Parameters →ₗ[ℝ] (W × W) × (W × W), ∀ v ≠ 0, H (ι v) (ι v) < 0 := by
  have hJi : ∀ x, J x = 0 → x = 0 := fun x hx => by
    have h := hJJ x
    rw [hx, map_zero, eq_comm, neg_eq_zero, smul_eq_zero] at h
    exact h.resolve_left hc.ne'
  obtain ⟨u, hu, hd, hf⟩ := exists_handle_pair hJ hp hq
  obtain ⟨u', hu', hd', hf'⟩ := exists_handle_pair hJ hp' hq'
  let N : Parameters → W →ₗ[ℝ] W := fun v => v 0 • LinearMap.id + v 1 • J
  have hN : ∀ v x y, ⟪N v x, N v y⟫ = (v 0 ^ 2 + c * v 1 ^ 2) * ⟪x, y⟫ := fun v x y => by
    have h1 : ⟪J x, J y⟫ = c * ⟪x, y⟫ := by rw [hJ, hJJ, inner_neg_right, inner_smul_right, neg_neg]
    simp only [N, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, hJ x y, h1, conj_trivial]
    ring
  have hmap : ∀ v, handleForm J p q ((N v).prodMap (N v) u) =
      (v 0 ^ 2 + c * v 1 ^ 2) * handleForm J p q u ∧
        defect p q ((N v).prodMap (N v) u) = 0 := fun v => by
    have h := handleForm_map (J := J) (p := p) (q := q) (N := N v) (fun x => by simp [N])
      (fun x => by simp [N, hp.comm]) (fun x => by simp [N, hq.comm]) (hN v) u
    exact ⟨h.1, by rw [h.2, hd, map_zero]⟩
  have hmap' : ∀ r : ℝ, handleForm J p' q' (r • u') = r ^ 2 * handleForm J p' q' u' ∧
      defect p' q' (r • u') = 0 := fun r => by
    have h := handleForm_map (J := J) (p := p') (q := q') (N := r • LinearMap.id) (k := r ^ 2)
      (fun x => by simp) (fun x => by simp) (fun x => by simp)
      (fun x y => by simp [inner_smul_left, inner_smul_right]; ring) u'
    exact ⟨h.1, by rw [show r • u' = (r • LinearMap.id : W →ₗ[ℝ] W).prodMap
      (r • LinearMap.id) u' from rfl, h.2, hd', map_zero]⟩
  let e : Parameters →ₗ[ℝ] (W × W) × (W × W) :=
    { toFun := fun v => ((N v).prodMap (N v) u, v 2 • u')
      map_add' := fun v w => by ext <;> simp [N] <;> module
      map_smul' := fun r v => by ext <;> simp [N] <;> module }
  have hA0 : A (0, 0) = 0 := by simpa [defect, handleForm] using (hH 0).symm
  have hadd : ∀ (p q : W →ₗ[ℝ] W) (x y : W × W), defect p q (x + y) = defect p q x + defect p q y :=
    fun p q x y => by simp [defect]; abel
  refine exists_neg_family H e (fun v => ?_) fun v hv => ?_
  · rw [hH, show (e v).1 = (N v).prodMap (N v) u from rfl, show (e v).2 = v 2 • u' from rfl,
      (hmap v).1, (hmap v).2, (hmap' _).1, (hmap' _).2, hA0, zero_add]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hf)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hf')
  · have hpol : ∀ w, H (e v) w + H w (e v) =
        (handleForm J p q ((e v).1 + w.1) - handleForm J p q (e v).1 - handleForm J p q w.1) +
        (handleForm J p' q' ((e v).2 + w.2) - handleForm J p' q' (e v).2 -
          handleForm J p' q' w.2) := fun w => by
      have h1 : H (e v) w + H w (e v) = H (e v + w) (e v + w) - H (e v) (e v) - H w w := by
        simp
        ring
      rw [h1, hH, hH, hH, Prod.fst_add, Prod.snd_add, hadd, hadd,
        show defect p q (e v).1 = 0 from (hmap v).2, show defect p' q' (e v).2 = 0 from (hmap' _).2,
        zero_add, zero_add, hA0]
      ring
    by_cases h0 : (e v).1 = 0
    · have h2 : (e v).2 ≠ 0 := fun h2 => hv ?_
      · obtain ⟨w, hw⟩ := exists_handleForm_add_ne hJ hJi hp' hq' h2 (hmap' _).2
        refine ⟨(0, w), ?_⟩
        rw [hpol]
        simpa [handleForm] using hw
      · have h3 : v 2 = 0 := (smul_eq_zero.1 h2).resolve_right hu'
        have h4 : ∀ x : W, x ≠ 0 → N v x = 0 → v 0 ^ 2 + c * v 1 ^ 2 = 0 := fun x hx h => by
          have h5 := hN v x x
          rw [h, inner_zero_left] at h5
          exact (mul_eq_zero.1 h5.symm).resolve_right fun h => hx (inner_self_eq_zero.1 h)
        have h5 : v 0 ^ 2 + c * v 1 ^ 2 = 0 := by
          by_cases hx : u.1 = 0
          · exact h4 u.2 (fun h => hu (Prod.ext hx h)) (congrArg Prod.snd h0)
          · exact h4 u.1 hx (congrArg Prod.fst h0)
        have h6 : v 0 = 0 := by nlinarith [mul_nonneg hc.le (sq_nonneg (v 1))]
        have h7 : v 1 = 0 := by
          rw [h6] at h5
          simpa [hc.ne'] using h5
        ext i
        fin_cases i <;> assumption
    · obtain ⟨w, hw⟩ := exists_handleForm_add_ne hJ hJi hp hq h0 (hmap v).2
      refine ⟨(w, 0), ?_⟩
      rw [hpol]
      simpa [handleForm] using hw

end Handle

end FurtherTheory.Faithful.Relator
