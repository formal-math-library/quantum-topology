/-
Loops of the maximal torus of a compact group of a complex semisimple Lie algebra.
-/
import Canon.Lemmas.Lie.CompactReal.Positivity
import Canon.Lemmas.Lie.HighestWeightCharacter.MatrixForm
import Canon.Lemmas.Lie.MatrixGroup.OneParameterLoop

/-!
# The maximal torus of a compact real form

In a compact group whose Lie algebra is a compact real form, every element of the Lie algebra is
conjugate into the Cartan subalgebra.  There the one-parameter loops are null-homotopic, if the
highest weights of a representation are the fundamental weights: their directions are integer
combinations of the `2 π i h j`, whose loops are contracted in the images of the `sl₂`-triples.

## Main results

* `LieAlgebra.Basis.exists_conj_mem_cartan`
* `LieAlgebra.Basis.hasNullLoop_coroot`
* `LieAlgebra.Basis.hasNullLoop_of_mem_cartan`
-/

open NormedSpace Module Topology Set Gauge
open scoped Matrix.Norms.L2Operator

namespace LieAlgebra.Basis

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} (b : Basis ι H) {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x)
  {τ : L →ₛₗ[starRingEnd ℂ] L} {G : Submonoid (Matrix n n ℂ)}
  (hK : ∀ x, τ x = x → φ x ∈ lieAlgebra G)

omit [Fintype n] [DecidableEq n] in
/-- A bilinear form on matrices that restricts to minus the real part of the Killing form along an
injective linear map. -/
theorem exists_killingForm_extension [IsKilling ℂ L] (hinj : Function.Injective φ) :
    ∃ B : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ, (∀ X Y, B X Y = B Y X) ∧
      ∀ x y, B (φ x) (φ y) = -(killingForm ℂ L x y).re := by
  obtain ⟨l, hl⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  have hlφ : ∀ y, l (φ y) = y := LinearMap.congr_fun hl
  refine ⟨LinearMap.mk₂ ℝ (fun X Y => -(killingForm ℂ L (l X) (l Y)).re)
    (fun X X' Y => by simp only [map_add, LinearMap.add_apply, Complex.add_re, neg_add])
    (fun t X Y => by
      show -(killingForm ℂ L (l ((t : ℂ) • X)) (l Y)).re = t * -(killingForm ℂ L (l X) (l Y)).re
      simp)
    (fun X Y Y' => by simp only [map_add, Complex.add_re, neg_add])
    (fun t X Y => by
      show -(killingForm ℂ L (l X) (l ((t : ℂ) • Y))).re = t * -(killingForm ℂ L (l X) (l Y)).re
      simp), fun X Y => ?_, fun x y => ?_⟩
  · simp only [LinearMap.mk₂_apply]
    rw [LieModule.traceForm_comm]
  · simp only [LinearMap.mk₂_apply, hlφ]

omit [Fintype ι] in
/-- The derivative of a linear functional along a conjugation by a one-parameter group. -/
theorem hasDerivAt_map_conj_exp (f : Matrix n n ℂ →L[ℝ] ℝ) (Y X : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => f (exp (t • Y) * X * exp ((-t) • Y))) (f (Y * X - X * Y)) 0 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  have h1 : HasDerivAt (fun t : ℝ => exp ((-t) • Y)) (-Y) 0 := by
    simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-Y) (0 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => exp (t • Y) * X * exp ((-t) • Y)) (Y * X - X * Y) 0 :=
    (((hasDerivAt_exp_smul_const Y (0 : ℝ)).mul_const X).mul h1).congr_deriv (by
      simp only [zero_smul, exp_zero, one_mul, neg_zero, mul_one]
      noncomm_ring)
  exact f.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2

include hφ hK in
/-- **Conjugacy into the maximal torus.** -/
theorem exists_conj_mem_cartan [IsKilling ℂ L] (hinj : Function.Injective φ)
    (hlie : ∀ x y, τ ⁅x, y⁆ = ⁅τ x, τ y⁆) (hτh : ∀ i, τ (b.h i) = -b.h i)
    (hdef : ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ killingForm ℂ L x (τ x) = -(r : ℂ))
    (hc : IsCompact (G : Set (Matrix n n ℂ))) (hdet : ∀ g ∈ G, g.det = 1)
    (hconj : ∀ g ∈ G, ∀ x, τ x = x → ∃ y, τ y = y ∧ g * φ x = φ y * g) {x : L} (hx : τ x = x) :
    ∃ g ∈ G, ∃ x' ∈ H, τ x' = x' ∧ g * φ x * g.adjugate = φ x' := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  obtain ⟨B, -, hB⟩ := exists_killingForm_extension hinj
  obtain ⟨cr, hcr⟩ := b.exists_regular
  set u₀ : L := Complex.I • ∑ j, (cr j : ℂ) • b.h j with hu₀def
  have hu₀ : τ u₀ = u₀ := by
    simp only [u₀, LinearMap.map_smulₛₗ, map_sum, hτh, Complex.conj_I, Complex.conj_ofReal,
      smul_neg, Finset.sum_neg_distrib, neg_smul, neg_neg]
  let f : Matrix n n ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (B.flip (φ u₀))
  have hf : ∀ y, f (φ y) = -(killingForm ℂ L y u₀).re := fun y => hB y u₀
  obtain ⟨g, hg, hmax⟩ := hc.exists_isMaxOn ⟨1, one_mem G⟩
    (f := fun g : Matrix n n ℂ => f (g * φ x * g.adjugate))
    (f.continuous.comp ((continuous_id.mul continuous_const).mul
      continuous_id.matrix_adjugate)).continuousOn
  obtain ⟨x', hx', hgx⟩ := hconj g hg x hx
  have hgg : g * g.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet g hg, one_smul]
  have hgX : g * φ x * g.adjugate = φ x' := by rw [hgx, mul_assoc, hgg, mul_one]
  have horth : ∀ y, τ y = y → (killingForm ℂ L ⁅y, x'⁆ u₀).re = 0 := fun y hy => by
    have h1 : ∀ t : ℝ, (exp (t • φ y)).adjugate = exp ((-t) • φ y) := fun t => by
      refine left_inv_eq_right_inv ?_ (by rw [neg_smul, exp_mul_exp_neg])
      rw [Matrix.adjugate_mul, hdet _ (hK y hy t), one_smul]
    have hloc : IsLocalMax (fun t : ℝ => f (exp (t • φ y) * φ x' * exp ((-t) • φ y))) 0 :=
      Filter.Eventually.of_forall fun t => by
        show f _ ≤ f _
        rw [neg_zero, zero_smul, exp_zero, one_mul, mul_one, ← hgX]
        have h := hmax (mul_mem (hK y hy t) hg)
        simp only [Set.mem_ofPred_eq, Matrix.adjugate_mul_distrib, h1, mul_assoc] at h ⊢
        exact h
    have h := hloc.hasDerivAt_eq_zero (hasDerivAt_map_conj_exp f (φ y) (φ x'))
    rwa [← hφ, hf, neg_eq_zero] at h
  have hcent : ⁅x', u₀⁆ = 0 := by
    by_contra hne
    have hfix : τ ⁅x', u₀⁆ = ⁅x', u₀⁆ := by rw [hlie, hx', hu₀]
    obtain ⟨r, hr, hrB⟩ := hdef _ hne
    rw [hfix] at hrB
    have h := horth _ hfix
    rw [LieModule.traceForm_apply_lie_apply, hrB] at h
    simp at h
    linarith
  refine ⟨g, hg, x', hcr x' ?_, hx', hgX⟩
  have h := hcent
  rw [← lie_skew, neg_eq_zero, hu₀def, smul_lie, smul_eq_zero] at h
  exact h.resolve_left Complex.I_ne_zero

variable [DecidableEq ι] {w : ι → n → ℂ}
  (hw : ∀ i j, (φ (b.h j)).mulVec (w i) = (if i = j then 1 else 0 : ℂ) • w i)

include hφ hK hw in
/-- The loop of a simple coroot is null-homotopic. -/
theorem hasNullLoop_coroot (hτh : ∀ i, τ (b.h i) = -b.h i) (hτe : ∀ i, τ (b.e i) = -b.f i)
    (hτf : ∀ i, τ (b.f i) = -b.e i)
    (hsep : ∀ x, τ x = x → (∀ y, exp (φ x) * φ y = φ y * exp (φ x)) →
      (∀ i, (exp (φ x)).mulVec (w i) = w i) → exp (φ x) = 1) (i : ι) :
    HasNullLoop G ((2 * Real.pi) • φ (Complex.I • b.h i)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  have hphiscal : ∀ (t : ℝ) x, t • φ x = φ ((t : ℂ) • x) := fun t x =>
    (map_smul φ (t : ℂ) x).symm
  have hJτ : τ (Complex.I • b.h i) = Complex.I • b.h i := by
    rw [LinearMap.map_smulₛₗ, hτh, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  have hWτ : τ ((Complex.I / 2) • (b.e i + b.f i)) = (Complex.I / 2) • (b.e i + b.f i) := by
    rw [LinearMap.map_smulₛₗ, map_add, hτe, hτf, map_div₀, Complex.conj_I, map_ofNat]
    module
  have he : ⁅b.h i, b.e i⁆ = (2 : ℂ) • b.e i := by
    rw [(b.sl2 i).lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
  have hf : ⁅b.h i, b.f i⁆ = -((2 : ℂ) • b.f i) := by
    rw [(b.sl2 i).lie_h_f_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
  have hA2 : ∀ j, ⁅b.h i, b.e j⁆ = (b.A j i : ℂ) • b.e j ∧
      ⁅b.h i, b.f j⁆ = (-(b.A j i : ℂ)) • b.f j := fun j => by
    rw [b.lie_h_e, b.lie_h_f, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ,
      Int.cast_neg]
    exact ⟨rfl, rfl⟩
  -- conjugation by the exponentials of the coroot on its eigenvectors
  have hconj : ∀ (t : ℝ) {x : L} {z : ℂ}, ⁅b.h i, x⁆ = z • x →
      exp (t • φ (Complex.I • b.h i)) * φ x =
        Complex.exp (t * Complex.I * z) • (φ x * exp (t • φ (Complex.I • b.h i))) := by
    intro t x z hx
    refine exp_mul_of_mul_eq ?_
    have h := hφ (((t : ℂ) * Complex.I) • b.h i) x
    rw [smul_lie, hx, smul_smul, map_smul φ _ x] at h
    rw [hphiscal, smul_smul, mul_add, mul_smul_comm, mul_one, h, add_sub_cancel]
  refine hasNullLoop_sl2 (U := φ (b.e i - b.f i))
    (W := φ ((Complex.I / 2) • (b.e i + b.f i))) (hK _ hJτ) (hK _ hWτ) ?_ ?_ ?_ ?_
  · rw [← hφ]
    congr 1
    rw [smul_lie, lie_smul, smul_smul, add_lie, ← lie_skew (b.e i), ← lie_skew (b.f i), he, hf]
    rw [show (Complex.I / 2) * Complex.I = -(1 / 2 : ℂ) by
      rw [div_mul_eq_mul_div, Complex.I_mul_I, neg_div]]
    module
  · rw [← hφ, ← map_neg]
    congr 1
    rw [smul_lie, add_lie, lie_sub, lie_sub, lie_self, lie_self, ← lie_skew (b.f i) (b.e i),
      (b.sl2 i).lie_e_f]
    module
  · have h1 : ∀ {x : L} {z : ℂ}, ⁅b.h i, x⁆ = z • x → Complex.exp (Real.pi * Complex.I * z) = 1 →
        Commute (exp (Real.pi • φ (Complex.I • b.h i))) (φ x) := fun {x z} hx hz => by
      have h := hconj Real.pi hx
      rwa [hz, one_smul] at h
    rw [map_smul φ (Complex.I / 2), map_add]
    refine (Commute.add_right (h1 he ?_) (h1 (by rw [hf, ← neg_smul]) ?_)).smul_right _
    · rw [mul_comm, ← mul_assoc, Complex.exp_two_pi_mul_I]
    · rw [mul_neg, mul_comm, ← mul_assoc, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  -- the period
  set x₀ := ((2 * Real.pi : ℝ) : ℂ) • (Complex.I • b.h i) with hx₀
  have hgen : ∀ {x : L} {z : ℤ}, ⁅b.h i, x⁆ = (z : ℂ) • x →
      exp (φ x₀) * φ x = φ x * exp (φ x₀) := fun {x z} hx => by
    rw [hx₀, ← hphiscal, hconj _ hx, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (z : ℂ) =
      (z : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, one_smul]
  rw [hphiscal]
  refine hsep x₀ (by rw [hx₀, LinearMap.map_smulₛₗ, hJτ, Complex.conj_ofReal]) (fun x => ?_)
    fun j => ?_
  · have hx : x ∈ LieSubalgebra.lieSpan ℂ L (range b.e ∪ range b.f) := by
      rw [b.span_ef]
      exact LieSubalgebra.mem_top x
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem u hu =>
      rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact hgen (z := b.A j i) (hA2 j).1
      · exact hgen (z := -b.A j i) (by rw [(hA2 j).2, Int.cast_neg])
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, mul_add, add_mul, hu, hv]
    | smul t u _ hu => rw [map_smul φ t u, mul_smul_comm, smul_mul_assoc, hu]
    | lie u v _ _ hu hv =>
      rw [hφ]
      exact (Commute.mul_right hu hv).sub_right (Commute.mul_right hv hu)
  · have h1 : (φ x₀).mulVec (w j) =
        (((2 * Real.pi : ℝ) : ℂ) * (Complex.I * if j = i then 1 else 0)) • w j := by
      simp only [hx₀, map_smul, Matrix.smul_mulVec, hw, smul_smul]
      ring_nf
    rw [Matrix.exp_mulVec_of_mulVec_eq_smul h1]
    split_ifs
    · rw [mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, one_smul]
    · simp

include hφ hw in
/-- The loop of an element of the Cartan subalgebra whose exponential is `1` is null-homotopic, if
those of the simple coroots are. -/
theorem hasNullLoop_of_mem_cartan (hw0 : ∀ i, w i ≠ 0)
    (hdet : ∀ g ∈ G, g.det = 1) (hadj : ∀ g ∈ G, g.adjugate ∈ G)
    (hcoroot : ∀ i, HasNullLoop G ((2 * Real.pi) • φ (Complex.I • b.h i)))
    {x : L} (hxH : x ∈ H) (hexp : exp (φ x) = 1) : HasNullLoop G (φ x) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (show x ∈ Submodule.span ℂ (range b.h) by
      rwa [← b.coe_cartan_eq_span, LieSubalgebra.mem_toSubmodule])
  have hint : ∀ i, ∃ z : ℤ, a i = (z : ℂ) * (2 * Real.pi * Complex.I) := fun i => by
    have h3 : (exp (φ x)).mulVec (w i) = Complex.exp (a i) • w i :=
      Matrix.exp_mulVec_of_mulVec_eq_smul (by
        rw [← ha]
        simp only [map_sum, map_smul, Matrix.sum_mulVec, Matrix.smul_mulVec, hw, smul_smul,
          mul_ite, mul_one, mul_zero, ← Finset.sum_smul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true])
    rw [hexp, Matrix.one_mulVec] at h3
    obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1
      (smul_left_injective ℂ (hw0 i) (h3.symm.trans (one_smul ℂ _).symm))
    exact ⟨z, hz⟩
  choose z hz using hint
  have hsum : φ x = ∑ i, z i • ((2 * Real.pi) • φ (Complex.I • b.h i)) := by
    rw [← ha, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz i, ← Int.cast_smul_eq_zsmul ℂ,
      show (2 * Real.pi) • φ (Complex.I • b.h i) =
        ((2 * Real.pi : ℝ) : ℂ) • φ (Complex.I • b.h i) from rfl,
      map_smul φ Complex.I, smul_smul, smul_smul, map_smul]
    push_cast
    ring_nf
  have hcommφ : ∀ i j, Commute (φ (Complex.I • b.h i)) (φ (Complex.I • b.h j)) := fun i j => by
    refine sub_eq_zero.1 ?_
    rw [← hφ, smul_lie, lie_smul, b.lie_h_h, smul_zero, smul_zero, map_zero]
  rw [hsum]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact HasNullLoop.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((hcoroot i).zsmul hdet hadj (z i)).add ih ?_
    exact Commute.sum_right _ _ _ fun j _ =>
      ((((hcommφ i j).smul_left _).smul_right _).smul_left _).smul_right _

end LieAlgebra.Basis
