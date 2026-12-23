/-
No class lies on the boundary of the triangle condition when the first cohomology vanishes.
-/
import Canon.Lemmas.Gauge.Holonomy.Cocycle
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Classification
import Mathlib.Analysis.Complex.Circle

/-!
# Vanishing first cohomology excludes degenerate triples

If the numbers `v i` of one parity satisfy the triangle condition with equality, their angles can
be chosen on one circle of `SU(2)` with sum zero.  The reducible representation which they give
has a two-dimensional space of cocycles with values in the plane orthogonal to the circle and a
one-dimensional space of coboundaries, so the first cohomology of its connection does not vanish.

## Main results

* `Gauge.SeifertLeadingTerm.exists_circle_of_sum_sq_eq`: the angles on one circle.
* `Manifold3.SeifertBlocks.IsPresentation.sum_halfTrace_sq_ne`: there are no degenerate triples.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator ComplexConjugate
open Matrix (specialUnitaryGroup)
open Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertLeadingTerm

/-- Three cosines with the triangle equality are those of angles with sum zero. -/
theorem exists_circle_of_sum_sq_eq {a b c : ℝ}
    (h : cos a ^ 2 + cos b ^ 2 + cos c ^ 2 = 1 + 2 * (cos a * cos b * cos c)) :
    ∃ e : Fin 3 → ℝ, e 0 + e 1 + e 2 = 0 ∧ ∀ i, cos (e i) = cos (![a, b, c] i) := by
  have h' : (cos c - cos (a + b)) * (cos c - cos (a - b)) = 0 := by
    rw [cos_add, cos_sub]
    linear_combination h - sin b ^ 2 * sin_sq_add_cos_sq a -
      (1 - cos a ^ 2) * sin_sq_add_cos_sq b
  rcases mul_eq_zero.1 h' with h1 | h1
  · refine ⟨![a, b, -(a + b)], by simp, fun i => ?_⟩
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cos_neg, sub_eq_zero.1 h1]
  · refine ⟨![a, -b, -(a - b)], by simp; ring, fun i => ?_⟩
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cos_neg, sub_eq_zero.1 h1]

/-- A point of the circle with the cosine of a class satisfies the relation of the fibre. -/
theorem circle_pow_mul_zpow_eq_one {p : ℕ} (hp : p ≠ 0) {v m : ℕ} (hvm : v % 2 = m) {α : ℤ}
    {e : ℝ} (he : cos e = cos (π * v * (-α : ℤ) / p)) :
    Circle.exp e ^ p * Circle.exp (π * m) ^ α = 1 := by
  obtain ⟨n, hn, hev⟩ : ∃ n : ℤ, (p : ℝ) * e = n * π ∧ (Even n ↔ Even ((v : ℤ) * α)) := by
    obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 he.symm
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
    rcases hk with hk | hk
    · exact ⟨2 * k * p + v * (-α), by rw [hk]; push_cast; field_simp,
        by simp [Int.even_add, Int.even_mul]⟩
    · exact ⟨2 * k * p - v * (-α), by rw [hk]; push_cast; field_simp,
        by simp [Int.even_add, Int.even_mul]⟩
  have hm : Even (v : ℤ) ↔ Even (m : ℤ) := by
    rw [Int.even_coe_nat, Int.even_coe_nat, Nat.even_iff, Nat.even_iff]
    omega
  obtain ⟨k, hk⟩ : Even (n + m * α) := by
    rw [Int.even_add, hev, Int.even_mul, Int.even_mul, hm]
  rw [← zpow_natCast, ← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add,
    Circle.exp_eq_one]
  refine ⟨k, ?_⟩
  have hkR : (n : ℝ) + m * α = k + k := by exact_mod_cast hk
  simp only [zsmul_eq_mul, Int.cast_natCast]
  linear_combination hn + π * hkR

/-- The points of the circle of a class do not square to one. -/
theorem circle_sq_ne_one {p : ℕ} {q : ℤ} (hpq : IsCoprime q p) {v : ℕ} (hv : 0 < v ∧ v < p)
    {e : ℝ} (he : cos e = cos (π * v * q / p)) :
    ((Circle.exp e : Circle) : ℂ) ^ 2 ≠ 1 := by
  intro h
  have h1 : cos e ^ 2 = 1 := by
    rw [← Complex.exp_ofReal_mul_I_re, ← Circle.coe_exp]
    rcases sq_eq_one_iff.1 h with h | h <;> simp [h]
  rw [he] at h1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) * π = π * v * q / p :=
    Real.sin_eq_zero_iff.1 (pow_eq_zero_iff (two_ne_zero) |>.1
      (by linarith [sin_sq_add_cos_sq (π * v * q / p)]))
  have hp : (p : ℝ) ≠ 0 := by norm_cast; omega
  have h2 : (n : ℝ) * p = (v : ℝ) * q := by
    field_simp at hn
    linear_combination hn
  have h3 : (p : ℤ) ∣ q * (v : ℤ) := ⟨n, by
    have : n * (p : ℤ) = (v : ℤ) * q := by exact_mod_cast h2
    linear_combination -this⟩
  have h4 := Int.le_of_dvd (by omega) (hpq.symm.dvd_of_dvd_mul_left h3)
  omega

end Gauge.SeifertLeadingTerm

namespace Gauge

/-- The diagonal element of `SU(2)` of a point of the circle. -/
private def diagonalCircle : Circle →* specialUnitaryGroup (Fin 2) ℂ where
  toFun l := ⟨!![(l : ℂ), 0; 0, conj (l : ℂ)], by
    have h : (l : ℂ) * conj (l : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    refine Matrix.mem_specialUnitaryGroup_iff.2
      ⟨Matrix.mem_unitaryGroup_iff.2 ?_, by simp [Matrix.det_fin_two, h]⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Matrix.star_eq_conjTranspose, Fin.sum_univ_two, h,
        mul_comm (conj (l : ℂ))]⟩
  map_one' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' l l' := Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp)

/-- The squares of the points of the circle, acting on the plane by multiplication. -/
private def rotationHom : Circle →* MulAut (Multiplicative ℂ) where
  toFun l :=
    { toFun := fun u => Multiplicative.ofAdd ((l : ℂ) ^ 2 * u.toAdd)
      invFun := fun u => Multiplicative.ofAdd (((l : ℂ) ^ 2)⁻¹ * u.toAdd)
      left_inv := fun u => inv_mul_cancel_left₀ (pow_ne_zero _ (Circle.coe_ne_zero l)) u.toAdd
      right_inv := fun u => mul_inv_cancel_left₀ (pow_ne_zero _ (Circle.coe_ne_zero l)) u.toAdd
      map_mul' := fun u w => mul_add ((l : ℂ) ^ 2) u.toAdd w.toAdd }
  map_one' := MulEquiv.ext fun u => by simp
  map_mul' l l' := MulEquiv.ext fun u => Multiplicative.toAdd.injective <| by
    change ((l * l' : Circle) : ℂ) ^ 2 * u.toAdd = (l : ℂ) ^ 2 * ((l' : ℂ) ^ 2 * u.toAdd)
    rw [Circle.coe_mul, mul_pow, mul_assoc]

private theorem toAdd_rotationHom (l : Circle) (u : Multiplicative ℂ) :
    (rotationHom l u).toAdd = (l : ℂ) ^ 2 * u.toAdd :=
  rfl

/-- The matrix of the plane orthogonal to the diagonal. -/
private def offDiagonal (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, u; -conj u, 0]

private theorem offDiagonal_mem (u : ℂ) :
    offDiagonal u ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) := by
  refine Submodule.subset_span ((mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [offDiagonal, Matrix.conjTranspose_apply]
  · simp [offDiagonal, Matrix.trace_fin_two]

private theorem offDiagonal_add_conj (l : Circle) (u w : ℂ) :
    offDiagonal (u + (l : ℂ) ^ 2 * w) = offDiagonal u +
      (diagonalCircle l : Matrix (Fin 2) (Fin 2) ℂ) * offDiagonal w *
        star (diagonalCircle l : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [offDiagonal, diagonalCircle, Matrix.vecMul, dotProduct, Matrix.star_eq_conjTranspose,
      Fin.sum_univ_two] <;> ring

end Gauge

namespace Manifold3.SeifertBlocks.IsPresentation

open Gauge.SeifertLeadingTerm (halfTrace)
open Gauge (diagonalCircle rotationHom offDiagonal toAdd_rotationHom)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : SeifertBlocks o α β a b} {x₀ : M} {h : FundamentalGroup M x₀}
  {x : Fin 3 → FundamentalGroup M x₀}

/-- **No degenerate triples.**  When the first cohomology of every flat connection vanishes, no
three numbers of one parity satisfy the triangle condition with equality. -/
theorem sum_halfTrace_sq_ne (P : B.IsPresentation x₀ h x) (hβ : ∀ i, 0 < β i)
    (hH1 : ∀ A : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → Subsingleton (A.twistedCohomology 1))
    (m : ℕ) (v : Fin 3 → ℕ) (hv : ∀ i, 0 < v i ∧ v i < (β i).toNat ∧ v i % 2 = m) :
    ∑ i, halfTrace (fun i => (β i).toNat) (fun i => -α i) v i ^ 2 ≠
      1 + 2 * ∏ i, halfTrace (fun i => (β i).toNat) (fun i => -α i) v i := by
  intro heq
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, halfTrace] at heq
  obtain ⟨e, hsum, he⟩ := Gauge.SeifertLeadingTerm.exists_circle_of_sum_sq_eq heq
  have he' : ∀ i, cos (e i) = cos (π * v i * (-α i : ℤ) / (β i).toNat) := fun i => by
    rw [he i]
    fin_cases i <;> rfl
  have hp : ∀ i, ((β i).toNat : ℤ) = β i := fun i => Int.toNat_of_nonneg (hβ i).le
  -- the fibre, the circles, their rotations and the translations
  set H := Circle.exp (π * m) with hHdef
  set l : Fin 3 → Circle := fun i => Circle.exp (e i) with hl
  have hrel : ∀ i, l i ^ β i * H ^ α i = 1 := fun i => by
    rw [← hp i, zpow_natCast]
    exact Gauge.SeifertLeadingTerm.circle_pow_mul_zpow_eq_one (by have := hβ i; omega)
      (hv i).2.2 (he' i)
  have hprod : l 0 * l 1 * l 2 = 1 := by
    rw [hl, ← Circle.exp_add, ← Circle.exp_add, hsum, Circle.exp_zero]
  have hne : ∀ i, (1 : ℂ) - (l i : ℂ) ^ 2 ≠ 0 := fun i => sub_ne_zero.2 (Ne.symm
    (Gauge.SeifertLeadingTerm.circle_sq_ne_one ((hp i).symm ▸ (B.isCoprime i).neg_left)
      ⟨(hv i).1, (hv i).2.1⟩ (he' i)))
  have hH2 : (H : ℂ) ^ 2 = 1 := by
    rw [← Circle.coe_pow, ← zpow_natCast, hHdef, ← Circle.exp_zsmul, Circle.coe_eq_one,
      Circle.exp_eq_one]
    exact ⟨m, by simp; ring⟩
  let w : Fin 3 → ℂ := ![-(l 0 : ℂ) ^ 2 * (1 - (l 1 : ℂ) ^ 2) / (1 - (l 0 : ℂ) ^ 2), 1, 0]
  let X : Fin 3 → Multiplicative ℂ ⋊[rotationHom] Circle := fun i =>
    SemidirectProduct.inl (Multiplicative.ofAdd (w i)) * SemidirectProduct.inr (l i) *
      (SemidirectProduct.inl (Multiplicative.ofAdd (w i)))⁻¹
  have hXl : ∀ i, (X i).left.toAdd = (1 - (l i : ℂ) ^ 2) * w i := fun i => by
    simp [X, toAdd_rotationHom, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
    ring
  have hXr : ∀ i, (X i).right = l i := fun i => by simp [X]
  have hcen : ∀ u : ℂ, Commute (SemidirectProduct.inl (Multiplicative.ofAdd u) :
      Multiplicative ℂ ⋊[rotationHom] Circle) (SemidirectProduct.inr H) := fun u =>
    SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [toAdd_rotationHom, hH2]))
      (by simp)
  obtain ⟨ψ, hψh, hψx⟩ := P.lift _ (SemidirectProduct.inr H) X
    (fun i => by
      have hc := hcen (w i)
      refine ⟨((hc.symm.mul_right ((Commute.all H (l i)).map SemidirectProduct.inr)).mul_right
        hc.symm.inv_right), ?_⟩
      have hconj : (SemidirectProduct.inr H : Multiplicative ℂ ⋊[rotationHom] Circle) =
          SemidirectProduct.inl (Multiplicative.ofAdd (w i)) * SemidirectProduct.inr H *
            (SemidirectProduct.inl (Multiplicative.ofAdd (w i)))⁻¹ := by
        rw [hc.eq, mul_inv_cancel_right]
      rw [hconj, conj_zpow, conj_zpow,
        ← map_zpow (SemidirectProduct.inr : Circle →* Multiplicative ℂ ⋊[rotationHom] Circle),
        ← map_zpow (SemidirectProduct.inr : Circle →* Multiplicative ℂ ⋊[rotationHom] Circle)]
      simp only [← mul_assoc, inv_mul_cancel_right]
      rw [mul_assoc (SemidirectProduct.inl _), ← map_mul, hrel i, map_one, mul_one,
        mul_inv_cancel])
    (SemidirectProduct.ext (by
      apply Multiplicative.toAdd.injective
      simp [hXl, hXr, toAdd_rotationHom, w]
      field_simp [hne 0]
      ring) (by simp [hXr, hprod]))
  -- the reducible connection and its cocycle
  have : PathConnectedSpace M := Gauge.pathConnectedSpace_of_boundaryless (I := 𝓡 3)
  obtain ⟨A, τ, hA, hτ, hhol⟩ := Gauge.exists_isFlat_holonomyHom_eq (I := 𝓡 3)
    (by rw [finrank_euclideanSpace_fin]; norm_num) x₀
    (diagonalCircle.comp (SemidirectProduct.rightHom.comp ψ))
  obtain ⟨V, -, hV⟩ := hτ.exists_eq_conj_sub hA (hH1 A hA) x₀
    (fun γ => offDiagonal (ψ γ).left.toAdd) (fun γ => Gauge.offDiagonal_mem _) fun γ δ => by
      rw [hhol, map_mul, SemidirectProduct.mul_left]
      exact Gauge.offDiagonal_add_conj _ _ _
  have hV' : ∀ i, (1 - (l i : ℂ) ^ 2) * w i = ((l i : ℂ) ^ 2 - 1) * V 0 1 := fun i => by
    have h1 := congrFun (congrFun (hV (x i)) 0) 1
    rw [hhol] at h1
    simp [offDiagonal, diagonalCircle, hψx, hXl, hXr, Matrix.vecMul, dotProduct,
      Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] at h1
    linear_combination h1
  have h1 : (1 - (l 1 : ℂ) ^ 2) * (1 + V 0 1) = 0 := by
    have := hV' 1
    simp [w] at this
    linear_combination this
  have h2 : (1 - (l 2 : ℂ) ^ 2) * V 0 1 = 0 := by
    have := hV' 2
    rw [show w 2 = 0 from rfl, mul_zero] at this
    linear_combination this
  have h3 : V 0 1 = 0 := (mul_eq_zero.1 h2).resolve_left (hne 2)
  rw [h3, add_zero, mul_one] at h1
  exact hne 1 h1

end Manifold3.SeifertBlocks.IsPresentation
