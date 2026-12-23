/-
The polar parts of the endomorphisms along a line of modifications.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.LaurentWords
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.Gluings

/-!
# Polar parts along a line

The conjugate of a holomorphic matrix function with the loop `1 + b s⁻¹ E_p` is a Laurent polynomial
up to the second order.  Its coefficients satisfy two equations in `b`, and these describe all the
Laurent polynomials that become holomorphic at the place `b` of the line with the root `p`.

## Main definition

* `LaszloRigidity.linePolars`: the Laurent polynomials with a polar part of the line.

## Main results

* `LaszloRigidity.exists_mem_linePolars`: the Laurent polynomial of a conjugate.
* `LaszloRigidity.isRegular_of_mem_linePolars`: the conjugates that have the polar part of the
  direction of the line.
* `LaszloRigidity.eq_zero_of_mem_linePolars`: the Laurent polynomial is unique.
* `LaszloRigidity.isLinePolar_of_mem_linePolars`: functions with such a polar part.
-/

open Filter Topology QuantumRep.SUn LaszloRoute LaszloHitchin LieAlgebra.SpecialLinear
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LaszloRigidity

variable {N : ℕ}

/-- The Laurent polynomials of degree at most one with a polar part of the line with the root
`p`. -/
def linePolars (p : {p : Fin N × Fin N // p.1 ≠ p.2}) : Submodule ℂ (ℤ →₀ sl (Fin N) ℂ) where
  carrier := {P | (∀ k ∈ P.support, -2 ≤ k ∧ k ≤ 1) ∧ ∃ (a : ℂ) (y : Matrix (Fin N) (Fin N) ℂ),
    (P (-2)).1 = a • Matrix.single p.1.1 p.1.2 1 ∧
      (P (-1)).1 = Matrix.single p.1.1 p.1.2 1 * y - y * Matrix.single p.1.1 p.1.2 1}
  add_mem' := by
    rintro P Q ⟨h1, a, y, h2, h3⟩ ⟨h4, b, z, h5, h6⟩
    refine ⟨fun k hk => ?_, a + b, y + z, ?_, ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add hk) with hk | hk
      exacts [h1 k hk, h4 k hk]
    · exact (congrArg₂ (· + ·) h2 h5).trans (add_smul ..).symm
    · refine (congrArg₂ (· + ·) h3 h6).trans ?_
      rw [mul_add, add_mul]
      abel
  zero_mem' := ⟨by simp, 0, 0, by simp, by simp⟩
  smul_mem' := by
    rintro c P ⟨h1, a, y, h2, h3⟩
    refine ⟨fun k hk => h1 k (Finsupp.support_smul hk), c * a, c • y, ?_, ?_⟩
    · exact (congrArg (c • ·) h2).trans (smul_smul ..)
    · refine (congrArg (c • ·) h3).trans ?_
      rw [smul_sub, mul_smul_comm, smul_mul_assoc]

variable {p : {p : Fin N × Fin N // p.1 ≠ p.2}} {P : ℤ →₀ sl (Fin N) ℂ}

/-! ### Laurent polynomials with four coefficients -/

/-- The value of a Laurent polynomial with the degrees from `-2` to `1`. -/
theorem laurentValue_of_support (hP : ∀ k ∈ P.support, -2 ≤ k ∧ k ≤ 1) (s : ℂ) :
    laurentValue s P = (s ^ 2)⁻¹ • (P (-2)).1 + s⁻¹ • (P (-1)).1 + (P 0).1 + s • (P 1).1 := by
  have h1 : P.support ⊆ {-2, -1, 0, 1} := fun k hk => by
    have := hP k hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [laurentValue_apply, Finset.sum_subset h1 fun k _ hk => by
    rw [Finsupp.notMem_support_iff.1 hk, ZeroMemClass.coe_zero, smul_zero]]
  simp [add_assoc, zpow_neg, zpow_ofNat]

/-- Laurent polynomials with four given coefficients. -/
theorem exists_laurent (X₂ X₁ X₀ X : sl (Fin N) ℂ) : ∃ P : ℤ →₀ sl (Fin N) ℂ,
    (∀ k ∈ P.support, -2 ≤ k ∧ k ≤ 1) ∧ P (-2) = X₂ ∧ P (-1) = X₁ ∧ P 0 = X₀ ∧ P 1 = X := by
  refine ⟨Finsupp.single (-2) X₂ + Finsupp.single (-1) X₁ + Finsupp.single 0 X₀ +
    Finsupp.single 1 X, fun k hk => ?_, by simp, by simp, by simp, by simp⟩
  by_contra h
  refine Finsupp.mem_support_iff.1 hk ?_
  simp only [Finsupp.add_apply]
  rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega),
    Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega)]
  simp

/-! ### Regular matrix functions -/

/-- Constant matrix functions are regular. -/
theorem isRegular_const (A : Matrix (Fin N) (Fin N) ℂ) : IsRegular fun _ => A :=
  isRegular_of_analyticAt fun _ _ => analyticAt_const

/-- Products of regular matrix functions with an analytic function are regular. -/
theorem IsRegular.analytic_smul {Z : ℂ → Matrix (Fin N) (Fin N) ℂ} (hZ : IsRegular Z) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) : IsRegular fun s => f s • Z s := by
  obtain ⟨X, hX, he⟩ := hZ
  exact ⟨fun s => f s • X s, fun i j => hf.mul (hX i j), he.mono fun s hs => congrArg _ hs⟩

/-- A simple pole is not regular. -/
theorem IsRegular.eq_zero_of_inv_smul {A : Matrix (Fin N) (Fin N) ℂ}
    {F : ℂ → Matrix (Fin N) (Fin N) ℂ} (hF : IsRegular F) (h : IsRegular fun s => s⁻¹ • A + F s) :
    A = 0 := by
  obtain ⟨X, hX, he⟩ := hF
  obtain ⟨Y, hY, he'⟩ := h
  ext i j
  have h1 : Tendsto (fun s => s * (Y s i j - X s i j)) (𝓝[≠] (0 : ℂ))
      (𝓝 (0 * (Y 0 i j - X 0 i j))) :=
    (continuousAt_id.mul ((hY i j).continuousAt.sub (hX i j).continuousAt)).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [zero_mul] at h1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
  filter_upwards [he, he', self_mem_nhdsWithin] with s hs hs' hs0
  have h2 := congrFun₂ hs' i j
  rw [hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h2
  rw [← h2, add_sub_cancel_right, mul_inv_cancel_left₀ hs0]

/-- The constant term of a regular function with traceless values. -/
theorem IsRegular.exists_eq_add_smul {Z : ℂ → Matrix (Fin N) (Fin N) ℂ} (hZ : IsRegular Z)
    (htr : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (Z s).trace = 0) :
    ∃ (A : sl (Fin N) ℂ) (W : ℂ → Matrix (Fin N) (Fin N) ℂ), IsRegular W ∧
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), (W s).trace = 0) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), Z s = A.1 + s • W s := by
  obtain ⟨X, hX, he⟩ := hZ
  have h1 : ∀ s, X s = X 0 + s • Matrix.of fun i j => dslope (fun s => X s i j) 0 s := fun s => by
    ext i j
    have := sub_smul_dslope (fun s => X s i j) 0 s
    simp only [sub_zero, smul_eq_mul] at this
    simp [this]
  have h2 : Tendsto (fun s => (X s).trace) (𝓝[≠] (0 : ℂ)) (𝓝 (X 0).trace) :=
    (tendsto_finsetSum _ fun i _ => (hX i i).continuousAt).mono_left nhdsWithin_le_nhds
  have h3 : (X 0).trace = 0 := tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (by
    filter_upwards [he, htr] with s hs hs'
    rw [← hs, hs']))
  refine ⟨⟨X 0, h3⟩, _, isRegular_of_analyticAt fun i j => ?_, ?_,
    by filter_upwards [he] with s hs using hs.trans (h1 s)⟩
  · obtain ⟨q, hq⟩ := hX i j
    exact ⟨_, hq.has_fpower_series_dslope_fslope⟩
  · filter_upwards [he, htr, self_mem_nhdsWithin] with s hs hs' hs0
    rw [hs, h1, Matrix.trace_add, h3, zero_add, Matrix.trace_smul, smul_eq_mul] at hs'
    exact (mul_eq_zero.1 hs').resolve_left hs0

/-! ### Conjugates along the line -/

/-- The square of an off-diagonal matrix unit. -/
theorem single_mul_single_self (p : {p : Fin N × Fin N // p.1 ≠ p.2}) :
    Matrix.single p.1.1 p.1.2 (1 : ℂ) * Matrix.single p.1.1 p.1.2 1 = 0 :=
  Matrix.single_mul_single_of_ne (h := p.2.symm) ..

/-- The inverse of the loop of a place on the line. -/
theorem adjugate_line (b s : ℂ) :
    (loopMatrix [(p, -1, b)] s).adjugate = 1 - (b * s⁻¹) • Matrix.single p.1.1 p.1.2 1 := by
  have h1 : (loopMatrix [(p, -1, b)] s).adjugate * loopMatrix [(p, -1, b)] s = 1 := by
    rw [Matrix.adjugate_mul, LaszloLoops.det_loopMatrix, one_smul]
  have h2 := congrArg ((loopMatrix [(p, -1, b)] s).adjugate * ·) (loopMatrix_mul_neg p (-1) b s)
  simp only [← mul_assoc, h1, one_mul, mul_one] at h2
  rw [← h2, loopMatrix_line, neg_mul, neg_smul, sub_eq_add_neg]

/-- **The conjugate of a holomorphic matrix function** with the loop of a place on the line. -/
theorem exists_mem_linePolars {Z : ℂ → Matrix (Fin N) (Fin N) ℂ} (hZ : IsRegular Z)
    (htr : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (Z s).trace = 0) (b : ℂ) : ∃ P ∈ linePolars p,
      (IsRegular fun s => (s ^ 2)⁻¹ • (loopMatrix [(p, -1, b)] s * Z s *
        (loopMatrix [(p, -1, b)] s).adjugate - laurentValue s P)) ∧
      (P (-2)).1 + b • ((P (-1)).1 * Matrix.single p.1.1 p.1.2 1) = 0 ∧
      (P (-1)).1 + b • ((P 0).1 * Matrix.single p.1.1 p.1.2 1 -
        Matrix.single p.1.1 p.1.2 1 * (P 0).1) -
          b ^ 2 • (Matrix.single p.1.1 p.1.2 1 * (P 1).1 * Matrix.single p.1.1 p.1.2 1) = 0 := by
  obtain ⟨A₀, W₀, hW₀, ht₀, he₀⟩ := hZ.exists_eq_add_smul htr
  obtain ⟨A₁, W₁, hW₁, ht₁, he₁⟩ := hW₀.exists_eq_add_smul ht₀
  obtain ⟨A₂, W₂, hW₂, ht₂, he₂⟩ := hW₁.exists_eq_add_smul ht₁
  obtain ⟨A₃, W₃, hW₃, -, he₃⟩ := hW₂.exists_eq_add_smul ht₂
  obtain ⟨P, hPs, h2, h1, h0, h3⟩ := exists_laurent
    (-(b ^ 2 * A₀.1 p.1.2 p.1.1) • single p.1.1 p.1.2 p.2 (1 : ℂ))
    (b • ⁅single p.1.1 p.1.2 p.2 (1 : ℂ), A₀⁆ -
      (b ^ 2 * A₁.1 p.1.2 p.1.1) • single p.1.1 p.1.2 p.2 (1 : ℂ))
    (A₀ + b • ⁅single p.1.1 p.1.2 p.2 (1 : ℂ), A₁⁆ -
      (b ^ 2 * A₂.1 p.1.2 p.1.1) • single p.1.1 p.1.2 p.2 (1 : ℂ))
    (A₁ + b • ⁅single p.1.1 p.1.2 p.2 (1 : ℂ), A₂⁆ -
      (b ^ 2 * A₃.1 p.1.2 p.1.1) • single p.1.1 p.1.2 p.2 (1 : ℂ))
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin N) (Fin N) ℂ, E = Matrix.single p.1.1 p.1.2 1 := ⟨_, rfl⟩
  have hE0 : E * E = 0 := hE ▸ single_mul_single_self p
  have hE1 : ∀ Z, E * Z * E = Z p.1.2 p.1.1 • E := fun Z => by
    rw [hE, Matrix.single_mul_mul_single]
    simp
  have hE2 : ∀ Z : Matrix (Fin N) (Fin N) ℂ, Z * E * E = 0 := fun Z => by
    rw [mul_assoc, hE0, mul_zero]
  have hP2 : (P (-2)).1 = -(b ^ 2 * A₀.1 p.1.2 p.1.1) • E := by rw [h2, hE]; rfl
  have hP1 : (P (-1)).1 = b • (E * A₀.1 - A₀.1 * E) - (b ^ 2 * A₁.1 p.1.2 p.1.1) • E := by
    rw [h1, hE]; rfl
  have hP0 : (P 0).1 = A₀.1 + b • (E * A₁.1 - A₁.1 * E) - (b ^ 2 * A₂.1 p.1.2 p.1.1) • E := by
    rw [h0, hE]; rfl
  have hP3 : (P 1).1 = A₁.1 + b • (E * A₂.1 - A₂.1 * E) - (b ^ 2 * A₃.1 p.1.2 p.1.1) • E := by
    rw [h3, hE]; rfl
  refine ⟨P, ⟨hPs, -(b ^ 2 * A₀.1 p.1.2 p.1.1), b • A₀.1 - (b ^ 2 * A₁.1 p.1.2 p.1.1) •
    Matrix.single p.1.2 p.1.2 1, hE ▸ hP2, ?_⟩, ?_, ?_, ?_⟩
  · rw [hP1, hE]
    simp [mul_sub, sub_mul, p.2.symm]
    module
  · refine (((isRegular_const A₂.1).add (hW₂.analytic_smul (f := fun s => s) (by fun_prop))).add
      ((((isRegular_const (b • E)).mul hW₂).add (hW₂.mul (isRegular_const (-b • E)))).add
        (((isRegular_const (-b ^ 2 • E)).mul hW₃).mul (isRegular_const E)))).congr ?_
    filter_upwards [he₀, he₁, he₂, he₃, self_mem_nhdsWithin] with s h0 h1 h2 h3 (hs : s ≠ 0)
    rw [adjugate_line, loopMatrix_line, laurentValue_of_support hPs, hP2, hP1, hP0, hP3, h0, h1, h2,
      h3, ← hE]
    simp only [mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hE1]
    match_scalars <;> field_simp <;> ring
  · rw [hP1, hP2, ← hE]
    simp only [sub_mul, smul_mul_assoc, hE0, hE1, hE2]
    module
  · rw [hP1, hP0, hP3, ← hE]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hE0,
      zero_mul, hE1, hE2]
    module

/-- The conjugates that have the polar part of the direction of the line. -/
theorem isRegular_of_mem_linePolars (hP : P ∈ linePolars p) {b c : ℂ}
    (h2 : (P (-2)).1 + b • ((P (-1)).1 * Matrix.single p.1.1 p.1.2 1) = 0)
    (h1 : (P (-1)).1 + b • ((P 0).1 * Matrix.single p.1.1 p.1.2 1 -
      Matrix.single p.1.1 p.1.2 1 * (P 0).1) -
        b ^ 2 • (Matrix.single p.1.1 p.1.2 1 * (P 1).1 * Matrix.single p.1.1 p.1.2 1) =
          c • Matrix.single p.1.1 p.1.2 1) :
    IsRegular fun s => (loopMatrix [(p, -1, b)] s).adjugate *
      (laurentValue s P - (c * s⁻¹) • Matrix.single p.1.1 p.1.2 1) * loopMatrix [(p, -1, b)] s := by
  obtain ⟨hPs, a, y, ha, hy⟩ := hP
  simp only [adjugate_line, laurentValue_of_support hPs]
  simp only [loopMatrix_line]
  generalize (P 0).1 = A at *
  generalize (P 1).1 = C at *
  generalize (P (-1)).1 = D at *
  rw [ha] at h2 ⊢
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin N) (Fin N) ℂ, E = Matrix.single p.1.1 p.1.2 1 := ⟨_, rfl⟩
  have hE0 : E * E = 0 := hE ▸ single_mul_single_self p
  rw [← hE] at h1 h2 hy ⊢
  have h4 : E * D * E = 0 := by
    rw [hy, mul_sub, ← mul_assoc, hE0, zero_mul, zero_sub, neg_mul, mul_assoc, mul_assoc, hE0,
      mul_zero, mul_zero, neg_zero]
  have h3 : E * D + b • (E * A * E) = 0 := by
    have := congrArg (E * ·) h1
    simpa [mul_add, mul_sub, ← mul_assoc, hE0] using this
  refine ((isRegular_const (A + b • (C * E - E * C))).add
    ((isRegular_const C).analytic_smul (f := fun s => s) (by fun_prop))).congr ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    zero_mul, smul_zero, hE0, h4]
  linear_combination (norm := skip) (s ^ 2)⁻¹ • h2 - (b * (s ^ 2)⁻¹) • h3 + s⁻¹ • h1
  match_scalars <;> field_simp <;> ring

/-- A Laurent polynomial up to the second order is unique. -/
theorem eq_zero_of_mem_linePolars (hP : P ∈ linePolars p)
    (h : IsRegular fun s => (s ^ 2)⁻¹ • laurentValue s P) : P = 0 := by
  have hPs := hP.1
  simp only [laurentValue_of_support hPs] at h
  have h2 : (P (-2)).1 = 0 := by
    refine IsRegular.eq_zero_of_inv_smul (F := fun s => (P (-1)).1 + s • (P 0).1 + s ^ 2 • (P 1).1)
      ?_ ((h.analytic_smul (f := fun s => s ^ 3) (by fun_prop)).congr ?_)
    · exact ((isRegular_const _).add ((isRegular_const _).analytic_smul (by fun_prop))).add
        ((isRegular_const _).analytic_smul (by fun_prop))
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
      match_scalars <;> field_simp
  have h1 : (P (-1)).1 = 0 := by
    refine IsRegular.eq_zero_of_inv_smul (F := fun s => (P 0).1 + s • (P 1).1) ?_
      ((h.analytic_smul (f := fun s => s ^ 2) (by fun_prop)).congr ?_)
    · exact (isRegular_const _).add ((isRegular_const _).analytic_smul (by fun_prop))
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
      rw [h2]
      match_scalars <;> field_simp
  have h0 : (P 0).1 = 0 := by
    refine IsRegular.eq_zero_of_inv_smul (F := fun s => (P 1).1) (isRegular_const _)
      ((h.analytic_smul (f := fun s => s) (by fun_prop)).congr ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [h2, h1]
    match_scalars <;> field_simp
  have h3 : (P 1).1 = 0 := by
    refine IsRegular.eq_zero_of_inv_smul (F := fun s => 0) (isRegular_const _) (h.congr ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [h2, h1, h0]
    match_scalars
    field_simp
  ext1 k
  by_cases hk : k ∈ P.support
  · have := hPs k hk
    have h4 : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> exact Subtype.ext ‹_›
  · exact Finsupp.notMem_support_iff.1 hk

/-- Matrix functions with the polar part of an element of `linePolars p`. -/
theorem isLinePolar_of_mem_linePolars (hP : P ∈ linePolars p) {Y : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (h : IsRegular fun s => (s ^ 2)⁻¹ • (Y s + laurentValue s P)) : IsLinePolar p Y := by
  obtain ⟨hPs, a, y, ha, hy⟩ := hP
  simp only [laurentValue_of_support hPs, ha, hy] at h
  refine ⟨-a, -y, ((h.analytic_smul (f := fun s => s ^ 2) (by fun_prop)).add
    ((isRegular_const (-(P 0).1)).add ((isRegular_const (P 1).1).analytic_smul (f := fun s => -s)
      (by fun_prop)))).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  have h1 : Matrix.single p.1.1 p.1.2 (-a * s ^ (-2 : ℤ)) =
      -((s ^ 2)⁻¹ • a • Matrix.single p.1.1 p.1.2 (1 : ℂ)) := by
    rw [smul_smul, Matrix.smul_single, Matrix.single_neg]
    simp [zpow_neg, zpow_ofNat, mul_comm]
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hs), one_smul, h1, mul_neg, neg_mul]
  module

end LaszloRigidity

end
