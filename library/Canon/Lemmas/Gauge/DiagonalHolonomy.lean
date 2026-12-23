/-
Homomorphisms to the diagonal torus of SU(2) from a group with infinite cyclic abelianisation.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Diagonal representations in SU(2) of a group with infinite cyclic abelianisation

Let `G` be a group with a homomorphism `ψ` to the infinite cyclic group whose kernel is the
commutator subgroup, and `P` a property of elements of `G` that holds for some element and
forces `ψ g` to be the generator, so that `ψ` is onto.  For a purely imaginary number `z`,
there is exactly one homomorphism from `G` to `SU(2)` with diagonal values that sends the
elements with the property `P` to the diagonal matrix with entries `e ^ z` and `e ^ (-z)`; it
sends `g` to the power `ψ g` of that matrix (`Gauge.exists_unique_diagonal_monoidHom`).  For
the group of a knot and its meridians this is the holonomy of the abelian flat connections.

The homomorphism is the composite of `ψ` with `Gauge.diagonalHom`, the homomorphism from the
infinite cyclic group to `SU(2)` that sends the `n`-th power of the generator to the diagonal
matrix with the entries `(e ^ z) ^ n` and `(e ^ (-z)) ^ n`.  It is unique because diagonal
matrices commute: a homomorphism with diagonal values is trivial on the commutator subgroup,
so it is determined by its value on one element that `ψ` sends to the generator.
-/

namespace Gauge

/-- For `z` purely imaginary the complex conjugate of `e ^ z` is `e ^ (-z)`. -/
theorem conj_exp_of_re_eq_zero {z : ℂ} (hz : z.re = 0) :
    (starRingEnd ℂ) (Complex.exp z) = Complex.exp (-z) := by
  rw [← Complex.exp_conj]
  congr 1
  apply Complex.ext <;> simp [hz]

/-- The diagonal matrix with the entries `(e ^ z) ^ n` and `(e ^ (-z)) ^ n`, for `z` purely
imaginary and an integer `n`, is special unitary. -/
theorem diagonal_mem_specialUnitaryGroup {z : ℂ} (hz : z.re = 0) (n : ℤ) :
    Matrix.diagonal ![Complex.exp z ^ n, Complex.exp (-z) ^ n] ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h1 : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hz' : (-z).re = 0 := by simp [hz]
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i
    · simp [conj_exp_of_re_eq_zero hz, ← mul_zpow, h1]
    · have h2 : Complex.exp (-z) * Complex.exp z = 1 := by rw [mul_comm, h1]
      simp [conj_exp_of_re_eq_zero hz', ← mul_zpow, h2]
  · rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_zpow, h1, one_zpow]

/-- The homomorphism from the infinite cyclic group to `SU(2)` that sends the `n`-th power of
the generator to the diagonal matrix with the entries `(e ^ z) ^ n` and `(e ^ (-z)) ^ n`, for
`z` purely imaginary. -/
noncomputable def diagonalHom (z : ℂ) (hz : z.re = 0) :
    Multiplicative ℤ →* Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun n := ⟨Matrix.diagonal ![Complex.exp z ^ Multiplicative.toAdd n,
    Complex.exp (-z) ^ Multiplicative.toAdd n], diagonal_mem_specialUnitaryGroup hz _⟩
  map_one' := by
    apply Subtype.ext
    simp [← Matrix.diagonal_one]
  map_mul' a b := by
    apply Subtype.ext
    rw [Submonoid.coe_mul]
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    fin_cases i <;> simp [zpow_add₀ (Complex.exp_ne_zero _)]

/-- The matrix of the value of `Gauge.diagonalHom`. -/
theorem coe_diagonalHom (z : ℂ) (hz : z.re = 0) (n : Multiplicative ℤ) :
    (diagonalHom z hz n : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp z ^ Multiplicative.toAdd n,
        Complex.exp (-z) ^ Multiplicative.toAdd n] :=
  rfl

/-- **Diagonal representations of a group with infinite cyclic abelianisation.**  Let `ψ` be a
homomorphism from `G` to the infinite cyclic group with kernel the commutator subgroup, and
`P` a property that holds for some element and implies that `ψ g` is the generator (so `ψ` is
onto).  For `z` purely imaginary, the homomorphism `σ` from `G` to `SU(2)` that sends `g` to
the diagonal matrix with the entries `(e ^ z) ^ ψ(g)` and `(e ^ (-z)) ^ ψ(g)` exists, and it
is the only homomorphism with diagonal values that sends the elements with the property `P` to
the diagonal matrix with the entries `e ^ z` and `e ^ (-z)`. -/
theorem exists_unique_diagonal_monoidHom {G : Type*} [Group G] (ψ : G →* Multiplicative ℤ)
    (hker : ψ.ker = commutator G) (P : G → Prop)
    (hP : ∀ g, P g → ψ g = Multiplicative.ofAdd 1) (hex : ∃ g, P g) (z : ℂ) (hz : z.re = 0) :
    ∃ σ : G →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (∀ g, (σ g : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp z ^ Multiplicative.toAdd (ψ g),
          Complex.exp (-z) ^ Multiplicative.toAdd (ψ g)]) ∧
      ∀ σ' : G →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
        (∀ g, (σ' g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) →
        (∀ g, P g → (σ' g : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp z, Complex.exp (-z)]) →
        σ' = σ := by
  obtain ⟨g₀, hg₀⟩ := hex
  refine ⟨(diagonalHom z hz).comp ψ, fun g => rfl, fun σ' hdiag hσ' => ?_⟩
  -- diagonal matrices commute, so `σ'` is trivial on the commutator subgroup
  have hcomm : ∀ a b : G, Commute (σ' a) (σ' b) := by
    intro a b
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← (hdiag a).diagonal_diag,
      ← (hdiag b).diagonal_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hle : ψ.ker ≤ σ'.ker := by
    rw [hker, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact hcomm a b
  -- the value on an element with the property `P`
  have h₀ : σ' g₀ = diagonalHom z hz (Multiplicative.ofAdd 1) := by
    apply Subtype.ext
    rw [hσ' g₀ hg₀, coe_diagonalHom]
    simp
  ext1 g
  have hψg : ψ g = ψ g₀ ^ Multiplicative.toAdd (ψ g) := by
    rw [hP g₀ hg₀, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  have hmem : g * g₀ ^ (-Multiplicative.toAdd (ψ g)) ∈ σ'.ker := by
    apply hle
    rw [MonoidHom.mem_ker, map_mul, map_zpow, zpow_neg, ← hψg, mul_inv_cancel]
  rw [MonoidHom.mem_ker, map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at hmem
  rw [MonoidHom.comp_apply, hψg, map_zpow, hP g₀ hg₀, ← h₀, hmem]

end Gauge
