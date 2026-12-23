import Canon.QuantumSl2.Tensor
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.WeightModule
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Logic.Equiv.Bool

/-!
# The weight modules of quantum `sl₂` in the proofs and the official ones

The proofs on the coloured Jones polynomial work with `Canon.QHolonomicity.WeightModule`: a weight
for each vector of a basis and two matrices that raise and lower weights by `2`. The official
`QuantumSl2.WeightModuleB q` is a module of the quantum group: its basis is finite, and `E F - F E`
is the quantum integer of the weight. So the official notion is a special case, and this file says
for which inputs: `weightModuleEquiv` identifies the official weight modules with those of the
proofs on a finite basis that satisfy this relation, and `isHom_iff` identifies the maps.

The parameter is `q = A ^ 2` for the bracket variable `A` of the proofs. At this `q` the modules
that the proofs build satisfy the relation: the irreducible ones are the official quotients
`QuantumSl2.vermaQuotient` of the Verma modules, the
fundamental one is the official `QuantumSl2.stdModule`, and the tensor product is isomorphic to the
official one, by the diagonal matrix `A ^ (-(wt ⊗ wt))`, since the two coproducts differ.

## Main results

* `Published2.Links.SlTwoWeightModule.weightModuleEquiv`
* `Published2.Links.SlTwoWeightModule.isHom_iff`
* `Published2.Links.SlTwoWeightModule.irreducible_eq`
* `Published2.Links.SlTwoWeightModule.reindex_stdModule`
* `Published2.Links.SlTwoWeightModule.isHom_tensorScaling`
-/

namespace Published2.Links.SlTwoWeightModule

open CategoryTheory QuantumSl2 Canon.QHolonomicity
open scoped Kronecker

variable {k : Type*} [Field k]

/-- The weight module of the proofs that belongs to an official one: the same basis with the same
weights, the raising operator is the matrix of `E`, the lowering operator that of `F`. -/
@[simps]
def toProofs {q : kˣ} (X : WeightModuleB q) : WeightModule k X.ι where
  wt := X.wt
  raise := X.E
  lower := X.F
  wt_raise := X.E_wt
  wt_lower := X.F_wt

/-- The relation of the quantum group that the weight modules of the proofs leave out: `E F - F E`
is the quantum integer of the weight. -/
def HasCommutator {ι : Type*} [Fintype ι] [DecidableEq ι] (q : kˣ) (M : WeightModule k ι) : Prop :=
  M.raise * M.lower - M.lower * M.raise = Matrix.diagonal fun i => QuantumGroup.qInt q (M.wt i)

/-- The official weight modules at `q` are exactly the weight modules of the proofs on a finite
basis in which `E F - F E` is the quantum integer of the weight. -/
def weightModuleEquiv (q : kˣ) : WeightModuleB q ≃
    Σ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
      {M : WeightModule k ι // HasCommutator q M} where
  toFun X := ⟨X.ι, X.fintype, X.decEq, toProofs X, X.comm⟩
  invFun M := @WeightModuleB.mk k _ q M.1 M.2.1 M.2.2.1 M.2.2.2.1.wt M.2.2.2.1.raise M.2.2.2.1.lower
    M.2.2.2.1.wt_raise M.2.2.2.1.wt_lower M.2.2.2.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Not every weight module of the proofs is a module of the quantum group: a single vector of
weight `1` that both operators kill is none. -/
theorem exists_not_hasCommutator (q : kˣ) : ∃ M : WeightModule k Unit, ¬ HasCommutator q M :=
  ⟨⟨fun _ => 1, 0, 0, fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩, fun h => by
    simpa using congrFun₂ h () ()⟩

/-- Between official weight modules the maps of modules in the sense of the proofs are exactly the
official morphisms. -/
theorem isHom_iff {q : kˣ} (X Y : WeightModuleB q) (g : Matrix Y.ι X.ι k) :
    (toProofs X).IsHom (toProofs Y) g ↔ g ∈ WeightModuleB.homSubmodule X Y :=
  ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

/-- The quantum integers of the proofs are the official ones. -/
theorem qNat_eq (q : kˣ) (n : ℕ) : Canon.qNat q n = QuantumGroup.qInt q n := by
  rw [QuantumGroup.qInt_natCast, Canon.qNat]

/-- The irreducible module of dimension `n + 1` of the proofs is the official quotient of the Verma
module of highest weight `n` at `q = A ^ 2`. -/
theorem irreducible_eq (A : kˣ) (n : ℕ) :
    WeightModule.irreducible A (n + 1) = toProofs (vermaQuotient (A ^ 2) n) := by
  apply WeightModule.ext
  · funext i
    change (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) = (n : ℤ) - 2 * ((i : ℕ) : ℤ)
    push_cast
    ring
  · ext i j
    change (if (i : ℕ) + 1 = j then Canon.qNat (A ^ 2) j * Canon.qNat (A ^ 2) (n + 1 - j) else 0) =
      if (j : ℕ) = i + 1 then QuantumGroup.qInt (A ^ 2) ((i : ℕ) + 1 : ℤ) *
        QuantumGroup.qInt (A ^ 2) ((n : ℤ) - (i : ℕ)) else 0
    by_cases h : (i : ℕ) + 1 = j
    · have hj : (j : ℕ) < n + 1 := j.2
      rw [if_pos h, if_pos h.symm, qNat_eq, qNat_eq, ← h, Nat.cast_sub (by omega)]
      push_cast
      congr 2
      ring
    · rw [if_neg h, if_neg fun h' => h h'.symm]
  · rfl

/-- The fundamental module of the proofs is the official one, its basis `v₀`, `v₁` renamed to
`true`, `false`. -/
theorem reindex_stdModule (q : kˣ) :
    (toProofs (stdModule q)).reindex (finTwoEquiv.trans Equiv.boolNot) =
      WeightModule.fundamental := by
  apply WeightModule.ext
  · funext b
    cases b <;> rfl
  · ext i j
    cases i <;> cases j <;>
      simp [WeightModule.reindex, WeightModule.fundamental, stdModule, finTwoEquiv]
  · ext i j
    cases i <;> cases j <;>
      simp [WeightModule.reindex, WeightModule.fundamental, stdModule, finTwoEquiv]

/-- The diagonal matrix `A ^ (-(wt ⊗ wt))` on a tensor product of official weight modules. -/
def tensorScaling {A : kˣ} (X Y : WeightModuleB (A ^ 2)) : Matrix (X.ι × Y.ι) (X.ι × Y.ι) k :=
  Matrix.diagonal fun p => ((A ^ (-(X.wt p.1 * Y.wt p.2)) : kˣ) : k)

/-- The diagonal matrix `A ^ (-(wt ⊗ wt))` is invertible. -/
theorem isUnit_tensorScaling {A : kˣ} (X Y : WeightModuleB (A ^ 2)) :
    IsUnit (tensorScaling X Y) :=
  Matrix.isUnit_diagonal.2 <| Pi.isUnit_iff.2 fun _ => Units.isUnit _

/-- The tensor product of the proofs is isomorphic to the official one at `q = A ^ 2`: the
invertible matrix `A ^ (-(wt ⊗ wt))` is a map of modules from the official tensor product to that of
the proofs. -/
theorem isHom_tensorScaling {A : kˣ} (X Y : WeightModuleB (A ^ 2)) :
    (toProofs (X.tensorObj Y)).IsHom ((toProofs X).tensor A (toProofs Y)) (tensorScaling X Y) := by
  refine ⟨fun i j h => ?_, ?_, ?_⟩
  · obtain rfl : i = j := by_contra fun hij => h (Matrix.diagonal_apply_ne _ hij)
    rfl
  · ext ⟨a, b⟩ ⟨c, d⟩
    rw [tensorScaling, Matrix.diagonal_mul, Matrix.mul_diagonal]
    change _ * (X.E a c * Y.K b d + (1 : Matrix X.ι X.ι k) a c * Y.E b d) =
      (X.E a c * (1 : Matrix Y.ι Y.ι k) b d +
        Matrix.diagonal (fun i => ((A ^ (-2 * X.wt i) : kˣ) : k)) a c * Y.E b d) * _
    rw [mul_add, add_mul]
    congr 1
    · by_cases hE : X.E a c = 0
      · simp [hE]
      by_cases hb : b = d
      · subst hb
        rw [WeightModuleB.K_apply_sq, if_pos rfl, Matrix.one_apply_eq, X.E_wt a c hE, mul_one,
          mul_left_comm, ← Units.val_mul, ← zpow_add]
        congr 3
        ring
      · simp [WeightModuleB.K_apply_sq, hb]
    · by_cases hE : Y.E b d = 0
      · simp [hE]
      by_cases ha : a = c
      · subst ha
        rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Y.E_wt b d hE, one_mul, mul_right_comm,
          ← Units.val_mul, ← zpow_add]
        congr 3
        ring
      · simp [ha]
  · ext ⟨a, b⟩ ⟨c, d⟩
    rw [tensorScaling, Matrix.diagonal_mul, Matrix.mul_diagonal]
    change _ * (X.F a c * (1 : Matrix Y.ι Y.ι k) b d + X.Kinv a c * Y.F b d) =
      (X.F a c * Matrix.diagonal (fun i => ((A ^ (2 * Y.wt i) : kˣ) : k)) b d +
        (1 : Matrix X.ι X.ι k) a c * Y.F b d) * _
    rw [mul_add, add_mul]
    congr 1
    · by_cases hF : X.F a c = 0
      · simp [hF]
      by_cases hb : b = d
      · subst hb
        rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, X.F_wt a c hF, mul_one, mul_assoc,
          mul_comm, ← Units.val_mul, ← zpow_add]
        congr 3
        ring
      · simp [hb]
    · by_cases hF : Y.F b d = 0
      · simp [hF]
      by_cases ha : a = c
      · subst ha
        rw [WeightModuleB.Kinv_apply_sq, if_pos rfl, Matrix.one_apply_eq, Y.F_wt b d hF, one_mul,
          ← mul_assoc, mul_comm, ← Units.val_mul, ← zpow_add]
        congr 3
        ring
      · simp [WeightModuleB.Kinv_apply_sq, ha]

/-- The tensor product of the proofs, at `q = A ^ 2`, of two modules of the quantum group is a
module of the quantum group. -/
theorem HasCommutator.tensor {A : kˣ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {M : WeightModule k ι} {N : WeightModule k κ} (hM : HasCommutator (A ^ 2) M)
    (hN : HasCommutator (A ^ 2) N) : HasCommutator (A ^ 2) (M.tensor A N) := by
  let X := (weightModuleEquiv (A ^ 2)).symm ⟨ι, inferInstance, inferInstance, M, hM⟩
  let Y := (weightModuleEquiv (A ^ 2)).symm ⟨κ, inferInstance, inferInstance, N, hN⟩
  obtain ⟨-, hE, hF⟩ := isHom_tensorScaling X Y
  refine (isUnit_tensorScaling X Y).mul_right_cancel ?_
  change (((toProofs X).tensor A (toProofs Y)).raise * ((toProofs X).tensor A (toProofs Y)).lower -
      ((toProofs X).tensor A (toProofs Y)).lower * ((toProofs X).tensor A (toProofs Y)).raise) *
    tensorScaling X Y = _
  rw [sub_mul, mul_assoc, mul_assoc, ← hE, ← hF, ← mul_assoc, ← mul_assoc, ← hE, ← hF, mul_assoc,
    mul_assoc, ← mul_sub]
  refine (congrArg (tensorScaling X Y * ·) (X.tensorObj Y).comm).trans ?_
  exact Matrix.commute_diagonal _ _

/-- Renaming the basis keeps the relation of the quantum group. -/
theorem HasCommutator.reindex {q : kˣ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {M : WeightModule k ι} (hM : HasCommutator q M) (e : ι ≃ κ) :
    HasCommutator q (M.reindex e) := by
  change M.raise.submatrix e.symm e.symm * M.lower.submatrix e.symm e.symm -
    M.lower.submatrix e.symm e.symm * M.raise.submatrix e.symm e.symm = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  refine (congrArg (·.submatrix e.symm e.symm) hM).trans ?_
  exact Matrix.submatrix_diagonal_equiv _ _

/-- The tensor powers of the fundamental module in the proofs are modules of the quantum group at
`q = A ^ 2`. -/
theorem hasCommutator_tensorPower (A : kˣ) :
    ∀ m, HasCommutator (A ^ 2) (WeightModule.tensorPower A m)
  | 0 => by
    change (0 : Matrix _ _ k) * 0 - 0 * 0 = Matrix.diagonal fun _ => QuantumGroup.qInt (A ^ 2) 0
    simp
  | m + 1 => by
    refine HasCommutator.reindex (HasCommutator.tensor ?_ (hasCommutator_tensorPower A m)) _
    rw [← reindex_stdModule (A ^ 2)]
    exact HasCommutator.reindex (M := toProofs (stdModule (A ^ 2))) (stdModule (A ^ 2)).comm _

end Published2.Links.SlTwoWeightModule
