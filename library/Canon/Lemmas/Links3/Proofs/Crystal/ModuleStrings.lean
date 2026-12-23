import Canon.Lemmas.Links3.CrystalBase.StringDecomposition
import Canon.Lemmas.Links3.Proofs.Crystal.KashiwaraModule

/-!
# The string decomposition of an integrable module

An integrable module of a quantum group is the direct sum of the spaces `F_i^(n) U_n`, where `U_n`
is spanned by the vectors killed by `E_i` on which `K_i` acts as `q_i ^ l` with `l ≥ n`.  The space
`U_n` is in turn the direct sum of its weight spaces.  `Canon.QuantumGroup.IsIntegrable.stringEquiv`
is the first decomposition, and `Published3.CrystalBase.stringMap` the finer one, by the pairs of a
number `n` and a weight.

Let `φ` be a linear isomorphism of an integrable module over the quantum group
`Canon.QuantumGroup` of the root lattice onto a module over `QuantumGroup.Uq` that commutes with the
generators `E_i`, `F_i` and `K_i`.  It takes the one decomposition to the other.

## Main results

* `Published3.Links.ModuleStrings.collect`: the isomorphism that puts together the terms of one `n`
  (`collect_lof`).
* `Published3.Links.ModuleStrings.map_stringEquiv_collect`: the two decompositions agree.
-/

noncomputable section

open QuantumGroup

namespace Published3.Links.ModuleStrings

open KashiwaraModule Published3.CrystalBase

open Canon.QuantumGroup (actionMap weightLine) in
open Canon.StringDecomposition (stringTop) in
/-- The space `U_n` of an integrable module: the span of the vectors killed by `E_i` on which `K_i`
acts as `q_i ^ l` with `l ≥ n`. -/
abbrev top {I : Type*} (C : CartanDatum I) (V : Type*) [AddCommGroup V] [Module (RatFunc ℚ) V]
    [Module (Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) V]
    [IsScalarTower (RatFunc ℚ) (Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) V]
    (i : I) (n : ℕ) : Submodule (RatFunc ℚ) V :=
  stringTop (actionMap (D := C.toOther) V (Canon.QuantumGroup.E i)) (weightLine C.toOther V i) n

variable {I : Type*} {C : CartanDatum I}
variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  [Module (Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) V]
  [IsScalarTower (RatFunc ℚ) (Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) V]
variable {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
  [Module (Uq (RatFunc ℚ) q (RootDatum.rootLattice C)) W]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) q (RootDatum.rootLattice C)) W]
  (φ : V ≃ₗ[RatFunc ℚ] W)
  (hE : ∀ i v, φ ((Canon.QuantumGroup.E i :
      Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
    Uq.E (RatFunc ℚ) q (RootDatum.rootLattice C) i • φ v)
  (hF : ∀ i v, φ ((Canon.QuantumGroup.F i :
      Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
    Uq.F (RatFunc ℚ) q (RootDatum.rootLattice C) i • φ v)
  (hK : ∀ i v, φ ((Canon.QuantumGroup.Ki i :
      Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
    Uq.K (RatFunc ℚ) q (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i) • φ v)
  (hV : Canon.QuantumGroup.IsIntegrable C.toOther Canon.qVar V) (i : I)

include hE hF hK hV

/-- A term of the pair `(n, ν)` comes from the space `U_n`. -/
theorem symm_mem_top {p : ℕ × ((I →₀ ℤ) →+ ℤ)} {u : W}
    (hu : u ∈ stringTerm q (RootDatum.rootLattice C) W i p) : φ.symm u ∈ top C V i p.1 := by
  obtain ⟨u, rfl⟩ := φ.surjective u
  rw [φ.symm_apply_apply]
  rcases eq_or_ne u 0 with rfl | h0
  · exact zero_mem _
  · by_cases hp : (C.d i : ℤ) * p.1 ≤ p.2 ((RootDatum.rootLattice C).root i)
    · rw [stringTerm_of_le hp] at hu
      obtain ⟨l, hl, hKu⟩ := Uq.exists_K_root_smul_of_mem_weightSpace mk0_X_zpow_ne_one i
        (exists_pow_smul_eq_zero φ (hE i) fun v => (hV.2 i v).1)
        (exists_pow_smul_eq_zero φ (hF i) fun v => (hV.2 i v).2) hu.2
        ((map_ne_zero_iff _ φ.injective).2 h0) hp
      exact mem_stringTop hl (φ.injective ((hE i u).trans (hu.1.trans (map_zero φ).symm)))
        (φ.injective ((hK i u).trans (hKu.trans (map_smul φ _ u).symm)))
    · rw [stringTerm_of_lt (not_le.1 hp), Submodule.mem_bot,
        map_eq_zero_iff _ φ.injective] at hu
      exact absurd hu h0

/-- The isomorphism `(u_(n, ν)) ↦ (∑ ν, φ⁻¹ u_(n, ν))_n`, which puts together the terms of one
`n` of the decomposition by pairs of a number `n` and a weight `ν`. -/
def collect : (DirectSum (ℕ × ((I →₀ ℤ) →+ ℤ)) fun p =>
      stringTerm q (RootDatum.rootLattice C) W i p) ≃ₗ[RatFunc ℚ]
    DirectSum ℕ fun n => top C V i n :=
  LinearEquiv.ofBijective (stringMap q (RootDatum.rootLattice C) W i)
    (stringMap_bijective mk0_X_zpow_ne_one i (isTypeOne φ hK hV)
      (exists_pow_smul_eq_zero φ (hE i) fun v => (hV.2 i v).1)
      (exists_pow_smul_eq_zero φ (hF i) fun v => (hV.2 i v).2)) ≪≫ₗ
    φ.symm ≪≫ₗ (hV.stringEquiv i).symm

/-- **String decompositions of an integrable module.**  The isomorphism `φ` takes the sum
`∑ n, F_i^(n) (∑ ν, φ⁻¹ u_(n, ν))` to `∑ (n, ν), F_i^(n) u_(n, ν)`. -/
theorem map_stringEquiv_collect (u : DirectSum (ℕ × ((I →₀ ℤ) →+ ℤ)) fun p =>
      stringTerm q (RootDatum.rootLattice C) W i p) :
    φ (hV.stringEquiv i (collect φ hE hF hK hV i u)) =
      stringMap q (RootDatum.rootLattice C) W i u := by
  simp [collect]

open scoped Classical in
/-- The isomorphism `collect` takes the term `u` of the pair `(n, ν)` to the term `φ⁻¹ u` of `n`. -/
theorem collect_lof (p : ℕ × ((I →₀ ℤ) →+ ℤ)) (u : stringTerm q (RootDatum.rootLattice C) W i p) :
    collect φ hE hF hK hV i (DirectSum.lof (RatFunc ℚ) _
        (fun p => stringTerm q (RootDatum.rootLattice C) W i p) p u) =
      DirectSum.lof (RatFunc ℚ) ℕ (fun n => top C V i n) p.1
        ⟨φ.symm u, symm_mem_top φ hE hF hK hV i u.2⟩ := by
  refine (hV.stringEquiv i).injective (φ.injective ?_)
  rw [map_stringEquiv_collect, stringMap_lof, Canon.QuantumGroup.IsIntegrable.stringEquiv,
    LinearEquiv.ofBijective_apply, DirectSum.toModule_lof]
  refine Eq.trans ?_ (map_dividedF_smul φ (hF i) p.1 (φ.symm u)).symm
  rw [φ.apply_symm_apply, dividedPowerB, Ring.inverse_eq_inv', smul_assoc]

end Published3.Links.ModuleStrings
