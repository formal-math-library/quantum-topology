/-
Integrable modules over a quantum group and Kashiwara's operators in the two parts of the library.
-/
import Canon.Lemmas.Crystal.UqStringSum
import Canon.Lemmas.Links2.Proofs.QuantumGroup.IntegerForm
import Canon.Lemmas.QuantumGroup.PBWMatrix
import Canon.Lemmas.QuantumGroup.WeightModule
import Canon.Other.Proofs.QuantumGroup.Crystal.Basic
import Canon.StandardForms.CanonicalBasis

/-!
# Integrable modules and Kashiwara's operators in the two parts of the library

The isomorphism `quantumGroup D q` of the two quantum groups of the root lattice turns a module `V`
over one of them into a module `V'` over the other. In this file `e : V ≃ V'` is a linear
equivalence that respects the two actions; for a given `V` one may take the same space for `V'`.

`Canon.QuantumGroup.IsIntegrable` is defined for the root lattice, over every field and for every
parameter. The official notion `StandardForms.CanonicalBasis.IsIntegrable` is defined over `ℚ(q)`,
for every lattice. For the root lattice over `ℚ(q)`, where both are defined, they agree, and
Kashiwara's operators of the two parts of the library are the same. For the other fields and parameters the
first notion is the condition that the official notion states, with the official modules of type 1.

## Main definitions

* `Published2.Links.IntegrableModules.quantumGroup`: the isomorphism of the quantum groups.

## Main statements

* `Published2.Links.IntegrableModules.isTypeOne_iff`: modules of type 1.
* `Published2.Links.IntegrableModules.isIntegrable_iff_isTypeOne`: integrable modules, over every
  field and for every parameter.
* `Published2.Links.IntegrableModules.isIntegrable_iff`: integrable modules over `ℚ(q)`.
* `Published2.Links.IntegrableModules.map_kashiwaraE`,
  `Published2.Links.IntegrableModules.map_kashiwaraF`: Kashiwara's operators.
-/

noncomputable section

namespace Published2.Links.IntegrableModules

open _root_.QuantumGroup _root_.Published2.Links.QuantumGroup
open StandardForms.CanonicalBasis (parameter RationalQuantumGroup)
open Canon.StringDecomposition (stringTop)
open Canon.QuantumGroup (actionMap weightLine dividedF)

variable {I : Type*} (D : Canon.CartanDatum I)

section Field

variable {k : Type*} [Field k] (q : kˣ)

/-- The quantum groups of the root lattice of the two parts of the library are isomorphic, over every field and
for every parameter; the isomorphism takes `E i`, `F i` and `K μ` to `E i`, `F i` and `K μ`. -/
def quantumGroup :
    Uq k q (RootDatum.rootLattice (cartanDatum D)) ≃ₐ[k] Canon.QuantumGroup D.rootLattice q :=
  Uq.otherEquiv (cartanDatum D) q

/-- The image of `E i`. -/
@[simp]
theorem quantumGroup_E (i : I) : quantumGroup D q (Uq.E _ _ _ i) = Canon.QuantumGroup.E i :=
  Uq.otherEquiv_E _ _ i

/-- The image of `F i`. -/
@[simp]
theorem quantumGroup_F (i : I) : quantumGroup D q (Uq.F _ _ _ i) = Canon.QuantumGroup.F i :=
  Uq.otherEquiv_F _ _ i

/-- The image of `K μ`. -/
@[simp]
theorem quantumGroup_K (μ : I →₀ ℤ) : quantumGroup D q (Uq.K _ _ _ μ) = Canon.QuantumGroup.K μ :=
  Uq.otherEquiv_K _ _ μ

variable {D q} {V V' : Type*} [AddCommGroup V] [Module k V]
  [Module (Canon.QuantumGroup D.rootLattice q) V] [AddCommGroup V'] [Module k V']
  [Module (Uq k q (RootDatum.rootLattice (cartanDatum D))) V'] (e : V ≃ₗ[k] V')
  (he : ∀ (u : Uq k q (RootDatum.rootLattice (cartanDatum D))) (v : V),
    e (quantumGroup D q u • v) = u • e v)

include he

/-- An element of the quantum group acts locally nilpotently on both modules or on neither. -/
theorem exists_pow_smul_eq_zero_iff (u : Uq k q (RootDatum.rootLattice (cartanDatum D))) (v : V) :
    (∃ m : ℕ, quantumGroup D q u ^ m • v = 0) ↔ ∃ m : ℕ, u ^ m • e v = 0 :=
  exists_congr fun m => by rw [← he, map_pow, e.map_eq_zero_iff]

variable [IsScalarTower k (Canon.QuantumGroup D.rootLattice q) V]

/-- The weight spaces correspond: the vectors on which every `K i` acts by `q_i ^ μ i`. -/
theorem mem_weightSpace_iff (μ : I → ℤ) (v : V) :
    v ∈ Canon.QuantumGroup.weightSpace D q V μ ↔ ∀ i,
      Uq.K k q (RootDatum.rootLattice (cartanDatum D)) (Finsupp.single i 1) • e v =
        ((q ^ (((cartanDatum D).d i : ℤ) * μ i) : kˣ) : k) • e v := by
  rw [Canon.QuantumGroup.mem_weightSpace]
  refine forall_congr' fun i => ?_
  rw [← he, quantumGroup_K, ← map_smul, e.injective.eq_iff, zpow_mul, zpow_natCast]
  rfl

variable [IsScalarTower k (Uq k q (RootDatum.rootLattice (cartanDatum D))) V']

/-- The modules of type 1 agree, over every field and for every parameter. -/
theorem isTypeOne_iff :
    Canon.QuantumGroup.IsTypeOne D q V ↔
      IsTypeOne q (RootDatum.rootLattice (cartanDatum D)) V' := by
  have hset : {v : V' | ∃ m : I → ℤ, ∀ i,
      Uq.K k q (RootDatum.rootLattice (cartanDatum D)) (Finsupp.single i 1) • v =
        ((q ^ (((cartanDatum D).d i : ℤ) * m i) : kˣ) : k) • v} =
      e '' ⋃ m : I → ℤ, (Canon.QuantumGroup.weightSpace D q V m : Set V) := by
    ext v
    obtain ⟨v, rfl⟩ := e.surjective v
    simp [e.injective.mem_set_image, mem_weightSpace_iff e he]
  rw [isTypeOne_rootLattice_iff, hset, Canon.QuantumGroup.IsTypeOne, Submodule.iSup_eq_span]
  exact (Submodule.map_eq_top_iff (e := e)).symm.trans (by rw [Submodule.map_span]; rfl)

/-- Over every field and for every parameter, a module of the quantum group of the root lattice is
integrable exactly when it is of type 1 and every `E i` and `F i` acts locally nilpotently. -/
theorem isIntegrable_iff_isTypeOne :
    Canon.QuantumGroup.IsIntegrable D q V ↔
      IsTypeOne q (RootDatum.rootLattice (cartanDatum D)) V' ∧ ∀ (i : I) (v : V'),
        (∃ m : ℕ, Uq.E k q (RootDatum.rootLattice (cartanDatum D)) i ^ m • v = 0) ∧
          ∃ m : ℕ, Uq.F k q (RootDatum.rootLattice (cartanDatum D)) i ^ m • v = 0 := by
  rw [← isTypeOne_iff e he, Canon.QuantumGroup.IsIntegrable]
  refine and_congr_right' (forall_congr' fun i => ?_)
  rw [e.surjective.forall]
  refine forall_congr' fun v => ?_
  rw [← exists_pow_smul_eq_zero_iff e he, ← exists_pow_smul_eq_zero_iff e he, quantumGroup_E,
    quantumGroup_F]

end Field

section Generic

variable {D} {V V' : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  [Module (Canon.GenericQuantumGroup D) V] [AddCommGroup V'] [Module (RatFunc ℚ) V']
  [Module (RationalQuantumGroup (RootDatum.rootLattice (cartanDatum D))) V']
  [IsScalarTower (RatFunc ℚ) (RationalQuantumGroup (RootDatum.rootLattice (cartanDatum D))) V']
  (e : V ≃ₗ[RatFunc ℚ] V')
  (he : ∀ (u : RationalQuantumGroup (RootDatum.rootLattice (cartanDatum D))) (v : V),
    e (genericQuantumGroup D u • v) = u • e v)

include he in
/-- The divided powers of `F i` correspond. -/
theorem map_dividedF_smul (i : I) (n : ℕ) (v : V) :
    e ((dividedF i n : Canon.GenericQuantumGroup D) • v) =
      (qFactorial (parameter ^ (cartanDatum D).d i) n)⁻¹ •
        Uq.F (RatFunc ℚ) parameter (RootDatum.rootLattice (cartanDatum D)) i ^ n • e v := by
  rw [← genericQuantumGroup_dividedPower_F, he, dividedPowerB, Ring.inverse_eq_inv', smul_assoc]

variable [IsScalarTower (RatFunc ℚ) (Canon.GenericQuantumGroup D) V]

include he in
/-- **Integrable modules.** A module over the quantum group of the root lattice over `ℚ(q)` is
integrable in the sense of `Canon.QuantumGroup.IsIntegrable` exactly when it is integrable in the
sense of `StandardForms.CanonicalBasis.IsIntegrable`, for every Cartan datum. -/
theorem isIntegrable_iff :
    Canon.QuantumGroup.IsIntegrable D Canon.qVar V ↔
      StandardForms.CanonicalBasis.IsIntegrable (RootDatum.rootLattice (cartanDatum D)) V' := by
  let : Module (Canon.QuantumGroup D.rootLattice parameter) V :=
    inferInstanceAs (Module (Canon.GenericQuantumGroup D) V)
  have : IsScalarTower (RatFunc ℚ) (Canon.QuantumGroup D.rootLattice parameter) V :=
    inferInstanceAs (IsScalarTower (RatFunc ℚ) (Canon.GenericQuantumGroup D) V)
  exact (isIntegrable_iff_isTypeOne (q := parameter) e he).trans
    ⟨fun h => ⟨h.1, fun i v => (h.2 i v).1, fun i v => (h.2 i v).2⟩,
      fun h => ⟨h.1, fun i v => ⟨h.2 i v, h.3 i v⟩⟩⟩

omit [IsScalarTower (RatFunc ℚ)
  (RationalQuantumGroup (RootDatum.rootLattice (cartanDatum D))) V'] in
include he in
/-- A vector killed by `E i` on which `K i` acts by `q_i ^ l` is the head of an `i`-string of length
`l`. -/
theorem mem_stringTop (i : I) {n l : ℕ} (hnl : n ≤ l) {v : V}
    (hE : Uq.E (RatFunc ℚ) parameter (RootDatum.rootLattice (cartanDatum D)) i • e v = 0)
    (hK : Uq.K (RatFunc ℚ) parameter (RootDatum.rootLattice (cartanDatum D))
        ((RootDatum.rootLattice (cartanDatum D)).root i) • e v =
      ((parameter ^ (cartanDatum D).d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ l • e v) :
    v ∈ stringTop (actionMap V (Canon.QuantumGroup.E i : Canon.GenericQuantumGroup D))
      (weightLine D V i) n := by
  rw [← he, genericQuantumGroup_E, e.map_eq_zero_iff] at hE
  rw [← he, genericQuantumGroup_K, ← map_smul, e.injective.eq_iff, ← Units.val_pow_eq_pow_val,
    ← zpow_natCast] at hK
  exact Submodule.mem_iSup_of_mem (l : ℤ) (Submodule.mem_iSup_of_mem (by exact_mod_cast hnl)
    ⟨hE, (Canon.QuantumGroup.mem_weightLine i).2 hK⟩)

/-- The string decomposition of the vector `F_i^(n) v`, for the head `v` of a string of length at
least `n`. -/
theorem stringEquiv_symm_dividedF_smul (hV : Canon.QuantumGroup.IsIntegrable D Canon.qVar V) (i : I)
    {n : ℕ} {v : V}
    (hv : v ∈ stringTop (actionMap V (Canon.QuantumGroup.E i : Canon.GenericQuantumGroup D))
      (weightLine D V i) n) :
    (hV.stringEquiv i).symm ((dividedF i n : Canon.GenericQuantumGroup D) • v) =
      DirectSum.lof (RatFunc ℚ) ℕ (fun n => stringTop
        (actionMap V (Canon.QuantumGroup.E i : Canon.GenericQuantumGroup D))
          (weightLine D V i) n) n ⟨v, hv⟩ := by
  rw [LinearEquiv.symm_apply_eq, Canon.QuantumGroup.IsIntegrable.stringEquiv,
    LinearEquiv.ofBijective_apply, DirectSum.toModule_lof]
  rfl

variable (hV : Canon.QuantumGroup.IsIntegrable D Canon.qVar V) (i : I) (v : V)

include he in
/-- **Kashiwara's operators `ẽ_i`.** On every integrable module over the quantum group of the root
lattice over `ℚ(q)`, the operator `Canon.QuantumGroup.IsIntegrable.kashiwaraE` is the official
operator `QuantumGroup.Uq.kashiwaraE`. -/
theorem map_kashiwaraE :
    e (hV.kashiwaraE i v) =
      Uq.kashiwaraE parameter (RootDatum.rootLattice (cartanDatum D)) V' i (e v) := by
  have hV' := (isIntegrable_iff e he).1 hV
  have h : e.toLinearMap ∘ₗ hV.kashiwaraE i ∘ₗ e.symm.toLinearMap =
      Uq.kashiwaraE parameter (RootDatum.rootLattice (cartanDatum D)) V' i := by
    refine Uq.eq_kashiwaraE_of_strings i
      (Uq.zpow_ne_one_of_not_root (C := cartanDatum D) Uq.mk0_X_zpow_ne_one i) hV'.1 (hV'.2 i)
      (hV'.3 i) _ (fun l u hE hK => ?_) fun n l u hnl hE hK => ?_
    · obtain ⟨v, rfl⟩ := e.surjective u
      have h := stringEquiv_symm_dividedF_smul hV i (mem_stringTop e he i l.zero_le hE hK)
      simp only [dividedF, Canon.qFactorial_zero, inv_one, one_smul, pow_zero] at h
      simp [Canon.QuantumGroup.IsIntegrable.kashiwaraE, h]
    · obtain ⟨v, rfl⟩ := e.surjective u
      have h := stringEquiv_symm_dividedF_smul hV i (mem_stringTop e he i hnl hE hK)
      rw [← map_dividedF_smul e he, ← map_dividedF_smul e he]
      simp [Canon.QuantumGroup.IsIntegrable.kashiwaraE, h]
  simpa using LinearMap.congr_fun h (e v)

include he in
/-- **Kashiwara's operators `f̃_i`.** On every integrable module over the quantum group of the root
lattice over `ℚ(q)`, the operator `Canon.QuantumGroup.IsIntegrable.kashiwaraF` is the official
operator `QuantumGroup.Uq.kashiwaraF`. -/
theorem map_kashiwaraF :
    e (hV.kashiwaraF i v) =
      Uq.kashiwaraF parameter (RootDatum.rootLattice (cartanDatum D)) V' i (e v) := by
  have hV' := (isIntegrable_iff e he).1 hV
  have h : e.toLinearMap ∘ₗ hV.kashiwaraF i ∘ₗ e.symm.toLinearMap =
      Uq.kashiwaraF parameter (RootDatum.rootLattice (cartanDatum D)) V' i := by
    refine Uq.eq_kashiwaraF_of_strings i
      (Uq.zpow_ne_one_of_not_root (C := cartanDatum D) Uq.mk0_X_zpow_ne_one i) hV'.1 (hV'.2 i)
      (hV'.3 i) _ fun n l u hnl hE hK => ?_
    obtain ⟨v, rfl⟩ := e.surjective u
    have h := stringEquiv_symm_dividedF_smul hV i (mem_stringTop e he i hnl hE hK)
    rw [← map_dividedF_smul e he, ← map_dividedF_smul e he]
    simp [Canon.QuantumGroup.IsIntegrable.kashiwaraF, h]
  simpa using LinearMap.congr_fun h (e v)

end Generic

end Published2.Links.IntegrableModules
