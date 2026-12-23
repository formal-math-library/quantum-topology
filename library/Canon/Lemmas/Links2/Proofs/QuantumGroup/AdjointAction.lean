import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Published2.QuantumAdjoint

/-!
# The quantum adjoint action of Chevalley generators

The proofs on finite-dimensional modules of quantum affine algebras let Chevalley generators of a
complex algebra act on the algebra itself.  Their weight spaces and relations have a parameter `v i`
for every index; officially these parameters are powers `q ^ d i` of one number `q`, as in all uses.

* `adRaise_eq_adE`, `adLower_eq_adF`: the actions of the generators.
* `adWeight_qPow_eq_weightSpace`: the weight spaces.
* `adWeight_eq_iInf_weightSpace`: the weight spaces of arbitrary parameters.
* `chevalleyRelations_iff`: the relations, where the proofs have no use for the quantum Serre
  relations.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.QuantumAdjoint

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- **The adjoint action of a raising generator** in the proofs is the official one, for all
elements and all units. -/
theorem adRaise_eq_adE (e : A) (k : Aˣ) :
    _root_.QuantumAffine.adRaise e k = Published2.QuantumAdjoint.adE ℂ e k :=
  LinearMap.ext fun y => _root_.QuantumAffine.adRaise_apply e k y

/-- **The adjoint action of a lowering generator** in the proofs is the official one, for all
elements and all units. -/
theorem adLower_eq_adF (f : A) (k : Aˣ) :
    _root_.QuantumAffine.adLower f k = Published2.QuantumAdjoint.adF ℂ f k :=
  LinearMap.ext fun y => by
    rw [_root_.QuantumAffine.adLower_apply, ← mul_assoc]
    rfl

/-- A unit commutes with an element up to a scalar if and only if conjugation by the unit multiplies
the element by the scalar. -/
private theorem mul_eq_smul_iff (k : Aˣ) (y : A) (c : ℂ) :
    (k : A) * y = c • (y * k) ↔ (k : A) * y * ((k⁻¹ : Aˣ) : A) = c • y := by
  rw [← smul_mul_assoc, Units.mul_inv_eq_iff_eq_mul]

variable {I : Type} [Fintype I] (C : CartanDatum I)

/-- The weight lattice of `sl₂`. -/
def weightLattice : LatticeDatum (CartanDatum.typeA 1) ℤ :=
  LatticeDatum.mk (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) fun i j => by
    rw [Subsingleton.elim i j, CartanDatum.cartan_diag]
    rfl

/-- **The weight spaces** of the proofs for arbitrary parameters are intersections of official
weight spaces for the weight lattice of `sl₂`, one for every index. -/
theorem adWeight_eq_iInf_weightSpace (v : I → ℂˣ) (k : I → Aˣ) (μ : I → ℤ) :
    _root_.QuantumAffine.adWeight C v k μ =
      ⨅ i, Published2.QuantumAdjoint.weightSpace (v i) weightLattice (fun _ => k i)
        (C.toWeight μ i) := by
  ext y
  rw [_root_.QuantumAffine.mem_adWeight, Submodule.mem_iInf]
  exact forall_congr' fun i => (mul_eq_smul_iff _ _ _).trans ⟨fun h _ => h, fun h => h 0⟩

/-- The pairing of a simple root with an element of the root lattice. -/
private theorem pairing_rootLattice (i : I) (μ : I →₀ ℤ) :
    (RootDatum.rootLattice C).pairing i μ = C.d i * C.toWeight μ i := by
  rw [CartanDatum.toWeight_apply, Finset.mul_sum]
  refine (Finsupp.sum_fintype μ _ fun j => by simp).trans (Finset.sum_congr rfl fun j _ => ?_)
  change μ j • ((C.d j : ℤ) * C.cartan j i) = _
  rw [C.symm j i, smul_eq_mul]
  ring

/-- **The weight spaces** of the proofs for the parameters `q ^ d i` are the official ones for the
root lattice. -/
theorem adWeight_qPow_eq_weightSpace (q : ℂˣ) (k : I → Aˣ) (μ : I →₀ ℤ) :
    _root_.QuantumAffine.adWeight C (qPow C q) k μ =
      Published2.QuantumAdjoint.weightSpace q (RootDatum.rootLattice C) k μ := by
  ext y
  rw [_root_.QuantumAffine.mem_adWeight]
  refine forall_congr' fun i => ?_
  rw [mul_eq_smul_iff, pairing_rootLattice, qPow, zpow_mul, zpow_natCast]

variable [DecidableEq I]

/-- **The relations of the Chevalley generators** are the relations in the proofs for the parameters
`q ^ d i` together with the quantum Serre relations. -/
theorem chevalleyRelations_iff (q : ℂˣ) (k : I → Aˣ) (e f : I → A) :
    Published2.QuantumAdjoint.ChevalleyRelations q C e f k ↔
      _root_.QuantumAffine.ChevalleyTriples C (qPow C q) k e f ∧
        (∀ i j, i ≠ j → qSerre ℂ (q ^ C.d i) (C.serreExp i j) (e i) (e j) = 0) ∧
          ∀ i j, i ≠ j → qSerre ℂ (q ^ C.d i) (C.serreExp i j) (f i) (f j) = 0 := by
  constructor
  · intro H
    refine ⟨⟨H.K_mul_K, fun i => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_⟩, H.qSerre_E,
      H.qSerre_F⟩
    · refine _root_.QuantumAffine.mem_adWeight.2 fun j => ?_
      rw [mul_eq_smul_iff, _root_.QuantumAffine.ChevalleyTriples.toWeight_single_apply]
      exact H.K_mul_E j i
    · refine _root_.QuantumAffine.mem_adWeight.2 fun j => ?_
      rw [mul_eq_smul_iff, C.toWeight_neg, Pi.neg_apply,
        _root_.QuantumAffine.ChevalleyTriples.toWeight_single_apply]
      exact H.K_mul_F j i
    · rw [qPow, qPow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, C.symm]
    · split_ifs with h
      · subst h
        exact H.E_mul_F_self i
      · rw [H.E_mul_F i j h, sub_self]
  · rintro ⟨H, hE, hF⟩
    refine ⟨fun i j => H.k_comm i j, fun i j => (mul_eq_smul_iff _ _ _).1 (H.k_mul_e i j),
      fun i j => (mul_eq_smul_iff _ _ _).1 (H.k_mul_f i j), fun i => ?_, fun i j hij => ?_, hE, hF⟩
    · rw [H.comm, if_pos rfl]
      rfl
    · rw [← sub_eq_zero, H.comm, if_neg hij]

end Published2.Links.QuantumAdjoint
