import Canon.Lemmas.Links.Proofs.QuantumGroup.Basic
import Canon.Published.QuantumGroup.UniversalProperty

/-!
# The universal property of the quantum group of a root datum

Elements of an algebra that satisfy the defining relations of a quantum group are the images of its
generators under exactly one homomorphism. `Published.QuantumGroup.homEquiv` says so for
`QuantumGroup.Uq`, and `Canon.QuantumGroup.lift` is this homomorphism for `Canon.QuantumGroup`. The
isomorphism `Published.Links.QuantumGroup.equiv` of the two quantum groups of a root datum carries
one to the other.

## Main results

* `Published.Links.UniversalProperty.satisfiesRelations_iff`: the two conditions on the elements are
  equivalent.
* `Published.Links.UniversalProperty.lift_eq_homEquiv_symm`: the two homomorphisms are equal.
-/

namespace Published.Links.UniversalProperty

open Published.Links.QuantumGroup Published.Links.CartanDatum

variable {I : Type*} {D : Canon.CartanDatum I} {X : Type*} [AddCommGroup X]
  {R : Canon.RootDatum D X} {k : Type*} [Field k] {q : kˣ} {A : Type*} [Ring A] [Algebra k A]
  {e f : I → A} {κ : X → A}

/-- **The defining relations for elements of an algebra agree.** Elements of an algebra satisfy the
relations `Published.QuantumGroup.SatisfiesRelations` for the lattice data of a root datum exactly
when they satisfy the relations `Canon.RootDatum.QuantumGroupRel` of the root datum. -/
theorem satisfiesRelations_iff :
    Published.QuantumGroup.SatisfiesRelations q (latticeDatum R) e f κ ↔
      ∀ ⦃a b⦄, R.QuantumGroupRel q e f κ a b → a = b := by
  have serre (x : I → A) (i j : I) :=
    _root_.QuantumGroup.qSerre_eq_quantumSerre (cartanDatumEquiv.symm D) q x i j
  constructor
  · intro h a b hab
    cases hab with
    | K_zero => exact h.torus_zero
    | K_add γ δ => exact h.torus_add γ δ
    | K_mul_E γ i => rw [← latticeDatum_pairing]; exact h.torus_mul_e γ i
    | K_mul_F γ i => rw [← latticeDatum_pairing]; exact h.torus_mul_f γ i
    | E_mul_F_self i => exact h.commutator i
    | E_mul_F_ne i j hij => exact h.commute i j hij
    | serre_E i j hij => exact (serre e i j).symm.trans (h.serre_e i j hij)
    | serre_F i j hij => exact (serre f i j).symm.trans (h.serre_f i j hij)
  · intro h
    exact
      { torus_zero := h .K_zero
        torus_add := fun μ ν => h (.K_add μ ν)
        torus_mul_e := fun μ i => by rw [latticeDatum_pairing]; exact h (.K_mul_E μ i)
        torus_mul_f := fun μ i => by rw [latticeDatum_pairing]; exact h (.K_mul_F μ i)
        commutator := fun i => h (.E_mul_F_self i)
        commute := fun i j hij => h (.E_mul_F_ne i j hij)
        serre_e := fun i j hij => (serre e i j).trans (h (.serre_E i j hij))
        serre_f := fun i j hij => (serre f i j).trans (h (.serre_F i j hij)) }

/-- **The universal properties agree.** The homomorphism `Canon.QuantumGroup.lift` that elements
satisfying the defining relations give is the homomorphism that `Published.QuantumGroup.homEquiv`
assigns to them, across the isomorphism of the two quantum groups of the root datum. -/
theorem lift_eq_homEquiv_symm (h : ∀ ⦃a b⦄, R.QuantumGroupRel q e f κ a b → a = b) :
    Canon.QuantumGroup.lift e f κ h =
      ((Published.QuantumGroup.homEquiv q (latticeDatum R)).symm
        ⟨(e, f, κ), satisfiesRelations_iff.2 h⟩).comp (equiv R q).toAlgHom := by
  have key := (Published.QuantumGroup.homEquiv q (latticeDatum R)).apply_symm_apply
    ⟨(e, f, κ), satisfiesRelations_iff.2 h⟩
  refine Canon.QuantumGroup.algHom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_
  · rw [Canon.QuantumGroup.lift_E]
    exact (congrFun (congrArg (fun x => x.1.1) key) i).symm.trans (congrArg _ (equiv_E R q i).symm)
  · rw [Canon.QuantumGroup.lift_F]
    exact (congrFun (congrArg (fun x => x.1.2.1) key) i).symm.trans
      (congrArg _ (equiv_F R q i).symm)
  · rw [Canon.QuantumGroup.lift_K]
    exact (congrFun (congrArg (fun x => x.1.2.2) key) γ).symm.trans
      (congrArg _ (equiv_K R q γ).symm)

end Published.Links.UniversalProperty
