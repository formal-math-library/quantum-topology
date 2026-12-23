/-
Knowledgeable Frobenius objects in vector spaces and knowledgeable Frobenius algebras.
-/
import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra
import Canon.Lemmas.Frobenius.KnowledgeableOfLinear
import Canon.Lemmas.Frobenius.OpenClosed.ModuleCatIso

/-!
# Knowledgeable Frobenius algebras as objects in vector spaces

A knowledgeable Frobenius object in the category of vector spaces over a field is a knowledgeable
Frobenius algebra: its algebras are the carriers with the counits as forms.  Every knowledgeable
Frobenius algebra arises, and isomorphic algebras come from isomorphic objects.

## Main definitions and results

* `ModuleCat.knowledgeableAlgebra Q`: the algebra of the object `Q`.
* `ModuleCat.exists_knowledgeableAlgebra_iso`: every algebra is isomorphic to one of an object.
* `ModuleCat.nonempty_iso_of_knowledgeableAlgebra`: isomorphisms descend.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Module
open scoped TensorProduct ModuleCat.MonModuleEquivalenceAlgebra

universe u

noncomputable section

namespace ModuleCat

variable {k : Type u} [Field k]

attribute [local instance] coalgebraOfComonObj

/-- Every basis of the open algebra has a dual basis. -/
theorem _root_.OpenClosed.KnowledgeableAlgebra.exists_dualBasis {v : Type*} [Finite v]
    [DecidableEq v] (K : OpenClosed.KnowledgeableAlgebra k) (e : Basis v k K.openAlgebra) :
    ∃ e' : Basis v k K.openAlgebra, ∀ i j, K.openCounit (e' i * e j) = if i = j then 1 else 0 := by
  let T := LinearEquiv.ofBijective ((LinearMap.mul k K.openAlgebra).compr₂ K.openCounit)
    K.isNondegenerateTrace.bijective
  refine ⟨e.dualBasis.map T.symm, fun i j => ?_⟩
  have h := LinearMap.congr_fun (T.apply_symm_apply (e.dualBasis i)) (e j)
  rw [e.dualBasis_apply_self] at h
  exact (h.trans (if_congr eq_comm rfl rfl) :)

/-- The commutative ring of a commutative monoid object. -/
abbrev commRingOfCommMonObj (M : ModuleCat.{u} k) [MonObj M] [IsCommMonObj M] : CommRing M :=
  { MonModuleEquivalenceAlgebra.MonObj.toRing M with
    mul_comm := fun a b =>
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsCommMonObj.mul_comm M)) (b ⊗ₜ[k] a) :) }

/-- The knowledgeable Frobenius algebra of a knowledgeable Frobenius object in vector spaces. -/
def knowledgeableAlgebra (Q : KnowledgeableFrobenius (ModuleCat.{u} k)) :
    OpenClosed.KnowledgeableAlgebra.{u, u} k :=
  letI := commRingOfCommMonObj Q.C
  haveI := (finiteDimensional_and_nondegenerate Q.A).1
  haveI hsymm := counit_mul_comm Q.A (IsSymmetricFrobeniusObj.braiding_mul_counit Q.A)
  { closedAlgebra :=
      { carrier := Q.C
        form := Coalgebra.counit
        isFrobeniusForm :=
          ⟨(finiteDimensional_and_nondegenerate Q.C).1, fun I hI =>
            (Submodule.eq_bot_iff I).2 fun x hx => (finiteDimensional_and_nondegenerate Q.C).2 x
              fun b => hI _ (I.mul_mem_right b hx)⟩ }
    openAlgebra := Q.A
    openCounit := Coalgebra.counit
    isNondegenerateTrace :=
      ⟨fun a a' => by rw [map_sub, hsymm a a', sub_self],
        haveI := frobeniusAlgebra_of_frobeniusObj Q.A
        FrobeniusAlgebra.bijective_mul_compr₂_counit⟩
    toOpen :=
      { toFun := Q.ι.hom
        map_one' :=
          (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.one_hom Q.ι)) (1 : k) :)
        map_mul' := fun a b =>
          (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.mul_hom Q.ι)) (a ⊗ₜ[k] b) :)
        map_zero' := Q.ι.hom.map_zero
        map_add' := Q.ι.hom.map_add
        commutes' := fun r =>
          (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.one_hom Q.ι)) r :) }
    central := fun c a =>
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 Q.isKnowledgeable.knowledge) (c ⊗ₜ[k] a) :)
    toClosed := Q.ιStar.hom
    adjoint_spec := fun a c =>
      ((counit_mul_comm_of_comm Q.C _ _).trans
        (adjoint_of_duality Q.isKnowledgeable.duality a c)).trans (hsymm _ _)
    cardy := fun n e e' h a => cardy_sum hsymm Q.isKnowledgeable.cardy e e'
      (fun i j => by rw [hsymm, h]; exact if_congr eq_comm rfl rfl) a }

/-- Every knowledgeable Frobenius algebra is isomorphic to that of a knowledgeable Frobenius
object in vector spaces. -/
theorem exists_knowledgeableAlgebra_iso (K : OpenClosed.KnowledgeableAlgebra.{u, u} k) :
    ∃ Q : KnowledgeableFrobenius (ModuleCat.{u} k),
      Nonempty (OpenClosed.KnowledgeableAlgebra.Iso (knowledgeableAlgebra Q) K) := by
  have : FiniteDimensional k K.closedAlgebra := K.closedAlgebra.isFrobeniusForm.finite
  have hA : ∀ a, (∀ b, K.openCounit (a * b) = 0) → a = 0 := fun a ha =>
    K.isNondegenerateTrace.bijective.1 ((LinearMap.ext fun b => by simp [ha b]) :
      K.openCounit ∘ₗ LinearMap.mulLeft k a = K.openCounit ∘ₗ LinearMap.mulLeft k 0)
  have hsymm : ∀ a b, K.openCounit (a * b) = K.openCounit (b * a) := fun a b =>
    sub_eq_zero.1 ((map_sub K.openCounit _ _).symm.trans
      (K.isNondegenerateTrace.map_commutator a b))
  have hC : ∀ c, (∀ c', K.closedAlgebra.form (c * c') = 0) → c = 0 := fun c hc => by
    refine Ideal.mem_bot.1 ((K.closedAlgebra.isFrobeniusForm.eq_bot_of_le_ker
      (Ideal.span {c}) fun x hx => ?_) ▸ Ideal.subset_span rfl)
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [mul_comm, hc]
  let e := Module.finBasis k K.openAlgebra
  obtain ⟨e', he⟩ := K.exists_dualBasis e
  obtain ⟨FC, FA, hMC, hMA, ⟨hεC, hεA⟩, hcomm, hs, hk⟩ := exists_knowledgeable_of_linear
    K.closedAlgebra K.openAlgebra K.closedAlgebra.form K.openCounit hC hA hsymm K.toOpen
    K.central K.toClosed K.adjoint_spec e e' he
    (K.cardy _ e e' fun i j => by rw [hsymm, he]; exact if_congr eq_comm rfl rfl)
  have hmC : FC.mul = (monObjOfAlgebra k K.closedAlgebra).mul :=
    congrArg (fun M : MonObj (ModuleCat.of k K.closedAlgebra) => M.mul) hMC
  have hoC : FC.one = (monObjOfAlgebra k K.closedAlgebra).one :=
    congrArg (fun M : MonObj (ModuleCat.of k K.closedAlgebra) => M.one) hMC
  have hmA : FA.mul = (monObjOfAlgebra k K.openAlgebra).mul :=
    congrArg (fun M : MonObj (ModuleCat.of k K.openAlgebra) => M.mul) hMA
  have hoA : FA.one = (monObjOfAlgebra k K.openAlgebra).one :=
    congrArg (fun M : MonObj (ModuleCat.of k K.openAlgebra) => M.one) hMA
  let Q : KnowledgeableFrobenius (ModuleCat.{u} k) :=
    { A := ModuleCat.of k K.openAlgebra, C := ModuleCat.of k K.closedAlgebra
      frobA := FA, symmA := hs, frobC := FC, commC := hcomm
      ι := ModuleCat.ofHom K.toOpen.toLinearMap, ιStar := ModuleCat.ofHom K.toClosed
      isKnowledgeable := hk }
  exact ⟨Q, ⟨{
    closedEquiv := AlgEquiv.ofLinearEquiv (A₁ := (knowledgeableAlgebra Q).closedAlgebra)
      { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hoC) (1 : k)).trans
        (map_one (algebraMap k K.closedAlgebra)) :)
      (fun a b => (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hmC) (a ⊗ₜ[k] b) :))
    openEquiv := AlgEquiv.ofLinearEquiv (A₁ := (knowledgeableAlgebra Q).openAlgebra)
      { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hoA) (1 : k)).trans
        (map_one (algebraMap k K.openAlgebra)) :)
      (fun a b => (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hmA) (a ⊗ₜ[k] b) :))
    form_closedEquiv := fun c => (LinearMap.congr_fun hεC c).symm
    openCounit_openEquiv := fun a => (LinearMap.congr_fun hεA a).symm
    toOpen_comm := fun _ => rfl }⟩⟩

/-- Knowledgeable Frobenius objects with isomorphic algebras are isomorphic. -/
theorem nonempty_iso_of_knowledgeableAlgebra (P Q : KnowledgeableFrobenius (ModuleCat.{u} k))
    (e : OpenClosed.KnowledgeableAlgebra.Iso (knowledgeableAlgebra P) (knowledgeableAlgebra Q)) :
    Nonempty (P ≅ Q) :=
  knowledgeable_nonempty_iso P Q e.openEquiv e.closedEquiv e.openCounit_openEquiv
    e.form_closedEquiv e.toOpen_comm

/-- Isomorphic knowledgeable Frobenius objects have isomorphic algebras. -/
theorem nonempty_knowledgeableAlgebra_iso {P Q : KnowledgeableFrobenius (ModuleCat.{u} k)}
    (i : P ≅ Q) :
    Nonempty (OpenClosed.KnowledgeableAlgebra.Iso (knowledgeableAlgebra P)
      (knowledgeableAlgebra Q)) := by
  let _ := commRingOfCommMonObj P.C
  let _ := commRingOfCommMonObj Q.C
  have hC : IsFrobeniusHom i.hom.homC := i.hom.isFrobeniusHomC
  have hA : IsFrobeniusHom i.hom.homA := i.hom.isFrobeniusHomA
  let fC : P.C ≅ Q.C := ⟨i.hom.homC, i.inv.homC,
    congrArg KnowledgeableFrobenius.Hom.homC i.hom_inv_id,
    congrArg KnowledgeableFrobenius.Hom.homC i.inv_hom_id⟩
  let fA : P.A ≅ Q.A := ⟨i.hom.homA, i.inv.homA,
    congrArg KnowledgeableFrobenius.Hom.homA i.hom_inv_id,
    congrArg KnowledgeableFrobenius.Hom.homA i.inv_hom_id⟩
  exact ⟨{
    closedEquiv := AlgEquiv.ofLinearEquiv fC.toLinearEquiv
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.one_hom i.hom.homC)) (1 : k) :)
      (fun a b =>
        (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.mul_hom i.hom.homC))
          (a ⊗ₜ[k] b) :))
    openEquiv := AlgEquiv.ofLinearEquiv fA.toLinearEquiv
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.one_hom i.hom.homA)) (1 : k) :)
      (fun a b =>
        (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.mul_hom i.hom.homA))
          (a ⊗ₜ[k] b) :))
    form_closedEquiv := fun c =>
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsComonHom.hom_counit i.hom.homC)) c :)
    openCounit_openEquiv := fun a =>
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsComonHom.hom_counit i.hom.homA)) a :)
    toOpen_comm := fun c =>
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 i.hom.ι_comm) c :) }⟩

end ModuleCat
