import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MatchedPoints
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.SuperUnit

/-!
# Summands of images of point particles

Let `K` be a linear monoidal homomorphism from a monoidal 2-category whose point particles are those
of a fermionic supergroup to a fusion 2-category. Then some image of a point particle has a simple
summand that is not the identity.

## Main results

* `FurtherProofs.EmergentFermions.exists_nontrivial_retract_obj`: the same for braided functors.
* `FurtherProofs.EmergentFermions.exists_simple_retract_map`
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.EmergentFermions

section Functor

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- A fusion category whose dimension is not one has a simple object that is not the unit. -/
theorem exists_simple_isEmpty_iso_unit {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsFusion k C] (h : FPdimCat k C ≠ 1) :
    ∃ X : C, Simple X ∧ IsEmpty (X ≅ 𝟙_ C) := by
  by_contra! H
  have := IsFusion.simple_unit k C
  have e (a : TensorCat.SimpleClass C) : Nonempty (a.out ≅ 𝟙_ C) := H _ inferInstance
  let _ : Unique (TensorCat.SimpleClass C) := ⟨⟨.mk (𝟙_ C)⟩, fun a => by
    rw [← a.mk_out]
    exact (SimpleClass.mk_eq_mk_iff _ _).2 (e a)⟩
  refine h ?_
  rw [FPdimCat, finsum_unique, FrobeniusPerron.FPdim_eq_of_iso (e default).some,
    FrobeniusPerron.FPdim_unit k, one_pow]

/-- Some image of a representation of a group with a nontrivial sign under a braided functor has a
simple summand that is not the unit. -/
theorem exists_nontrivial_retract_obj [CharZero k] {G : Type w} [Group G] [Finite G] {z : G}
    [Fact (z ∈ Subgroup.center G)] [Fact (z ^ 2 = 1)] (hz : z ≠ 1) {D : Type u}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
    [IsFusion k D] (F : FDRep.Super k G z ⥤ D) [F.Braided] [F.Additive] [F.Linear k] :
    ∃ (X : FDRep.Super k G z) (T : D), Simple T ∧ IsEmpty (T ≅ 𝟙_ D) ∧
      Nonempty (Retract T (F.obj X)) := by
  obtain ⟨B, _, _, _, _, _, _, Q, iQ, hQ, _⟩ := exists_isBraidedEquivalent_small k D
  have := hQ.1
  have := hQ.2.1
  let E := Q.asEquivalence
  let _ : E.functor.Braided := iQ
  let _ := inverseBraided E
  have : E.functor.Additive := inferInstanceAs Q.Additive
  have : E.functor.Linear k := inferInstanceAs (Q.Linear k)
  have : E.inverse.Additive := E.inverse_additive
  have : E.inverse.Linear k := E.inverseLinear k
  obtain ⟨-, _, _, h⟩ := two_le_FPdimCat_retract_obj hz (F ⋙ E.inverse)
  obtain ⟨T, hT, hT'⟩ := exists_simple_isEmpty_iso_unit (one_lt_two.trans_le h).ne'
  obtain ⟨X, ⟨r⟩⟩ := T.2
  let P : ObjectProperty B := fun Y ↦ ∃ X, Nonempty (Retract Y ((F ⋙ E.inverse).obj X))
  let Q' := P.ι ⋙ E.functor
  exact ⟨X, Q'.obj T, simple_map_of_full k Q' T,
    ⟨fun i => hT'.false (Q'.preimageIso (i ≪≫ Functor.Monoidal.εIso Q'))⟩,
    ⟨(r.map E.functor).trans (.ofIso (E.counitIso.app _))⟩⟩

end Functor

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)] {D : Type u}
  [Bicategory.{w, v} D] {MD : MonoidalBicategory D} [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)]

/-- Some image of a point particle has a simple summand that is not the identity. -/
theorem exists_simple_retract_map {S : FiniteSupergroup.{0}} (hS : S.IsFermionic)
    (hZ : HasPointParticles ℂ MZ S) (hD : IsFusionTwoCategory ℂ MD) (K : MonoidalHomomorphism MZ MD)
    (hK : K.toPseudofunctor.IsLinear ℂ) :
    ∃ (v : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit)
      (t : K.obj MZ.tensorUnit.unit ⟶ K.obj MZ.tensorUnit.unit), Simple t ∧ IsEmpty (t ≅ 𝟙 _) ∧
        Nonempty (Retract t (K.map v)) := by
  obtain ⟨θ, e, _, hl, he⟩ := hZ
  obtain ⟨θ'⟩ := nonempty_unitorsIso MD
  let I := MZ.tensorUnit.unit
  let _ := UnitBraiding.endSwapBraided MZ.tensorUnit θ
  let _ := UnitBraiding.endSwapBraided MD.tensorUnit θ'
  have := hD.isLinear.toLocallyLinear
  have := isFusion_endUnit hD
  have : Fact (S.parity ∈ Subgroup.center S.carrier) := ⟨S.parity_mem_center⟩
  have : Fact (S.parity ^ 2 = 1) := ⟨(pow_two _).trans S.parity_mul_self⟩
  let E : EndMonoidal I ≌ FDRep.Super ℂ S.carrier S.parity := e
  let _ : E.functor.Braided := { toMonoidal := ‹_›, braided := he }
  let _ := inverseBraided E
  have : E.symm.functor.Additive := Functor.additive_of_preserves_binary_products e.inverse
  have : E.inverse.Additive := this
  have : E.functor.Additive := E.symm.inverse_additive
  have : E.functor.Linear ℂ := hl
  have : E.inverse.Linear ℂ := E.inverseLinear ℂ
  let Φ := K.endFunctor I ⋙ K.ι.endFunctor
  let _ : Φ.Monoidal := inferInstanceAs (K.endFunctor I ⋙ K.ι.endFunctor).Monoidal
  let _ : Φ.Braided := ⟨UnitBraiding.map_endSwap K θ'⟩
  have := (additive_and_linear_endFunctor K hK).1
  have := (additive_and_linear_endFunctor K hK).2
  obtain ⟨X, T, hT, hT', ⟨r⟩⟩ := exists_nontrivial_retract_obj hS (E.inverse ⋙ Φ)
  have := endFunctor_isEquivalence K.ι
  let J := K.ι.endFunctor.asEquivalence
  exact ⟨E.inverse.obj X, J.inverse.obj T, simple_obj J.inverse T,
    ⟨fun i => hT'.false ((J.counitIso.app T).symm ≪≫ J.functor.mapIso i ≪≫
      (Functor.Monoidal.εIso K.ι.endFunctor).symm)⟩,
    ⟨(r.map J.inverse).trans (.ofIso (J.unitIso.app _).symm)⟩⟩

end FurtherProofs.EmergentFermions
