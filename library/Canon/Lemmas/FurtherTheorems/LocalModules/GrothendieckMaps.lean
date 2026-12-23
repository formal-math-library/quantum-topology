/-
The maps between the Grothendieck rings of a fusion category and of its local modules.
-/
import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.TensorCat.Condensation.GaussSum
import Canon.Lemmas.TensorCat.FPdimUnique
import Canon.Lemmas.TensorCat.RightModule.LocalClosure
import Canon.FurtherTheorems.LocalModules.Maps

/-!
# Grothendieck rings of local modules

Let `A` be a condensable algebra in a braided fusion category `C`.  The functor that forgets the
actions gives a map from the Grothendieck ring of the local modules to that of `C`.  The free
modules give a map from the Grothendieck ring of `C` to that of all modules, which is followed by
the projection to the classes of the simple local modules.

## Main results

* `TensorCat.LocalMod.exists_forgetMatrix_eq_repr`: the matrix of the first map.
* `TensorCat.LocalMod.exists_freeMatrix_eq_repr`: the matrix of the second map.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u v' u'

namespace TensorCat

namespace GrothendieckRing

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] [HasZeroObject D] [MonoidalCategory D]

include k

/-- **An additive functor** from a semisimple multitensor category gives a map of Grothendieck
rings. -/
theorem exists_addMonoidHom_obj (F : C ⥤ D) [F.Additive] :
    ∃ m : GrothendieckRing C →+ GrothendieckRing D, ∀ X, m (mk X) = mk (F.obj X) := by
  let := IsLocallyFinite.toAbelian k C
  refine exists_addMonoidHom_of_map_shortExact k (fun X => mk (F.obj X))
    (fun X Y ⟨e⟩ => mk_eq_of_iso (F.mapIso e)) fun S hS => ?_
  obtain ⟨s⟩ := Semisimple.nonempty_splitting_of_shortExact IsSemisimple.isSemisimpleObject S hS
  exact mk_shortExact (s.map F).shortExact

end GrothendieckRing

/-- The multiplicities of the simple objects in an object are its coordinates in the Grothendieck
ring. -/
private theorem repr_mk (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    {b : Basis (SimpleClass C) ℤ (GrothendieckRing C)} (hb : ∀ V, b V = GrothendieckRing.mk V.out)
    (X : C) (V : SimpleClass C) :
    b.repr (GrothendieckRing.mk X) V = finrank k (V.out ⟶ X) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  rw [GrothendieckRing.mk_eq_sum_finrank_smul k X]
  simp_rw [← hb]
  rw [b.repr_sum_self]

namespace LocalMod

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [IsFusion k C]
  {A : C} [MonObj A] [MonoidalLinear k C] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsFusion k (LocalMod A)]

/-- **The matrix of the map that forgets the actions.**  There is a map `G` of Grothendieck rings
that takes the class of each local module to that of its object, and `forgetMatrix k A` is its
matrix in the bases of the classes of simple objects. -/
theorem exists_forgetMatrix_eq_repr :
    ∃ (b : Basis (SimpleClass C) ℤ (GrothendieckRing C))
      (b' : Basis (SimpleClass (LocalMod A)) ℤ (GrothendieckRing (LocalMod A)))
      (G : GrothendieckRing (LocalMod A) →+ GrothendieckRing C),
      (∀ V, b V = GrothendieckRing.mk V.out) ∧ (∀ M, b' M = GrothendieckRing.mk M.out) ∧
        (∀ M : LocalMod A, G (GrothendieckRing.mk M) = GrothendieckRing.mk M.X) ∧
          ∀ V M, forgetMatrix k A V M = b.repr (G (b' M)) V := by
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  obtain ⟨b', hb'⟩ := GrothendieckRing.exists_basis_simpleClass k (C := LocalMod A)
  have : HasZeroObject C := (IsLocallyFinite.toAbelian k C).hasZeroObject
  obtain ⟨G, hG⟩ := GrothendieckRing.exists_addMonoidHom_obj k (LocalMod.forget A)
  refine ⟨b, b', G, hb, hb', hG, fun V M => ?_⟩
  rw [hb', hG, repr_mk k hb]
  exact (Int.cast_natCast _).symm

/-- The functor of the free modules. -/
private def freeFunctor (A : C) [MonObj A] : C ⥤ RightMod A where
  obj := RightMod.free A
  map f := ⟨f ▷ A, by simp [RightMod.free, whisker_exchange]⟩
  map_id X := RightMod.hom_ext (id_whiskerRight X A)
  map_comp f g := RightMod.hom_ext (comp_whiskerRight f g A)

private instance : (freeFunctor A).Additive where
  map_add := RightMod.hom_ext (MonoidalPreadditive.add_whiskerRight ..)

/-- A simple local module is simple as a module. -/
private theorem simple_toRightMod_obj (hA : IsCondensable k A) (M : LocalMod A) [Simple M] :
    Simple ((toRightMod A).obj M) := by
  have : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have := IsLocallyFinite.hasKernels k (LocalMod A)
  have : ∀ X Y : LocalMod A, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  refine simple_of_finrank_end_eq_one k _ ?_
  rw [finrank_end_toRightMod]
  exact finrank_endomorphism_simple_eq_one k M

/-- **The matrix of the map to the local modules.**  Let `F` be the map of Grothendieck rings that
takes the class of each object `V` to that of the free module `V ⊗ A`, and `P` the projection that
keeps the classes of local modules and takes those of the other simple modules to zero.  Then
`freeMatrix k A` is the matrix of `P ∘ F` in the bases of the classes of simple objects. -/
theorem exists_freeMatrix_eq_repr (hA : IsCondensable k A) :
    ∃ (b : Basis (SimpleClass C) ℤ (GrothendieckRing C))
      (b' : Basis (SimpleClass (LocalMod A)) ℤ (GrothendieckRing (LocalMod A)))
      (F : GrothendieckRing C →+ GrothendieckRing (RightMod A))
      (P : GrothendieckRing (RightMod A) →+ GrothendieckRing (LocalMod A)),
      (∀ V, b V = GrothendieckRing.mk V.out) ∧ (∀ M, b' M = GrothendieckRing.mk M.out) ∧
        (∀ V, F (GrothendieckRing.mk V) = GrothendieckRing.mk (RightMod.free A V)) ∧
        (∀ M : LocalMod A,
          P (GrothendieckRing.mk ((toRightMod A).obj M)) = GrothendieckRing.mk M) ∧
        (∀ R : RightMod A, Simple R → ¬ RightMod.isLocal A R → P (GrothendieckRing.mk R) = 0) ∧
          ∀ M V, freeMatrix k A M V = b'.repr (P (F (b V))) M := by
  classical
  have hR : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have := SimpleClass.finite_of_isFiniteAbelian k (LocalMod A)
  let _ := Fintype.ofFinite (SimpleClass (LocalMod A))
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  obtain ⟨b', hb'⟩ := GrothendieckRing.exists_basis_simpleClass k (C := LocalMod A)
  have : HasZeroObject (RightMod A) := (IsLocallyFinite.toAbelian k (RightMod A)).hasZeroObject
  obtain ⟨F, hF⟩ := GrothendieckRing.exists_addMonoidHom_obj k (freeFunctor A)
  choose m hm using fun M : SimpleClass (LocalMod A) =>
    GrothendieckRing.exists_addMonoidHom_finrank_hom k ((toRightMod A).obj M.out)
  let P : GrothendieckRing (RightMod A) →+ GrothendieckRing (LocalMod A) :=
    ∑ M, (zmultiplesHom _ (b' M)).comp (m M)
  have hP (R : RightMod A) : P (GrothendieckRing.mk R) =
      ∑ M, (finrank k ((toRightMod A).obj M.out ⟶ R) : ℤ) • b' M := by
    simp [P, hm]
  refine ⟨b, b', F, P, hb, hb', hF, fun M => ?_, fun R _ h => ?_, fun M V => ?_⟩
  · rw [hP, GrothendieckRing.mk_eq_sum_finrank_smul k M]
    exact Finset.sum_congr rfl fun N _ => by rw [hb', finrank_hom_map k (toRightMod A) N.out M]
  · have := IsLocallyFinite.hasKernels k (RightMod A)
    refine (hP R).trans (Finset.sum_eq_zero fun M _ => ?_)
    have := simple_toRightMod_obj hA M.out
    rw [finrank_hom_simple_simple_eq_zero_of_not_iso k fun e : (toRightMod A).obj M.out ≅ R =>
      h ((RightMod.isLocal A).prop_of_iso e M.out.act_local), Nat.cast_zero, zero_smul]
  · rw [hb, hF, hP, b'.repr_sum_self]
    exact (Int.cast_natCast _).symm

end LocalMod

end TensorCat
