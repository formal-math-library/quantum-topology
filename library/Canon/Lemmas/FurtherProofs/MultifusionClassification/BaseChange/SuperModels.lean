/-
Linear categories equivalent to super vector spaces, as braided fusion categories.
-/
import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# Linear categories equivalent to super vector spaces

A linear category with an equivalence from `sVect` is a braided fusion category over `sVect`, and a
functor between two such categories with a compatibility is a braided equivalence over `sVect` in
exactly one way.  So equivalences over `sVect` can be given without their tensor structures.

## Main definitions

* `FurtherProofs.MultifusionClassification.superModel J`: the braided fusion category.
* `FurtherProofs.MultifusionClassification.superHom F i`: the braided equivalence.

## Main results

* `FurtherProofs.MultifusionClassification.superHom_ext`: its uniqueness.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FurtherProofs.MultifusionClassification

section

variable {B C D : Type*} [Category B] [Category C] [Category D] (F : C ⥤ D) (e : B ≌ C) {G : B ⥤ D}

/-- A functor in terms of its composite with an equivalence. -/
def precompIso (i : e.functor ⋙ F ≅ G) : e.inverse ⋙ G ≅ F :=
  Functor.isoWhiskerLeft e.inverse i.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.counitIso F ≪≫ F.leftUnitor

variable [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] [G.Monoidal]

/-- The unit cell of a functor in terms of its composite with a functor. -/
theorem ε_eq_of_precomp (J : B ⥤ C) [J.Monoidal] (i : J ⋙ F ≅ G)
    [NatTrans.IsMonoidal i.hom] : ε F = ε G ≫ i.inv.app (𝟙_ B) ≫ F.map (η J) := by
  rw [← NatTrans.IsMonoidal.unit (τ := i.hom)]
  simp

/-- The tensor cells of a functor in terms of its composite with an essentially surjective
functor. -/
theorem μ_eq_of_precomp (J : B ⥤ C) [J.Monoidal] [J.EssSurj] (i : J ⋙ F ≅ G)
    [NatTrans.IsMonoidal i.hom] (X Y : C) :
    μ F X Y = (F.map (J.objObjPreimageIso X).inv ⊗ₘ F.map (J.objObjPreimageIso Y).inv) ≫
      (i.hom.app _ ⊗ₘ i.hom.app _) ≫ μ G _ _ ≫ i.inv.app _ ≫ F.map (δ J _ _) ≫
        F.map ((J.objObjPreimageIso X).hom ⊗ₘ (J.objObjPreimageIso Y).hom) := by
  rw [← NatTrans.IsMonoidal.tensor_assoc (τ := i.hom)]
  simp

/-- A comparison with the composite with an equivalence is monoidal if the comparison that it
gives with the functor is. -/
theorem isMonoidal_of_precompIso [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
    (i : e.functor ⋙ F ≅ G) [NatTrans.IsMonoidal (precompIso F e i).hom] :
    NatTrans.IsMonoidal i.hom := by
  have h : i.hom = Functor.whiskerLeft e.functor (precompIso F e i).inv ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight e.unitIso.inv G ≫
        G.leftUnitor.hom := by
    ext X
    have h' := i.hom.naturality (e.unitIso.inv.app X)
    dsimp at h'
    simp [precompIso, ← h', ← Functor.map_comp_assoc]
  rw [h]
  infer_instance

end

/-- A linear category equivalent to a fusion category is one, with the transported tensor
product. -/
theorem isFusion_transport (k : Type*) [Field k] {C D : Type*} [Category C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [Category D] [Preadditive D] [Linear k D] (e : C ≌ D)
    [e.functor.Additive] [e.functor.Linear k] [IsFusion k C] :
    letI := Monoidal.transport e
    IsFusion k D :=
  letI := Monoidal.transport e
  letI : e.functor.Monoidal :=
    (inferInstance : (Monoidal.equivalenceTransported e).functor.Monoidal)
  IsFusion.of_equivalence k e

variable {k : Type u} [Field k] {A B : SVectNondegenerate k}

/-- Braided equivalences over `sVect` out of a category equivalent to `sVect` are determined by the
functor and the compatibility. -/
theorem superHom_ext [A.embedding.EssSurj] {f g : A ⟶ B}
    (h : SVectNondegenerate.Hom.functor f = SVectNondegenerate.Hom.functor g)
    (h' : ∀ e, HEq ((SVectNondegenerate.Hom.iso f).hom.app e)
      ((SVectNondegenerate.Hom.iso g).hom.app e)) : f = g := by
  rcases f with @⟨F, b, _, i, hi⟩
  rcases g with @⟨G, b', _, j, hj⟩
  dsimp only at h h'
  subst h
  obtain rfl : i = j := Iso.ext (NatTrans.ext (funext fun e => eq_of_heq (h' e)))
  have h1 (b : F.Braided) (_ : NatTrans.IsMonoidal i.hom) := ε_eq_of_precomp F A.embedding i
  have h2 (b : F.Braided) (_ : NatTrans.IsMonoidal i.hom) := μ_eq_of_precomp F A.embedding i
  exact SVectNondegenerate.Hom.ext' rfl (heq_of_eq ((h1 b hi).trans (h1 b' hj).symm))
    (fun X Y => heq_of_eq ((h2 b hi X Y).trans (h2 b' hj X Y).symm)) fun _ => HEq.rfl

/-- A functor between categories equivalent to `sVect`, with a compatibility, as a braided
equivalence over `sVect`. -/
noncomputable def superHom [A.embedding.IsEquivalence] [B.embedding.IsEquivalence]
    (F : A.carrier ⥤ B.carrier) (i : A.embedding ⋙ F ≅ B.embedding) : A ⟶ B :=
  let e := A.embedding.asEquivalence
  letI : e.functor.Braided := A.braided
  letI : e.inverse.Braided := inverseBraided e
  haveI : e.IsMonoidal := isMonoidal_inverseMonoidal e
  let φ := precompIso F e i
  letI : F.Monoidal := Functor.Monoidal.transport φ
  haveI : NatTrans.IsMonoidal φ.hom := Functor.Monoidal.natTransIsMonoidal_of_transport φ
  { functor := F
    braided := { braided := (Functor.LaxBraided.ofNatIso φ).braided }
    equivalence := by
      have := B.embedding_linear.1
      have := B.embedding_linear.2.1
      have : e.functor.Additive := A.embedding_linear.1
      have : e.functor.Linear k := A.embedding_linear.2.1
      have := e.inverse_additive
      have := e.inverseLinear k
      exact ⟨Functor.additive_of_iso φ, Functor.linear_of_iso k φ, Functor.isEquivalence_of_iso φ⟩
    iso := i
    isMonoidal := isMonoidal_of_precompIso F e i }

/-- A linear category with an equivalence from `sVect`, as a braided fusion category over
`sVect`. -/
noncomputable def superModel {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
    (J : (SuperVec k).1 ⥤ C) [J.Additive] [J.Linear k] [J.IsEquivalence] :
    SVectNondegenerate k where
  carrier := C
  monoidal := inferInstanceAs (MonoidalCategory (Monoidal.Transported J.asEquivalence))
  braidedCategory := inferInstanceAs (BraidedCategory (Monoidal.Transported J.asEquivalence))
  isFusion := by
    have : J.asEquivalence.functor.Additive := inferInstanceAs J.Additive
    have : J.asEquivalence.functor.Linear k := inferInstanceAs (J.Linear k)
    have : IsFusion k (SuperVec k).1 := VecG.isFusion
    exact isFusion_transport k J.asEquivalence
  embedding := J
  braided := inferInstanceAs (Monoidal.equivalenceTransported J.asEquivalence).functor.Braided
  embedding_linear := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  essImage_embedding := by
    ext X
    exact ⟨fun _ Y _ => SymmetricCategory.symmetry
      (C := Monoidal.Transported J.asEquivalence) X Y, fun _ => Functor.EssSurj.mem_essImage J X⟩

end FurtherProofs.MultifusionClassification
