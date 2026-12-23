import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingContext

/-!
# Deloopings of nondegenerate braided fusion categories over super vector spaces

For a braided fusion category `A` with Müger centre identified with `sVect` the delooping of its
words, with `sVect` acting through the unit, is a Morita context on one object: the linear Gray
monoid of free modules over `A`.

## Main definitions

* `HigherFusion.Delooping.context A`: the delooping of `A` as a Morita context on one object.
-/

universe u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter TensorCat

namespace HigherFusion.Delooping

variable {k : Type u} [Field k] (A : SVectNondegenerate k)

noncomputable instance carrierRightRigid : RightRigidCategory A.carrier :=
  A.isFusion.rigid.some.toRightRigidCategory

/-- The inverse of forgetting words of `A`. -/
noncomputable abbrev word : A.carrier ⥤ SignedWord A.carrier := toWord A.carrier

/-- The identification of the Müger centre of `A`, as words. -/
noncomputable abbrev embeddingWord : (SuperVec k).1 ⥤ SignedWord A.carrier := A.embedding ⋙ word A

theorem mugerCenter_embeddingWord (e : (SuperVec k).1) :
    mugerCenter (SignedWord A.carrier) ((embeddingWord A).obj e) :=
  (congrFun (essImage_comp_toWord A.essImage_embedding) _).mp ⟨e, ⟨Iso.refl _⟩⟩

/-- The delooping of `A` as a Morita context on one object. -/
noncomputable def context : WittContext.{u, u} k 0 :=
  haveI := A.embedding_linear.1
  haveI := A.embedding_linear.2.1
  haveI := A.embedding_linear.2.2.1
  haveI := A.embedding_linear.2.2.2
  wittContext (essImage_comp_toWord A.essImage_embedding) (mugerCenter_embeddingWord A)

end HigherFusion.Delooping
