import Canon.HigherFusion.Condensation.Proofs.FullSub.EssentialImage

/-!
# The universal property of a full subcategory

Functors into the full subobject of an n-uple simplicial space on a class of objects are the
functors all of whose objects belong to the class.

## Main results

* `HigherFusion.Condensation.existsUnique_comp_fullSubι_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- **The universal property of a full subcategory.** A functor with values in `X` factors through
the full subobject `fullSub X S` on a class `S` of objects exactly if it takes every object to one
of the class, and then in exactly one way.  So the full subobject contains the objects of the class,
no others, and everything between them. -/
theorem existsUnique_comp_fullSubι_iff {n : ℕ} {M : NUpleSimplicialSpace.{u} n}
    (X : NUpleSimplicialSpace.{u} n) (S : Set (SSet.π₀ (X.obj (op (zeroIndex n)))))
    (v : M ⟶ X) :
    (∃! w : M ⟶ fullSub X S, w ≫ fullSubι X S = v) ↔
      ∀ m : M.Obj, SSet.π₀.mk (objMap v m) ∈ S := by
  constructor
  · rintro ⟨w, rfl, -⟩ m
    have h := (objMap w m).2 (𝟙 _)
    rw [op_id, X.map_id] at h
    exact mem_componentsSubcomplex_zero.1 h
  · intro h
    obtain ⟨w, hw⟩ := exists_comp_fullSubι X S v h
    refine ⟨w, hw, fun w' hw' => ?_⟩
    refine NatTrans.ext (funext fun K => ?_)
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
    exact congrArg (fun t => (t.app K).app L x) (hw'.trans hw.symm)

end HigherFusion.Condensation
