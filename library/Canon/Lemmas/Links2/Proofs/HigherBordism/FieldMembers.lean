/-
Families of members with fields, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.HigherBordism.Structured

/-!
# Families of members with fields

The proofs about field theories speak of families of bordisms with a value at each point, for any
space of parameters.  For the fields of classes of orthonormal frames of a vector bundle and the
parameters of an extended simplex these are the official structured bordisms, except that they need
not be smooth in the parameters: the official ones are exactly those whose underlying bordisms come
from an official family.  Without parameters all of them are official.

## Main results

* `Published2.Links.HigherBordism.isFieldMemberFamily_iff`: families over an extended simplex.
* `Published2.Links.HigherBordism.isFieldMemberFamily_point_iff`: the case without parameters.
-/

open CategoryTheory Opposite Simplicial Bundle Canon.Bordism HigherBord CobordismLow

namespace Published2.Links.HigherBordism

variable {n : ℕ} {X : Type} [TopologicalSpace X] {ζ : X → Type} [∀ x, NormedAddCommGroup (ζ x)]
  [∀ x, InnerProductSpace ℝ (ζ x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) ζ] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) ζ]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) ζ]
  {m : HigherCat.SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ}

/-- **Families of members with fields.**  A function `v` from an extended simplex to members with
classes of frames of the bundle `ζ` comes from a simplex of the official space of bordisms with a
structure in `ζ` exactly when it is a family of members with fields and its underlying members come
from a simplex of the official space of bordisms. -/
theorem isFieldMemberFamily_iff {l : ℕ}
    (v : ExtSimplex l → FieldMember (structureClassType n (OrthonormalFrameB n ζ)) m
      fun i => (K.unop i).len) :
    (∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) ζ n n).obj m).obj K).obj (op ⦋l⦌),
      strMembers p = v) ↔
      IsFieldMemberFamily v ∧ ∃ T : (((PBordGamma n n).obj m).obj K).obj (op ⦋l⦌),
        (StablePBordTuple.toFamily T).member = fun s => (v s).base := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨isFieldMemberFamily_strMembers p, StableStrTuple.forget p, rfl⟩
  · rintro ⟨hv, T, hT⟩
    exact exists_strMembers_eq hv hT

/-- **Members with fields.**  Without parameters a member with classes of frames of the bundle `ζ`
is a family of members with fields exactly when it comes from a vertex of the official space of
bordisms with a structure in `ζ`, and then from one only. -/
theorem isFieldMemberFamily_point_iff
    (v : ExtSimplex 0 → FieldMember (structureClassType n (OrthonormalFrameB n ζ)) m
      fun i => (K.unop i).len) :
    IsFieldMemberFamily v ↔
      ∃! p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) ζ n n).obj m).obj K).obj (op ⦋0⦌),
        strMembers p = v := by
  constructor
  · intro hv
    obtain ⟨G, hG⟩ := hv.isMemberFamily
    obtain ⟨T, rfl⟩ := isSmooth_of_point G
    obtain ⟨p, hp⟩ := exists_strMembers_eq hv hG
    exact ⟨p, hp, fun q hq => strMembers_injective (hq.trans hp.symm)⟩
  · rintro ⟨p, rfl, -⟩
    exact isFieldMemberFamily_strMembers p

end Published2.Links.HigherBordism
