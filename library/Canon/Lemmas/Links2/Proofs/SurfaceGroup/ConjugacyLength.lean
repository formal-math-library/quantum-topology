/-
The least length of a word in a conjugacy class of a surface group.
-/
import Canon.Lemmas.Links2.Proofs.SurfaceGroup.ConjugatorBound
import Canon.Surface.ConjugacyProblem.Proofs.Model.Classes

/-!
# Lengths of conjugacy classes in surface groups

The proofs measure the elements of a surface group up to conjugation and inverse by the length of a
shortest word.  This is the official length of the conjugacy class for the standard generators.

## Main statements

* `Published2.Links.SurfaceGroup.classLength_elementClass`
-/

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open NormalSurfaces.Conjugacy

namespace Published2.Links.SurfaceGroup

/-- **Lengths of conjugacy classes**: the least length of a word in the class of `x` up to
conjugation and inverse is the official length of the conjugacy class of `x` for the standard
generators, for every element `x` of a surface group. -/
theorem classLength_elementClass {G : ℕ} (x : SurfaceGroup G) :
    (classLength (elementClass x) : ℕ∞) =
      conjugacyLength (Set.range PresentedGroup.of) (ConjClasses.mk x) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ENat.forall_natCast_le_iff_le.1 fun a ha => ?_
    by_contra h
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 h))
    rw [← hn, Nat.cast_le, not_le] at h
    have hxy : elementClass y = elementClass x :=
      elementClass_eq_iff.2 (.inl (ConjClasses.mk_eq_mk_iff_isConj.1
        (ConjClasses.mem_carrier_iff_mk_eq.1 hy)))
    exact absurd ((Nat.cast_le.1 ha).trans
      (classLength_le_iff.2 ⟨y, hxy, hasLengthLE_iff_wordLength.2 hn.ge⟩)) h.not_ge
  · obtain ⟨z, hz⟩ := classLength_le_iff_isSmallClass.1 (le_refl (classLength (elementClass x)))
    have h : z * x * z⁻¹ ∈ (ConjClasses.mk x).carrier := ConjClasses.mem_carrier_iff_mk_eq.2
      (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨z, rfl⟩).symm)
    exact (sInf_le (Set.mem_image_of_mem _ h)).trans (hasLengthLE_iff_wordLength.1 hz)

end Published2.Links.SurfaceGroup
