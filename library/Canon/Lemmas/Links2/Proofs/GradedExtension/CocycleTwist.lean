import Canon.Lemmas.TensorCat.GradedExtension.RatioClass
import Canon.Published2.GradedExtension.CocycleTwist
import Canon.TensorCat.CocycleTwist

/-!
# The twist of a graded extension by a cocycle

For a cocycle `ω` that is `1` as soon as one argument is `1`, `TensorCat.GradedExtension.twist`
multiplies the associativity constraint of a graded extension by `ω`.  It is
`Published2.GradedExtension.cocycleTwist`, and its category `TensorCat.GradedExtension.twistTotal`
is the twist `TensorCat.Grading.Twist` of a graded category.  The realised extensions equivalent to
the twist `TensorCat.RealisedExtension.twist` of a realised extension are its twists by the class of
`ω` in the sense of `TensorCat.RealisedExtension.IsTwist`.

## Main results

* `Published2.Links.GradedExtension.twist_eq_cocycleTwist`
* `Published2.Links.GradedExtension.twist_grading_eq_twistTotal`
* `Published2.Links.GradedExtension.isTwist_iff_isEquivalent_twist`,
  `Published2.Links.GradedExtension.isTwist_iff_exists_twist`
-/

universe w v₁ u₁ t

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat groupCohomology

namespace Published2.Links.GradedExtension

/-- The cocycles that are `1` as soon as one argument is `1` are the normalised ones. -/
theorem isUnitalCocycle_iff {k : Type w} [Field k] {G : Type t} [Group G] {ω : G → G → G → kˣ} :
    IsUnitalCocycle ω ↔ IsNormalizedMulCocycle₃ ω :=
  ⟨fun h => ⟨h.isCocycle, h.map_one_mid⟩, fun h => ⟨h.1, fun a b => by
    simpa [h.2] using h.1 1 1 a b, h.2, fun a b => by simpa [h.2] using h.1 a b 1 1⟩⟩

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- The twist `TensorCat.GradedExtension.twist` of an extension by a normalised cocycle is the twist
`Published2.GradedExtension.cocycleTwist`. -/
theorem twist_eq_cocycleTwist {G : Type t} [Group G] [h : DecidableEq G] {ω : G → G → G → kˣ}
    (E : GradedExtension C G) (hω : IsUnitalCocycle ω) :
    E.twist hω = Published2.GradedExtension.cocycleTwist E ω (isUnitalCocycle_iff.1 hω) := by
  obtain rfl : h = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rfl

/-- The category of an extension with the associativity constraint multiplied by a normalised
cocycle, `TensorCat.GradedExtension.twistTotal`, is the twist `TensorCat.Grading.Twist` of the
graded category of the extension: the objects and all the structures are the same. -/
theorem twist_grading_eq_twistTotal {G : Type t} [Group G] [DecidableEq G] {ω : G → G → G → kˣ}
    (E : GradedExtension C G) (hω : IsUnitalCocycle ω) :
    E.grading.Twist ω hω.isCocycle =
      ⟨(E.twistTotal hω).carrier, inferInstance, inferInstance, inferInstance, inferInstance⟩ :=
  rfl

variable {G : Type w} [Group G] [DecidableEq G] {P : Type u₁} [Category.{v₁} P]
  [MonoidalCategory P] {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}
  {ω : G → G → G → kˣ} (hω : IsUnitalCocycle ω)

/-- The realised extensions that are twists of `R` by the class of a normalised cocycle, in the
sense of `TensorCat.RealisedExtension.IsTwist`, are those equivalent to the twist
`TensorCat.RealisedExtension.twist` of `R` by the cocycle. -/
theorem isTwist_iff_isEquivalent_twist [IsAlgClosed k] [Simple (𝟙_ C.carrier)] [Finite G]
    (R R' : RealisedExtension S T) :
    RealisedExtension.IsTwist (π (unitsModule k G) 3 (mkCocycle₃ ω hω.isCocycle)) R R' ↔
      (R.twist hω).IsEquivalent R' := by
  rw [RealisedExtension.isTwist_iff_ratioClass_eq, ← RealisedExtension.ratioClass_eq_zero_iff,
    ← RealisedExtension.ratioClass_add (R' := R.twist hω),
    ((R.twistEquiv hω).hasRatio hω).ratioClass_eq hω.isCocycle, add_eq_left]

/-- The twists of `R` by a class `x`, in the sense of `TensorCat.RealisedExtension.IsTwist`, are the
realised extensions equivalent to the twist `TensorCat.RealisedExtension.twist` of `R` by a
normalised cocycle in `x`. -/
theorem isTwist_iff_exists_twist [IsAlgClosed k] [Simple (𝟙_ C.carrier)] [Finite G]
    (x : groupCohomology (unitsModule k G) 3) (R R' : RealisedExtension S T) :
    RealisedExtension.IsTwist x R R' ↔
      ∃ (ω : G → G → G → kˣ) (hω : IsUnitalCocycle ω),
        π (unitsModule k G) 3 (mkCocycle₃ ω hω.isCocycle) = x ∧ (R.twist hω).IsEquivalent R' := by
  constructor
  · intro h
    obtain ⟨ω, hω, rfl, hl, hm, hr⟩ := exists_unital_π_eq x
    exact ⟨ω, ⟨hω, hl, hm, hr⟩, rfl, (isTwist_iff_isEquivalent_twist ⟨hω, hl, hm, hr⟩ R R').1 h⟩
  · rintro ⟨ω, hω, rfl, h⟩
    exact (isTwist_iff_isEquivalent_twist hω R R').2 h

end Published2.Links.GradedExtension
