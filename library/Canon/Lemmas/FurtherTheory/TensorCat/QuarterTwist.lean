/-
The vector spaces graded by `ℤ/4`, an extension that a nontrivial twist does not change.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.TwistRefinement
import Canon.Lemmas.TensorCat.GradedExtension.SignTwistExample

/-!
# An extension that is equivalent to a twist by a nontrivial class

* `FurtherTheory.QuarterTwist.extension`: the complex vector spaces graded by `ℤ/4`, an extension
  of those graded by `ℤ/2`.
* `FurtherTheory.QuarterTwist.isEquivalent_twist`: the twist by the sign cocycle is equivalent to
  it, as the cocycle becomes a coboundary on `ℤ/4`.
-/

noncomputable section

namespace FurtherTheory.QuarterTwist

open CategoryTheory MonoidalCategory TensorCat groupCohomology SignTwistExample

/-- The group `ℤ/4`. -/
abbrev Z4 : Type := Multiplicative (ZMod 4)

/-- The complex vector spaces graded by `ℤ/2`. -/
abbrev base : FinTensorCat.{0, 0, 1} ℂ :=
  FinTensorCat.vecG ℂ (1 : mulCocycles₃ Z2 ℂˣ)

/-- Those graded by `ℤ/4`. -/
abbrev total : FinTensorCat.{0, 0, 1} ℂ :=
  FinTensorCat.vecG ℂ (1 : mulCocycles₃ Z4 ℂˣ)

/-- Reduction from `ℤ/4` to `ℤ/2`. -/
def parity : Z4 →* Z2 :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (x.val : ZMod 2), map_zero' := by decide, map_add' := by decide }

/-- The inclusion of the even elements, compatible with the trivial cocycles. -/
def double : VecG.CocycleHom (1 : mulCocycles₃ Z2 ℂˣ) (1 : mulCocycles₃ Z4 ℂˣ) :=
  ⟨AddMonoidHom.toMultiplicative
    { toFun := fun x => if x = 0 then 0 else 2, map_zero' := by decide, map_add' := by decide },
    fun _ _ _ => rfl⟩

/-- The grading by parity. -/
def degrees : Grading Z2 total.carrier :=
  VecG.gradingOfHom parity

/-- The inclusion of the even part, as a functor of the tensor categories. -/
def push : base.carrier ⥤ total.carrier :=
  VecG.pushforward double

instance : push.Monoidal := inferInstanceAs (VecG.pushforward double).Monoidal
instance : push.Additive := inferInstanceAs (VecG.pushforward double).Additive
instance : push.Linear ℂ := inferInstanceAs ((VecG.pushforward double).Linear ℂ)
instance : push.Faithful := inferInstanceAs (VecG.pushforward double).Faithful

theorem parity_eq_one_iff (a : Z4) : parity a = 1 ↔ a ∈ Set.range double.1 := by
  revert a
  decide

theorem push_mem (X : base.carrier) : degrees.component 1 (push.obj X) :=
  fun i => (parity_eq_one_iff _).2 ⟨X.deg i, rfl⟩

/-- The vector spaces graded by `ℤ/4` extend those graded by `ℤ/2`. -/
def extension : GradedExtension base Z2 :=
  letI := SubcategoryLift.monoidal (degrees.component 1) push push_mem
  haveI := SubcategoryLift.additive (degrees.component 1) push push_mem
  haveI := SubcategoryLift.linear (k := ℂ) (degrees.component 1) push push_mem
  haveI : push.Full := VecG.pushforward_full double (by decide)
  haveI : ((degrees.component 1).lift push push_mem).EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨e⟩⟩ := (VecG.essImage_pushforward_iff double Y.obj).2
      fun i => (parity_eq_one_iff _).1 (Y.property i)
    exact ⟨X, ⟨(degrees.component 1).isoMk e⟩⟩⟩
  haveI : ((degrees.component 1).lift push push_mem).IsEquivalence := { }
  { total := total
    isFusion := VecG.isFusion
    grading := degrees
    isFaithful := (VecG.gradingOfHom_isFaithful_iff _).2 (by decide)
    ι := (degrees.component 1).lift push push_mem
    ι_isTensorFunctor := IsTensorFunctor.of_isEquivalence _
    ι_isEquivalence := inferInstance }

/-- `-1` at `(a, b)` for `a` odd and `b` equal to `2` or `3`, and `1` elsewhere. -/
def quarter (a b : Z4) : ℂˣ :=
  Units.map (Int.castRingHom ℂ).toMonoidHom
    (if (parity a).toAdd = 1 ∧ (b.toAdd = 2 ∨ b.toAdd = 3) then -1 else 1)

/-- Its coboundary is the sign cocycle of the parities. -/
theorem quarter_coboundary (a b c : Z4) :
    quarter b c * quarter a (b * c) =
      sign (parity a) (parity b) (parity c) * quarter a b * quarter (a * b) c := by
  simp only [quarter, sign, ← map_mul]
  refine congrArg _ ?_
  revert a b c
  decide

/-- The twist of `Vec(ℤ/4)` over `Vec(ℤ/2)` by the sign cocycle is equivalent to it. -/
theorem isEquivalent_twist : (extension.twist isUnitalCocycle_sign).IsEquivalent extension :=
  GradedExtension.isEquivalent_twist extension (VecG.gradingOfHom (MonoidHom.id Z4)) parity
    (fun _ _ h i => congrArg parity (h i)) isUnitalCocycle_sign quarter quarter_coboundary
    fun a b ha _ => by simp [quarter, ha]

end FurtherTheory.QuarterTwist

end
