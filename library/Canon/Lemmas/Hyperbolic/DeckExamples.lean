/-
The deck transformations of the fan over the punctured monogon and of the upper half-plane over
the sphere with three punctures.
-/
import Canon.Lemmas.Hyperbolic.DeckHolonomy
import Canon.Lemmas.Hyperbolic.PleatedExamples

/-!
# Deck transformations of two universal covers

The fan covers the punctured monogon, and its deck transformations are the translations by the
integers (`fanShiftDeck`, `exists_eq_fanShiftDeck`).  The upper half-plane covers the sphere with
three punctures, and the Möbius transformations of the level two group are deck transformations
(`sanovDeck`).  The holonomy homomorphisms of the two surfaces are computed on the classes of
these deck transformations: the class of the translation by `n` goes to the `n`-th power of the
matrix, and the class of the Möbius transformation of a matrix goes to that matrix.
-/

namespace Hyperbolic

namespace Pleated

open Matrix UpperHalfSpace Surface

open scoped MatrixGroups UpperHalfPlane

open FareySet.Modular (sanov)

attribute [local instance] simplyConnectedSpace_fan

/-- The translation by the integer `n`, as a deck transformation of the fan over the punctured
monogon. -/
noncomputable def fanShiftDeck (n : ℤ) :
    deckTransformations (fanProj : fan → IdealRealization monogonSide) :=
  ⟨{  toFun := fanShift n
      invFun := fanShift (-n)
      left_inv := fun q => Subtype.ext (Prod.ext (by
        show q.1.1 + (n : ℝ) + ((-n : ℤ) : ℝ) = q.1.1
        push_cast
        ring) rfl)
      right_inv := fun q => Subtype.ext (Prod.ext (by
        show q.1.1 + ((-n : ℤ) : ℝ) + (n : ℝ) = q.1.1
        push_cast
        ring) rfl)
      continuous_toFun := continuous_fan_vadd n
      continuous_invFun := continuous_fan_vadd (-n) }, funext fun q => fanProjFun_vadd n q⟩

/-- The deck transformation `fanShiftDeck n` translates by `n`. -/
theorem fanShiftDeck_apply (n : ℤ) (q : fan) : (fanShiftDeck n).1 q = fanShift n q :=
  rfl

/-- Every deck transformation of the fan over the punctured monogon is the translation by an
integer. -/
theorem exists_eq_fanShiftDeck
    (D : deckTransformations (fanProj : fan → IdealRealization monogonSide)) :
    ∃ n : ℤ, D = fanShiftDeck n := by
  obtain ⟨n, hn⟩ := fanProj_eq_iff.mp (map_deck fanProj D fanBase)
  have hcomp : (fanProj : fan → IdealRealization monogonSide) ∘ D.1 =
      (fanProj : fan → IdealRealization monogonSide) ∘ (fanShiftDeck n).1 :=
    (show (fanProj : fan → IdealRealization monogonSide) ∘ D.1 = fanProj from D.2).trans
      (show (fanProj : fan → IdealRealization monogonSide) ∘ (fanShiftDeck n).1 = fanProj from
        (fanShiftDeck n).2).symm
  exact ⟨n, Subtype.ext (Homeomorph.ext (congrFun (isCoveringMap_fanProj.eq_of_comp_eq
    D.1.continuous (fanShiftDeck n).1.continuous hcomp fanBase hn.symm)))⟩

/-- Distinct integers give distinct translations of the fan. -/
theorem fanShiftDeck_injective : Function.Injective fanShiftDeck := by
  intro m n h
  have h1 : fanBase.1.1 + (m : ℝ) = fanBase.1.1 + n :=
    congrArg (fun D : deckTransformations (fanProj : fan → IdealRealization monogonSide) =>
      (D.1 fanBase).1.1) h
  exact_mod_cast add_left_cancel h1

/-- The holonomy of the punctured monogon for a matrix `g` sends the class of the translation by
`n` to `g ^ n`. -/
theorem monogonHolonomy_deckLoopHom (g : SpecialLinearGroup (Fin 2) ℂ) (n : ℤ) :
    monogonHolonomy g (deckLoopHom fanProj fanBase (fanShiftDeck n)) = g ^ n := by
  rw [← deckClass_eq_deckLoopHom fanProj (fanShiftDeck n) (Path.refl fanBase)
    (PathConnectedSpace.somePath fanBase ((fanShiftDeck n).1 fanBase))]
  have h := monogonHolonomy_fromPath g (Path.refl fanBase)
    (PathConnectedSpace.somePath fanBase ((fanShiftDeck n).1 fanBase))
    (map_deck fanProj (fanShiftDeck n) fanBase).symm (n := -n)
    ((fanShiftDeck n).1.symm_apply_apply fanBase)
  rw [neg_neg] at h
  exact h

/-- The Möbius transformation of a matrix of the level two group, as a deck transformation of
the upper half-plane over the sphere with three punctures. -/
noncomputable def sanovDeck (γ : sanov) :
    deckTransformations (sphereProj : ℍ → IdealRealization sphereSide) :=
  ⟨Homeomorph.smul γ, funext fun z => sphereProjFun_smul γ z⟩

/-- The deck transformation `sanovDeck γ` is the Möbius transformation of `γ`. -/
theorem sanovDeck_apply (γ : sanov) (z : ℍ) : (sanovDeck γ).1 z = γ • z :=
  rfl

/-- The holonomy of the sphere with three punctures sends the class of the Möbius transformation
of a matrix of the level two group to that matrix. -/
theorem sphereHolonomy_deckLoopHom (γ : sanov) :
    sphereHolonomy (deckLoopHom sphereProj UpperHalfPlane.I (sanovDeck γ)) =
      SpecialLinearGroup.map (Int.castRingHom ℂ) (γ : SL(2, ℤ)) := by
  rw [← deckClass_eq_deckLoopHom sphereProj (sanovDeck γ) (Path.refl UpperHalfPlane.I)
    (PathConnectedSpace.somePath UpperHalfPlane.I ((sanovDeck γ).1 UpperHalfPlane.I))]
  have h := sphereHolonomy_fromPath (Path.refl UpperHalfPlane.I)
    (PathConnectedSpace.somePath UpperHalfPlane.I ((sanovDeck γ).1 UpperHalfPlane.I))
    (map_deck sphereProj (sanovDeck γ) UpperHalfPlane.I).symm (γ₀ := γ⁻¹)
    (inv_smul_smul γ UpperHalfPlane.I)
  rw [inv_inv] at h
  exact h

end Pleated

end Hyperbolic
