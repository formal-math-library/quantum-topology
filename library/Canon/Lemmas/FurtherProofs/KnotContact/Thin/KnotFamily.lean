/-
Thin knots along all words in blocks, with the choices that give their differentials.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.Words
import Canon.Lemmas.KnotContact.StandardRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Convergence
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Rotation
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Covectors
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Chord

/-!
# Thin knots along all words

The thin knots of all words with a given number of blocks are counted with one almost complex
structure near that of the quadric, and with choices that agree where the knots agree.  The discs of
a chord are flat or make half a turn round the axis.

## Main definitions

* `KnotContact.Thin.modelStructure`: the structure of the quadric, made standard far away.
* `KnotContact.Thin.KnotFamily n M q`: knots for all words, with their choices.
* `KnotContact.Thin.KnotFamily.IsThin`: they are thin, and the choices fit.
* `KnotContact.Thin.KnotFamily.IsCapping`: capping operators for all knots.
* `KnotContact.Thin.KnotFamily.IsDifferential`, `KnotContact.Thin.KnotFamily.IsApproximation`: the
  parts of the differentials, for one structure and for structures that tend to the model.
-/

open ComplementaryLemmas (lineWord)
open Filter Set

noncomputable section

namespace KnotContact.Thin

variable {n M q : ℕ}

/-- The structure of the quadric over the ball of radius `2`, and the standard one far away. -/
def modelStructure : Phase → Phase →L[ℝ] Phase :=
  quadricStructure fun q => Real.smoothTransition (5 - ‖q‖ ^ 2)

/-- Knots for all words in `M` blocks of `q` steps on `n` strands, with names of their chords and
with framed paths. -/
structure KnotFamily (n M q : ℕ) where
  /-- The knots. -/
  knot : Blocks n → SpaceKnot
  /-- The names of the chords. -/
  name (β : Blocks n) : SlicedChord n (M * q) → ReebChord (knot β)
  /-- A point off each knot. -/
  base : Blocks n → Space
  /-- Coordinates along the knots. -/
  coordinates (β : Blocks n) : LinkCoordinates (knot β) (base β)
  /-- The framed paths. -/
  path (β : Blocks n) (c : ReebChord (knot β)) : FramedPath (knot β) (coordinates β).normal c

namespace KnotFamily

variable (T : KnotFamily n M q)

/-- The knots follow the strands of their words with the phase `δ` and with waves of the depth `b`,
near the unit circle for small `ε`.  They are cut on the strand `0` in the step `1`. -/
structure IsThin (δ b ε : ℝ) : Prop where
  /-- There are strands. -/
  pos : 0 < n
  /-- The strands have slices. -/
  isSliced : ∀ β : Blocks n, β.IsClosed M → IsSliced (M * q) (β.slot M)
    (ripple (M * q) b (b ^ 2) (β.radius δ)) (ripple (M * q) b 0 (β.height δ))
  /-- The knots follow them. -/
  knot_eq : ∀ β : Blocks n, β.IsClosed M → ∀ a, T.knot β 0 a =
    point (ripple (M * q) b (b ^ 2) (β.radius δ)) (ripple (M * q) b 0 (β.height δ)) ε ⟨0, pos⟩
      (n * a)
  /-- The names are those of the slices. -/
  isNaming : ∀ β : Blocks n, β.IsClosed M → IsNaming (ripple (M * q) b (b ^ 2) (β.radius δ))
    (ripple (M * q) b 0 (β.height δ)) ε (β.strandAt q) (T.name β)
  /-- The points are near, too. -/
  norm_base_le : ∀ β : Blocks n, β.IsClosed M → ‖T.base β‖ ≤ 2
  /-- The framed paths are those of the cut knot. -/
  isCutFraming : ∀ β : Blocks n, β.IsClosed M → ∃ (Θ : (Fin 3 → ℝ) → ℝ) (γ : ℝ × ℝ → ℝ),
    Continuous Θ ∧ (∀ v, HasAngle (n * v 0) (Θ v)
      (torusPoint (T.knot β) (T.coordinates β).normal (v 0) (v 1)).2) ∧
    (∀ v A, Θ (v + turns A) = Θ v + 2 * Real.pi * (β.loopClass 1 * A 0 - A 1)) ∧
    (T.coordinates β).IsFibreAngle (β.loopClass 2) γ ∧
    IsCutFraming (9 * Real.pi / (4 * (M * q : ℕ))) Θ γ fun x =>
      (T.path β (T.name β x)).framedChord (T.coordinates β)

/-- The operators `cap` are capping operators for the structure `J`, the same for common chords of
two knots if the knots agree near their ends. -/
structure IsCapping (cap : ∀ β, ReebChord (T.knot β) → EndOperator)
    (J : Phase → Phase →L[ℝ] Phase) : Prop where
  exists_eq : ∀ β, β.IsClosed M → ∀ c, ∃ C : FramedCapping J c, C.toEndOperator = cap β c
  carry : ∀ β β', β.IsClosed M → β'.IsClosed M → ∀ (U : Set Space)
    (h : AgreesOver U (T.knot β) (T.knot β')) (c : ReebChord (T.knot β)) (hc : c.IsOver U),
    cap β' (c.carry h hc) = cap β c

/-- The rigid discs with the property `P` and the chord `x` at infinity sum up to `a`, in the names
of the chords. -/
def IsPart (cap : ∀ β, ReebChord (T.knot β) → EndOperator) (J : Phase → Phase →L[ℝ] Phase)
    (β : Blocks n) (P : ConeDisc (T.knot β) J → Prop) (x : SlicedChord n (M * q))
    (a : FreeAlgebra Coefficient (SlicedChord n (M * q))) : Prop :=
  ∃ C : ∀ c : ReebChord (T.knot β), FramedCapping J c, (∀ c, (C c).toEndOperator = cap β c) ∧
    IsSumOverClasses (fun D : ConeDisc (T.knot β) J =>
        (D.positive = T.name β x ∧ D.IsRigid) ∧ P D) ConeDisc.IsSame
      (fun D σ m => D.HasFramedSign C σ ∧
        D.HasFramedWeight (T.coordinates β).isSeifertNormal (T.path β) m)
      lineWord (NgDGA.rename Coefficient (T.name β) a)

/-- The discs for the structure `J` give the parts `flat` and `half` of the differentials. -/
structure IsDifferential (cap : ∀ β, ReebChord (T.knot β) → EndOperator)
    (J : Phase → Phase →L[ℝ] Phase)
    (flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q)))
    (half : Blocks n → ℤˣ → SlicedChord n (M * q) →
      FreeAlgebra Coefficient (SlicedChord n (M * q))) : Prop where
  isRegular : ∀ β, β.IsClosed M → IsStandardRegular (T.knot β) J
  flat : ∀ β, β.IsClosed M → ∀ x, T.IsPart cap J β (fun D => D.RotatesBy 0) x (flat β x)
  half : ∀ β, β.IsClosed M → ∀ (σ : ℤˣ) x,
    T.IsPart cap J β (fun D => D.RotatesBy ((σ : ℤ) * Real.pi)) x (half β σ x)

/-- The structures `J` tend to the model, with the parts `flat` and `half` of the differentials. -/
structure IsApproximation (cap : ∀ β, ReebChord (T.knot β) → EndOperator)
    (J : ℕ → Phase → Phase →L[ℝ] Phase)
    (flat : ℕ → Blocks n → SlicedChord n (M * q) →
      FreeAlgebra Coefficient (SlicedChord n (M * q)))
    (half : ℕ → Blocks n → ℤˣ → SlicedChord n (M * q) →
      FreeAlgebra Coefficient (SlicedChord n (M * q))) : Prop where
  tendsto : StructureTendsto 3 J modelStructure
  isDifferential : ∀ j, T.IsDifferential cap (J j) (flat j) (half j)

end KnotFamily

end KnotContact.Thin

end
