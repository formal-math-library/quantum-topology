/-
The scalars of Heegaard diagrams which present a framing up to homotopy.
-/
import Canon.Lemmas.Hennings.SignOrder.PairSign
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseCode
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFan

/-!
# Scalars of loosely presented framings

A Heegaard diagram with base points presents a framing loosely when the framing has fans on both
handlebodies up to homotopy. Its scalar is read from the values of the framing on the Heegaard
surface. In this form a framing need not change while the circles of the diagram move.

The scalar is an endomorphism of the unit object. When another framing is chosen for the same
diagram it is multiplied by an automorphism which need not be a number. For integrals of odd type it
also depends on the order and on the directions of the circles. So it is multiplied by the scalar of
a sign, unless the circles are listed in their canonical sign-ordering.

## Main definitions

* `IsLooselyPresented o F h α β χ`: the framing `F` is presented by the diagram `(α, β)` up to
  homotopies on the two sides of the surface `h = 0`, with the chart `χ` around the singular point.
* `IsLooseElement P o F h α β χ w`: moreover the diagram has the scalar `w` for `F`.
-/

open CategoryTheory MonoidalCategory Set Kuperberg AdditionalLemmas.Hennings
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]

/-- The framing `F` is presented by the circles `α`, which bound discs on the side `h ≤ 0`, and `β`,
which bound discs on the side `0 ≤ h`, up to homotopies on the two sides. The chart `χ` shows the
singular point of the combing, and its unit ball is off the circles. -/
structure IsLooselyPresented (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ) {g : ℕ}
    (α β : Fin g → Circle → M) (χ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  chart : IsSurfaceChart o h χ
  off : ∀ v, ‖v‖ ≤ 1 → ∀ (i : Fin g) (z : Circle), χ v ≠ α i z ∧ χ v ≠ β i z
  lower : HasLooseFan o h (-1) α χ F
  upper : HasLooseFan o h 1 β χ F

variable [T2Space M] {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H]

/-- The framing `F` is loosely presented by the Heegaard diagram `(α, β)` on the two sides of the
surface `h = 0`, in the chart `χ`, and Kuperberg's rule gives the endomorphism `w` of the unit
object for the framed diagram, whose circles cross transversally, if they are listed in their
canonical sign-ordering. Otherwise it gives `w` times the scalar with which two integrals change
places. -/
def IsLooseElement (P : TypedIntegrals H L) (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ) {g : ℕ}
    (α β : Fin g → Circle → M) (χ : EuclideanSpace ℝ (Fin 3) → M) (w : End (𝟙_ C)) : Prop :=
  IsLooselyPresented o F h α β χ ∧
    ∃ (θl : Fin g → ℝ) (ϑl ψl : Fin g → ℝ → ℝ) (θu : Fin g → ℝ) (ϑu ψu : Fin g → ℝ → ℝ),
      IsCombed o F {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu ψu ∧
        IsReadingElement P α β θl ϑl ψl θu ϑu ψu
          (signScalar L (pairSign o {p | h p ≤ 0} {p | 0 ≤ h p} α β) * w)

end FurtherProofs.KuperbergFramed
