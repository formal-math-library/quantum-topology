/-
Orientations of families of operators which are compatible with glueing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Orientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Together

/-!
# Coherent orientations

Let manifolds with long necks be cut into two halves, and let the operators over the manifolds and
over the halves be oriented.  The orientations are compatible with glueing if the sign of a glued
operator is the product of the signs on the halves.  One more sign comes from the order of the
further unknowns and equations: those of the first half come first.

A manifold with a cylindrical end is the result of glueing itself and the whole cylinder.  So the
orientations for different limits at the end are compared with those over the cylinder.

## Main definitions

* `FurtherProofs.InstantonKnot.Orientation.IsGlued`: compatibility with glueing.
* `FurtherProofs.InstantonKnot.Orientation.IsCoherent`: the same for a manifold and the cylinder
  over one of its ends.
-/

open Filter

namespace FurtherProofs.InstantonKnot.Orientation

variable {ι : Type*} {E F Z : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, TopologicalSpace (Z i)]
  {D : ∀ i, Z i → E i →L[ℝ] F i}
  {E₁ F₁ Z₁ E₂ F₂ Z₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [TopologicalSpace Z₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [TopologicalSpace Z₂] {D₁ : Z₁ → E₁ →L[ℝ] F₁}
  {D₂ : Z₂ → E₂ →L[ℝ] F₂}

/-- The orientations `o i` come from the orientations `o₁` and `o₂` on the halves by glueing, up to
the signs `χ`: if an operator is close to one which is glued from `D₁ z₁` and `D₂ z₂` and if the
necks are long, its signs are those on the halves. -/
def IsGlued (l : Filter ι) (P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)) (χ : ι → Z₁ → Z₂ → ℤ)
    (o : ∀ i, Orientation (D i)) (o₁ : Orientation D₁) (o₂ : Orientation D₂) : Prop :=
  ∀ (z₁ : Z₁) (z₂ : Z₂) (p₁ q₁ p₂ q₂ : ℕ) (S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ))
    (S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)), corner S₁ = D₁ z₁ → corner S₂ = D₂ z₂ →
      S₁.IsInvertible → S₂.IsInvertible → ∃ ε > 0, ∀ᶠ i in l, ∀ z : Z i,
        (P i).IsSplit (D i z) ((D₁ z₁).prodMap (D₂ z₂)) ε →
          (o i).sign z ((P i).glued (D i z) (together S₁ S₂)) =
            (-1) ^ (p₁ * (p₂ + q₂)) * χ i z₁ z₂ * (o₁.sign z₁ S₁ * o₂.sign z₂ S₂)

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace Z] {D : Z → E →L[ℝ] F}

/-- The orientation `o` of the operators over a manifold is coherent with the orientation `o₀` of
those over the cylinder: operators which are followed by others far out on the end have the product
of the signs. -/
def IsCoherent (l : Filter ι) (P : ι → Pieces E F (E × E₂) (F × F₂)) (o : Orientation D)
    (o₀ : Orientation D₂) : Prop :=
  IsGlued l P (fun _ _ _ => 1) (fun _ => o) o o₀

end FurtherProofs.InstantonKnot.Orientation
