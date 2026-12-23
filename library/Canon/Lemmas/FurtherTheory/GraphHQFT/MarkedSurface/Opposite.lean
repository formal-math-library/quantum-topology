/-
The opposite of a coloured surface.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Surface

/-!
# Opposite coloured surfaces

Reversing the orientation of the surface and the signs of all marked points leaves the loop around a
marked point that belongs to a track unchanged, so the colours of a colouring keep their degrees.

## Main definitions

* `ColouredSurface.opposite`: the opposite of a coloured surface.

## Main results

* `MarkedSurface.isMeridian_opposite`: the loops around the marked points are the same.
* `ColouredSurface.opposite_opposite`: the opposite of the opposite surface is the surface.
-/

open CategoryTheory TensorCat HQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The **opposite** marked surface: the orientation and the signs are reversed. -/
@[reducible] def MarkedSurface.opposite (M : MarkedSurface X x) : MarkedSurface X x :=
  { M with
    orientation := M.orientation.reverse
    sign := fun a => !M.sign a }

/-- The loops around the marked points that belong to the tracks are those of the opposite
surface. -/
theorem MarkedSurface.isMeridian_opposite {M : MarkedSurface X x} {p : M.Point} {a : M.marks}
    (γ : M.Arrival p a) (μ : M.Loop p) :
    Arrival.IsMeridian (M := M.opposite) (p := p) (a := a) γ μ ↔ γ.IsMeridian μ := by
  have e : (if !M.sign a then -1 else 1) * ((M.orientation.reverse.sign a : ℤ) : ℝ) =
      (if M.sign a then -1 else 1) * ((M.orientation.sign a : ℤ) : ℝ) := by
    cases M.sign a <;> simp [ManifoldOrientation.reverse]
  refine Filter.eventually_congr (.of_forall fun t => exists₃_congr fun q δ c =>
    and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun s => ?_)
  rw [← e]

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- The **opposite** coloured surface: the orientation and the signs are reversed, the colours of
the tracks are kept. -/
def ColouredSurface.opposite (M : ColouredSurface S φ) : ColouredSurface S φ where
  toMarkedSurface := M.toMarkedSurface.opposite
  colour := M.colour
  colour_mem γ μ h := M.colour_mem γ μ
    ((MarkedSurface.isMeridian_opposite (M := M.toMarkedSurface) γ μ).1 h)
  iso := M.iso
  iso_refl := M.iso_refl
  iso_trans := M.iso_trans

/-- The opposite of the opposite surface is the surface. -/
theorem ColouredSurface.opposite_opposite (M : ColouredSurface S φ) : M.opposite.opposite = M := by
  have key : ∀ (o : ManifoldOrientation (𝓡 2) M.M) (s : M.marks → Bool) (_ : o = M.orientation)
      (_ : s = M.sign) (h), { M with orientation := o, sign := s, colour_mem := h } = M := by
    rintro _ _ rfl rfl _
    rfl
  have hr : ∀ o : ManifoldOrientation (𝓡 2) M.M, o.reverse.reverse = o := fun ⟨s, h⟩ => by
    simp [ManifoldOrientation.reverse]
  exact key _ _ (hr _) (funext fun a => Bool.not_not _) _

end FurtherTheory.GraphHQFT

end
