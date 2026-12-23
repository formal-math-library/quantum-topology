/-
Lenses over the boundary of a side of a based manifold.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Ordered
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SideReading

/-!
# Lenses

Let `F` be the boundary of a side `V` of a based three-manifold, and `e` a Morse function on `F` with
one minimum. The lens over `F` is a thickened copy of the part of `F` above a level of `e` near the
minimum. It lies in the collar of `F`, which is given by the flow of an ordered function, and its
complement is a side again, whose boundary is the double of that part of `F`.

## Main definitions

* `FurtherProofs.FloerNaturality.IsFold`: a fold of the line;
* `FurtherProofs.FloerNaturality.IsLensHeight`: the Morse functions on the surface;
* `FurtherProofs.FloerNaturality.IsCollared`: ordered functions which give a collar;
* `FurtherProofs.FloerNaturality.SideReading.Lens`: a lens over the boundary of a side;
* `FurtherProofs.FloerNaturality.SideReading.Lens.IsCore`: cores of the side off the lens.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A fold of the line at `1`: the identity up to `1 / 2`, symmetric about its maximum at `1`. -/
structure IsFold (a : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ a
  apply_of_le : ∀ s ≤ 1 / 2, a s = s
  apply_two_sub : ∀ s, a (2 - s) = a s
  deriv_pos : ∀ s < 1, 0 < deriv a s
  deriv_deriv_neg : deriv (deriv a) 1 < 0
  apply_one_le : a 1 ≤ 1

/-- A Morse function on a based surface with the minimum `m` below the level `-1` and all other
critical points above the level `0` of the basepoint. -/
structure IsLensHeight (F : BasedSurface) (e : F → ℝ) (m : F) : Prop where
  isMorseFunction : IsMorseFunction (𝓡 2) e
  mem_Icc : ∀ x, e x ∈ Icc (-5 / 4 : ℝ) (1 / 4)
  apply_lt : e m < -1
  apply_point : e F.point = 0
  critical : ∀ p, IsCriticalPoint (𝓡 2) e p → p ≠ m → 0 < e p ∧ ¬HasMorseIndex 2 e p 0

/-- Near its level the ordered function `f` is the time of the flow `Φ`. -/
structure IsCollared {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    (f : M → ℝ) (Z : M → E3) (Φ : ℝ → M → M) : Prop where
  isOrdered : IsOrdered f Z
  isFlowOf : IsFlowOf Φ Z
  apply_flow : ∀ x, f x = 0 → ∀ t ∈ Icc (-16 : ℝ) 16, f (Φ t x) = t
  apply_foot : ∀ x, f x ∈ Icc (-16 : ℝ) 16 → f (Φ (-f x) x) = 0

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C}

/-- A lens over the boundary of the side `V`, in the collar of an ordered function, and the side of
the points off it. -/
structure SideReading.Lens (R : SideReading S T) (V : BasedSide X) where
  /-- The ordered function. -/
  time : X.carrier → ℝ
  /-- Its field. -/
  field : X.carrier → E3
  /-- The flow of the field. -/
  flow : ℝ → X.carrier → X.carrier
  isCollared : IsCollared time field flow
  carrier_eq : V.carrier = {x | time x < 0}
  /-- The fold. -/
  fold : ℝ → ℝ
  isFold : IsFold fold
  /-- The height on the boundary. -/
  height : R.surface V → ℝ
  /-- The minimum of the height. -/
  centre : R.surface V
  isLensHeight : IsLensHeight (R.surface V) height centre
  /-- The points off the lens. -/
  side : BasedSide X
  compl_side : side.carrierᶜ = {y | ∃ x, ∃ t ∈ Icc (-4 : ℝ) 4,
    0 ≤ fold (t - height x) + height x ∧ flow t (R.incl V x) = y}

/-- A cut of the field below which there is only a core of the side `V`, off the edge of the
lens. -/
structure SideReading.Lens.IsCore {R : SideReading S T} {V : BasedSide X} (L : R.Lens V)
    (a : X.carrier → ℝ) : Prop where
  isSplitting : IsSplitting L.time L.field a
  apply_basepoint : a X.basepoint = 0
  time_neg : ∀ x, a x ≤ 0 → x ≠ X.basepoint → L.time x < 0
  le_height : ∀ x, ∀ t ∈ Icc (-4 : ℝ) 4, a (L.flow t (R.incl V x)) ≤ 0 → t ≤ L.height x + 1 / 4

end FurtherProofs.FloerNaturality

end
