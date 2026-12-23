/-
Smooth arcs of maps of the half plane that cross the symmetries, and their directions.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MapSpace
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Slices for the symmetries

Maps of the half plane with one parameter modulo symmetries are given near each of them by a smooth
arc that crosses the symmetries.  A rule that gives a sign to each velocity that crosses them, and
that does not change under the symmetries and along arcs, orients the space of classes.

## Main definitions

* `KnotContact.HalfMap.symmetryField`: the velocities of the symmetries that fix infinity.
* `KnotContact.IsSmoothArcAt`, `KnotContact.IsCrossing`: smooth arcs and the velocities that cross
  the symmetries.
* `KnotContact.HasSlices S A`: the classes of the maps in `A` have one parameter.
* `KnotContact.IsDirection S A κ`: such a rule.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact

/-- The map as a function of a complex variable; its values off the half plane are not used. -/
def HalfMap.toComplex (u : HalfMap) (w : ℂ) : Phase :=
  u (ofComplex w)

/-- The velocity of the affine maps `z ↦ (1 + a t) z + b t` of the half plane, together with the
scaling of the covectors by `1 + c t`. -/
def HalfMap.symmetryField (u : HalfMap) (a b c : ℝ) (z : ℍ) : Phase :=
  fderiv ℝ u.toComplex z (a * z + b) + (0, c • (u z).2)

/-- Near the time `t₀` the maps `γ t` depend smoothly on the time and on the point. -/
def IsSmoothArcAt (γ : ℝ → HalfMap) (t₀ : ℝ) : Prop :=
  ∃ U ∈ 𝓝 t₀, ContDiffOn ℝ 1 (fun q : ℝ × ℂ => (γ q.1).toComplex q.2) (U ×ˢ {w | 0 < w.im})

/-- The velocity of a path of maps. -/
def arcVelocity (γ : ℝ → HalfMap) (t : ℝ) (z : ℍ) : Phase :=
  deriv (fun s => γ s z) t

/-- No combination of the velocity `V` and those of the affine maps, and of the scalings if `S`
contains some, is zero. -/
def IsCrossing (S : Subgroup ℝˣ) (u : HalfMap) (V : ℍ → Phase) : Prop :=
  ∀ a b c d : ℝ, (S = ⊥ → c = 0) → u.symmetryField a b c + d • V = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

/-- Each map in `A` lies on a smooth arc in `A` that crosses the symmetries and meets the classes of
all maps of `A` near it. The symmetries keep `A` or move it off itself, those that keep it fix
infinity, and only small ones carry maps near one of `A` to maps near it. -/
structure HasSlices (S : Subgroup ℝˣ) (A : Set HalfMap) : Prop where
  exists_arc : ∀ u ∈ A, ∃ γ : ℝ → HalfMap, γ 0 = u ∧ (∀ᶠ t in 𝓝 0, γ t ∈ A) ∧ IsSmoothArcAt γ 0 ∧
    IsCrossing S u (arcVelocity γ 0) ∧
      ∀ ε > 0, ∀ᶠ v in 𝓝[A] u, ∃ t, |t| < ε ∧ HalfMap.IsMoved S (γ t) v
  move_mem : ∀ (g : SL(2, ℝ)) (c : ℝˣ), c ∈ S → g 1 0 = 0 → ∀ u ∈ A, HalfMap.move g c u ∈ A
  apply_eq_zero : ∀ (g : SL(2, ℝ)) (c : ℝˣ), c ∈ S → ∀ u ∈ A, HalfMap.move g c u ∈ A → g 1 0 = 0
  eventually_near : ∀ u ∈ A, ∀ ε > 0, ∀ᶠ q in 𝓝[A] u ×ˢ 𝓝[A] u, ∀ (g : SL(2, ℝ)) (c : ℝˣ), c ∈ S →
    HalfMap.move g c q.1 = q.2 → ‖((g • I : ℍ) : ℂ) - Complex.I‖ < ε ∧ |(c : ℝ) - 1| < ε

/-- The rule `κ` gives a sign to the velocities that cross the symmetries at maps in `A`.  It does
not change when a symmetry acts, when velocities of symmetries are added, and along smooth arcs. -/
structure IsDirection (S : Subgroup ℝˣ) (A : Set HalfMap) (κ : HalfMap → (ℍ → Phase) → ℤ) :
    Prop where
  neg : ∀ u ∈ A, ∀ V, κ u (-V) = -κ u V
  smul_add : ∀ u ∈ A, ∀ V, ∀ r > (0 : ℝ), ∀ a b c : ℝ, (S = ⊥ → c = 0) →
    κ u (r • V + u.symmetryField a b c) = κ u V
  move : ∀ u ∈ A, ∀ V (g : SL(2, ℝ)) (c : ℝˣ), c ∈ S → HalfMap.move g c u ∈ A →
    κ (HalfMap.move g c u) (fun z => ((V (g • z)).1, (c : ℝ) • (V (g • z)).2)) = κ u V
  eq_one_or : ∀ γ t₀, IsSmoothArcAt γ t₀ → (∀ᶠ t in 𝓝 t₀, γ t ∈ A) →
    IsCrossing S (γ t₀) (arcVelocity γ t₀) →
      (κ (γ t₀) (arcVelocity γ t₀) = 1 ∨ κ (γ t₀) (arcVelocity γ t₀) = -1) ∧
        ∀ᶠ t in 𝓝 t₀, κ (γ t) (arcVelocity γ t) = κ (γ t₀) (arcVelocity γ t₀)

end KnotContact

end
