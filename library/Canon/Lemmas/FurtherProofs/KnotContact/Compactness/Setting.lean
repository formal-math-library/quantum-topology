/-
The setting of compactness for holomorphic discs with boundary on a conical Lagrangian, and the
buildings to which sequences of discs converge.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Target

/-!
# Clusters and buildings

A disc is a curve on the half plane without finitely many real points, which tends to cylinders at
these points and at infinity.  A cluster is a sequence of curves between one large half circle and
some small ones, near cylinders at each of them; discs are clusters, and so are the parts of a
sequence of discs that shrink to a point in the limit.  A cluster that converges to a building is
either near one cylinder, or converges after a change of coordinates to a disc, off small half
discs at the negative ends of that disc, where it is again a cluster that converges to a building.

## Main definitions

* `KnotContact.Compactness.IsSetting`: the hypotheses on targets, boundary and cylinders.
* `KnotContact.Compactness.HasCylinderEnds`: discs with cylinders at their ends.
* `KnotContact.Compactness.IsCluster`: sequences of curves between half circles.
* `KnotContact.Compactness.IsDiscLimit`, `KnotContact.Compactness.IsBuilding`: clusters that
  converge to a disc off small half discs, and clusters that converge to a building.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*}

/-- Curves on the half plane without the origin, with the actions of their half circles. -/
structure Cylinders (ι : Type*) where
  /-- The curves. -/
  map : ι → ℂ → Phase
  /-- The actions. -/
  action : ι → ℝ

/-- A curve for the target `T` whose points have distance at most `R` from the origin of
three-space. -/
structure IsBoundedCurve (T : Target) (L : Set Phase) (R : ℝ) (S D : Set ℂ) (u : ℂ → Phase) : Prop
    extends IsCurve T.acs L S D u where
  norm_le : ∀ z ∈ D ∩ S, ‖(u z).1‖ ≤ R

/-- Between the half circles of radius `r` and `r'` about the real point `x` the map `u` is within
`η` of one translate of `V`. -/
def IsNearTranslate (V : ℂ → Phase) (η : ℝ) (u : ℂ → Phase) (x r r' : ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ z ∈ upperHalf, r ≤ ‖z - x‖ → ‖z - x‖ ≤ r' →
    relDist (u z) (scaleFibre s (V (z - x))) ≤ η

/-- The setting of compactness: a family of targets, a conical Lagrangian and finitely many
cylinders.  Bounded curves without energy are constant on the plane and on the half plane, and
constant or a cylinder on the half plane without the origin; and a curve that is near translates
of a cylinder on short pieces is near one translate. -/
structure IsSetting (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) : Prop where
  isFamily : IsFamily 𝒯
  isLagrangianCone : IsLagrangianCone L
  finite : Finite ι
  action_ne_zero : ∀ i, V.action i ≠ 0
  isBoundedCurve : ∀ i, ∃ T ∈ 𝒯, IsBoundedCurve T L R upperHalf {0}ᶜ (V.map i) ∧
    ∀ r > 0, T.halfAction (V.map i) 0 r = V.action i
  map_mul : ∀ i, ∃ κ : ℝ, ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
    V.map i (a * z) = scaleFibre (a ^ κ) (V.map i z)
  eq_of_translate : ∀ i j (s : ℝ), 0 < s → V.action i = V.action j →
    (∀ z ∈ upperHalf, z ≠ 0 → V.map i z = scaleFibre s (V.map j z)) → i = j
  exists_eq : ∀ T ∈ 𝒯, ∀ S : Set ℂ, S = univ ∨ S = upperHalf → ∀ u,
    IsBoundedCurve T L R S univ u → (∀ z ∈ S, T.density S u z = 0) → ∃ y, ∀ z ∈ S, u z = y
  exists_eq_or : ∀ T ∈ 𝒯, ∀ u, IsBoundedCurve T L R upperHalf {0}ᶜ u →
    (∀ z ∈ upperHalf, z ≠ 0 → T.density upperHalf u z = 0) →
    (∃ y, ∀ z ∈ upperHalf, z ≠ 0 → u z = y) ∨ ∃ i, T.halfAction u 0 1 = V.action i ∧
      ∃ s : ℝ, 0 < s ∧ ∀ z ∈ upperHalf, z ≠ 0 → u z = scaleFibre s (V.map i z)
  stiff : ∀ i, ∀ η > 0, ∃ η' > 0, ∀ T ∈ 𝒯, ∀ (u : ℂ → Phase) (x r r' : ℝ), 0 < r → 2 * r ≤ r' →
    IsBoundedCurve T L R upperHalf {z | r / 2 < ‖z - x‖ ∧ ‖z - x‖ < 2 * r'} u →
    (∀ t, r ≤ t → 2 * t ≤ r' → IsNearTranslate (V.map i) η' u x t (2 * t)) →
      IsNearTranslate (V.map i) η u x r r'

/-- A disc for the target `T` in the setting: a bounded curve on the half plane without the points
of `Z`, which tends to a translate of the cylinder `c` at infinity and of `e a` at the point `a` of
`Z`. -/
structure HasCylinderEnds (T : Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) (Z : Finset ℝ)
    (c : ι) (e : ℝ → ι) (w : ℂ → Phase) : Prop
    extends IsBoundedCurve T L R upperHalf {z | ∀ a ∈ Z, z ≠ (a : ℂ)} w where
  top : ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (w z) (scaleFibre s (V.map c z)))
    (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)
  top_action : Tendsto (T.halfAction w 0) atTop (𝓝 (V.action c))
  ends : ∀ a ∈ Z, ∃ s : ℝ, 0 < s ∧ Tendsto
    (fun z => relDist (w z) (scaleFibre s (V.map (e a) (z - a)))) (𝓝[upperHalf \ {(a : ℂ)}] a)
    (𝓝 0)
  ends_action : ∀ a ∈ Z, Tendsto (T.halfAction w a) (𝓝[>] 0) (𝓝 (V.action (e a)))

/-- A sequence of bounded curves `u n` between the half circle of radius `ρ n` about `x n` and the
half circles of radius `r n i` about `p n i`, which are small compared with it and with their
distances.  For large `n` the curve is near the cylinder `c` at the first, and near the cylinders
`e i` at the others, also on half circles whose radius differs by a bounded factor. -/
structure IsCluster (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) {κ : Type}
    (T : ℕ → Target) (u : ℕ → ℂ → Phase) (x ρ : ℕ → ℝ) (c : ι) (p r : ℕ → κ → ℝ) (e : κ → ι) :
    Prop where
  mem : ∀ n, T n ∈ 𝒯
  radius_pos : ∀ n, 0 < ρ n
  size_pos : ∀ n i, 0 < r n i
  inside : ∀ i, ∀ Λ : ℝ, ∀ᶠ n in atTop, Λ * (|p n i - x n| + r n i) ≤ ρ n
  apart : ∀ i j, i ≠ j → ∀ Λ : ℝ, ∀ᶠ n in atTop, Λ * (r n i + r n j) ≤ |p n i - p n j|
  isBoundedCurve : ∀ Λ ≥ 1, ∀ᶠ n in atTop, IsBoundedCurve (T n) L R upperHalf
    (ball (x n : ℂ) (Λ * ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i / Λ)) (u n)
  top : ∀ Λ ≥ 1, ∀ η > 0, ∀ᶠ n in atTop,
    IsNearTranslate (V.map c) η (u n) (x n) (ρ n / Λ) (Λ * ρ n)
  top_action : ∀ t > 0,
    Tendsto (fun n => (T n).halfAction (u n) (x n) (t * ρ n)) atTop (𝓝 (V.action c))
  ends : ∀ i, ∀ Λ ≥ 1, ∀ η > 0, ∀ᶠ n in atTop,
    IsNearTranslate (V.map (e i)) η (u n) (p n i) (r n i / Λ) (Λ * r n i)
  ends_action : ∀ i, ∀ t > 0,
    Tendsto (fun n => (T n).halfAction (u n) (p n i) (t * r n i)) atTop (𝓝 (V.action (e i)))

/-- In affine coordinates and up to translations, given by `y n`, `σ n` and `s n`, the curves `u n`
converge to the disc `w` for the target `T'`, uniformly in the half disc of radius `ρ n` about `x n`
and off half discs of radius `t n`, which tends to zero, about the points of `Z`.  The half disc of
radius `ρ n` grows in these coordinates, and `w` is no cylinder. -/
structure IsDiscLimit (L : Set Phase) (R : ℝ) (V : Cylinders ι) (T : ℕ → Target)
    (u : ℕ → ℂ → Phase) (x ρ : ℕ → ℝ) (c : ι) (y σ s t : ℕ → ℝ) (T' : Target) (Z : Finset ℝ)
    (e : ℝ → ι) (w : ℂ → Phase) : Prop where
  scale_pos : ∀ n, 0 < σ n ∧ 0 < s n
  inside : ∀ Λ : ℝ, ∀ᶠ n in atTop, Λ * (|y n - x n| + σ n) ≤ ρ n
  hasCylinderEnds : HasCylinderEnds T' L R V Z c e w
  density_ne_zero : Z.card = 1 →
    ∃ z ∈ upperHalf, (∀ a ∈ Z, z ≠ (a : ℂ)) ∧ T'.density upperHalf w z ≠ 0
  tendsto_target : TendstoTarget (fun n => (T n).scale (s n)⁻¹) T'
  tendsto_radius : Tendsto t atTop (𝓝 0)
  near : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf, ‖y n + σ n * z - x n‖ ≤ ρ n →
    (∀ a ∈ Z, t n ≤ ‖z - a‖) → relDist (scaleFibre (s n) (u n (y n + σ n * z))) (w z) ≤ η

/-- A cluster converges to a building: it has one small half circle and is near one translate of
one cylinder; or it converges to a disc in the sense of `IsDiscLimit`, and in the small half discs
about the points of `Z` it is again a cluster that converges to a building.  The cylinder there has
positive action, unless a small end of negative action lies there. -/
inductive IsBuilding (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) :
    {κ : Type} → (ℕ → Target) → (ℕ → ℂ → Phase) → (ℕ → ℝ) → (ℕ → ℝ) → ι → (ℕ → κ → ℝ) →
      (ℕ → κ → ℝ) → (κ → ι) → Prop
  | cylinder {κ : Type} {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι}
      {p r : ℕ → κ → ℝ} {e : κ → ι} (isCluster : IsCluster 𝒯 L R V T u x ρ c p r e) (i : κ)
      (eq : ∀ j, j = i) (end_eq : e i = c)
      (near : ∀ η > 0, ∀ᶠ n in atTop, IsNearTranslate (V.map c) η (u n) (p n i) (r n i) (ρ n)) :
      IsBuilding 𝒯 L R V T u x ρ c p r e
  | disc {κ : Type} {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι}
      {p r : ℕ → κ → ℝ} {e : κ → ι} (isCluster : IsCluster 𝒯 L R V T u x ρ c p r e)
      {y σ s t : ℕ → ℝ} {T' : Target} (mem : T' ∈ 𝒯) {Z : Finset ℝ} {e' : ℝ → ι} {w : ℂ → Phase}
      (isDiscLimit : IsDiscLimit L R V T u x ρ c y σ s t T' Z e' w) (f : κ → ℝ)
      (mem_points : ∀ i, f i ∈ Z)
      (pos : ∀ a ∈ Z, 0 < V.action (e' a) ∨ ∃ i, f i = a ∧ V.action (e i) < 0)
      (ends : ∀ a ∈ Z, IsBuilding 𝒯 L R V (κ := {i // f i = a}) (fun n => (T n).scale (s n)⁻¹)
        (fun n z => scaleFibre (s n) (u n (y n + σ n * z))) (fun _ => a) t (e' a)
        (fun n i => (p n i - y n) / σ n) (fun n i => r n i / σ n) (fun i => e i)) :
      IsBuilding 𝒯 L R V T u x ρ c p r e

end KnotContact.Compactness
