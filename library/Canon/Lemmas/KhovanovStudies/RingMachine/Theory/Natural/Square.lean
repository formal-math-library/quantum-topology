/-
The lasagna machine over a commutative ring: square (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Natural.Square
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.SpaceTheory

/-!
# Over a commutative ring: square

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Natural.Square`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SpaceTheory.map_moved_square_along`: **The square of a path and a motion that runs with the
  time commutes.**
* `SpaceTheory.map_moved_square`: **The square of a path and a motion commutes.**
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

open LevelFamily

variable {k : Type} [CommRing k] (A : SpaceTheory k) {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {W : LevelFamily Q} {G : Motion} {D : Set ℝ}
  {hD : IsOpen D} {hA : ∀ u ∈ D, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ G.source}

/-- **The square of a path and a motion that runs with the time commutes.** -/
theorem SpaceTheory.map_moved_square_along {C : Set ℝ} (hC : Convex ℝ C) (hCD : C ⊆ D)
    (h0C : (0 : ℝ) ∈ C) (h0 : ∀ y, (0, y) ∈ G.source → G.toFun (0, y) = y) {τ : ℝ → Q}
    (hτ : W.IsTransversal τ) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrest : ∃ ε > 0, (∀ t < ε, r t = r 0) ∧ ∀ t > 1 - ε, r t = r 1) (hrC : ∀ t, r t ∈ C)
    {L M L' M' : SpaceLink} (hL : W.IsLevelLink (τ 0) L)
    (hM' : (moved W G D hD hA).IsLevelLink (r 1, τ 1) M')
    {S : Knot.LinkCobordism L.2 M.2} (hS : W.IsPathCobordism τ S)
    {S' : Knot.LinkCobordism L'.2 M'.2}
    (hS' : (moved W G D hD hA).IsPathCobordism (fun t => (r t, τ t)) S')
    {PL : Knot.LinkCobordism L.2 L'.2}
    (hPL : (moved W G D hD hA).IsPathCobordism (fun t => (ramp t * r 0, τ 0)) PL)
    {PM : Knot.LinkCobordism M.2 M'.2}
    (hPM : (moved W G D hD hA).IsPathCobordism (fun t => (ramp t * r 1, τ 1)) PM) (h : ℤ) :
    A.map S' h ∘ₗ A.map PL h = A.map PM h ∘ₗ A.map S h := by
  have hmap := congrFun (A.map_isotopic' _ _
    (isotopicB_moved_square_along hC hCD h0C h0 hτ hr hrest hrC hL hM' hS hS' hPL hPM)) h
  simp only [A.map_stack', A.map_cylinder', LinearMap.id_comp, LinearMap.comp_id] at hmap
  exact hmap

/-- **The square of a path and a motion commutes.** -/
theorem SpaceTheory.map_moved_square (h01 : Icc 0 1 ⊆ D)
    (h0 : ∀ y, (0, y) ∈ G.source → G.toFun (0, y) = y) {τ : ℝ → Q} (hτ : W.IsTransversal τ)
    {L M L' M' : SpaceLink} (hL : W.IsLevelLink (τ 0) L)
    (hM' : (moved W G D hD hA).IsLevelLink (1, τ 1) M')
    {S : Knot.LinkCobordism L.2 M.2} (hS : W.IsPathCobordism τ S)
    {S' : Knot.LinkCobordism L'.2 M'.2}
    (hS' : (moved W G D hD hA).IsPathCobordism (fun t => (1, τ t)) S')
    {PL : Knot.LinkCobordism L.2 L'.2}
    (hPL : (moved W G D hD hA).IsPathCobordism (fun t => (ramp t, τ 0)) PL)
    {PM : Knot.LinkCobordism M.2 M'.2}
    (hPM : (moved W G D hD hA).IsPathCobordism (fun t => (ramp t, τ 1)) PM) (h : ℤ) :
    A.map S' h ∘ₗ A.map PL h = A.map PM h ∘ₗ A.map S h :=
  A.map_moved_square_along (convex_Icc 0 1) h01 (left_mem_Icc.2 zero_le_one) h0 hτ contDiff_const
    ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => right_mem_Icc.2 zero_le_one) hL hM' hS
    hS' (by simpa using hPL) (by simpa using hPM) h

end KhovanovStudies.RingMachine

end
