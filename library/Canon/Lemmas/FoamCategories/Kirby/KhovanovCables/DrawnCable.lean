/-
The projections of the cables along ribbon tubes.
-/
import Canon.Lemmas.Diagram.CableFamilyLink
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.PlacedCable
import Canon.Lemmas.Knot.RibbonTube

/-!
# Cables along ribbon tubes, drawn

Curves along a narrow ribbon tube at real places of its discs have a regular projection, whatever
their number and their places: they are parallels of the diagram of the link, at levels below the
width of the tube.

## Main results

* `Knot.Tube.IsRibbon.exists_isProjectionOf`: the projection.
* `Knot.Tube.IsRibbon.exists_isProjectionOf_placedCable`: that of a cable.
-/

open scoped Manifold
open Diagram FoamCat.KirbyColour
open Lasagna.CableBraid.Winding (tubeOffset)

noncomputable section

namespace Knot.Tube.IsRibbon

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Tube L} {ε : ℝ}
  {D : PlaneDiagram n} {ε₀ δ : ℝ}

/-- **Curves along a narrow ribbon tube have a regular projection**, made of parallels of the
diagram of the link. -/
theorem exists_isProjectionOf (hT : T.IsRibbon ε) (hD : D.IsProjectionOf L)
    (hgrid : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) (hε : 2 * ε ≤ ε₀) {N : ℕ}
    {own : Fin N → Fin n} {dir : Fin N → Bool} {x : Fin N → ℝ}
    (hx : ∀ a b, own a = own b → x a = x b → a = b) (C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) N)
    (hC : ∀ a t, C a t = T (own a) (PlaneDiagram.flipParam (dir a) t, (x a : ℂ))) :
    ∃ E : PlaneDiagram N, E.IsProjectionOf C ∧ ∀ a t,
      E a t = Diagram.parallel (D (own a)) (-(ε * Real.arctan (x a)))
        (PlaneDiagram.flipParam (dir a) t) := by
  have hlev : ∀ a, |-(ε * Real.arctan (x a))| ≤ ε₀ := fun a => by
    rw [abs_neg, abs_mul, abs_of_pos hT.1, mul_comm]
    refine (mul_le_mul_of_nonneg_right (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le,
      (Real.arctan_lt_pi_div_two _).le⟩) hT.1.le).trans (le_trans ?_ hε)
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) hT.1.le
  obtain ⟨E, hE, -, hproj⟩ := hD.exists_familyDiagram hgrid hlev (fun a b hab h => by
    refine hx a b hab (Real.arctan_injective (mul_left_cancel₀ hT.1.ne' (neg_injective h))))
    (C := C.reorient dir) fun a t => by
      show C a (Link.flip (dir a) t) = _
      rw [hC, show PlaneDiagram.flipParam (dir a) (Link.flip (dir a) t) = t from
        PlaneDiagram.flipParam_involutive _ t, hT.2]
      simp [besidePoint, tubeOffset, sub_eq_add_neg]
  refine ⟨E.reorient dir, ?_, fun a t => hE a _⟩
  have h := hproj.reorient dir
  rwa [show (C.reorient dir).reorient dir = C from Link.ext fun a t =>
    congrArg (C a) (PlaneDiagram.flipParam_involutive (dir a) t)] at h

/-- **The cables along a narrow ribbon tube have a regular projection.** -/
theorem exists_isProjectionOf_placedCable (hT : T.IsRibbon ε) (hD : D.IsProjectionOf L)
    (hgrid : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) (hε : 2 * ε ≤ ε₀) {m : Fin n → ℕ}
    {x : Parallel m → ℝ} (hx : ArePlaces x) :
    ∃ E, PlaneDiagram.IsProjectionOf E (placedCable T hx) := by
  let ψ := (Fintype.equivFin (Parallel m)).symm
  obtain ⟨E, hE, -⟩ := hT.exists_isProjectionOf hD hgrid hε (own := fun a => (ψ a).1)
    (dir := fun a => decide (Odd (ψ a).2.val)) (x := fun a => x (ψ a))
    (fun a b hab h => ψ.injective (hx.eq_of_eq hab h)) (placedCable T hx) fun a t => by
      show T (ψ a).1 (parallelSign (ψ a).2 * t, (x (ψ a) : ℂ)) = _
      rcases Nat.even_or_odd (ψ a).2.val with h | h
      · simp [parallelSign, h.neg_one_pow, PlaneDiagram.flipParam, Nat.not_odd_iff_even.2 h]
      · simp [parallelSign, h.neg_one_pow, PlaneDiagram.flipParam, h]
  exact ⟨E, hE⟩

end Knot.Tube.IsRibbon

end
