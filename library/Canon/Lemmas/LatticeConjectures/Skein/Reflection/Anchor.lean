import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.BandModel
import Canon.Lemmas.LatticeConjectures.Skein.Reflection.Space

/-!
# The middles of reflected edges

The homeomorphism of the cellulated spaces of curves and reflected curves carries the middle of
an edge to the middle of the same edge, with the coordinate across turned round exactly when the
edge is reflected. So the models of the middles fix which components change orientation.

## Main definitions

* `LatticeConjectures.Reflection.turnBand`: the band coordinates turned round.

## Main results

* `LatticeConjectures.Reflection.spaceHomeomorph_bandModel`: the homeomorphism in band coordinates.
-/

open CombinatorialMapB Set
open LatticeConjectures.Skein LatticeConjectures.PlaquetteCurves

noncomputable section

namespace LatticeConjectures.Reflection

universe u

/-- The band coordinates with the one across turned round when `b` holds. -/
def turnBand (b : Bool) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  bif b then (q.1, -q.2.1, q.2.2) else q

/-- Turning keeps the middle of a band. -/
theorem turnBand_mem_middleBox (b : Bool) {q : ℝ × ℝ × ℝ} (hq : q ∈ middleBox) :
    turnBand b q ∈ middleBox := by
  obtain ⟨ht, ⟨hu, hu'⟩, hz⟩ := hq
  cases b
  exacts [⟨ht, ⟨hu, hu'⟩, hz⟩, ⟨ht, ⟨neg_lt_neg hu', neg_lt.1 hu⟩, hz⟩]

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} (σ : V → Bool) {P : Type*} (L : PlaquetteCurves Γ P)
  (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d))

/-- The triangle of a reflected flag in the mouth is mirrored. -/
theorem mouthPoint_flag (δ : ℝ) : ∀ (f : L.Flag) (p : ℝ × ℝ),
    (curves σ L hσ).mouthPoint δ (flag σ L hσ f) p =
      bif σ (Γ.vert f.1.1.1) then (-(L.mouthPoint δ f p).1, (L.mouthPoint δ f p).2)
      else L.mouthPoint δ f p
  | (⟨⟨d, false, top, i⟩, hc⟩, s), p => by
    cases hd : σ (Γ.vert d)
    · rw [flag_of_false σ L hσ hd]
      rfl
    · rw [flag_of_true σ L hσ hd, cond_true, ← L.mouthPoint_otherEnd δ]
      simp only [otherEnd, joinPoint, mouthPoint, flagRim, flagArc, mixedOffset, Fin.val_cast,
        Fin.val_rev, Γ.edge_flip_apply, sidePoints, cond_false,
        show (map Γ σ).edge = Γ.edge from rfl]
  | (⟨⟨_, true, _, _⟩, h⟩, _), _ => nomatch h

/-- The band coordinates of a reflected point. -/
theorem middlePoint_flag {tail : E → D} (htail : ∀ e, Γ.edge (tail e) = e) {e : E}
    {a : L.Flag × stdSimplex ℝ (Fin 4)} (ha : L.IsEdgeMiddle e a) (δ : ℝ) :
    (curves σ L hσ).middlePoint tail δ (flag σ L hσ a.1, a.2) =
      turnBand (σ (Γ.vert (tail e))) (L.middlePoint tail δ a) := by
  have hside : σ (Γ.vert a.1.1.1.1) = σ (Γ.vert (tail e)) := by
    rcases (Γ.edge_eq_iff (tail e) a.1.1.1.1).1 ((htail e).trans ha.1.symm) with h | h
    · rw [h]
    · rw [h, hσ]
  obtain ⟨⟨⟨⟨d, c, top, i⟩, hc⟩, s⟩, t⟩ := a
  obtain rfl : c = false := hc
  simp only [middlePoint, edgeCellPoint, mouthPoint_flag, hside]
  have hdart : (flag σ L hσ (⟨⟨d, false, top, i⟩, rfl⟩, s)).1.1.1 = d := rfl
  simp only [hdart, show (map Γ σ).edge = Γ.edge from rfl]
  cases σ (Γ.vert (tail e)) <;> split_ifs <;>
    simp [turnBand, bandPoint, bodyMargin]

/-- The homeomorphism of the cellulated spaces carries the middle of an edge to that of the same
edge, turned round across when the edge is reflected. -/
theorem spaceHomeomorph_bandModel (hmid : ∀ e, ∃ top, L.mid e top ≠ 0) {tail : E → D}
    (htail : ∀ e, Γ.edge (tail e) = e) (e : E) {q : ℝ × ℝ × ℝ} (hq : q ∈ middleBox) :
    spaceHomeomorph σ L hσ (L.bandModel hmid tail e q) =
      (curves σ L hσ).bandModel hmid tail e (turnBand (σ (Γ.vert (tail e))) q) := by
  obtain ⟨a, ha, rfl⟩ := exists_middlePoint_eq hmid htail 0 e hq
  have ha' : (curves σ L hσ).IsEdgeMiddle e (flag σ L hσ a.1, a.2) := by
    obtain ⟨⟨⟨⟨d, c, top, i⟩, hc⟩, s⟩, t⟩ := a
    obtain rfl : c = false := hc
    exact ha
  rw [bandModel_middlePoint hmid htail ha, spaceHomeomorph_toCellulatedSpace,
    ← middlePoint_flag σ L hσ htail ha,
    bandModel_middlePoint (L := curves σ L hσ) hmid htail ha']

end LatticeConjectures.Reflection
