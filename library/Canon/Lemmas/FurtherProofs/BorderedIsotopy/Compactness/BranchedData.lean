/-
The chords of a level of twisted curves where one branch value runs into the edge.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LevelData
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.BranchedChords

/-!
# A branch value at the edge of a level

Where late translated twisted curves have one simple branch value tending to a point of the edge to
which the height of one set tends, the limit carries the chords of that set, or they have split or
been interleaved.

## Main results

* `BorderedFloer.Isotopy.eq_or_weakMove_of_branched`: the chords of the limit.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis
open BorderedFloer.Strips.East (eastPoint)

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}
  {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xs : ℕ → Type} [∀ j, TopologicalSpace (Xs j)]
  [∀ j, ChartedSpace (EuclideanHalfSpace 2) (Xs j)] {x' y' : H.Generator}
  {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pms Pps Es : ∀ j, Set (Xs j)}
  {us : ∀ j, Xs j → H.Surface} {vs : ∀ j, Xs j → ℂ} {t : ℕ → Fin ρs'.length → ℝ} {M : ℕ}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {c : ℕ → ℝ}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ} {V : Set H.Surface}

/-- **One set and one branch value.**  Where one height tends to a point of the edge and one simple
branch value of late translated curves tends to it, the limit carries there the chords of that
set, a weak splitting or a weak shuffle of them. -/
theorem eq_or_weakMove_of_branched (h : IsLimitMap H J M (fun j => translate (c j) (w j)) W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V)
    (hc : ∀ j, IsTwistedCurve H.1 J x' y' ρs' (Pms j) (Pps j) (Es j) (us j) (vs j))
    (hT : ∀ j, IsTautological H.1 (Pms j) (Pps j) (us j) (vs j) (w j))
    (hcov : ∀ j, ∀ q ∈ Es j, ∃ l, vs j q = 1 + t j l * Complex.I)
    (hiff : ∀ j (l : Fin ρs'.length) d, d ∈ ρs'[(l : ℕ)] ↔
      ∃ q ∈ Es j, vs j q = 1 + t j l * Complex.I ∧ H.HasChord (us j) q d)
    (h₀ : IsSimpleCurve H J x y ρs Pm Pp E u v) (hwW : IsTautological H.1 Pm Pp u v wW)
    (hW : ∀ p ∈ closedStrip, stripForm wW p = W p) {T R : ℝ} (hR : 0 < R) {b : ℕ → ℂ}
    (hb : Tendsto b atTop (𝓝 0))
    (hone : ∀ᶠ j in atTop, 0 < (b j).im ∧
      {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint (T + c j) (b j)}.ncard + 1 = H.genus ∧
      ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im → ζ ≠ b j →
        {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint (T + c j) ζ}.ncard = H.genus)
    {l : Fin ρs'.length} (hl : Tendsto (fun j => t j l - c j) atTop (𝓝 T))
    (hnear : ∀ᶠ j in atTop, ∀ l', |t j l' - c j - T| < R → l' = l)
    {D₀ : Finset (Fin (4 * k) × Fin (4 * k))}
    (hD₀ : ∀ d, d ∈ D₀ ↔ ∃ q ∈ E, v q = 1 + T * Complex.I ∧ H.HasChord u q d) :
    D₀ = ρs'[(l : ℕ)] ∨ IsWeakSplitting ρs'[(l : ℕ)] D₀ ∨ IsWeakShuffle ρs'[(l : ℕ)] D₀ := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hone.and hnear)
  have hψ : StrictMono fun j => N₀ + j := fun _ _ h => Nat.add_lt_add_left h _
  have hgood := fun j => hN₀ (N₀ + j) (Nat.le_add_right _ _)
  have he : ∀ j q ζ, vs j q + (-c j : ℝ) * Complex.I = eastPoint T ζ ↔
      vs j q = eastPoint (T + c j) ζ := fun j q ζ => by
    simp only [East.eastPoint]
    push_cast
    constructor <;> intro e <;> linear_combination e
  refine East.exists_branched_chords (h.comp hψ) hJ hV hpV
    (fun j => (hc (N₀ + j)).translate _) (fun j => (hT (N₀ + j)).translate _) h₀ hwW hW
    (lt_min hR one_pos) (min_le_right _ _) (fun j => (hgood j).1.1) (hb.comp hψ.tendsto_atTop)
    (fun j ζ hζ hne => ?_) (fun j => ?_) (hl.comp hψ.tendsto_atTop)
    (fun j q hq hqT => ?_) (fun j d => ?_) hD₀
  · simp only [he]
    obtain ⟨hζ1, hζ2⟩ := hζ
    rw [mem_ball_zero_iff] at hζ1
    rcases (show 0 ≤ ζ.im from hζ2).lt_or_eq with hi | hi
    · exact (hgood j).1.2.2 ζ (hζ1.trans_le (min_le_left _ _)) hi hne
    · obtain ⟨_, _, _, hc⟩ := hc (N₀ + j)
      exact hc.fibre_bounds.2.1 _ (.inr (by simp [← hi]))
  · simp only [he]
    exact (hgood j).1.2.1
  · obtain ⟨l', hl'⟩ := hcov _ q hq
    have him : (vs (N₀ + j) q + (-c (N₀ + j) : ℝ) * Complex.I).im =
        t (N₀ + j) l' - c (N₀ + j) := by simp [hl', sub_eq_add_neg]
    rw [him] at hqT ⊢
    rw [(hgood j).2 l' (hqT.trans_le (min_le_left _ _))]
    rfl
  · refine (hiff (N₀ + j) l d).trans (exists_congr fun q => and_congr_right fun _ =>
      and_congr_left fun _ => ?_)
    simp only [Function.comp_apply]
    push_cast
    constructor <;> intro e <;> linear_combination e

end BorderedFloer.Isotopy

end
