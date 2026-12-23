import Canon.Lemmas.Links3.Proofs.DiscMove.AddedCrossings
import Canon.Lemmas.Links3.Proofs.DiscMove.ThreeLayers

/-!
# The strands of a drawn triangle

The sides of a triangle that is drawn over a round disc run on three arcs of the disc.  In the order
of their heights these are three layers.

## Main definitions

* `Published3.Links.DiscMove.HasStrands`.

## Main results

* `Published3.Links.DiscMove.exists_hasStrands`, `HasStrands.hasLayers`.
-/

noncomputable section

open Set Real Function
open scoped Manifold
open Canon (openRoundDisc)
open Diagram (PlaneDiagram coordPairL)

namespace Published3.Links.DiscMove

variable {n : ℕ} {ι : Type*} {E : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {A : ι → Fin n × ℝ × ℝ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {D : Canon.LinkDiagram} {V : D.Drawing L.toPeriodOne} {I : Finset (Fin D.numCrossings)}
  {S : Fin D.numCrossings × Fin 4 → Prop}
  {F : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}

/-- The side that begins at a corner belongs to the upper strand there. -/
def beginsAbove (T : D.SlidTriangle F) (k : Fin 3) : Bool := decide (((T.leave k).2 : ℕ) % 2 = 1)

/-- Whether the side that begins at the corner `k` passes over the one that begins at the
corner `l`, told from whether each side begins above. -/
def sideOver (up : Fin 3 → Bool) (k l : Fin 3) : Bool := if l = k + 1 then !up l else up k

/-- Where the sides of a triangle run on the arcs: the side that begins at the corner `k` is on the
arc `κ k`, from the parameter `w k false` to the parameter `w k true`. -/
structure HasStrands (V : D.Drawing L.toPeriodOne) (A : ι → Fin n × ℝ × ℝ) (T : D.SlidTriangle F)
    (κ : Fin 3 → ι) (w : Fin 3 → Bool → ℝ) : Prop where
  /-- The arcs are different. -/
  injective : Injective κ
  /-- Where a side begins. -/
  start : ∀ k, PassedAt V A ((T.leave k).1, beginsAbove T k) (κ k) (w k false)
  /-- Where a side ends. -/
  stop : ∀ k, PassedAt V A ((T.leave (k + 1)).1, !beginsAbove T (k + 1)) (κ k) (w k true)
  /-- The two ends of a side are different. -/
  ne : ∀ k, w k false ≠ w k true
  /-- A side begins at an outgoing slot exactly if it runs forwards. -/
  isOutgoing : ∀ k, D.isOutgoing (T.leave k) = decide (w k false < w k true)

/-- The sides of a drawn triangle run on three arcs. -/
theorem exists_hasStrands (T : D.SlidTriangle F)
    (hs : HasSides V (openRoundDisc (coordPairL c) r) I S)
    (hI : ∀ d, T.IsCorner d → d ∈ I) (hS : ∀ x, T.IsSide x → S x) (h : MeetsInArcs E c r A)
    (hr : 0 < r) (hL : E.IsProjectionOf L) : ∃ κ w, HasStrands V A T κ w := by
  have hpar : ∀ s e : Fin 4, (e = 1 ∨ e = 3) →
      decide (((s - e : Fin 4) : ℕ) % 2 = 1) = !decide ((s : ℕ) % 2 = 1) := by decide
  have hstop : ∀ k, D.visitOfSlot (D.edge (T.leave k)) =
      ((T.leave (k + 1)).1, !beginsAbove T (k + 1)) := fun k => by
    rw [T.edge_leave, visitOfSlot_eq]
    exact congrArg _ (hpar _ _ T.step_odd)
  have key : ∀ k, ∃ (κ : ι) (w : Bool → ℝ),
      PassedAt V A ((T.leave k).1, beginsAbove T k) κ (w false) ∧
        PassedAt V A ((T.leave (k + 1)).1, !beginsAbove T (k + 1)) κ (w true) ∧
          w false ≠ w true ∧ D.isOutgoing (T.leave k) = decide (w false < w true) := fun k => by
    obtain ⟨κ, u, hu⟩ := h.exists_passedAt hr hL (x := D.visitOfSlot (T.leave k))
      (hs.mem _ (hI _ ⟨k, rfl⟩))
    obtain ⟨v, hv, huv, ho⟩ := hs.exists_end h hr hL hu (hS _ (T.isSide_leave k))
      (hI _ ⟨k + 1, by rw [T.edge_leave]⟩)
    exact ⟨κ, fun b => bif b then v else u, visitOfSlot_eq D _ ▸ hu, hstop k ▸ hv, huv, ho⟩
  choose κ w hstart hend hne ho using key
  refine ⟨κ, w, fun k l hkl => ?_, hstart, hend, hne, ho⟩
  by_contra hne'
  have h₁ := hs.eq_or_eq h hr hL (hstart k) (hend k) (hkl ▸ hstart l) fun e =>
    hne k ((hstart k).eq_place h (e ▸ hend k)).2
  have h₂ := hs.eq_or_eq h hr hL (hstart k) (hend k) (hkl ▸ hend l) fun e =>
    hne k ((hstart k).eq_place h (e ▸ hend k)).2
  have h3 : ∀ k l : Fin 3, k ≠ l → ¬ (l = k ∨ l = k + 1) ∨ ¬ (l + 1 = k ∨ l + 1 = k + 1) := by
    decide
  have hinj : ∀ {i j : Fin 3} {b b' : Bool}, ((T.leave i).1, b) = ((T.leave j).1, b') → i = j :=
    fun e => T.corner_injective (Prod.mk_inj.1 e).1
  exact (h3 k l hne').elim (fun e => e (h₁.imp hinj hinj)) fun e => e (h₂.imp hinj hinj)

/-- The sides of a triangle in the order of their heights are three layers. -/
theorem HasStrands.hasLayers {T : D.SlidTriangle F} {κ : Fin 3 → ι} {w : Fin 3 → Bool → ℝ}
    (hκ : HasStrands V A T κ w) {σ : Fin 3 → Fin 3} (hσ : Injective σ)
    (hup : ∀ i j, i < j → sideOver (beginsAbove T) (σ i) (σ j) = true) :
    HasLayers V A (κ ∘ σ) fun i j => w (σ i) (decide (σ j = σ i + 1)) := by
  refine ⟨hκ.injective.comp hσ, fun i j hij => ?_⟩
  have hne : σ i ≠ σ j := hσ.ne hij.ne
  have ho := hup i j hij
  show ∃ d, PassedAt V A (d, true) (κ (σ i)) (w (σ i) (decide (σ j = σ i + 1))) ∧
    PassedAt V A (d, false) (κ (σ j)) (w (σ j) (decide (σ i = σ j + 1)))
  generalize σ i = k at hne ho
  generalize σ j = l at hne ho
  have h3 : ∀ k l : Fin 3, k ≠ l → l = k + 1 ∧ k ≠ l + 1 ∨ l ≠ k + 1 ∧ k = l + 1 := by decide
  rcases h3 k l hne with ⟨rfl, e⟩ | ⟨e, rfl⟩
  · have hb : beginsAbove T (k + 1) = false := by simpa [sideOver] using ho
    have h₁ := hκ.stop k
    have h₂ := hκ.start (k + 1)
    rw [hb] at h₁ h₂
    exact ⟨_, by simpa using h₁, by simpa [e] using h₂⟩
  · have hb : beginsAbove T (l + 1) = true := by simpa [sideOver, e] using ho
    have h₁ := hκ.stop l
    have h₂ := hκ.start (l + 1)
    rw [hb] at h₁ h₂
    exact ⟨_, by simpa [e] using h₂, by simpa using h₁⟩

end Published3.Links.DiscMove
