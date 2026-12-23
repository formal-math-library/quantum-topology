/-
Arcs of a link that runs along parallels, level by level.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ArcNames
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.LayerArcs
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.PictureCrossings

/-!
# Readings of pictures of parallels

A framed tangle diagram without ends is read off a plane diagram, and a drawn link runs along
parallels of the curves of this diagram.  At the parameters of the strands at a level the parallels
lie on arcs of the drawn link, and the layers join these arcs as the cables of the layers do.

## Main definitions

* `FoamCat.parallelArc`, `FoamCat.levelArcs`: the arcs on the parallels.

## Main results

* `FoamCat.IsParallelPicture.layerReads`: the arcs beside a layer.
-/

noncomputable section

open Diagram Diagram.Layered Set KhRTwo

namespace FoamCat

variable {r : ℕ} {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ ε : ℝ} {Z : Canon.DrawnDiagram}
  [Nonempty (CodeArc Z.diagram)] {z : Fin r → ℝ → ℝ} {m : Fin r → ℕ} {lev : Fin r → ℕ → ℝ}
  {G : Fin r → ℕ → Set ℝ}

/-- The arc on the parallel number `n` of the curve `i` at the parameter `θ`. -/
def parallelArc (Z : Canon.DrawnDiagram) [Nonempty (CodeArc Z.diagram)] (D : PlaneDiagram r)
    (z : Fin r → ℝ → ℝ) (lev : Fin r → ℕ → ℝ) (i : Fin r) (θ : ℝ) (n : ℕ) : CodeArc Z.diagram :=
  arcOver Z (planePoint (ribbonPoint D z i (lev i n) θ))

/-- The arcs on the parallels of the strands `w` at the parameters `θ`. -/
def levelArcs (Z : Canon.DrawnDiagram) [Nonempty (CodeArc Z.diagram)] (D : PlaneDiagram r)
    (z : Fin r → ℝ → ℝ) (m : Fin r → ℕ) (lev : Fin r → ℕ → ℝ) (w : List (TangleStrand r))
    (θ : ℕ → ℝ) : List (List (CodeArc Z.diagram)) :=
  lineArcs m w fun s n => ((w[s]?).bind Prod.fst).elim (Classical.arbitrary _) fun i =>
    parallelArc Z D z lev i (θ s) n

namespace IsParallelPicture

variable (h : IsParallelPicture Z D z ε δ m lev G) (S : StrandParameters T D δ)
include h

theorem parallelArc_add_int_mul (i : Fin r) (θ : ℝ) (n : ℕ) (k : ℤ) :
    parallelArc Z D z lev i (θ + k * (2 * Real.pi)) n = parallelArc Z D z lev i θ n := by
  rw [parallelArc, h.ribbonPoint_eq_of_sameParam (lev i n) (i' := i) (θ' := θ) ⟨rfl, k, by ring⟩]
  rfl

/-- **A parallel lies on one arc between crossings.** -/
theorem parallelArc_eq {i : Fin r} {n : ℕ} (hn : n < m i) {θ θ' : ℝ} (hle : θ ≤ θ')
    (hG : ∀ u ∈ Icc θ θ', u ∉ G i n) (hc : IsClear D δ i θ θ') :
    parallelArc Z D z lev i θ n = parallelArc Z D z lev i θ' n := by
  refine arcOver_eq_of_isPreconnected (S := ribbonPoint D z i (lev i n) '' Icc θ θ')
    (isPreconnected_Icc.image _ (contDiff_ribbonPoint (h.contDiff i) _).continuous.continuousOn)
    ?_ ?_ (mem_image_of_mem _ ⟨le_rfl, hle⟩) (mem_image_of_mem _ ⟨hle, le_rfl⟩)
  · rintro _ ⟨u, hu, rfl⟩
    exact h.mem i n hn u (hG u hu)
  · rintro _ ⟨u, hu, rfl⟩
    exact h.isSingle (h.abs_le i n hn) (hc u hu)

omit [Nonempty (CodeArc Z.diagram)] in
/-- The parameters right after a crossing. -/
theorem isClear_after {i i' : Fin r} {a b : ℝ} (hab : D.IsCrossingParam i i' a b) :
    IsClear D δ i (a + δ) (a + 3 / 2 * δ) := by
  intro u hu j a' b' hab'
  have hδ := h.grid.δ_pos
  rcases eq_or_ne a a' with rfl | hne
  · exact (le_sub_iff_add_le'.2 hu.1).trans (le_abs_self _)
  · have h1 := h.grid.separated _ _ _ _ _ _ _ hab hab' hne
    have h2 := abs_sub_le a u a'
    have h3 : |a - u| ≤ 3 / 2 * δ := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.1])]
      linarith [hu.2]
    linarith

/-- **The arcs of the parallels beside a crossing.** -/
theorem parallelArc_eq_of_isBeside {i i' : Fin r} {a b θ : ℝ} {c : Bool}
    (hab : D.IsCrossingParam i i' a b) (hθ : IsBeside D δ i a θ c) {n : ℕ} (hn : n < m i)
    (hG : if c then ∀ u ∈ Icc (a + δ) (a + 3 / 2 * δ), u ∉ G i n
      else ∀ k : ℤ, ∀ u ∈ Icc (θ + k * (2 * Real.pi)) (a - δ),
        IsClear D δ i (θ + k * (2 * Real.pi)) (a - δ) → u ∉ G i n) :
    parallelArc Z D z lev i θ n = parallelArc Z D z lev i (if c then a + δ else a - δ) n := by
  obtain ⟨k, hk⟩ := hθ
  cases c
  · obtain ⟨h1, h2⟩ := hk
    rw [← h.parallelArc_add_int_mul i θ n k]
    exact h.parallelArc_eq hn h1 (fun u hu => hG k u hu h2) h2
  · have hk' : θ = a + 3 / 2 * δ + k * (2 * Real.pi) := hk
    rw [hk', h.parallelArc_add_int_mul]
    exact (h.parallelArc_eq hn (by linarith [h.grid.δ_pos]) hG (h.isClear_after hab)).symm

/-- **The arcs beside a layer**: straight strands, cups and caps keep the arcs on the parallels, and
those at a crossing are the arcs of the parallels at the ends of the window of the crossing. -/
theorem layerReads {slot : Fin Z.diagram.numCrossings → Fin 4}
    (hslot : ∀ c, IsMeetingSlot S Z z m lev c (slot c)) {j : ℕ} {l : TangleLayer r}
    (hl : T.layers[j]? = some l) {u v : ℕ → ℝ}
    (hleft : ∀ s i up, l.1[s]? = some (some i, up) → ∀ n < m i,
      parallelArc Z D z lev i (u s) n = parallelArc Z D z lev i (v s) n)
    (hright : ∀ s i up, l.2.2[s]? = some (some i, up) → ∀ n < m i, parallelArc Z D z lev i
        (u (l.1.length + (l.2.1.dom TangleStrand.reverse PEmpty.elim).length + s)) n =
      parallelArc Z D z lev i
        (v (l.1.length + (l.2.1.cod TangleStrand.reverse PEmpty.elim).length + s)) n)
    (hcap : ∀ i up, l.2.1 = .inr (.inl (some i, up)) → ∀ n < m i,
      parallelArc Z D z lev i (u l.1.length) n = parallelArc Z D z lev i (u (l.1.length + 1)) n)
    (hcup : ∀ i up, l.2.1 = .inr (.inr (.inl (some i, up))) → ∀ n < m i,
      parallelArc Z D z lev i (v l.1.length) n = parallelArc Z D z lev i (v (l.1.length + 1)) n)
    (hcross : ∀ i up i' up' o, l.2.1 = .inr (.inr (.inr ((some i, up), (some i', up'), o))) →
      (∀ n < m i, parallelArc Z D z lev i (u l.1.length) n =
          parallelArc Z D z lev i ((S.cross j).1 - upSign up * δ) n ∧
        parallelArc Z D z lev i (v (l.1.length + 1)) n =
          parallelArc Z D z lev i ((S.cross j).1 + upSign up * δ) n) ∧
      ∀ n < m i', parallelArc Z D z lev i' (u (l.1.length + 1)) n =
          parallelArc Z D z lev i' ((S.cross j).2 - upSign up' * δ) n ∧
        parallelArc Z D z lev i' (v l.1.length) n =
          parallelArc Z D z lev i' ((S.cross j).2 + upSign up' * δ) n) :
    LayerReads Z.diagram l (levelArcs Z D z m lev (l.dom TangleStrand.reverse PEmpty.elim) u)
      (levelArcs Z D z m lev (l.cod TangleStrand.reverse PEmpty.elim) v)
      (meetingAt S Z m lev j) slot := by
  have h1 : ∀ {A B C : List (TangleStrand r)} {s : ℕ} {y : TangleStrand r}, A[s]? = some y →
      (A ++ B ++ C)[s]? = some y := fun {A B C s y} hs => by
    have := (List.getElem?_eq_some_iff.1 hs).1
    rw [List.append_assoc, List.getElem?_append_left this, hs]
  have h2 : ∀ {A B C : List (TangleStrand r)} {s : ℕ} {y : TangleStrand r}, C[s]? = some y →
      (A ++ B ++ C)[A.length + B.length + s]? = some y := fun {A B C s y} hs => by
    rw [List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left, hs]
  have h3 : ∀ {A C : List (TangleStrand r)} {a b : TangleStrand r},
      (A ++ [a, b] ++ C)[A.length]? = some a ∧ (A ++ [a, b] ++ C)[A.length + 1]? = some b := by
    intro A C a b
    simp
  refine layerReads_lineArcs (fun s y hs n hn => ?_) (fun s y hs n hn => ?_) ?_
  · rw [Layer.dom, Layer.cod, h1 hs, h1 hs]
    obtain ⟨_ | i, up⟩ := y
    · rfl
    · exact hleft s i up hs n hn
  · rw [Layer.dom, Layer.cod, h2 hs, h2 hs]
    obtain ⟨_ | i, up⟩ := y
    · rfl
    · exact hright s i up hs n hn
  · obtain ⟨p, f | ⟨_ | i, up⟩ | ⟨_ | i, up⟩ | ⟨y, y', o⟩, q⟩ := l
    · exact f.elim
    · intro n _
      simp only [Layer.dom, Piece.dom, h3]
      rfl
    · intro n hn
      simp only [Layer.dom, Piece.dom, h3]
      exact hcap i up rfl n hn
    · intro n _
      simp only [Layer.cod, Piece.cod, h3]
      rfl
    · intro n hn
      simp only [Layer.cod, Piece.cod, h3]
      exact hcup i up rfl n hn
    · obtain ⟨i, i', hi, hi', hcr, hdet, ho, -⟩ := S.crossing j _ _ _ _ _ hl
      obtain ⟨_, up⟩ := y
      obtain ⟨_, up'⟩ := y'
      obtain rfl := hi
      obtain rfl := hi'
      obtain ⟨ξ, η, hξ, hη, hc⟩ := h.exists_arcGrid hcr up up' o hdet ho
      obtain ⟨c1, c2⟩ := hcross i up i' up' o rfl
      simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, h3]
      have htrack : ∀ i up α a t, arcOver Z (planePoint (parallelTrack D z m lev i up α a t)) =
          parallelArc Z D z lev i (α + upSign up * t) (laneIndex (m i) up a) := fun _ _ _ _ _ => rfl
      simp only [htrack, mul_neg, ← sub_eq_add_neg] at hξ hη
      refine ⟨ξ, η, fun a ha => ?_, fun b hb => ?_, fun a ha b hb => ?_⟩
      · obtain ⟨e1, e2⟩ := c1 _ (laneIndex_lt up ha)
        exact ⟨(hξ a ha).1.trans e1.symm, (hξ a ha).2.trans e2.symm⟩
      · obtain ⟨e1, e2⟩ := c2 _ (laneIndex_lt up' hb)
        exact ⟨(hη b hb).1.trans e1.symm, (hη b hb).2.trans e2.symm⟩
      · obtain ⟨c, θ, θ', hθ, hθ', he, hx, -, hc⟩ := hc a ha b hb
        exact ⟨c, (h.meetingAt_eq_some_iff S).2
          ⟨p, q, _, _, o, i, i', θ, θ', hl, rfl, rfl, ha, hb, hθ, hθ', he, hx⟩,
          hc _ (hslot c j p q up up' o i i' a b θ θ' hl ha hb hθ hθ' he hx)⟩

end IsParallelPicture

end FoamCat

end
