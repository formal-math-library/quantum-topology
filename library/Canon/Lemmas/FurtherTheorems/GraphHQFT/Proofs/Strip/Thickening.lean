/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutOpen
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph
import Mathlib.Dynamics.Flow

/-!
# Slits that are closed by a flow

Slits in a space are thickened by blocks, and a flow leads out of the blocks.  The space outside the
blocks is the space cut open along the slits: its points near the blocks are moved along the lines
of the flow and on to the slits, on straight lines in the half-planes across them.

## Main definitions

* `FieldTheoryResults.CutOpen.Thickening`: slits with a thickening and a flow.
* `FieldTheoryResults.CutOpen.Thickening.press`: the motion of the points outside the blocks.
* `FieldTheoryResults.CutOpen.Thickening.close`: the map that closes the slits.

## Main results

* `FieldTheoryResults.CutOpen.Thickening.isClosing_close`: it closes them.
* `FieldTheoryResults.CutOpen.Thickening.press_notMem`: points do not meet a graph in the slits on their way.
-/

open Set Function Filter Topology
open FieldTheoryResults.SurgeryHQFT (box)
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.CutOpen

section Chord

/-- The side of a slit in the half-plane across it: up the edge of the half-rectangle
`[0, 1] × [-1, 1]` from the back `(0, -1)` to the front `(0, 1)`. -/
def edge (ζ : ℝ) : ℝ × ℝ :=
  (min 1 (2 - 2 * |ζ|), max (-1) (min 1 (2 * ζ)))

/-- The point at the distance `v` on the line from a point of the edge to the slit. -/
def chord (ζ v : ℝ) : ℝ × ℝ :=
  ((edge ζ).1 - v, (edge ζ).2 * (1 - v / 2))

variable {ζ ζ' v v' : ℝ}

theorem edge_of_le (h : |ζ| ≤ 1 / 2) : edge ζ = (1, 2 * ζ) := by
  have := abs_le.1 h
  rw [edge, min_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]

theorem edge_of_ge (h : 1 / 2 ≤ ζ) : edge ζ = (2 - 2 * ζ, 1) := by
  rw [edge, abs_of_nonneg (by linarith), min_eq_right (by linarith), min_eq_left (by linarith),
    max_eq_right (by linarith)]

theorem edge_of_le_neg (h : ζ ≤ -(1 / 2)) : edge ζ = (2 + 2 * ζ, -1) := by
  rw [edge, abs_of_nonpos (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
    max_eq_left (by linarith)]
  ring_nf

theorem edge_cases (ζ : ℝ) : (|ζ| ≤ 1 / 2 ∧ edge ζ = (1, 2 * ζ)) ∨
    (1 / 2 ≤ ζ ∧ edge ζ = (2 - 2 * ζ, 1)) ∨ (ζ ≤ -(1 / 2) ∧ edge ζ = (2 + 2 * ζ, -1)) := by
  rcases le_total |ζ| (1 / 2) with h | h
  · exact Or.inl ⟨h, edge_of_le h⟩
  · rcases le_abs.1 h with h | h
    · exact Or.inr (Or.inl ⟨h, edge_of_ge h⟩)
    · exact Or.inr (Or.inr ⟨by linarith, edge_of_le_neg (by linarith)⟩)

theorem edge_mem (h : ζ ∈ Icc (-1 : ℝ) 1) : edge ζ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := h
  rcases edge_cases ζ with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
  · have := abs_le.1 h
    exact ⟨by norm_num, by dsimp only; linarith, by dsimp only; linarith⟩
  · exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, by norm_num⟩
  · exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, by norm_num⟩

theorem edge_eq_one_or (ζ : ℝ) : (edge ζ).1 = 1 ∨ |(edge ζ).2| = 1 := by
  rcases edge_cases ζ with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> simp [e]

theorem exists_edge_eq {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (h : p.1 = 1 ∨ |p.2| = 1) : ∃ ζ ∈ Icc (-1 : ℝ) 1, edge ζ = p := by
  obtain ⟨y, z⟩ := p
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hp
  simp only at h h₀ h₁ h₂ h₃
  rcases h with rfl | h
  · have hz : |z / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨z / 2, ⟨by linarith, by linarith⟩, by rw [edge_of_le hz]; ring_nf⟩
  · rcases (abs_eq zero_le_one).1 h with rfl | rfl
    · exact ⟨1 - y / 2, ⟨by linarith, by linarith⟩, by rw [edge_of_ge (by linarith)]; ring_nf⟩
    · exact ⟨y / 2 - 1, ⟨by linarith, by linarith⟩, by rw [edge_of_le_neg (by linarith)]; ring_nf⟩

/-- The line from a point of the edge ends on the slit. -/
theorem chord_end (ζ : ℝ) : chord ζ (edge ζ).1 = (0, ζ) := by
  rcases edge_cases ζ with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [chord, e] <;> ext <;> simp <;> ring

theorem chord_mem (h : ζ ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc 0 (edge ζ).1) :
    chord ζ v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := edge_mem h
  obtain ⟨h₄, h₅⟩ := hv
  refine ⟨⟨by simpa [chord] using h₅, by dsimp only [chord]; linarith⟩, ?_, ?_⟩ <;>
    dsimp only [chord] <;> nlinarith

/-- Different lines do not meet. -/
theorem chord_injective (h : ζ ∈ Icc (-1 : ℝ) 1) (h' : ζ' ∈ Icc (-1 : ℝ) 1)
    (hv : v ∈ Icc 0 (edge ζ).1) (hv' : v' ∈ Icc 0 (edge ζ').1) (he : chord ζ v = chord ζ' v') :
    ζ = ζ' ∧ v = v' := by
  have h₁ := hv.2.trans (edge_mem h).1.2
  have h₁' := hv'.2.trans (edge_mem h').1.2
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 he
  simp only [chord] at h₂ h₃
  have key : ∀ {ζ ζ' v v' : ℝ}, |ζ| ≤ 1 / 2 → 1 / 2 ≤ ζ' → v ≤ 1 → 1 - v = 2 - 2 * ζ' - v' →
      2 * ζ * (1 - v / 2) = 1 * (1 - v' / 2) → ζ = ζ' ∧ v = v' := by
    intro ζ ζ' v v' hζ hζ' hv h₂ h₃
    have h₄ := (abs_le.1 hζ).2
    have h₅ : 2 * ζ * (1 - v / 2) ≤ 1 - v / 2 := by nlinarith
    obtain rfl : v = v' := by linarith
    obtain rfl : ζ' = 1 / 2 := by linarith
    have h₆ : (1 - v / 2) * (2 * ζ - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h₆ with h₆ | h₆
    · linarith
    · exact ⟨by linarith, rfl⟩
  rcases edge_cases ζ with ⟨hζ, e⟩ | ⟨hζ, e⟩ | ⟨hζ, e⟩ <;>
    rcases edge_cases ζ' with ⟨hζ', e'⟩ | ⟨hζ', e'⟩ | ⟨hζ', e'⟩ <;>
    rw [e, e'] at h₂ h₃ <;> simp only at h₂ h₃
  · obtain rfl : v = v' := by linarith
    refine ⟨?_, rfl⟩
    have h₆ : (1 - v / 2) * (ζ - ζ') = 0 := by linarith
    rcases mul_eq_zero.1 h₆ with h₆ | h₆ <;> linarith
  · exact key hζ hζ' h₁ h₂ h₃
  · have := key (ζ := -ζ) (ζ' := -ζ') (v := v) (v' := v') (by rwa [abs_neg]) (by linarith) h₁
      (by linarith) (by linarith)
    exact ⟨neg_injective this.1, this.2⟩
  · exact (key hζ' hζ h₁' h₂.symm h₃.symm).imp Eq.symm Eq.symm
  · constructor <;> linarith
  · linarith
  · have := key (ζ := -ζ') (ζ' := -ζ) (v := v') (v' := v) (by rwa [abs_neg]) (by linarith) h₁'
      (by linarith) (by linarith)
    exact ⟨neg_injective this.1.symm, this.2.symm⟩
  · linarith
  · constructor <;> linarith

/-- The lines fill the half-rectangle. -/
theorem exists_chord_eq {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ∃ ζ ∈ Icc (-1 : ℝ) 1, ∃ v ∈ Icc 0 (edge ζ).1, chord ζ v = p := by
  obtain ⟨y, z⟩ := p
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hp
  simp only at h₀ h₁ h₂ h₃
  have hy : 0 < 1 + y := by linarith
  rcases le_total |z| ((1 + y) / 2) with h | h
  · have hz : |z / (1 + y)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hy, div_le_iff₀ hy]
      linarith
    have hz' := abs_le.1 hz
    refine ⟨z / (1 + y), ⟨by linarith, by linarith⟩, 1 - y, ?_, ?_⟩ <;>
      simp only [chord, edge_of_le hz]
    · exact ⟨by linarith, by linarith⟩
    · ext <;> simp only
      · ring
      · field_simp
        ring
  · rcases le_abs.1 h with h | h
    · have hz : 1 / 2 ≤ z - y / 2 := by linarith
      refine ⟨z - y / 2, ⟨by linarith, by linarith⟩, 2 * (1 - z), ?_, ?_⟩ <;>
        simp only [chord, edge_of_ge hz]
      · exact ⟨by linarith, by linarith⟩
      · ext <;> simp only <;> ring
    · have hz : z + y / 2 ≤ -(1 / 2) := by linarith
      refine ⟨z + y / 2, ⟨by linarith, by linarith⟩, 2 * (1 + z), ?_, ?_⟩ <;>
        simp only [chord, edge_of_le_neg hz]
      · exact ⟨by linarith, by linarith⟩
      · ext <;> simp only <;> ring

end Chord

/-- **A thickening of slits** in a space `W`: blocks with coordinates along, away from and across
the slits, which meet in points with equal coordinates away from and across the slits, and a flow
out of them. -/
structure Thickening (W ι : Type*) [TopologicalSpace W] where
  /-- The blocks. -/
  block : ι → ℝ × ℝ × ℝ → W
  continuousOn : ∀ a, ContinuousOn (block a) box
  injOn : ∀ a, InjOn (block a) box
  eq_of_eq : ∀ {a b p q}, p ∈ box → q ∈ box → block a p = block b q → p.2 = q.2 ∧ (p.2.1 = 0 ∨
    ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, block a (p.1, u) = block b (q.1, u))
  mem_interior_iff : ∀ {a p}, p ∈ box →
    (block a p ∈ interior (⋃ a, block a '' box) ↔ p.2.1 < 1 ∧ |p.2.2| < 1)
  /-- The flow. -/
  flow : Flow ℝ W
  flow_mem : ∀ t < 0, ∀ w ∈ ⋃ a, block a '' box, flow t w ∈ interior (⋃ a, block a '' box)

namespace Thickening

variable {W ι : Type*} [TopologicalSpace W] (T : Thickening W ι)

/-- The union of the blocks. -/
def body : Set W :=
  ⋃ a, T.block a '' box

/-- The slits. -/
def slits : Set W :=
  ⋃ a, T.block a '' (Icc 0 1 ×ˢ {0} ×ˢ Icc (-1) 1)

/-- The space outside the blocks. -/
def exterior : Set W :=
  (interior T.body)ᶜ

/-- The point at the position `u` on the line that comes from a slit to the side of a block and
continues along the flow. -/
def pos (a : ι) (s ζ u : ℝ) : W :=
  T.flow (max u 0) (T.block a (s, chord ζ (max (-u) 0)))

variable {T} {a b : ι} {s s' ζ ζ' u u' : ℝ}

theorem pos_of_nonneg (h : 0 ≤ u) : T.pos a s ζ u = T.flow u (T.block a (s, edge ζ)) := by
  rw [pos, max_eq_left h, max_eq_right (neg_nonpos.2 h)]
  simp [chord]

theorem pos_of_nonpos (h : u ≤ 0) : T.pos a s ζ u = T.block a (s, chord ζ (-u)) := by
  rw [pos, max_eq_right h, max_eq_left (neg_nonneg.2 h), Flow.map_zero_apply]

theorem block_mem (a : ι) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : T.block a p ∈ T.body :=
  mem_iUnion.2 ⟨a, mem_image_of_mem _ hp⟩

theorem edge_mem_box (hs : s ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1) : (s, edge ζ) ∈ box :=
  ⟨hs, edge_mem hζ⟩

theorem edge_notMem_interior (a : ι) (hs : s ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1) :
    T.block a (s, edge ζ) ∉ interior T.body := fun h => by
  obtain ⟨h₁, h₂⟩ := (T.mem_interior_iff (edge_mem_box hs hζ)).1 h
  rcases edge_eq_one_or ζ with h | h
  exacts [h₁.ne h, h₂.ne h]

theorem flow_mem' {t : ℝ} (ht : t < 0) {w : W} (hw : w ∈ T.body) : T.flow t w ∈ interior T.body :=
  T.flow_mem t ht w hw

/-- Points on the sides of the blocks leave them along the flow. -/
theorem flow_notMem {w : W} (hw : w ∉ interior T.body) {t : ℝ} (ht : 0 < t) : T.flow t w ∉ T.body :=
  fun h => hw (by
    have := flow_mem' (neg_neg_of_pos ht) h
    rwa [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at this)

theorem flow_notMem_interior {w : W} (hw : w ∉ interior T.body) {t : ℝ} (ht : 0 ≤ t) :
    T.flow t w ∉ interior T.body := by
  rcases ht.eq_or_lt with rfl | ht
  · rwa [Flow.map_zero_apply]
  · exact fun h => flow_notMem hw ht (interior_subset h)

/-- Points on the sides of the blocks are on different lines of the flow. -/
theorem eq_of_flow_eq {w w' : W} (hw : w ∈ T.body \ interior T.body)
    (hw' : w' ∈ T.body \ interior T.body) {t t' : ℝ} (h : T.flow t w = T.flow t' w') :
    t = t' ∧ w = w' := by
  have key : ∀ {w w' : W}, w ∈ T.body → w' ∉ interior T.body → ∀ {t t' : ℝ},
      T.flow t w = T.flow t' w' → t' ≤ t := by
    intro w w' hw hw' t t' h
    by_contra hlt
    refine flow_notMem hw' (sub_pos.2 (not_le.1 hlt)) ?_
    rwa [sub_eq_neg_add, Flow.map_add, ← h, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  obtain rfl : t = t' := le_antisymm (key hw'.1 hw.2 h.symm) (key hw.1 hw'.2 h)
  refine ⟨rfl, ?_⟩
  have := congrArg (T.flow (-t)) h
  rwa [← Flow.map_add, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply,
    Flow.map_zero_apply] at this

theorem edge_mem_diff (a : ι) (hs : s ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1) :
    T.block a (s, edge ζ) ∈ T.body \ interior T.body :=
  ⟨block_mem a (edge_mem_box hs hζ), edge_notMem_interior a hs hζ⟩

/-- The lines through one point of the sides are one line. -/
theorem pos_congr (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (hζ' : ζ' ∈ Icc (-1 : ℝ) 1) (h : T.block a (s, edge ζ) = T.block b (s', edge ζ')) :
    ζ = ζ' ∧ ∀ u, -(edge ζ).1 ≤ u → T.pos a s ζ u = T.pos b s' ζ' u := by
  obtain ⟨h₁, h₂⟩ := T.eq_of_eq (edge_mem_box hs hζ) (edge_mem_box hs' hζ') h
  obtain ⟨rfl, -⟩ := chord_injective hζ hζ' ⟨le_rfl, (edge_mem hζ).1.1⟩ ⟨le_rfl, (edge_mem hζ').1.1⟩
    (by simpa [chord] using h₁)
  refine ⟨rfl, fun u hu => ?_⟩
  rcases le_total 0 u with h₀ | h₀
  · rw [pos_of_nonneg h₀, pos_of_nonneg h₀, h]
  · rcases h₂ with h₂ | h₂
    · have h₂ : (edge ζ).1 = 0 := h₂
      obtain rfl : u = 0 := by linarith
      rw [pos_of_nonneg le_rfl, pos_of_nonneg le_rfl, h]
    · rw [pos_of_nonpos h₀, pos_of_nonpos h₀]
      exact h₂ _ (chord_mem hζ ⟨neg_nonneg.2 h₀, by linarith⟩)

variable (T) in
theorem continuousOn_pos (a : ι) : ContinuousOn (fun x : ℝ × ℝ × ℝ => T.pos a x.1 x.2.1 x.2.2)
    {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 ∈ Icc (-1 : ℝ) 1 ∧ -(edge x.2.1).1 ≤ x.2.2} := by
  have h : ContinuousOn (fun x : ℝ × ℝ × ℝ => T.block a (x.1, chord x.2.1 (max (-x.2.2) 0)))
      {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 ∈ Icc (-1 : ℝ) 1 ∧ -(edge x.2.1).1 ≤ x.2.2} := by
    refine (T.continuousOn a).comp (Continuous.continuousOn ?_) fun x hx => ⟨hx.1, chord_mem hx.2.1
      ⟨le_max_right _ _, max_le (by linarith [hx.2.2]) (edge_mem hx.2.1).1.1⟩⟩
    unfold chord edge
    fun_prop
  exact T.flow.cont'.comp_continuousOn
    (ContinuousOn.prodMk (Continuous.continuousOn (by fun_prop)) h)

variable (T) in
/-- The points that are not near the blocks. -/
def far : Set W :=
  {x | T.flow (-1) x ∉ interior T.body}

theorem notMem_of_far {x : W} (h : x ∈ T.far) : x ∉ interior T.body := fun hx =>
  h (flow_mem' (by norm_num) (interior_subset hx))

theorem notMem_body_of_far {x : W} (h : x ∈ T.far) : x ∉ T.body := fun hx =>
  h (flow_mem' (by norm_num) hx)

theorem isClosed_far : IsClosed T.far :=
  (isOpen_interior.preimage (T.flow.continuous_toFun (-1))).isClosed_compl

theorem pos_notMem (a : ι) (hs : s ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1) (hu : 0 ≤ u) :
    T.pos a s ζ u ∉ interior T.body := by
  rw [pos_of_nonneg hu]
  exact flow_notMem_interior (edge_notMem_interior a hs hζ) hu

/-- A point near the blocks is on a line at the time `1` at most. -/
theorem eq_one_of_far {x : W} (h : x ∈ T.far) (hs : s ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (hu' : -(edge ζ).1 ≤ u) (hu : u ≤ 1) (he : T.pos a s ζ u = x) : u = 1 := by
  by_contra hn
  rcases le_total 0 u with h₀ | h₀
  · rw [pos_of_nonneg h₀] at he
    refine h ?_
    rw [← he, ← Flow.map_add]
    exact flow_mem' (by linarith [lt_of_le_of_ne hu hn]) (block_mem a (edge_mem_box hs hζ))
  · rw [pos_of_nonpos h₀] at he
    exact notMem_body_of_far h (he ▸ block_mem a ⟨hs, chord_mem hζ ⟨neg_nonneg.2 h₀, by linarith⟩⟩)

/-- The position at the time `l` of a point that moves towards the slit at the distance `y` from the
side of the block, from the position `u`. -/
def lower (y u l : ℝ) : ℝ :=
  u - l * y * (1 - u)

theorem lower_mem {y u l : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) : lower y u l ∈ Icc (-y) 1 := by
  have h₁ := mul_nonneg hl.1 hy.1
  have h₂ : l * y ≤ y := mul_le_of_le_one_left hy.1 hl.2
  have h₃ := sub_nonneg.2 hu.2
  constructor <;> unfold lower <;> nlinarith [hu.1, mul_nonneg h₁ hu.1, mul_nonneg h₁ h₃]

variable (T) in
/-- The points outside the blocks at all times, near the blocks by their lines. -/
def cover : ((_ : ι) × ((I × Icc (-1 : ℝ) 1 × I) × I)) ⊕ (T.far × I) → T.exterior × I :=
  Sum.elim (fun x => (⟨T.pos x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2,
    pos_notMem _ x.2.1.1.2 x.2.1.2.1.2 x.2.1.2.2.2.1⟩, x.2.2))
    fun x => (⟨x.1, notMem_of_far x.1.2⟩, x.2)

variable (T) in
/-- The motion of the points outside the blocks. -/
def motion : ((_ : ι) × ((I × Icc (-1 : ℝ) 1 × I) × I)) ⊕ (T.far × I) → W :=
  Sum.elim (fun x => T.pos x.1 x.2.1.1 x.2.1.2.1 (lower (edge x.2.1.2.1).1 x.2.1.2.2 x.2.2))
    fun x => x.1

theorem continuous_cover : Continuous T.cover := by
  refine continuous_sum_dom.2 ⟨continuous_sigma fun a => ?_, ?_⟩
  · refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    exact (T.continuousOn_pos a).comp_continuous
      (f := fun x : (I × Icc (-1 : ℝ) 1 × I) × I => (x.1.1.1, x.1.2.1.1, x.1.2.2.1)) (by fun_prop)
        fun x => ⟨x.1.1.2, x.1.2.1.2, (neg_nonpos.2 (edge_mem x.1.2.1.2).1.1).trans x.1.2.2.2.1⟩
  · exact Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) (by fun_prop)

theorem continuous_motion : Continuous T.motion := by
  refine continuous_sum_dom.2 ⟨continuous_sigma fun a => ?_,
    continuous_subtype_val.comp continuous_fst⟩
  refine (T.continuousOn_pos a).comp_continuous
    (f := fun x : (I × Icc (-1 : ℝ) 1 × I) × I =>
      (x.1.1.1, x.1.2.1.1, lower (edge x.1.2.1.1).1 x.1.2.2 x.2)) ?_ fun x => ⟨x.1.1.2, x.1.2.1.2,
        (lower_mem (edge_mem x.1.2.1.2).1 x.1.2.2.2 x.2.2).1⟩
  unfold lower edge
  fun_prop

/-- The line of a point near the blocks is unique. -/
theorem pos_eq_pos (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (hζ' : ζ' ∈ Icc (-1 : ℝ) 1) (hu : 0 ≤ u) (hu' : 0 ≤ u') (h : T.pos a s ζ u = T.pos b s' ζ' u') :
    u = u' ∧ ζ = ζ' ∧ ∀ v, -(edge ζ).1 ≤ v → T.pos a s ζ v = T.pos b s' ζ' v := by
  rw [pos_of_nonneg hu, pos_of_nonneg hu'] at h
  obtain ⟨h₁, h₂⟩ := eq_of_flow_eq (edge_mem_diff a hs hζ) (edge_mem_diff b hs' hζ') h
  exact ⟨h₁, pos_congr hs hs' hζ hζ' h₂⟩

theorem factorsThrough_motion : FactorsThrough T.motion T.cover := by
  have key : ∀ (x : (_ : ι) × ((I × Icc (-1 : ℝ) 1 × I) × I)) (y : T.far × I),
      T.cover (.inl x) = T.cover (.inr y) → T.motion (.inl x) = T.motion (.inr y) := by
    rintro ⟨a, ⟨s, ζ, u⟩, l⟩ ⟨y, l'⟩ h
    have h : T.pos a s ζ u = y := congrArg (fun z => z.1.1) h
    have hu : (u : ℝ) = 1 := eq_one_of_far y.2 s.2 ζ.2
      ((neg_nonpos.2 (edge_mem ζ.2).1.1).trans u.2.1) u.2.2 h
    refine Eq.trans ?_ h
    simp [motion, lower, hu]
  rintro (x | x) (y | y) h
  · obtain ⟨a, ⟨s, ζ, u⟩, l⟩ := x
    obtain ⟨b, ⟨s', ζ', u'⟩, l'⟩ := y
    obtain rfl : l = l' := congrArg Prod.snd h
    obtain ⟨h₁, h₂, h₃⟩ := pos_eq_pos s.2 s'.2 ζ.2 ζ'.2 u.2.1 u'.2.1 (congrArg (fun z => z.1.1) h)
    obtain rfl := Subtype.ext h₁
    obtain rfl := Subtype.ext h₂
    exact h₃ _ (lower_mem (edge_mem ζ.2).1 u.2 l.2).1
  · exact key x y h
  · exact (key y x h.symm).symm
  · exact congrArg (fun z => z.1.1) h

theorem slits_subset : T.slits ⊆ T.body :=
  iUnion_mono fun a => image_mono (prod_mono le_rfl (prod_mono (by simp) le_rfl))

/-- A point of a line is on the slit only at its end. -/
theorem pos_mem_slits_iff (a : ι) (hs : s ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (hu : -(edge ζ).1 ≤ u) : T.pos a s ζ u ∈ T.slits ↔ u = -(edge ζ).1 := by
  have hσ := (edge_mem hζ).1
  constructor
  · intro h
    rcases le_or_gt u 0 with h₀ | h₀
    · rw [pos_of_nonpos h₀] at h
      obtain ⟨b, ⟨s', y, z⟩, ⟨hs', rfl : y = 0, hz⟩, he⟩ := mem_iUnion.1 h
      have := congrArg Prod.fst (T.eq_of_eq ⟨hs', by norm_num, hz⟩
        ⟨hs, chord_mem hζ ⟨neg_nonneg.2 h₀, by linarith⟩⟩ he).1
      simp only [chord] at this
      linarith
    · rw [pos_of_nonneg h₀.le] at h
      exact (flow_notMem (edge_notMem_interior a hs hζ) h₀ (slits_subset h)).elim
  · rintro rfl
    rw [pos_of_nonpos (neg_nonpos.2 hσ.1), neg_neg, chord_end]
    exact mem_iUnion.2 ⟨a, mem_image_of_mem _ ⟨hs, rfl, hζ⟩⟩

/-- A point off the slits is on one line. -/
theorem eq_of_pos_eq (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (hζ' : ζ' ∈ Icc (-1 : ℝ) 1) (hu : -(edge ζ).1 < u) (hu' : -(edge ζ').1 < u')
    (h : T.pos a s ζ u = T.pos b s' ζ' u') :
    u = u' ∧ ζ = ζ' ∧ ∀ v, -(edge ζ).1 ≤ v → T.pos a s ζ v = T.pos b s' ζ' v := by
  have key : ∀ {a b : ι} {s s' ζ ζ' u u' : ℝ}, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
      ζ ∈ Icc (-1 : ℝ) 1 → ζ' ∈ Icc (-1 : ℝ) 1 → -(edge ζ).1 < u → u ≤ 0 → 0 < u' →
        T.pos a s ζ u ≠ T.pos b s' ζ' u' := by
    intro a b s s' ζ ζ' u u' hs hs' hζ hζ' hu h₀ h₀' h
    rw [pos_of_nonpos h₀, pos_of_nonneg h₀'.le] at h
    exact flow_notMem (edge_notMem_interior b hs' hζ') h₀' (h ▸ block_mem a
      ⟨hs, chord_mem hζ ⟨neg_nonneg.2 h₀, by linarith⟩⟩)
  rcases le_or_gt u 0 with h₀ | h₀ <;> rcases le_or_gt u' 0 with h₀' | h₀'
  · rw [pos_of_nonpos h₀, pos_of_nonpos h₀'] at h
    have hv : -u ∈ Icc 0 (edge ζ).1 := ⟨neg_nonneg.2 h₀, by linarith⟩
    have hv' : -u' ∈ Icc 0 (edge ζ').1 := ⟨neg_nonneg.2 h₀', by linarith⟩
    obtain ⟨h₁, h₂⟩ := T.eq_of_eq ⟨hs, chord_mem hζ hv⟩ ⟨hs', chord_mem hζ' hv'⟩ h
    obtain ⟨rfl, h₃⟩ := chord_injective hζ hζ' hv hv' h₁
    refine ⟨neg_injective h₃, (pos_congr hs hs' hζ hζ' ?_)⟩
    refine (h₂.resolve_left fun h₄ => ?_) _ (edge_mem hζ)
    have h₄ : (edge ζ).1 - -u = 0 := h₄
    linarith
  · exact (key hs hs' hζ hζ' hu h₀ h₀' h).elim
  · exact (key hs' hs hζ' hζ hu' h₀' h₀ h.symm).elim
  · exact pos_eq_pos hs hs' hζ hζ' h₀.le h₀'.le h

variable (T) in
/-- The flow on the space outside the blocks. -/
def push (x : ℝ × T.exterior) : T.exterior :=
  ⟨T.flow (max x.1 0) x.2, flow_notMem_interior x.2.2 (le_max_right _ _)⟩

theorem continuous_push : Continuous T.push := by
  unfold push
  fun_prop

theorem push_zero (x : T.exterior) : T.push (0, x) = x :=
  Subtype.ext (by simp [push])

theorem push_notMem {t : ℝ} (ht : 0 < t) (x : T.exterior) : (T.push (t, x) : W) ∉ T.body := by
  have : (T.push (t, x) : W) = T.flow t x := by simp [push, ht.le]
  rw [this]
  exact flow_notMem x.2 ht

variable [Finite ι] [T2Space W]

theorem isClosed_body : IsClosed T.body :=
  isClosed_iUnion_of_finite fun a => (((isCompact_Icc.prod (isCompact_Icc.prod
    isCompact_Icc)).image_of_continuousOn (T.continuousOn a)).isClosed)

/-- The points outside the blocks are near them or not. -/
theorem exists_pos_eq {x : W} (hx : x ∉ interior T.body) : x ∈ T.far ∨ ∃ a, ∃ s ∈ Icc (0 : ℝ) 1,
    ∃ ζ ∈ Icc (-1 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, T.pos a s ζ u = x := by
  by_cases hf : x ∈ T.far
  · exact Or.inl hf
  refine Or.inr ?_
  have hf : T.flow (-1) x ∈ interior T.body := not_not.1 hf
  obtain ⟨t, ht, hb', hb''⟩ : ∃ t ∈ Icc (0 : ℝ) 1, T.flow (-t) x ∈ T.body ∧
      T.flow (-t) x ∉ interior T.body := by
    by_contra! H
    have hpre : IsPreconnected ((fun t => T.flow (-t) x) '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))
    have h₀ : x ∉ T.body := fun h => hx (by simpa using H 0 (by norm_num) (by simpa using h))
    obtain ⟨y, -, h₁, h₂⟩ := hpre _ _ isOpen_interior isClosed_body.isOpen_compl
      (by
        rintro _ ⟨t, ht, rfl⟩
        by_cases h : T.flow (-t) x ∈ T.body
        exacts [Or.inl (H t ht h), Or.inr h])
      ⟨_, ⟨1, by norm_num, rfl⟩, hf⟩ ⟨_, ⟨0, by norm_num, rfl⟩, by simpa using h₀⟩
    exact h₂ (interior_subset h₁)
  obtain ⟨a, p, hp, he⟩ := mem_iUnion.1 hb'
  rw [← he, body, T.mem_interior_iff hp, not_and_or, not_lt, not_lt] at hb''
  obtain ⟨ζ, hζ, h⟩ := exists_edge_eq hp.2 (hb''.imp (fun h => le_antisymm hp.2.1.2 h) fun h =>
    le_antisymm (abs_le.2 hp.2.2) h)
  refine ⟨a, p.1, hp.1, ζ, hζ, t, ht, ?_⟩
  rw [pos_of_nonneg ht.1, h]
  refine (congrArg (T.flow t) he).trans ?_
  rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]

variable [CompactSpace W]

variable (T) in
theorem isQuotientMap_cover :
    IsQuotientMap (⟨T.cover, continuous_cover⟩ : C(_, T.exterior × I)) := by
  have : CompactSpace T.far := isCompact_iff_compactSpace.1 isClosed_far.isCompact
  refine continuous_cover.isClosedMap.isQuotientMap continuous_cover ?_
  rintro ⟨⟨x, hx⟩, l⟩
  rcases exists_pos_eq hx with h | ⟨a, s, hs, ζ, hζ, u, hu, h⟩
  · exact ⟨.inr (⟨x, h⟩, l), rfl⟩
  · exact ⟨.inl ⟨a, (⟨s, hs⟩, ⟨ζ, hζ⟩, ⟨u, hu⟩), l⟩, Prod.ext (Subtype.ext h) rfl⟩

variable (T) in
/-- **The homotopy** from the inclusion of the space outside the blocks that closes the slits. -/
def press : C(T.exterior × I, W) :=
  T.isQuotientMap_cover.lift ⟨T.motion, continuous_motion⟩ factorsThrough_motion

theorem press_cover (x) : T.press (T.cover x) = T.motion x :=
  DFunLike.congr_fun (T.isQuotientMap_cover.lift_comp ⟨T.motion, continuous_motion⟩
    factorsThrough_motion) x

theorem press_pos (a : ι) (hs : s ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (l : I) : T.press (⟨T.pos a s ζ u, pos_notMem a hs hζ hu.1⟩, l) =
      T.pos a s ζ (lower (edge ζ).1 u l) :=
  press_cover (.inl ⟨a, (⟨s, hs⟩, ⟨ζ, hζ⟩, ⟨u, hu⟩), l⟩)

theorem press_far {x : W} (hx : x ∈ T.far) (l : I) : T.press (⟨x, notMem_of_far hx⟩, l) = x :=
  press_cover (.inr (⟨x, hx⟩, l))

theorem press_zero (x : T.exterior) : T.press (x, 0) = x := by
  obtain ⟨x, hx⟩ := x
  rcases exists_pos_eq hx with h | ⟨a, s, hs, ζ, hζ, u, hu, rfl⟩
  · exact press_far h 0
  · rw [press_pos a hs hζ hu]
    simp [lower]

variable (T) in
/-- **The map that closes the slits.** -/
def close : C(T.exterior, W) :=
  T.press.comp ⟨fun x => (x, 1), by fun_prop⟩

theorem close_pos (a : ι) (hs : s ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : T.close ⟨T.pos a s ζ u, pos_notMem a hs hζ hu.1⟩ =
      T.pos a s ζ (lower (edge ζ).1 u 1) :=
  press_pos a hs hζ hu 1

theorem close_far {x : W} (hx : x ∈ T.far) : T.close ⟨x, notMem_of_far hx⟩ = x :=
  press_far hx 1

omit [CompactSpace W] in
/-- Every point is on a line or not near the blocks. -/
theorem exists_pos_eq' (w : W) : w ∈ T.far ∨ ∃ a, ∃ s ∈ Icc (0 : ℝ) 1, ∃ ζ ∈ Icc (-1 : ℝ) 1,
    ∃ u ∈ Icc (-(edge ζ).1) 1, T.pos a s ζ u = w := by
  by_cases hw : w ∈ interior T.body
  · obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 (interior_subset hw)
    obtain ⟨ζ, hζ, v, hv, h⟩ := exists_chord_eq hp.2
    refine Or.inr ⟨a, p.1, hp.1, ζ, hζ, -v, ⟨neg_le_neg hv.2, by linarith [hv.1]⟩, ?_⟩
    rw [pos_of_nonpos (neg_nonpos.2 hv.1), neg_neg, h]
  · refine (exists_pos_eq hw).imp_right ?_
    rintro ⟨a, s, hs, ζ, hζ, u, hu, h⟩
    exact ⟨a, s, hs, ζ, hζ, u, ⟨(neg_nonpos.2 (edge_mem hζ).1.1).trans hu.1, hu.2⟩, h⟩

/-- The position before the slits are closed. -/
theorem exists_lower_eq {y v : ℝ} (hy : 0 ≤ y) (hv : v ∈ Icc (-y) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, lower y u 1 = v := by
  have h : 0 < 1 + y := by linarith
  refine ⟨(v + y) / (1 + y), ⟨div_nonneg (by linarith [hv.1]) h.le,
    (div_le_one h).2 (by linarith [hv.2])⟩, ?_⟩
  unfold lower
  field_simp
  ring

theorem lower_injective {y u u' : ℝ} (hy : 0 ≤ y) (h : lower y u 1 = lower y u' 1) : u = u' := by
  unfold lower at h
  have : (1 + y) * (u - u') = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h <;> linarith

theorem lower_eq_neg_iff {y u : ℝ} (hy : 0 ≤ y) : lower y u 1 = -y ↔ u = 0 :=
  ⟨fun h => lower_injective hy (h.trans (by simp [lower])), by rintro rfl; simp [lower]⟩

/-- The slits are closed on the sides of the blocks. -/
theorem close_mem_slits_iff (x : T.exterior) : T.close x ∈ T.slits ↔ (x : W) ∈ T.body := by
  obtain ⟨x, hx⟩ := x
  rcases exists_pos_eq hx with h | ⟨a, s, hs, ζ, hζ, u, hu, rfl⟩
  · rw [close_far h]
    exact iff_of_false (fun h' => notMem_body_of_far h (slits_subset h')) (notMem_body_of_far h)
  · have hσ := (edge_mem hζ).1
    rw [close_pos a hs hζ hu, pos_mem_slits_iff a hs hζ (lower_mem hσ hu (by norm_num)).1,
      lower_eq_neg_iff hσ.1]
    refine ⟨?_, fun h => ?_⟩
    · rintro rfl
      show T.pos a s ζ 0 ∈ T.body
      rw [pos_of_nonneg le_rfl, Flow.map_zero_apply]
      exact block_mem a (edge_mem_box hs hζ)
    · by_contra h₀
      have h : T.pos a s ζ u ∈ T.body := h
      rw [pos_of_nonneg hu.1] at h
      exact flow_notMem (edge_notMem_interior a hs hζ) (lt_of_le_of_ne hu.1 (Ne.symm h₀)) h

theorem surjective_close : Surjective T.close := fun w => by
  rcases exists_pos_eq' (T := T) w with h | ⟨a, s, hs, ζ, hζ, v, hv, rfl⟩
  · exact ⟨_, close_far h⟩
  · obtain ⟨u, hu, rfl⟩ := exists_lower_eq (edge_mem hζ).1.1 hv
    exact ⟨_, close_pos a hs hζ hu⟩

theorem eq_of_close_eq {x x' : T.exterior} (h : T.close x ∉ T.slits) (he : T.close x = T.close x') :
    x = x' := by
  have key : ∀ {x x' : W} (hx : x ∈ T.far) (hx' : x' ∉ interior T.body), x = T.close ⟨x', hx'⟩ →
      x = x' := by
    intro x x' hx hx' h
    rcases exists_pos_eq hx' with h' | ⟨a, s, hs, ζ, hζ, u, hu, rfl⟩
    · exact h.trans (close_far h')
    · rw [close_pos a hs hζ hu] at h
      have hσ := (edge_mem hζ).1
      have hm := lower_mem hσ hu (l := 1) (by norm_num)
      have h₁ := eq_one_of_far hx hs hζ hm.1 hm.2 h.symm
      have h₂ : u = 1 := lower_injective hσ.1 (h₁.trans (by simp [lower]))
      rw [h, h₁, h₂]
  obtain ⟨x, hx⟩ := x
  obtain ⟨x', hx'⟩ := x'
  refine Subtype.ext ?_
  rcases exists_pos_eq hx with h₁ | ⟨a, s, hs, ζ, hζ, u, hu, rfl⟩
  · exact key h₁ hx' ((close_far h₁).symm.trans he)
  rcases exists_pos_eq hx' with h₂ | ⟨b, s', hs', ζ', hζ', u', hu', rfl⟩
  · exact (key h₂ hx ((close_far h₂).symm.trans he.symm)).symm
  have hσ := (edge_mem hζ).1
  have hσ' := (edge_mem hζ').1
  have h' := h
  rw [he] at h'
  rw [close_pos a hs hζ hu] at h he
  rw [close_pos b hs' hζ' hu'] at h' he
  have hm := lower_mem hσ hu (l := 1) (by norm_num)
  have hm' := lower_mem hσ' hu' (l := 1) (by norm_num)
  rw [pos_mem_slits_iff a hs hζ hm.1] at h
  rw [pos_mem_slits_iff b hs' hζ' hm'.1] at h'
  obtain ⟨h₁, rfl, h₂⟩ := eq_of_pos_eq hs hs' hζ hζ' (lt_of_le_of_ne hm.1 (Ne.symm h))
    (lt_of_le_of_ne hm'.1 (Ne.symm h')) he
  obtain rfl := lower_injective hσ.1 h₁
  exact h₂ _ ((neg_nonpos.2 hσ.1).trans hu'.1)

theorem finite_fibre (w : W) : (T.close ⁻¹' {w}).Finite := by
  by_cases hw : w ∈ T.slits
  · refine (finite_iUnion (f := fun a =>
      {x : T.exterior | ∃ s ∈ Icc (0 : ℝ) 1, ∃ ζ ∈ Icc (-1 : ℝ) 1,
        T.block a (s, edge ζ) = x ∧ T.block a (s, 0, ζ) = w})
      fun a => Set.Subsingleton.finite ?_).subset ?_
    · rintro x ⟨s, hs, ζ, hζ, hx, h⟩ x' ⟨s', hs', ζ', hζ', hx', h'⟩
      obtain ⟨rfl, h₁⟩ := Prod.ext_iff.1 (T.injOn a (x₁ := (s, 0, ζ)) (x₂ := (s', 0, ζ'))
        ⟨hs, by norm_num, hζ⟩ ⟨hs', by norm_num, hζ'⟩ (h.trans h'.symm))
      obtain rfl : ζ = ζ' := congrArg Prod.snd h₁
      exact Subtype.ext (hx.symm.trans hx')
    · rintro ⟨x, hx⟩ h
      have h : T.close ⟨x, hx⟩ = w := h
      have hb : x ∈ T.body := (close_mem_slits_iff ⟨x, hx⟩).1 (h ▸ hw)
      rcases exists_pos_eq hx with h' | ⟨a, s, hs, ζ, hζ, u, hu, rfl⟩
      · exact (notMem_body_of_far h' hb).elim
      have hσ := (edge_mem hζ).1
      obtain rfl : u = 0 := by
        by_contra h₀
        rw [pos_of_nonneg hu.1] at hb
        exact flow_notMem (edge_notMem_interior a hs hζ) (lt_of_le_of_ne hu.1 (Ne.symm h₀)) hb
      refine mem_iUnion.2 ⟨a, s, hs, ζ, hζ, ?_, ?_⟩
      · show _ = T.pos a s ζ 0
        rw [pos_of_nonneg le_rfl, Flow.map_zero_apply]
      · rw [← h, close_pos a hs hζ hu, (lower_eq_neg_iff hσ.1).2 rfl, pos_of_nonpos
          (neg_nonpos.2 hσ.1), neg_neg, chord_end]
  · refine Set.Subsingleton.finite fun x hx x' hx' => eq_of_close_eq ?_ (Eq.trans hx (Eq.symm hx'))
    rwa [show T.close x = w from hx]

/-- **The slits are closed.** -/
theorem isClosing_close [LocallyConnectedSpace T.exterior] : IsClosing T.close T.slits where
  surjective := surjective_close
  eq_of_notMem := eq_of_close_eq
  finite_fibre := finite_fibre
  dense x := by
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    have h : Continuous fun t => T.push (t, x) := continuous_push.comp (by fun_prop)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (h.continuousAt.preimage_mem_nhds (x := 0)
      (by rwa [push_zero]))
    refine ⟨T.push (ε / 2, x), hb (by simp [abs_of_pos hε, hε]), fun h' => ?_⟩
    exact push_notMem (half_pos hε) x ((close_mem_slits_iff _).1 h')
  exists_preconnected x U hU := by
    obtain ⟨ε, hε, V, hV, hxV, hcon, hb⟩ : ∃ ε > 0, ∃ V : Set T.exterior, IsOpen V ∧ x ∈ V ∧
        IsConnected V ∧ ∀ t ∈ Ico 0 ε, ∀ y ∈ V, T.push (t, y) ∈ U := by
      obtain ⟨A, hA, B, hB, hAB⟩ :=
        mem_nhds_prod_iff.1 (continuous_push.continuousAt.preimage_mem_nhds
        (x := (0, x)) (by rwa [push_zero]))
      obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.1 hA
      obtain ⟨V, hVB, hV, hxV, hcon⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
        ‹_› x B hB
      exact ⟨ε, hε, V, hV, hxV, hcon, fun t ht y hy =>
        hAB ⟨hε' (by simp [abs_of_nonneg ht.1, ht.2]),
        hVB hy⟩⟩
    refine ⟨V ∪ T.push '' (Ioo 0 ε ×ˢ V),
      mem_of_superset (hV.mem_nhds hxV) subset_union_left, ?_, ?_⟩
    · rintro y (hy | ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩)
      · simpa [push_zero] using hb 0 ⟨le_rfl, hε⟩ y hy
      · exact hb t ⟨ht.1.le, ht.2⟩ y hy
    · have : (V ∪ T.push '' (Ioo 0 ε ×ˢ V)) \ T.close ⁻¹' T.slits = T.push '' (Ioo 0 ε ×ˢ V) := by
        refine subset_antisymm ?_ ?_
        · rintro y ⟨hy | hy, hn⟩
          · have hn : (y : W) ∉ T.body := fun h => hn ((close_mem_slits_iff y).2 h)
            obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
            have h : Continuous fun t : ℝ => T.flow (-t) y := by fun_prop
            obtain ⟨δ, hδ, hb'⟩ := Metric.mem_nhds_iff.1 (h.continuousAt.preimage_mem_nhds (x := 0)
              ((hO.inter isClosed_body.isOpen_compl).mem_nhds (by simpa using ⟨hy, hn⟩)))
            have hm : min δ ε / 2 ∈ Ioo 0 ε := ⟨half_pos (lt_min hδ hε),
              (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)⟩
            obtain ⟨h₁, h₂⟩ := hb' (a := min δ ε / 2) (by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hm.1]
              exact (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _))
            refine ⟨(min δ ε / 2, ⟨_, fun h => h₂ (interior_subset h)⟩), ⟨hm, h₁⟩, Subtype.ext ?_⟩
            simp only [push, max_eq_left hm.1.le]
            rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
          · exact hy
        · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
          exact ⟨Or.inr ⟨_, ⟨ht, hy⟩, rfl⟩, fun h =>
            push_notMem ht.1 y ((close_mem_slits_iff _).1 h)⟩
      rw [this]
      exact (isPreconnected_Ioo.prod hcon.isPreconnected).image _ continuous_push.continuousOn

/-- The motion of the sides of the blocks. -/
theorem press_edge (x : T.exterior) (a : ι) (hs : s ∈ Icc (0 : ℝ) 1)
    (hζ : ζ ∈ Icc (-1 : ℝ) 1) (h : (x : W) = T.block a (s, edge ζ)) (l : I) :
    T.press (x, l) = T.block a (s, chord ζ (l * (edge ζ).1)) := by
  have hσ := (edge_mem hζ).1
  obtain rfl : x = ⟨T.pos a s ζ 0, pos_notMem a hs hζ le_rfl⟩ := Subtype.ext
    (h.trans ((pos_of_nonneg le_rfl).trans (Flow.map_zero_apply _ _)).symm)
  rw [press_pos a hs hζ (by norm_num), pos_of_nonpos]
  · simp [lower]
  · simpa [lower] using mul_nonneg l.2.1 hσ.1

/-- The sides of the blocks are closed to the slits. -/
theorem close_edge (x : T.exterior) (a : ι) (hs : s ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (h : (x : W) = T.block a (s, edge ζ)) : T.close x = T.block a (s, 0, ζ) := by
  refine (press_edge x a hs hζ h 1).trans ?_
  rw [Icc.coe_one, one_mul, chord_end]

/-- The ends of the slits do not move. -/
theorem press_of_mem_slits {x : T.exterior} (hx : (x : W) ∈ T.slits) (l : I) :
    T.press (x, l) = x := by
  obtain ⟨a, ⟨s, y, ζ⟩, ⟨hs, rfl : y = 0, hζ⟩, he⟩ := mem_iUnion.1 hx
  have h₁ : ¬ ((0 : ℝ) < 1 ∧ |ζ| < 1) := fun h => x.2 (he ▸ (T.mem_interior_iff
    (p := (s, 0, ζ)) ⟨hs, by norm_num, hζ⟩).2 h)
  have h₂ : |ζ| = 1 := le_antisymm (abs_le.2 hζ) (not_lt.1 fun h => h₁ ⟨one_pos, h⟩)
  have h₃ : edge ζ = (0, ζ) := by
    rcases (abs_eq zero_le_one).1 h₂ with rfl | rfl
    · rw [edge_of_ge (by norm_num)]
      norm_num
    · rw [edge_of_le_neg (by norm_num)]
      norm_num
  rw [press_edge x a hs hζ (by rw [h₃, he]), h₃, ← he]
  simp [chord, h₃]

omit [CompactSpace W] in
/-- A point of the sides of the blocks on an edge. -/
theorem exists_eq_edge (x : T.exterior) (hx : (x : W) ∈ T.body) : ∃ a, ∃ s ∈ Icc (0 : ℝ) 1,
    ∃ ζ ∈ Icc (-1 : ℝ) 1, (x : W) = T.block a (s, edge ζ) := by
  obtain ⟨x, hx'⟩ := x
  rcases exists_pos_eq hx' with h | ⟨a, s, hs, ζ, hζ, u, hu, rfl⟩
  · exact (notMem_body_of_far h hx).elim
  refine ⟨a, s, hs, ζ, hζ, ?_⟩
  obtain rfl : u = 0 := by
    by_contra h₀
    have hx : T.pos a s ζ u ∈ T.body := hx
    rw [pos_of_nonneg hu.1] at hx
    exact flow_notMem (edge_notMem_interior a hs hζ) (lt_of_le_of_ne hu.1 (Ne.symm h₀)) hx
  exact (pos_of_nonneg le_rfl).trans (Flow.map_zero_apply _ _)

/-- The sides of the blocks stay in the blocks. -/
theorem press_mem_body {x : T.exterior} (hx : (x : W) ∈ T.body) (l : I) :
    T.press (x, l) ∈ T.body := by
  obtain ⟨a, s, hs, ζ, hζ, h⟩ := exists_eq_edge x hx
  have hσ := (edge_mem hζ).1
  rw [press_edge x a hs hζ h]
  exact block_mem a ⟨hs, chord_mem hζ ⟨mul_nonneg l.2.1 hσ.1, mul_le_of_le_one_left hσ.1 l.2.2⟩⟩

/-- Points near the side of a block go to this block. -/
theorem eventually_close {x : T.exterior} (hx : (x : W) ∈ T.body) (hx' : (x : W) ∉ T.slits) :
    ∀ᶠ e in 𝓝 x, ∃ a, (x : W) ∈ T.block a '' box ∧ T.close e ∈ T.block a '' box := by
  -- the points on the lines of a block
  let B : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcl : ∀ a, ∀ A : Set (ℝ × ℝ × ℝ), IsClosed A →
      IsClosed ((fun p : ℝ × ℝ × ℝ => T.pos a p.1 p.2.1 p.2.2) '' (B ∩ A)) := fun a A hA =>
    ((hB.inter_right hA).image_of_continuousOn ((T.continuousOn_pos a).mono fun p hp =>
      ⟨hp.1.1, hp.1.2.1, (neg_nonpos.2 (edge_mem hp.1.2.1).1.1).trans hp.1.2.2.1⟩)).isClosed
  have hzero : ∀ a, ∀ p ∈ B, T.pos a p.1 p.2.1 p.2.2 = x → p.2.2 = 0 ∧
      (x : W) = T.block a (p.1, edge p.2.1) := by
    rintro a ⟨s, ζ, u⟩ ⟨hs, hζ, hu⟩ h
    simp only at hs hζ hu h
    obtain rfl : u = 0 := by
      by_contra h₀
      rw [← h, pos_of_nonneg hu.1] at hx
      exact flow_notMem (edge_notMem_interior a hs hζ) (lt_of_le_of_ne hu.1 (Ne.symm h₀)) hx
    rw [pos_of_nonneg le_rfl, Flow.map_zero_apply] at h
    exact ⟨rfl, h.symm⟩
  have h₁ : ∀ᶠ e : T.exterior in 𝓝 x, (e : W) ∉ T.far :=
    continuous_subtype_val.continuousAt.eventually_mem (isClosed_far.isOpen_compl.mem_nhds
      fun h => notMem_body_of_far h hx)
  have h₂ : ∀ᶠ e : T.exterior in 𝓝 x, ∀ a, (x : W) ∉ T.block a '' box →
      (e : W) ∉ (fun p : ℝ × ℝ × ℝ => T.pos a p.1 p.2.1 p.2.2) '' (B ∩ univ) := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : (x : W) ∈ T.block a '' box
    · exact Eventually.of_forall fun e h => (h ha).elim
    refine (continuous_subtype_val.continuousAt.eventually_mem
      ((hcl a univ isClosed_univ).isOpen_compl.mem_nhds ?_)).mono fun e he _ => he
    rintro ⟨p, ⟨hp, -⟩, h⟩
    exact ha ⟨_, edge_mem_box hp.1 hp.2.1, (hzero a p hp h).2.symm⟩
  have h₃ : ∀ᶠ e : T.exterior in 𝓝 x, ∀ a, (e : W) ∉
      (fun p : ℝ × ℝ × ℝ => T.pos a p.1 p.2.1 p.2.2) ''
        (B ∩ {p | 0 ≤ lower (edge p.2.1).1 p.2.2 1}) := by
    refine eventually_all.2 fun a => continuous_subtype_val.continuousAt.eventually_mem
      ((hcl a _ ?_).isOpen_compl.mem_nhds ?_)
    · refine isClosed_le continuous_const ?_
      unfold lower edge
      fun_prop
    · rintro ⟨p, ⟨hp, hp'⟩, h⟩
      obtain ⟨h₀, h'⟩ := hzero a p hp h
      have hp' : 0 ≤ lower (edge p.2.1).1 p.2.2 1 := hp'
      rw [h₀] at hp'
      have h₁ : (edge p.2.1).1 = 0 := le_antisymm (by simpa [lower] using hp') (edge_mem hp.2.1).1.1
      exact hx' (mem_iUnion.2 ⟨a, (p.1, edge p.2.1), ⟨hp.1, h₁, (edge_mem hp.2.1).2⟩, h'.symm⟩)
  filter_upwards [h₁, h₂, h₃] with e h₁ h₂ h₃
  obtain ⟨e, he⟩ := e
  obtain h | ⟨a, s, hs, ζ, hζ, u, hu, rfl⟩ := exists_pos_eq he
  · exact (h₁ h).elim
  refine ⟨a, by_contra fun h => h₂ a h ⟨(s, ζ, u), ⟨⟨hs, hζ, hu⟩, trivial⟩, rfl⟩, ?_⟩
  have hσ := (edge_mem hζ).1
  have hl : lower (edge ζ).1 u 1 < 0 := not_le.1 fun h => h₃ a ⟨(s, ζ, u), ⟨⟨hs, hζ, hu⟩, h⟩, rfl⟩
  rw [close_pos a hs hζ hu, pos_of_nonpos hl.le]
  exact mem_image_of_mem _ ⟨hs, chord_mem hζ ⟨by linarith, by
    linarith [(lower_mem hσ hu (l := 1) (by norm_num)).1]⟩⟩

/-- Points do not meet a graph on the way if they do not end on it.  The graph is in the middle of
the slits or, for some blocks, in the middle across the slits. -/
theorem press_notMem {S : Set W} (hS : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ w ∈ T.body, T.flow t w ∉ T.body →
      T.flow t w ∉ S)
    (hb : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, (∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      T.block a (s, u) ∈ S ↔ u.2 = 0) ∨ ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        T.block a (s, u) ∈ S ↔ u = 0) {x : T.exterior} (hx : T.close x ∉ S) (l : I) :
    T.press (x, l) ∉ S := by
  obtain ⟨x, hx'⟩ := x
  rcases exists_pos_eq hx' with h | ⟨a, s, hs, ζ, hζ, u, hu, rfl⟩
  · rw [press_far h]
    rwa [close_far h] at hx
  · have hσ := (edge_mem hζ).1
    rw [press_pos a hs hζ hu]
    rw [close_pos a hs hζ hu] at hx
    have hm := lower_mem hσ hu l.2
    have hm' := lower_mem hσ hu (l := 1) (by norm_num)
    have hle : lower (edge ζ).1 u 1 ≤ lower (edge ζ).1 u l := by
      have : l * (edge ζ).1 * (1 - u) ≤ 1 * (edge ζ).1 * (1 - u) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right l.2.2 hσ.1) (sub_nonneg.2 hu.2)
      unfold lower
      linarith
    rcases lt_or_ge 0 (lower (edge ζ).1 u l) with h₀ | h₀
    · rw [pos_of_nonneg h₀.le]
      exact hS _ ⟨h₀, hm.2⟩ _ (block_mem a (edge_mem_box hs hζ))
        (flow_notMem (edge_notMem_interior a hs hζ) h₀)
    · rw [pos_of_nonpos (hle.trans h₀)] at hx
      rw [pos_of_nonpos h₀]
      have h₁ := chord_mem hζ ⟨neg_nonneg.2 h₀, by linarith [hm.1]⟩
      have h₂ := chord_mem hζ ⟨neg_nonneg.2 (hle.trans h₀), by linarith [hm'.1]⟩
      intro h
      rcases hb a s hs with H | H
      · have h₃ := (H _ h₁).1 h
        simp only [chord, mul_eq_zero] at h₃
        refine hx ((H _ h₂).2 ?_)
        rw [chord, h₃.resolve_right (by linarith [hm.1, hσ.2]), zero_mul]
      · have h₃ : (edge ζ).1 - -lower (edge ζ).1 u l = 0 := congrArg Prod.fst ((H _ h₁).1 h)
        rw [le_antisymm hle (by linarith [hm'.1])] at hx
        exact hx h

end Thickening

end FieldTheoryResults.CutOpen
