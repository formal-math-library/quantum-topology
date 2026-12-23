/-
Foams whose seams are graphs of functions of the height.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Nodes

/-!
# Foams whose seams go up

If every seam is the graph of a function of the height, then the slices are read from the order of
the values of these functions, and the nodes are the points where two values agree.

## Main definitions and results

* `FoamCat.SpaceFoam.graphs S f dot`: the foam.
* `FoamCat.SpaceFoam.isSlice_graphs`, `FoamCat.SpaceFoam.isLayerAt_graphs_left`,
  `FoamCat.SpaceFoam.isLayerAt_graphs_right`: how it is read.
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι : Type}

/-- The foam whose seams are the graphs of the functions `f k` of the height, for the colours `k` in
`S`. -/
noncomputable def graphs (S : Finset ℕ) (f : ℕ → ℝ → ℝ) (dot : ι → ℂ) : SpaceFoam ι where
  gap k z := if k ∈ S then z.re - f k z.im else 1
  dot := dot

variable {S : Finset ℕ} {f : ℕ → ℝ → ℝ} {dot : ι → ℂ} {κ : ι → ℕ × ℕ × ℕ} {k l : ℕ} {t : ℝ}

theorem gap_graphs_eq_zero_iff {z : ℂ} :
    (graphs S f dot).gap k z = 0 ↔ k ∈ S ∧ f k z.im = z.re := by
  simp only [graphs]
  split_ifs with h <;> simp [h, sub_eq_zero, eq_comm]

theorem contDiff_graphs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℕ → ℝ → ℝ}
    (dot : E → ι → ℂ) (hf : ContDiff ℝ ∞ fun q : E × ℝ => f q.1 k q.2) :
    ContDiff ℝ ∞ fun q : E × ℂ => (graphs S (f q.1) (dot q.1)).gap k q.2 := by
  by_cases hk : k ∈ S
  · simp only [graphs, hk, if_true]
    exact (contDiff_re.comp contDiff_snd).sub
      (hf.comp (contDiff_fst.prodMk (contDiff_im.comp contDiff_snd)))
  · simp only [graphs, hk, if_false]
    exact contDiff_const

theorem dx_graphs (hk : k ∈ S) (hf : ContDiff ℝ ∞ (f k)) (z : ℂ) :
    dx ((graphs S f dot).gap k) z = 1 := by
  simp only [graphs, hk, if_true]
  exact dx_eq_of_hasDerivAt (contDiff_re.sub (hf.comp contDiff_im))
    ((hasDerivAt_id z.re).sub_const (f k z.im))

theorem dt_graphs (hk : k ∈ S) (hf : ContDiff ℝ ∞ (f k)) (z : ℂ) :
    dt ((graphs S f dot).gap k) z = -deriv (f k) z.im := by
  simp only [graphs, hk, if_true]
  exact dt_eq_of_hasDerivAt (contDiff_re.sub (hf.comp contDiff_im))
    ((hf.differentiable (by simp) z.im).hasDerivAt.const_sub z.re)

/-- A slice is read from the order of the values. -/
theorem isSlice_graphs {I : Set ℝ} {w : List ℕ} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hw : w.Pairwise fun k l => f k t < f l t) (h : ∀ k, k ∈ w ↔ k ∈ S ∧ f k t ∈ I)
    (hd : ∀ i, (dot i).im = t → (dot i).re ∉ I) : (graphs S f dot).IsSlice I t w := by
  refine isSlice_iff.2 ⟨⟨w.map fun k => (f k t, k), by simp [Function.comp_def],
    by simpa [List.pairwise_map] using hw, fun x k => ?_⟩, fun x _ k hk => ?_, hd⟩
  · rw [gap_graphs_eq_zero_iff]
    simp only [List.mem_map, Prod.mk.injEq, exists_eq_right_right, h]
    constructor
    · rintro ⟨hx, hk, rfl⟩
      exact ⟨⟨hk, hx⟩, rfl⟩
    · rintro ⟨⟨hk, hx⟩, rfl⟩
      exact ⟨hx, hk, rfl⟩
  · rw [dx_graphs (gap_graphs_eq_zero_iff.1 hk).1 (hf k)]
    exact one_ne_zero

/-- A crossing is a point where two values agree. -/
theorem isLayerAt_graphs {u v : List ℕ} (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hk : k ∈ S) (hl : l ∈ S)
    (h : f k t = f l t) (h' : deriv (f l) t < deriv (f k) t) (hd : ∀ i, (dot i).im ≠ t)
    (hu : u.Pairwise fun k l => f k t < f l t) (hv : v.Pairwise fun k l => f k t < f l t)
    (hu' : ∀ m, m ∈ u ↔ m ∈ S ∧ f m t < f l t) (hv' : ∀ m, m ∈ v ↔ m ∈ S ∧ f l t < f m t)
    (hm : ∀ m ∈ S, m ≠ k → m ≠ l → f m t ≠ f l t) :
    (graphs S f dot).IsLayerAt κ t (u, .cross k l, v) := by
  refine ⟨f l t, ⟨gap_graphs_eq_zero_iff.2 ⟨hk, h⟩, gap_graphs_eq_zero_iff.2 ⟨hl, rfl⟩,
    (dx_graphs hk (hf k) _).trans_ne one_ne_zero, (dx_graphs hl (hf l) _).trans_ne one_ne_zero, ?_,
    fun m h₁ h₂ h₃ => ?_, fun i hi => hd i (congrArg Complex.im hi)⟩,
    isSlice_graphs hf hu hu' fun i hi => (hd i hi).elim,
    isSlice_graphs hf hv hv' fun i hi => (hd i hi).elim⟩
  · rw [dx_graphs hk (hf k), dx_graphs hl (hf l), dt_graphs hk (hf k), dt_graphs hl (hf l), div_one,
      div_one]
    exact neg_lt_neg h'
  · have h₃ := gap_graphs_eq_zero_iff.1 h₃
    exact hm m h₃.1 h₁ h₂ h₃.2

variable {a b c : ℕ}

/-- Slices of three seams. -/
theorem isSlice_graphs_three (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hS : ∀ l, l ∈ S ↔ l = a ∨ l = b ∨ l = c) (hd : ∀ i, (dot i).im ≠ t) (h₁ : f a t < f b t)
    (h₂ : f b t < f c t) : (graphs S f dot).IsSlice univ t [a, b, c] :=
  isSlice_graphs hf (by simp [h₁, h₂, h₁.trans h₂]) (fun l => by simp [hS])
    fun i hi => (hd i hi).elim

/-- A crossing to the left of a third seam. -/
theorem isLayerAt_graphs_left (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hS : ∀ l, l ∈ S ↔ l = a ∨ l = b ∨ l = c) (hd : ∀ i, (dot i).im ≠ t) (h₁ : f a t = f b t)
    (h₂ : f b t < f c t) (h₃ : deriv (f b) t < deriv (f a) t) :
    (graphs S f dot).IsLayerAt κ t ([], .cross a b, [c]) := by
  refine isLayerAt_graphs hf ((hS a).2 (by simp)) ((hS b).2 (by simp)) h₁ h₃ hd .nil (by simp)
    (fun m => ?_) (fun m => ?_) fun m hm ha hb => ?_
  · simp only [List.not_mem_nil, hS, false_iff, not_and, not_lt]
    rintro (rfl | rfl | rfl)
    exacts [h₁.ge, le_rfl, h₂.le]
  · simp only [List.mem_singleton, hS]
    refine ⟨fun h => ⟨.inr (.inr h), h ▸ h₂⟩, ?_⟩
    rintro ⟨rfl | rfl | rfl, h⟩
    exacts [absurd h₁ h.ne', absurd rfl h.ne, rfl]
  · obtain rfl := (((hS m).1 hm).resolve_left ha).resolve_left hb
    exact h₂.ne'

/-- A crossing to the right of a third seam. -/
theorem isLayerAt_graphs_right (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hS : ∀ l, l ∈ S ↔ l = a ∨ l = b ∨ l = c) (hd : ∀ i, (dot i).im ≠ t) (h₁ : f a t < f b t)
    (h₂ : f b t = f c t) (h₃ : deriv (f c) t < deriv (f b) t) :
    (graphs S f dot).IsLayerAt κ t ([a], .cross b c, []) := by
  refine isLayerAt_graphs hf ((hS b).2 (by simp)) ((hS c).2 (by simp)) h₂ h₃ hd (by simp) .nil
    (fun m => ?_) (fun m => ?_) fun m hm ha hb => ?_
  · simp only [List.mem_singleton, hS]
    refine ⟨fun h => ⟨.inl h, h ▸ h₁.trans_eq h₂⟩, ?_⟩
    rintro ⟨rfl | rfl | rfl, h⟩
    exacts [rfl, absurd h₂ h.ne, absurd rfl h.ne]
  · simp only [List.not_mem_nil, hS, false_iff, not_and, not_lt]
    rintro (rfl | rfl | rfl)
    exacts [(h₁.trans_eq h₂).le, h₂.le, le_rfl]
  · obtain rfl : m = a := ((hS m).1 hm).resolve_right (by tauto)
    exact (h₁.trans_eq h₂).ne

end FoamCat.SpaceFoam
