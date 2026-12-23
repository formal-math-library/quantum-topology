/-
In the join of the cylinder the part about the slits is replaced by a ring.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Necks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Extend

/-!
# The ring in the join

The cylinder is cut along the boundaries of two tubes into the part about the slits and the rest.
In the join the same cuts lead from the product of the surface and a ring to the rest.

## Main results

* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin.isCut`: the join is cut there.
-/

open scoped Manifold ContDiff
open Set Real Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {S Y Y' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [TopologicalSpace Z] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ}

/-- The points of the first part in the ring come from the part about the slits. -/
private theorem mem_ring_iff (hΨ : IsCrossing oS o o' u v Ψ) (h : IsCylinderJoin o oZ u i r t)
    {U : Set (ℝ × Y)} {c : ℝ} (hU : ∀ x, x ∈ U ↔ x ∈ slits (collarTube u) ∨
      ∃ b s w, 1 < ‖w‖ ∧ ‖w‖ < c ∧ collarTube u (copy b s, fold w) = x)
    {q : ℝ × Y} (hq : q ∈ i.source) : i q ∈ r '' {p | c⁻¹ < ‖p.2‖ ∧ ‖p.2‖ < c} ↔ q ∈ U := by
  have hfold (w : ℂ) (hw : w ≠ 0) : fold (-w⁻¹) = fold w :=
    (fold_eq_fold_iff (neg_ne_zero.2 (inv_ne_zero hw)) hw).2 (.inr rfl)
  have hnorm (w : ℂ) : ‖-w⁻¹‖ = ‖w‖⁻¹ := by rw [norm_neg, norm_inv]
  rw [hU]
  constructor
  · rintro ⟨⟨s, w⟩, ⟨hw : c⁻¹ < ‖w‖, hw' : ‖w‖ < c⟩, hz⟩
    have hc : 0 < c := (norm_nonneg w).trans_lt hw'
    have hw0 : w ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hc).trans hw)
    have hw1 : ‖w‖ ≠ 1 := fun h1 =>
      (h.compl_target.superset ⟨(s, w), h1, hz⟩ : i q ∉ i.target) (i.map_source hq)
    rcases hw1.lt_or_gt with h1 | h1
    · rw [h.apply_eq_inr s w hw0 h1] at hz
      refine .inr ⟨false, s, -w⁻¹, ?_, ?_, ?_⟩
      · rw [hnorm]
        exact (one_lt_inv₀ (norm_pos_iff.2 hw0)).2 h1
      · rw [hnorm]
        exact inv_lt_of_inv_lt₀ hc hw
      · rw [hfold w hw0]
        exact i.injOn (hΨ.mem_source h hw0 hw1) hq hz
    · rw [h.apply_eq_inl s w h1] at hz
      exact .inr ⟨true, s, w, h1, hw', i.injOn (hΨ.mem_source h hw0 hw1) hq hz⟩
  · rintro (h1 | ⟨b, s, w, h1, h2, rfl⟩)
    · exact absurd h1 (h.source_left.subset hq)
    have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
    have hc : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ (h1.trans h2)
    cases b
    · have h3 : ‖-w⁻¹‖ < 1 := by
        rw [hnorm]
        exact inv_lt_one_of_one_lt₀ h1
      refine ⟨(s, -w⁻¹), ⟨?_, h3.trans (h1.trans h2)⟩, ?_⟩
      · show c⁻¹ < ‖-w⁻¹‖
        rw [hnorm]
        exact inv_strictAnti₀ (one_pos.trans h1) h2
      · rw [h.apply_eq_inr s _ (neg_ne_zero.2 (inv_ne_zero hw0)) h3, hfold w hw0]
        rfl
    · exact ⟨(s, w), ⟨hc.trans h1, h2⟩, h.apply_eq_inl s w h1⟩

/-- In the join the part about the slits is replaced by a ring. -/
theorem IsCylinderJoin.isCut {η η' : Type*} {K : η → Type*} {K' : η' → Type*}
    [∀ k, TopologicalSpace (K k)] [∀ k, TopologicalSpace (K' k)] (hΨ : IsCrossing oS o o' u v Ψ)
    (h : IsCylinderJoin o oZ u i r t) {n : ∀ k, OpenPartialHomeomorph (ℝ × K k) (ℝ × Y)}
    {n' : ∀ k, OpenPartialHomeomorph (ℝ × K' k) (ℝ × Y)} {U V : Set (ℝ × Y)} (hc : IsCut n n' U V)
    (hU : ∀ x, x ∈ U ↔ x ∈ slits (collarTube u) ∨ ∃ b s w, 1 < ‖w‖ ∧ ‖w‖ < exp (4 * π) ∧
      collarTube u (copy b s, fold w) = x)
    (hn : ∀ k, (n k).target ⊆ i.source) (hn' : ∀ k, (n' k).target ⊆ i.source) :
    IsCut (fun k => (n k).trans i) (fun k => (n' k).trans i)
      (r '' {p | exp (-(4 * π)) < ‖p.2‖ ∧ ‖p.2‖ < exp (4 * π)}) (i '' V) := by
  have hR {q : ℝ × Y} (hq : q ∈ i.source) :
      i q ∈ r '' {p | exp (-(4 * π)) < ‖p.2‖ ∧ ‖p.2‖ < exp (4 * π)} ↔ q ∈ U := by
    rw [exp_neg]
    exact mem_ring_iff hΨ h hU hq
  have hV : V ⊆ i.source := fun q hq => h.source_left.superset fun h1 =>
    disjoint_left.1 hc.disjoint ((hU q).2 (.inl h1)) hq
  have hVi {q : ℝ × Y} (hq : q ∈ i.source) : i q ∈ i '' V ↔ q ∈ V :=
    ⟨fun ⟨q', hq', h1⟩ => i.injOn (hV hq') hq h1 ▸ hq', fun h1 => ⟨q, h1, rfl⟩⟩
  have hns (k) {x : ℝ} (hx : x ∈ Ioo (-1) 1) (y : K k) : n k (x, y) ∈ i.source :=
    hn k ((n k).map_source ((hc.source_eq k).superset ⟨hx, trivial⟩))
  have hns' (k) {x : ℝ} (hx : x ∈ Ioo (-1) 1) (y : K' k) : n' k (x, y) ∈ i.source :=
    hn' k ((n' k).map_source ((hc.source_eq' k).superset ⟨hx, trivial⟩))
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by simp
  refine ⟨r.isOpen_image_of_subset_source ?_ fun p hp => h.source_right.superset ?_,
    i.isOpen_image_of_subset_source hc.isOpen_right hV, disjoint_left.2 ?_, ?_, fun k => ?_,
    fun k => ?_,
    fun k x y h1 h2 => (hR (hns k ⟨h1, h2.trans one_pos⟩ y)).2 (hc.mem_left k x y h1 h2),
    fun k x y h1 h2 => ⟨_, hc.mem_right k x y h1 h2, rfl⟩,
    fun k x y h1 h2 => ⟨_, hc.mem_right' k x y h1 h2, rfl⟩, fun k x y h1 h2 =>
      (hR (hns' k ⟨(neg_lt_zero.2 one_pos).trans h1, h2⟩ y)).2 (hc.mem_left' k x y h1 h2)⟩
  · exact (isOpen_lt continuous_const continuous_snd.norm).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  · exact norm_pos_iff.1 ((exp_pos _).trans hp.1)
  · rintro _ h1 ⟨q, hq, rfl⟩
    exact disjoint_left.1 hc.disjoint ((hR (hV hq)).1 h1) hq
  · ext z
    simp only [mem_compl_iff, mem_union, mem_iUnion, mem_range, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      have hz : z ∈ i.target := by
        by_contra hz
        obtain ⟨p, hp : ‖p.2‖ = 1, rfl⟩ := h.compl_target.subset hz
        refine h1 ⟨p, ⟨?_, ?_⟩, rfl⟩ <;> rw [hp]
        · exact exp_lt_one_iff.2 (by linarith [pi_pos])
        · exact one_lt_exp_iff.2 (by linarith [pi_pos])
      obtain ⟨q, hq, rfl⟩ := i.image_source_eq_target.superset hz
      rw [hR hq] at h1
      rw [hVi hq] at h2
      rcases hc.mem_or q with h3 | h3 | ⟨k, y, rfl⟩ | ⟨k, y, rfl⟩
      · exact absurd h3 h1
      · exact absurd h3 h2
      · exact .inl ⟨k, y, rfl⟩
      · exact .inr ⟨k, y, rfl⟩
    · rintro (⟨k, y, rfl⟩ | ⟨k, y, rfl⟩)
      · have h1 := hns k h0 y
        exact ⟨(hR h1).not.2 (hc.notMem k y), (hVi h1).not.2 (hc.symm.notMem' k y)⟩
      · have h1 := hns' k h0 y
        exact ⟨(hR h1).not.2 (hc.notMem' k y), (hVi h1).not.2 (hc.symm.notMem k y)⟩
  · rw [(n k).trans_source, hc.source_eq]
    exact inter_eq_left.2 fun p hp => hns k hp.1 p.2
  · rw [(n' k).trans_source, hc.source_eq']
    exact inter_eq_left.2 fun p hp => hns' k hp.1 p.2

end FurtherProofs.InstantonKnot.Join
