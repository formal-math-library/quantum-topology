/-
Two markings of an annulus which differ in the distinguished edge.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartModels
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.WithoutCuts

/-!
# The markings without cuts of an annulus

The graph of such a marking runs from one boundary circle to the other and has two edges.  A map
which exchanges the circles preserves the graph and exchanges the edges.

## Main result

* `FurtherTheorems.MaximalMarkings.exists_annulus_pair`: either edge may be distinguished.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar BordismPresentation FurtherTheory
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- A segment of the negative imaginary axis. -/
theorem segment_axis {s t : ℝ} (h : s ≤ t) : segment ℝ (-(s * Complex.I)) (-(t * Complex.I)) =
    (fun u : ℝ => -(u * Complex.I)) '' Icc s t := by
  rw [← segment_eq_Icc h]
  exact (image_segment ℝ (-(LinearMap.toSpanSingleton ℝ ℂ Complex.I)).toAffineMap s t).symm.trans
    (by simp)

/-- The map `w ↦ -1 / w` turns the segments of the negative imaginary axis on the two sides of `-i`
into each other. -/
theorem image_axis {s t : ℝ} (hs : 0 < s) (h : s ≤ t) :
    (fun w : ℂ => -(2 / 2) * w⁻¹) '' segment ℝ (-(s * Complex.I)) (-(t * Complex.I)) =
      segment ℝ (-((t⁻¹ : ℝ) * Complex.I)) (-((s⁻¹ : ℝ) * Complex.I)) := by
  have ht := hs.trans_le h
  rw [segment_axis h, segment_axis (inv_anti₀ hs h), image_image]
  have hmap : ∀ u : ℝ, u ≠ 0 → -(2 / 2) * (-(u * Complex.I))⁻¹ = -((u⁻¹ : ℝ) * Complex.I) := by
    intro u hu
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    push_cast
    rw [inv_neg, mul_inv, Complex.inv_I]
    ring
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu0 := hs.trans_le hu.1
    exact ⟨u⁻¹, ⟨inv_anti₀ hu0 hu.2, inv_anti₀ hs hu.1⟩, (hmap u hu0.ne').symm⟩
  · rintro ⟨u, hu, rfl⟩
    have hu0 := (inv_pos.2 ht).trans_le hu.1
    refine ⟨u⁻¹, ⟨?_, ?_⟩, ?_⟩
    · rw [← inv_inv s]
      exact inv_anti₀ hu0 hu.2
    · rw [← inv_inv t]
      exact inv_anti₀ (inv_pos.2 ht) hu.1
    · simpa using hmap u⁻¹ (inv_ne_zero hu0.ne')

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- An annulus has two markings without cuts which have the same edges, but of which different edges
are distinguished.  They are not isotopic. -/
theorem exists_annulus_pair (X : ESurface I S) (hS : IsOfType S 0 2 0) :
    ∃ (M M' : Marking X) (A B : Set S), M.curves = ∅ ∧ M'.curves = ∅ ∧ M.edges = {A, B} ∧
      M'.edges = {A, B} ∧ M.distinguished = {A} ∧ M'.distinguished = {B} ∧ A ≠ B ∧
      (⟦M⟧ : MarkingClass X) ≠ ⟦M'⟧ := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ X.finrank_eq_two
  obtain ⟨ψ, hψ, hb, hint⟩ := exists_isPieceChart X (R := 2) (a := {0}) two_pos
    (by norm_num) (by simp) (by simp) (by simpa using hS)
  let L (t : ℝ) : Set ℂ := segment ℝ (-Complex.I) (-(t * Complex.I))
  have hG : IsStandardGraph 2 {0} {L 2, L (1 / 2)} {L 2} := by
    refine ⟨by norm_num, by simp, -Complex.I, by norm_num, by norm_num, ?_, ?_⟩
    · simp [L, vertices, image_insert_eq, div_eq_inv_mul]
    · simp [L]
  let ρ : ℂ → ℂ := fun w => -(2 / 2) * w⁻¹
  have hρ : ρ '' L 2 = L (1 / 2) ∧ ρ '' L (1 / 2) = L 2 := by
    have h₁ := image_axis one_pos one_le_two
    have h₂ := image_axis (s := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    simp only [Complex.ofReal_one, one_mul, inv_one, one_div, inv_inv] at h₁ h₂
    refine ⟨h₁.trans ?_, ?_⟩
    · rw [segment_symm]
      simp [L]
    · simp only [L, one_div]
      rw [segment_symm, h₂]
  -- the lowest point of the surface lies on one of the edges only
  have hp : -(2 * Complex.I) ∈ holedDisc 2 {0} := by
    refine (hG.edge (mem_insert _ _)).1 ?_
    simpa [L] using right_mem_segment ℝ (-Complex.I) (-(2 * Complex.I))
  have hpA : ψ (-(2 * Complex.I)) ∈ ψ '' L 2 :=
    mem_image_of_mem ψ (by simpa [L] using right_mem_segment ℝ (-Complex.I) (-(2 * Complex.I)))
  have hpB : ψ (-(2 * Complex.I)) ∉ ψ '' L (1 / 2) := by
    rintro ⟨z, hz, e⟩
    obtain rfl := hb.injOn ((hG.edge (mem_insert_of_mem _ rfl)).1 hz) hp e
    have := (convex_closedBall (0 : ℂ) 1).segment_subset (by simp) (by simp; norm_num) hz
    norm_num at this
  have hpb : ψ (-(2 * Complex.I)) ∈ I.boundary S := by
    rw [← ModelWithCorners.compl_interior, ← hint]
    rintro ⟨z, hz, e⟩
    obtain rfl := hb.injOn (openHoledDisc_subset 2 _ hz) hp e
    simp [openHoledDisc] at hz
  obtain ⟨M, hM, he, hd⟩ := Marking.exists_of_isPieceChart hG hψ hint (by simp)
    fun A hA => (hG.edge hA).2
  obtain ⟨hψ', hint', -⟩ := isPieceChart_flip hψ (by norm_num) (ρ := ρ) (by simp [ρ])
  obtain ⟨M', hM', he', hd'⟩ := Marking.exists_of_isPieceChart hG hψ' (hint'.trans hint) (by simp)
    fun A hA => (hG.edge hA).2
  refine ⟨M, M', ψ '' L 2, ψ '' L (1 / 2), hM, hM', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he, image_pair]
  · rw [he', image_pair, image_comp, image_comp, hρ.1, hρ.2, pair_comm]
  · rw [hd, image_singleton]
  · rw [hd', image_singleton, image_comp, hρ.1]
  · exact fun e => hpB (e ▸ hpA)
  · intro e
    obtain ⟨h, -, -, -, -, hD⟩ := Quotient.exact e
    rw [hd, hd', image_singleton, image_singleton, image_singleton, image_comp, hρ.1,
      singleton_eq_singleton_iff] at hD
    exact hpB (hD ▸ ⟨_, hpA, h.2 _ hpb⟩)

end FurtherTheorems.MaximalMarkings
