/-
The collars of a crossing of a three-orbifold at its vertices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.MainComponent

/-!
# The collars of a crossing

A connected three-orbifold is cut along the boundaries of balls round its vertices, which come in
pairs, and glued again crosswise.  The complement of the balls becomes the main component.  It
contains the second one of the new collars, and the first one lies in the other components.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars.apply_mem_target_iff`
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X Y X' Z ι : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] [TopologicalSpace Y] [OrbifoldSpace I Y]
  [TopologicalSpace Z] {T : MetricFrame I X 3} {T' : MetricFrame I Y 3} {F : QuaternionBundle T}
  {φ : Bool × ι → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I
    (EuclideanSpace ℝ (Fin 3)) (Cover I X) ∞} {R : Bool × ι → ℝ}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Z) X} {r : ℝ → ℝ} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [OrbifoldSpace I' (Σ _ : ι, Z)]
  {S : MetricFrame I' (Σ _ : ι, Z) 2} {v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Z) Y}
  {Ψ : X ≃ Y} [Finite ι] [CompactSpace Z] [ConnectedSpace Z] [ConnectedSpace X]
  (h : F.AreVertexCollars φ R u r) (hΨ : Join.IsFrameCrossing S T T' u v Ψ)
include h hΨ

omit [T2Space X] [Finite ι] [CompactSpace Z] [ConnectedSpace Z] [ConnectedSpace X] in
/-- The points of the collars in the pairs of balls. -/
private theorem apply_mem_image_iff (b : Bool) (i : ι) (z : ℝ × Σ _ : ι, Z) :
    v b z ∈ Ψ '' ballPair (fun k => φ k) R i ↔ b = false ∧ z.2.1 = i := by
  obtain ⟨t, s⟩ := z
  have h1 (c : Bool) : u c (t, s) ∈ ballPair (fun k => φ k) R i ↔ c = decide (0 < t) ∧ s.1 = i := by
    have h2 : u c (t, s) ∈ (fun s => u false (0, s)) '' range (Sigma.mk i) ↔
        c = false ∧ t = 0 ∧ s.1 = i := by
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, h2⟩
        obtain ⟨rfl, h3⟩ := hΨ.isPair.apply_eq_iff.1 h2
        obtain ⟨⟩ := h3
        exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨s, ⟨s.2, rfl⟩, rfl⟩
    rw [← h.union_eq_ballPair, mem_union, mem_iUnion, h2]
    simp only [h.mem_image_iff, exists_eq_left]
    cases c
    · simp [le_iff_lt_or_eq, or_and_right]
    · simp
  obtain ht | ht := le_or_gt t 0
  · rw [← hΨ.apply_of_nonpos b t s ht, Ψ.injective.mem_set_image, h1, decide_eq_false ht.not_gt]
  · rw [← Bool.not_not b, ← hΨ.apply_of_pos (!b) t s ht, Ψ.injective.mem_set_image, h1,
      decide_eq_true ht]
    simp

/-- **The main component** of a crossing contains the second collar and does not meet the first
one. -/
theorem apply_mem_target_iff [TopologicalSpace X'] [ConnectedSpace X']
    {p : OpenPartialHomeomorph X' Y} (hp : p.source = univ) (hp' : IsClosed p.target) {x : X}
    (hx : ∀ i, x ∉ ballPair (fun k => φ k) R i) (hxp : Ψ x ∈ p.target) {b : Bool}
    {z : ℝ × Σ _ : ι, Z} : v b z ∈ p.target ↔ b = true := by
  have ht : IsPreconnected p.target := by
    rw [← p.image_source_eq_target, hp]
    exact isPreconnected_univ.image _ (hp ▸ p.continuousOn)
  constructor
  · intro h1
    by_contra h2
    have h3 := (h.apply_mem_image_iff hΨ b z.2.1 z).2 ⟨by simpa using h2, rfl⟩
    obtain ⟨y, hy, h4⟩ := ht.subset_isClopen (h.isClopen_image hΨ z.2.1) ⟨_, h1, h3⟩ hxp
    exact hx _ (Ψ.injective h4 ▸ hy)
  · rintro rfl
    refine (h.isPreconnected_image_compl hΨ).subset_isClopen ⟨hp', p.open_target⟩
      ⟨_, ⟨x, by simpa using hx, rfl⟩, hxp⟩ ?_
    obtain ⟨y, hy⟩ := Ψ.surjective (v true z)
    refine ⟨y, fun h1 => ?_, hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    exact absurd ((h.apply_mem_image_iff hΨ true i z).1 ⟨y, hi, hy⟩).1 (by simp)

end FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars
