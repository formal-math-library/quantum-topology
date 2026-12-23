/-
The components of a crossing which are not pairs of balls round vertices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CollaredBalls

/-!
# The main component of a crossing

A connected three-orbifold is cut along the boundaries of balls round its vertices, which come in
pairs, and glued again crosswise.  Then the complement of the balls becomes one component.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars.isPreconnected_image_compl`: the
  complement of the balls.
* `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars.exists_target_eq`: **the other
  components** are pairs of balls.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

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

/-- **The complement of the balls** is connected in the crossing. -/
theorem isPreconnected_image_compl :
    IsPreconnected (Ψ '' (⋃ i, ballPair (fun k => φ k) R i)ᶜ) := by
  set D : Bool × ι → Set X := fun k => (fun z => (proj (φ k z) : X)) '' ball 0 (R k / 2)
  have hD := h.areCollared hΨ.isPair
  set C : Set X := (⋃ k, D k ∪ collarPart u k '' {p | 0 ≤ cond k.1 1 (-1) * p.1})ᶜ
  have h1 {x : X} {i : ι} : x ∈ ballPair (fun k => φ k) R i ↔
      (∃ c, x ∈ D (c, i)) ∨ ∃ s, u false (0, ⟨i, s⟩) = x := by
    rw [← h.union_eq_ballPair, mem_union, mem_iUnion, ← range_comp]
    exact Iff.rfl
  have h2 {x : X} : x ∈ C ↔ (∀ k, x ∉ D k) ∧ ∀ b s, u b (0, s) ≠ x := by
    rw [mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun hx => ⟨fun k hk => hx k (.inl hk), fun b ⟨i, s⟩ hs =>
      hx (b, i) (.inr ⟨(0, s), (mul_zero (cond b 1 (-1) : ℝ)).ge, hs⟩)⟩, fun hx k => ?_⟩
    rintro (hk | ⟨⟨t, s⟩, ht : 0 ≤ cond k.1 1 (-1) * t, rfl⟩)
    · exact hx.1 k hk
    · obtain ht | ht := ht.lt_or_eq
      · exact hx.1 k ((hD.mem_iff k _).2 ht)
      · obtain rfl : t = 0 := by cases hk : k.1 <;> simpa [hk] using ht.symm
        exact hx.2 k.1 ⟨k.2, s⟩ rfl
  have h3 : IsPreconnected (Ψ '' C) := by
    refine (hD.isConnected_compl le_rfl).isPreconnected.image _ fun x hx => ?_
    obtain ⟨j, hj, h4, -⟩ := hΨ.exists_isPositive x (h2.1 hx).2
    exact ((j.continuousAt hj).congr h4).continuousWithinAt
  refine h3.subset_closure (image_mono fun x hx => ?_) ?_
  · rw [mem_compl_iff, mem_iUnion]
    rintro ⟨i, hi⟩
    obtain ⟨c, hc⟩ | ⟨s, hs⟩ := h1.1 hi
    exacts [(h2.1 hx).1 _ hc, (h2.1 hx).2 _ _ hs]
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_compl_iff, mem_iUnion, not_exists] at hx
    by_cases hC : x ∈ C
    · exact subset_closure ⟨x, hC, rfl⟩
    have h4 : ∃ s, u true (0, s) = x := by
      by_contra! h4
      refine hC (h2.2 ⟨fun k hk => hx k.2 (h1.2 (.inl ⟨k.1, hk⟩)), fun b s hs => ?_⟩)
      cases b
      exacts [hx s.1 (h1.2 (.inr ⟨s.2, hs⟩)), h4 s hs]
    obtain ⟨s, rfl⟩ := h4
    have h5 : Tendsto (fun t : ℝ => v true (t, s)) (𝓝[<] 0) (𝓝 (v true (0, s))) :=
      (((v true).continuousAt (hΨ.isPair'.mem_source _ (0, s))).comp (f := fun t : ℝ => (t, s))
        (by fun_prop)).mono_left nhdsWithin_le_nhds
    rw [hΨ.apply_of_nonpos true 0 s le_rfl]
    refine mem_closure_of_tendsto h5 ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [← hΨ.apply_of_nonpos true t s ht.le]
    refine mem_image_of_mem Ψ (h2.2 ⟨fun k hk => ?_, fun b s' hs => ?_⟩)
    · exact (neg_pos.2 ht).not_gt (((h.mem_image_iff true k.1 k.2 t s).1 hk).2.1)
    · exact ht.ne (congrArg Prod.fst (hΨ.isPair.apply_eq_iff.1 hs).2).symm

/-- **The other components** of the crossing are pairs of balls. -/
theorem exists_target_eq [TopologicalSpace X'] [ConnectedSpace X']
    {p : OpenPartialHomeomorph X' Y} (hp : p.source = univ) (hp' : IsClosed p.target) {x : X}
    (hx : ∀ i, x ∉ ballPair (fun k => φ k) R i) (hxp : Ψ x ∉ p.target) :
    ∃ i, p.target = Ψ '' ballPair (fun k => φ k) R i := by
  have ht : IsPreconnected p.target := by
    rw [← p.image_source_eq_target, hp]
    exact isPreconnected_univ.image _ (hp ▸ p.continuousOn)
  obtain ⟨x'⟩ : Nonempty X' := inferInstance
  obtain ⟨z, hz⟩ := Ψ.surjective (p x')
  have hz' : Ψ z ∈ p.target := hz ▸ p.map_source (hp ▸ mem_univ x')
  have h1 : ∃ i, z ∈ ballPair (fun k => φ k) R i := by
    by_contra! h1
    exact hxp ((h.isPreconnected_image_compl hΨ).subset_isClopen ⟨hp', p.open_target⟩
      ⟨_, ⟨z, by simpa using h1, rfl⟩, hz'⟩ ⟨x, by simpa using hx, rfl⟩)
  obtain ⟨i, hi⟩ := h1
  exact ⟨i, subset_antisymm (ht.subset_isClopen (h.isClopen_image hΨ i) ⟨_, hz', z, hi, rfl⟩)
    ((h.isPreconnected_image hΨ i).subset_isClopen ⟨hp', p.open_target⟩ ⟨_, ⟨z, hi, rfl⟩, hz'⟩)⟩

end FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars
