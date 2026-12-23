/-
A web in two disjoint open sets is the union of a web in each.
-/
import Canon.Lemmas.Skein.SLnCut.ArcRemoval
import Canon.Lemmas.Skein.SLnSkein.StackRelators

/-!
# The parts of a web in disjoint open sets

Each circle and each edge of a web is connected.  So if the web lies in the union of two disjoint
open sets, those of its circles and edges that lie in one of the sets form a web, and the web is
the union of these two parts.  In particular a web without points at height zero is the union of a
web above and one below, hence a stack of the two.

## Main results

* `FurtherTheory.CornerGeneration.exists_isUnion_of_subset_union`: the two parts of a web.
* `FurtherTheory.CornerGeneration.exists_isUnion_of_height_ne_zero`: the parts above and below.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {U V : Set (S × ℝ)}

/-- The circles and edges of a web that lie in an open set form a web, if the others lie in a
disjoint open set. -/
theorem exists_part (W : FramedWeb I S n) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hW : W.carrier ⊆ U ∪ V) :
    ∃ W₁ : FramedWeb I S n, W₁.frames = W.frames ∩ pairsOver U ∧ W₁.vertices = W.vertices ∩ U ∧
      ∀ k, W₁.states k = W.states k ∩ U := by
  classical
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs⟩ := W.exists_param
  have hend : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have key : ∀ {T : Set ℝ} {F : ℝ → S × ℝ}, IsPreconnected T → ContinuousOn F T →
      (∀ t ∈ T, F t ∈ W.carrier) → ∀ t ∈ T, ∀ t' ∈ T, F t ∈ U → F t' ∈ U :=
    fun {T F} hT hF hm t ht t' ht' h =>
      (hT.image F hF).subset_left_of_subset_union hU hV hUV
        (by rintro _ ⟨r, hr, rfl⟩; exact hW (hm r hr)) ⟨F t, mem_image_of_mem F ht, h⟩
        (mem_image_of_mem F ht')
  have hC : ∀ i t t', (c i t).proj ∈ U → (c i t').proj ∈ U := fun i t t' h =>
    key isPreconnected_univ (hp.1 i).1.1.continuousOn (fun r _ =>
      (FramedWeb.mem_carrier_iff_of_frames_eq hf).2 (Or.inl ⟨i, r, rfl⟩)) t trivial t' trivial h
  have hE : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ U → (e j t').proj ∈ U :=
    fun j t ht t' ht' h => key isPreconnected_Icc (hp.2.1 j).1.1.continuousOn (fun r hr =>
      (FramedWeb.mem_carrier_iff_of_frames_eq hf).2 (Or.inr ⟨j, r, hr, rfl⟩)) t ht t' ht' h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- enumerate the circles and the edges in the set
  obtain ⟨kC, gC, hgC, hrC⟩ : ∃ (k : ℕ) (g : Fin k → Fin nC), Function.Injective g ∧
      ∀ i, i ∈ range g ↔ (c i 0).proj ∈ U :=
    ⟨_, (Finset.univ.filter fun i => (c i 0).proj ∈ U).orderEmbOfFin rfl,
      RelEmbedding.injective _, fun i => by rw [Finset.range_orderEmbOfFin]; simp⟩
  obtain ⟨kE, gE, hgE, hrE⟩ : ∃ (k : ℕ) (g : Fin k → Fin nE), Function.Injective g ∧
      ∀ j, j ∈ range g ↔ (e j 0).proj ∈ U :=
    ⟨_, (Finset.univ.filter fun j => (e j 0).proj ∈ U).orderEmbOfFin rfl,
      RelEmbedding.injective _, fun j => by rw [Finset.range_orderEmbOfFin]; simp⟩
  have hrE' : ∀ x : Fin nE × Bool, x.1 ∈ range gE ↔ (endFrame e x).proj ∈ U := fun x =>
    (hrE x.1).trans ⟨hE x.1 0 h0 _ (hend x.2), hE x.1 _ (hend x.2) 0 h0⟩
  have hpE : IsWebParam n c (e ∘ gE) := hp.comp_edges hgE fun x y he _ hx =>
    (hrE' y).2 (he ▸ (hrE' x).1 hx)
  have hpar : IsWebParam n (c ∘ gC) (e ∘ gE) :=
    ⟨fun i => hpE.1 (gC i), hpE.2.1, fun i i' t t' h => (hpE.2.2.1 _ _ t t' h).imp_left (@hgC i i'),
      fun i => hpE.2.2.2.1 (gC i), hpE.2.2.2.2⟩
  refine ⟨⟨_, _, _, kC, kE, _, _, s ∘ gE, hpar, rfl, rfl, rfl⟩, ?_, ?_, fun k => ?_⟩
  · rw [hf]
    ext x
    constructor
    · rintro (hx | hx) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hx <;>
        obtain ⟨t, ht, a, b, d, -, -, hxt⟩ := id hi
      · refine ⟨Or.inl (mem_iUnion.2 ⟨_, hi⟩), ?_⟩
        rw [hxt]
        exact hC _ 0 t ((hrC _).1 (mem_range_self i))
      · refine ⟨Or.inr (mem_iUnion.2 ⟨_, hi⟩), ?_⟩
        rw [hxt]
        exact hE _ 0 h0 t ht ((hrE _).1 (mem_range_self i))
    · rintro ⟨hx | hx, hxU⟩ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hx <;>
        obtain ⟨t, ht, a, b, d, -, -, hxt⟩ := id hi
      · rw [hxt] at hxU
        obtain ⟨l, rfl⟩ := (hrC i).2 (hC i t 0 hxU)
        exact Or.inl (mem_iUnion.2 ⟨l, hi⟩)
      · rw [hxt] at hxU
        obtain ⟨l, rfl⟩ := (hrE i).2 (hE i t ht 0 h0 hxU)
        exact Or.inr (mem_iUnion.2 ⟨l, hi⟩)
  · rw [hv]
    ext p
    constructor
    · rintro ⟨hpI, x, rfl⟩
      exact ⟨⟨hpI, (gE x.1, x.2), rfl⟩, (hrE' (gE x.1, x.2)).1 (mem_range_self _)⟩
    · rintro ⟨⟨hpI, x, rfl⟩, hpU⟩
      obtain ⟨l, hl⟩ := (hrE' x).2 hpU
      obtain ⟨j, b⟩ := x
      obtain rfl : gE l = j := hl
      exact ⟨hpI, (l, b), rfl⟩
  · rw [hs]
    ext p
    constructor
    · rintro ⟨hpI, x, rfl, hk⟩
      exact ⟨⟨hpI, (gE x.1, x.2), rfl, hk⟩, (hrE' (gE x.1, x.2)).1 (mem_range_self _)⟩
    · rintro ⟨⟨hpI, x, rfl, hk⟩, hpU⟩
      obtain ⟨l, hl⟩ := (hrE' x).2 hpU
      obtain ⟨j, b⟩ := x
      obtain rfl : gE l = j := hl
      exact ⟨hpI, (l, b), rfl, hk⟩

/-- **The two parts of a web.**  A web in the union of two disjoint open sets is the union of a web
in each. -/
theorem exists_isUnion_of_subset_union (W : FramedWeb I S n) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hW : W.carrier ⊆ U ∪ V) :
    ∃ W₁ W₂ : FramedWeb I S n, FramedWeb.IsUnion W₁ W₂ W ∧ W₁.carrier ⊆ U ∧ W₂.carrier ⊆ V := by
  obtain ⟨W₁, hf₁, hv₁, hs₁⟩ := exists_part W hU hV hUV hW
  obtain ⟨W₂, hf₂, hv₂, hs₂⟩ := exists_part W hV hU hUV.symm (hW.trans (union_comm U V).subset)
  refine ⟨W₁, W₂, ⟨?_, ?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [hf₁, hf₂, ← inter_union_distrib_left]
    exact (inter_eq_left.2 fun x hx => (hW ⟨x, hx, rfl⟩ : x.1 ∈ U ∪ V)).symm
  · rw [hv₁, hv₂, ← inter_union_distrib_left]
    exact (inter_eq_left.2 fun p hp => hW (W.vertices_subset_carrier hp)).symm
  · rw [hs₁, hs₂, ← inter_union_distrib_left]
    exact (inter_eq_left.2 fun p hp => hW (W.states_subset_carrier k hp)).symm
  · rw [FramedWeb.carrier, hf₁]
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · rw [FramedWeb.carrier, hf₂]
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2

/-- **The parts above and below height zero.**  A web without points at height zero is the union
of a web at positive and one at negative heights. -/
theorem exists_isUnion_of_height_ne_zero (W : FramedWeb I S n) (h : ∀ z ∈ W.carrier, z.2 ≠ 0) :
    ∃ W₁ W₂ : FramedWeb I S n, FramedWeb.IsUnion W₁ W₂ W ∧ (∀ z ∈ W₁.carrier, 0 < z.2) ∧
      ∀ z ∈ W₂.carrier, z.2 < 0 :=
  exists_isUnion_of_subset_union W (isOpen_lt continuous_const continuous_snd)
    (isOpen_lt continuous_snd continuous_const)
    (disjoint_left.2 fun z (h : 0 < z.2) (h' : z.2 < 0) => lt_asymm h h')
    fun z hz => (h z hz).lt_or_gt.symm

end FurtherTheory.CornerGeneration
