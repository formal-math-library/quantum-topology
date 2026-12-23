/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.GermMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRays
import Canon.Lemmas.FurtherTheorems.SLnInjective.WebGluing

/-!
# Pictures over the interior of the surface may be replaced

If a web is a picture in a chart over the interior of the surface, then every other picture which is
a web near each of its points, and which differs from the first one only in a compact part of the
chart, can be put in its place.

## Main results

* `FurtherTheorems.SLnInjective.exists_picture_replaced`: the web with the other picture.
-/

open Set Filter Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n : ℕ} {φ : Space → S × ℝ} {B U K : Set Space}
  {W : FramedWeb (𝓡∂ 2) S n} {A A' : Set (TangentPair (𝓡 3) Space)} {V V' : Set Space}

/-- **A picture over the interior may be replaced by another one** that differs from it only in a
compact part `K` of the open part `U` of the region `B`. -/
theorem exists_picture_replaced (hφ : IsOpenChart (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ U)
    (hint : ∀ q ∈ U, (φ q).1 ∈ (𝓡∂ 2).interior S) (hUB : U ⊆ B) (hinj : InjOn φ B)
    (hcont : ContinuousOn φ B) (hK : IsCompact K) (hKU : K ⊆ U)
    (hW : W.HasPicture φ B A V fun _ => ∅)
    (hA : ∀ x : TangentPair (𝓡 3) Space, x.1 ∈ B → x.1 ∉ K → (x ∈ A' ↔ x ∈ A))
    (hV : ∀ q ∈ B, q ∉ K → (q ∈ V' ↔ q ∈ V)) (hc : IsCompact (Sigma.fst '' A' ∩ B))
    (hA' : ∀ q ∈ K, q ∈ Sigma.fst '' A' → IsInnerWebAt A' n V' q) (hfin : (V' ∩ K).Finite)
    (hV' : V' ∩ K ⊆ Sigma.fst '' A') :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W'.HasPicture φ B A' V' (fun _ => ∅) ∧ W'.states = W.states ∧
      FramedWeb.AgreeOutside (φ '' K) W W' := by
  obtain ⟨hWf, hWv, hWs⟩ := hW
  have hKB : K ⊆ B := hKU.trans hUB
  set N : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
    W.frames \ pairsOver (φ '' K) ∪ tangentPairMap φ '' (A' ∩ pairsOver K) with hN
  set X : Set (S × ℝ) := W.vertices \ φ '' K ∪ φ '' (V' ∩ K) with hX
  have hmemK : ∀ {q}, q ∈ B → (φ q ∈ φ '' K ↔ q ∈ K) := fun hq =>
    ⟨fun ⟨q', hq', he⟩ => hinj (hKB hq') hq he ▸ hq', mem_image_of_mem φ⟩
  have hst : ∀ {q}, q ∈ B → ∀ k, φ q ∉ W.states k := fun {q} hq k h => by
    have h1 := (hWs k).subset ⟨h, mem_image_of_mem φ hq⟩
    rw [empty_inter, image_empty] at h1
    exact h1
  have hNb : ∀ {q}, q ∈ B → ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1 = φ q →
      (x ∈ N ↔ ∃ y ∈ A', y.1 = q ∧ tangentPairMap φ y = x) := by
    intro q hq x hx
    by_cases hqK : q ∈ K
    · constructor
      · rintro (h | ⟨y, hy, rfl⟩)
        · exact absurd (show x.1 ∈ φ '' K from hx ▸ mem_image_of_mem φ hqK) h.2
        · exact ⟨y, hy.1, hinj (hKB hy.2) hq hx, rfl⟩
      · rintro ⟨y, hy, rfl, rfl⟩
        exact Or.inr ⟨y, ⟨hy, hqK⟩, rfl⟩
    · have h1 : x ∈ N ↔ x ∈ W.frames := by
        constructor
        · rintro (h | ⟨y, hy, rfl⟩)
          · exact h.1
          · exact absurd (hinj (hKB hy.2) hq hx ▸ hy.2) hqK
        · exact fun h => Or.inl ⟨h, fun h' => hqK ((hmemK hq).1 (hx ▸ h'))⟩
      rw [h1]
      constructor
      · intro h
        obtain ⟨y, hy, rfl⟩ := hWf.subset ⟨h, q, hq, hx.symm⟩
        obtain rfl := hinj hy.2 hq hx
        exact ⟨y, (hA y hq hqK).2 hy.1, rfl, rfl⟩
      · rintro ⟨y, hy, rfl, rfl⟩
        exact (hWf.superset ⟨y, ⟨(hA y hq hqK).1 hy, hq⟩, rfl⟩).1
  have hXb : ∀ {q}, q ∈ B → (φ q ∈ X ↔ q ∈ V') := by
    intro q hq
    by_cases hqK : q ∈ K
    · constructor
      · rintro (h | ⟨q', hq', he⟩)
        · exact absurd (mem_image_of_mem φ hqK) h.2
        · exact hinj (hKB hq'.2) hq he ▸ hq'.1
      · exact fun h => Or.inr ⟨q, ⟨h, hqK⟩, rfl⟩
    · rw [hV q hq hqK]
      constructor
      · rintro (h | ⟨q', hq', he⟩)
        · obtain ⟨q', hq', he⟩ := hWv.subset ⟨h.1, mem_image_of_mem φ hq⟩
          exact hinj hq'.2 hq he ▸ hq'.1
        · exact absurd (hinj (hKB hq'.2) hq he ▸ hq'.2) hqK
      · exact fun h => Or.inl ⟨(hWv.superset ⟨q, ⟨h, hq⟩, rfl⟩).1, fun h' => hqK ((hmemK hq).1 h')⟩
  have hNo : ∀ p ∉ φ '' K, ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1 = p →
      (x ∈ N ↔ x ∈ W.frames) := by
    rintro p hp x rfl
    refine ⟨fun h => h.elim And.left ?_, fun h => Or.inl ⟨h, hp⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact absurd (mem_image_of_mem φ hy.2) hp
  have hXo : ∀ p ∉ φ '' K, (p ∈ X ↔ p ∈ W.vertices) := fun p hp =>
    ⟨fun h => h.elim And.left fun h' => absurd (image_mono inter_subset_right h') hp,
      fun h => Or.inl ⟨h, hp⟩⟩
  have hcar : Sigma.fst '' N = (W.carrier \ φ '' U) ∪ φ '' (Sigma.fst '' A' ∩ B) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hp : x.1 ∈ φ '' B
      · obtain ⟨q, hq, hqx⟩ := hp
        obtain ⟨y, hy, rfl, -⟩ := (hNb hq x hqx.symm).1 hx
        exact Or.inr ⟨_, ⟨⟨y, hy, rfl⟩, hq⟩, hqx⟩
      · exact Or.inl ⟨⟨x, (hNo _ (fun h => hp (image_mono hKB h)) x rfl).1 hx, rfl⟩,
          fun h => hp (image_mono hUB h)⟩
    · rintro (⟨⟨x, hx, rfl⟩, h⟩ | ⟨_, ⟨⟨y, hy, rfl⟩, hq⟩, rfl⟩)
      · exact ⟨x, (hNo _ (fun h' => h (image_mono hKU h')) x rfl).2 hx, rfl⟩
      · exact ⟨_, (hNb hq _ rfl).2 ⟨y, hy, rfl, rfl⟩, rfl⟩
  have hcompact : IsCompact (Sigma.fst '' N) := by
    rw [hcar]
    exact ((isCompact_carrier W).diff (hφ.isOpen_image U subset_rfl hφ.isOpen)).union
      (hc.image_of_continuousOn (hcont.mono inter_subset_right))
  have hsubW : ∀ p ∉ φ '' K, p ∈ W.carrier → p ∈ Sigma.fst '' N := by
    rintro _ hp ⟨x, hx, rfl⟩
    exact ⟨x, (hNo _ hp x rfl).2 hx, rfl⟩
  have hKc : _root_.IsClosed (φ '' K) := (hK.image_of_continuousOn (hcont.mono hKB)).isClosed
  obtain ⟨W', h1, h2, h3⟩ := exists_framedWeb (V := X) (T := W.states) hcompact (fun p hp => by
      by_cases hpK : p ∈ φ '' K
      · obtain ⟨q, hq, rfl⟩ := hpK
        have hqA : q ∈ Sigma.fst '' A' := by
          obtain ⟨x, hx, hxq⟩ := hp
          obtain ⟨y, hy, hyq, -⟩ := (hNb (hKB hq) x hxq).1 hx
          exact ⟨y, hy, hyq⟩
        refine Or.inl ⟨hint q (hKU hq), hst (hKB hq), (hA' q hq hqA).image hφ (hKU hq) ?_
          (hXb (hKB hq)).symm⟩
        filter_upwards [(hφ.isOpen_image U subset_rfl hφ.isOpen).mem_nhds
          (mem_image_of_mem φ (hKU hq))] with p hp x hx
        obtain ⟨q', hq', rfl⟩ := hp
        rw [hNb (hUB hq') x hx]
        constructor
        · rintro ⟨y, hy, rfl, rfl⟩
          exact ⟨y, ⟨hy, hq'⟩, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, hy.1, hinj (hUB hy.2) (hUB hq') hx, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := hp
        refine (isWebAt_framedWeb W ⟨x, (hNo _ hpK x rfl).1 hx, rfl⟩).congr ?_ (hXo _ hpK).symm
          fun k => Iff.rfl
        filter_upwards [hKc.isOpen_compl.mem_nhds hpK] with q hq y hy
        exact (hNo q hq y hy).symm)
    (W.finite_vertices.sdiff.union (hfin.image φ)) W.finite_states (by
      rintro p (hp | ⟨q, hq, rfl⟩)
      · exact hsubW p hp.2 (W.vertices_subset_carrier hp.1)
      · obtain ⟨y, hy, rfl⟩ := hV' hq
        exact ⟨_, (hNb (hKB hq.2) _ rfl).2 ⟨y, hy, rfl, rfl⟩, rfl⟩)
    (fun k p hp => hsubW p (fun ⟨q, hq, he⟩ => hst (hKB hq) k (he ▸ hp))
      (W.states_subset_carrier k hp)) (by
      intro p hp q hq hpq h4
      obtain ⟨nC, nE, c, e, s, h5, -, -, hs⟩ := W.exists_param
      obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro (mem_iUnion.1 hp) (mem_iUnion.1 hq)
      rw [hs] at hk hl
      obtain ⟨⟨hpb, x, rfl, -⟩, hqb, y, rfl, -⟩ := And.intro hk hl
      rw [h5.2.2.2.2.2.2.1 x y hpb hqb hpq h4])
  refine ⟨W', ⟨?_, ?_, fun k => h3 ▸ hWs k⟩, h3, ?_, ?_, fun k => by rw [h3]⟩
  · rw [h1]
    ext x
    constructor
    · rintro ⟨hx, q, hq, hqx⟩
      obtain ⟨y, hy, rfl, rfl⟩ := (hNb hq x hqx.symm).1 hx
      exact ⟨y, ⟨hy, hq⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hNb hy.2 _ rfl).2 ⟨y, hy.1, rfl, rfl⟩, mem_image_of_mem φ hy.2⟩
  · rw [h2]
    ext p
    constructor
    · rintro ⟨hp, q, hq, rfl⟩
      exact ⟨q, ⟨(hXb hq).1 hp, hq⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(hXb hq.2).2 hq.1, mem_image_of_mem φ hq.2⟩
  · rw [h1]
    exact Set.ext fun x => and_congr_left fun hx => (hNo _ hx x rfl).symm
  · rw [h2]
    exact Set.ext fun p => and_congr_left fun hp => (hXo p hp).symm

end FurtherTheorems.SLnInjective
