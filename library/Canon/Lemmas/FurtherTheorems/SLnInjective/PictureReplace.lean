/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.GermMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.LocalWebMaps
import Canon.Lemmas.FurtherTheorems.SLnInjective.WebStars
import Canon.Lemmas.Skein.SLnSkein.StackRelators
import Canon.Lemmas.Skein.SLnSkein.StateWeight
import Canon.Lemmas.Skein.SLnSkein.VertexCount

/-!
# Pictures at a wall may be replaced

If a web shows a picture in a half-ball at a wall, then every other picture which is a web near each
of its points, and which is the same near the sides of the half-ball, can be put in its place.

## Main definitions

* `FurtherTheorems.SLnInjective.IsWallPicture K A V T A' V' T'`: the picture with a prime is another
  one which differs only in the compact set `K`.

## Main results

* `FurtherTheorems.SLnInjective.exists_replace`: the web with the other picture.
-/

open Set Filter Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ}

/-- In the compact part `K` of the open half-ball the picture `A'`, `V'`, `T'` is a web near each of
its points, and in the rest of the half-ball it is the picture `A`, `V`, `T`. -/
structure IsWallPicture (K : Set (EuclideanHalfSpace 2 × ℝ))
    (A : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)))
    (V : Set (EuclideanHalfSpace 2 × ℝ)) (T : Fin n → Set (EuclideanHalfSpace 2 × ℝ))
    (A' : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)))
    (V' : Set (EuclideanHalfSpace 2 × ℝ)) (T' : Fin n → Set (EuclideanHalfSpace 2 × ℝ)) :
    Prop where
  /-- The set is compact. -/
  isCompact : IsCompact K
  /-- It is in the open half-ball. -/
  subset : K ⊆ openHalfBall
  /-- Outside it the oriented framed points are the same. -/
  frames : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
    x.1 ∈ standardHalfBall → x.1 ∉ K → (x ∈ A' ↔ x ∈ A)
  /-- The vertices are in the set or the same. -/
  vertices : ∀ q ∈ standardHalfBall, q ∉ K → (q ∈ V' ↔ q ∈ V)
  /-- The end points are in the set or the same. -/
  states : ∀ k, ∀ q ∈ standardHalfBall, q ∉ K → (q ∈ T' k ↔ q ∈ T k)
  /-- The new points are a compact set. -/
  points : IsCompact (Sigma.fst '' A' ∩ standardHalfBall)
  /-- They are locally a web. -/
  isWebAt : ∀ p ∈ K, p ∈ Sigma.fst '' A' → IsWebAt A' V' T' p
  /-- There are finitely many new vertices, and they are among the points. -/
  finite_vertices : (V' ∩ K).Finite ∧ V' ∩ K ⊆ Sigma.fst '' A'
  /-- There are finitely many new end points, and they are among the points. -/
  finite_states : ∀ k, (T' k ∩ K).Finite ∧ T' k ∩ K ⊆ Sigma.fst '' A'

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {W : FramedWeb (𝓡∂ 2) S n}
  {K : Set (EuclideanHalfSpace 2 × ℝ)}
  {A A' : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
  {V V' : Set (EuclideanHalfSpace 2 × ℝ)} {T T' : Fin n → Set (EuclideanHalfSpace 2 × ℝ)}

/-- **A picture at a wall may be replaced by another one** with the same sides, if the heights of
the new ends are different from one another and from those of the other ends on the wall. -/
theorem exists_replace (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    (hW : W.HasPicture (Prod.map ψ f) standardHalfBall A V T)
    (h : IsWallPicture K A V T A' V' T')
    (hnew : ∀ p ∈ (⋃ k, T' k) ∩ standardHalfBall, ∀ q ∈ (⋃ k, T' k) ∩ standardHalfBall,
      p.2 = q.2 → p = q)
    (hold : ∀ p ∈ (⋃ k, T' k) ∩ standardHalfBall, ∀ q ∈ ⋃ k, W.states k,
      q ∉ Prod.map ψ f '' standardHalfBall → connectedComponentIn ((𝓡∂ 2).boundary S) q.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ p.1) → q.2 ≠ f p.2) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W'.HasPicture (Prod.map ψ f) standardHalfBall A' V' T' ∧
      FramedWeb.AgreeOutside (Prod.map ψ f '' standardHalfBall) W W' := by
  set Φ : EuclideanHalfSpace 2 × ℝ → S × ℝ := Prod.map ψ f with hΦ
  obtain ⟨hWf, hWv, hWs⟩ := hW
  have hinj : ∀ {q q'}, q ∈ standardHalfBall → q' ∈ standardHalfBall → Φ q = Φ q' → q = q' :=
    fun hq hq' he => Prod.ext (hψ.2.2.1 hq.1 hq'.1 (congrArg Prod.fst he))
      ((strictMono_of_deriv_pos hf.2).injective (congrArg Prod.snd he))
  have hchart := isOpenChart_wallChart hψ hf
  -- the new data
  set N : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
    W.frames \ pairsOver (Φ '' standardHalfBall) ∪
      tangentPairMap Φ '' (A' ∩ pairsOver standardHalfBall) with hN
  set X : Set (S × ℝ) := W.vertices \ Φ '' standardHalfBall ∪ Φ '' (V' ∩ standardHalfBall) with hX
  set Y : Fin n → Set (S × ℝ) := fun k =>
    W.states k \ Φ '' standardHalfBall ∪ Φ '' (T' k ∩ standardHalfBall) with hY
  have himage : ∀ (Z : Set (EuclideanHalfSpace 2 × ℝ)) {q}, q ∈ standardHalfBall →
      (Φ q ∈ Φ '' (Z ∩ standardHalfBall) ↔ q ∈ Z) := fun Z q hq =>
    ⟨fun ⟨q', hq', he⟩ => hinj hq'.2 hq he ▸ hq'.1, fun hZ => ⟨q, ⟨hZ, hq⟩, rfl⟩⟩
  have hpair : ∀ (Z : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))) {q},
      q ∈ standardHalfBall → ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1 = Φ q →
      (x ∈ tangentPairMap Φ '' (Z ∩ pairsOver standardHalfBall) ↔
        ∃ y ∈ Z, y.1 = q ∧ tangentPairMap Φ y = x) := fun Z q hq x hx =>
    ⟨fun ⟨y, hy, he⟩ => ⟨y, hy.1, hinj hy.2 hq ((congrArg Sigma.fst he).trans hx), he⟩,
      fun ⟨y, hy, hyq, he⟩ => ⟨y, ⟨hy, show y.1 ∈ standardHalfBall from hyq ▸ hq⟩, he⟩⟩
  have hNb : ∀ {q}, q ∈ standardHalfBall → ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
      x.1 = Φ q → (x ∈ N ↔ ∃ y ∈ A', y.1 = q ∧ tangentPairMap Φ y = x) := fun {q} hq x hx =>
    ⟨fun hxN => hxN.elim (fun h1 => absurd ⟨q, hq, hx.symm⟩ h1.2) (hpair A' hq x hx).1,
      fun h1 => Or.inr ((hpair A' hq x hx).2 h1)⟩
  have hXb : ∀ {q}, q ∈ standardHalfBall → (Φ q ∈ X ↔ q ∈ V') := fun {q} hq =>
    ⟨fun h1 => h1.elim (fun h2 => absurd (mem_image_of_mem _ hq) h2.2) (himage V' hq).1,
      fun h1 => Or.inr ((himage V' hq).2 h1)⟩
  have hYb : ∀ k {q}, q ∈ standardHalfBall → (Φ q ∈ Y k ↔ q ∈ T' k) := fun k {q} hq =>
    ⟨fun h1 => h1.elim (fun h2 => absurd (mem_image_of_mem _ hq) h2.2) (himage (T' k) hq).1,
      fun h1 => Or.inr ((himage (T' k) hq).2 h1)⟩
  -- outside the set they are the old ones
  have hNo : ∀ p ∉ Φ '' K, ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1 = p →
      (x ∈ N ↔ x ∈ W.frames) := by
    intro p hp x hx
    by_cases hpB : p ∈ Φ '' standardHalfBall
    · obtain ⟨q, hq, rfl⟩ := hpB
      have hqK : q ∉ K := fun h1 => hp (mem_image_of_mem _ h1)
      have h1 : x ∈ W.frames ↔ x ∈ tangentPairMap Φ '' (A ∩ pairsOver standardHalfBall) := by
        rw [← hWf]
        exact ⟨fun h2 => ⟨h2, q, hq, hx.symm⟩, fun h2 => h2.1⟩
      rw [hNb hq x hx, h1, hpair A hq x hx]
      exact exists_congr fun y => ⟨fun h2 => ⟨(h.frames y (h2.2.1 ▸ hq) (h2.2.1 ▸ hqK)).1 h2.1,
        h2.2⟩, fun h2 => ⟨(h.frames y (h2.2.1 ▸ hq) (h2.2.1 ▸ hqK)).2 h2.1, h2.2⟩⟩
    · refine ⟨fun h1 => h1.elim And.left fun ⟨y, hy, he⟩ => absurd ?_ hpB, fun h1 => Or.inl
        ⟨h1, fun h2 => hpB (hx ▸ h2)⟩⟩
      exact hx ▸ ⟨y.1, hy.2, congrArg Sigma.fst he⟩
  have hXo : ∀ p ∉ Φ '' K, (p ∈ X ↔ p ∈ W.vertices) := by
    intro p hp
    by_cases hpB : p ∈ Φ '' standardHalfBall
    · obtain ⟨q, hq, rfl⟩ := hpB
      have h1 : Φ q ∈ W.vertices ↔ Φ q ∈ Φ '' (V ∩ standardHalfBall) := by
        rw [← hWv]
        exact ⟨fun h2 => ⟨h2, mem_image_of_mem _ hq⟩, fun h2 => h2.1⟩
      rw [hXb hq, h1, himage V hq]
      exact h.vertices q hq fun h1 => hp (mem_image_of_mem _ h1)
    · exact ⟨fun h1 => h1.elim And.left fun ⟨y, hy, he⟩ => absurd ⟨y, hy.2, he⟩ hpB,
        fun h1 => Or.inl ⟨h1, hpB⟩⟩
  have hYo : ∀ k, ∀ p ∉ Φ '' K, (p ∈ Y k ↔ p ∈ W.states k) := by
    intro k p hp
    by_cases hpB : p ∈ Φ '' standardHalfBall
    · obtain ⟨q, hq, rfl⟩ := hpB
      have h1 : Φ q ∈ W.states k ↔ Φ q ∈ Φ '' (T k ∩ standardHalfBall) := by
        rw [← hWs k]
        exact ⟨fun h2 => ⟨h2, mem_image_of_mem _ hq⟩, fun h2 => h2.1⟩
      rw [hYb k hq, h1, himage (T k) hq]
      exact h.states k q hq fun h1 => hp (mem_image_of_mem _ h1)
    · exact ⟨fun h1 => h1.elim And.left fun ⟨y, hy, he⟩ => absurd ⟨y, hy.2, he⟩ hpB,
        fun h1 => Or.inl ⟨h1, hpB⟩⟩
  have hcarN : ∀ p, p ∈ Sigma.fst '' N ↔ (p ∈ W.carrier ∧ p ∉ Φ '' openHalfBall) ∨
      p ∈ Φ '' (Sigma.fst '' A' ∩ standardHalfBall) := by
    intro p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨⟨x, hx.1, rfl⟩, fun h1 => hx.2 (image_mono openHalfBall_subset h1)⟩
      · exact Or.inr ⟨y.1, ⟨⟨y, hy.1, rfl⟩, hy.2⟩, rfl⟩
    · rintro (⟨⟨x, hx, rfl⟩, h1⟩ | ⟨_, ⟨⟨y, hy, rfl⟩, hyB⟩, rfl⟩)
      · exact ⟨x, (hNo x.1 (fun h2 => h1 (image_mono h.subset h2)) x rfl).2 hx, rfl⟩
      · exact ⟨_, Or.inr ⟨y, ⟨hy, hyB⟩, rfl⟩, rfl⟩
  have hcont : Continuous Φ := hψ.1.continuous.prodMap hf.1.continuous
  have hKc : _root_.IsClosed (Φ '' K) := (h.isCompact.image hcont).isClosed
  have hcompact : IsCompact (Sigma.fst '' N) := by
    have h1 : Sigma.fst '' N = (W.carrier \ Φ '' openHalfBall) ∪
        Φ '' (Sigma.fst '' A' ∩ standardHalfBall) := Set.ext fun p => hcarN p
    rw [h1]
    exact ((isCompact_carrier W).diff (hchart.isOpen_image _ subset_rfl isOpen_openHalfBall)).union
      (h.points.image hcont)
  have hfinV : X.Finite := by
    refine (W.finite_vertices.union (h.finite_vertices.1.image Φ)).subset fun p hp => ?_
    by_cases hpK : p ∈ Φ '' K
    · obtain ⟨q, hq, rfl⟩ := hpK
      exact Or.inr ⟨q, ⟨(hXb (openHalfBall_subset (h.subset hq))).1 hp, hq⟩, rfl⟩
    · exact Or.inl ((hXo p hpK).1 hp)
  have hsubV : X ⊆ Sigma.fst '' N := fun p hp => by
    by_cases hpK : p ∈ Φ '' K
    · obtain ⟨q, hq, rfl⟩ := hpK
      have hqB := openHalfBall_subset (h.subset hq)
      exact (hcarN _).2 (Or.inr ⟨q, ⟨h.finite_vertices.2 ⟨(hXb hqB).1 hp, hq⟩, hqB⟩, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := W.vertices_subset_carrier ((hXo p hpK).1 hp)
      exact ⟨x, (hNo _ hpK x rfl).2 hx, rfl⟩
  have hfinT : ∀ k, (Y k).Finite := fun k => by
    refine ((W.finite_states k).union ((h.finite_states k).1.image Φ)).subset fun p hp => ?_
    by_cases hpK : p ∈ Φ '' K
    · obtain ⟨q, hq, rfl⟩ := hpK
      exact Or.inr ⟨q, ⟨(hYb k (openHalfBall_subset (h.subset hq))).1 hp, hq⟩, rfl⟩
    · exact Or.inl ((hYo k p hpK).1 hp)
  have hsubT : ∀ k, Y k ⊆ Sigma.fst '' N := fun k p hp => by
    by_cases hpK : p ∈ Φ '' K
    · obtain ⟨q, hq, rfl⟩ := hpK
      have hqB := openHalfBall_subset (h.subset hq)
      exact (hcarN _).2 (Or.inr ⟨q, ⟨(h.finite_states k).2 ⟨(hYb k hqB).1 hp, hq⟩, hqB⟩, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := W.states_subset_carrier k ((hYo k p hpK).1 hp)
      exact ⟨x, (hNo _ hpK x rfl).2 hx, rfl⟩
  have : T2Space (EuclideanHalfSpace 2) := inferInstanceAs (T2Space (Subtype _))
  have hat : ∀ p ∈ Sigma.fst '' N, IsWebAt N X Y p := by
    intro p hp
    by_cases hpK : p ∈ Φ '' K
    · obtain ⟨q, hq, rfl⟩ := hpK
      have hqB := openHalfBall_subset (h.subset hq)
      have hqA : q ∈ Sigma.fst '' A' := by
        obtain ⟨x, hx, hxq⟩ := hp
        obtain ⟨y, hy, hyq, -⟩ := (hNb hqB x hxq).1 hx
        exact ⟨y, hy, hyq⟩
      refine (h.isWebAt q hq hqA).image hchart (h.subset hq) (hψ.1.mdifferentiableAt (by simp))
        (hf.1.contDiffAt.differentiableAt (by simp)) (hf.2 _) ?_ ?_ (hXb hqB).symm
        fun k => (hYb k hqB).symm
      · exact (hψ.2.2.2 q.1).trans (Manifold.mem_boundary_euclideanHalfSpace_iff q.1).symm
      · filter_upwards [(hchart.isOpen_image _ subset_rfl isOpen_openHalfBall).mem_nhds
          (mem_image_of_mem _ (h.subset hq))] with q' hq' x hx
        obtain ⟨q'', h1, rfl⟩ := hq'
        rw [hNb (openHalfBall_subset h1) x hx]
        exact ⟨fun ⟨y, hy, hyq, he⟩ => ⟨y, ⟨hy, show y.1 ∈ openHalfBall from hyq ▸ h1⟩, he⟩,
          fun ⟨y, hy, he⟩ => ⟨y, hy.1, hinj (openHalfBall_subset hy.2) (openHalfBall_subset h1)
            ((congrArg Sigma.fst he).trans hx), he⟩⟩
    · have h1 : p ∈ W.carrier := by
        obtain ⟨x, hx, rfl⟩ := hp
        exact ⟨x, (hNo _ hpK x rfl).1 hx, rfl⟩
      refine (isWebAt_framedWeb W h1).congr ?_ (hXo p hpK).symm fun k => (hYo k p hpK).symm
      filter_upwards [hKc.isOpen_compl.mem_nhds hpK] with q hq x hx
      exact (hNo q hq x hx).symm
  have hheight : ∀ p ∈ ⋃ k, Y k, ∀ q ∈ ⋃ k, Y k, connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) q.1 → p.2 = q.2 → p = q := by
    have hcase : ∀ p ∈ ⋃ k, Y k, (p ∈ ⋃ k, W.states k) ∧ p ∉ Φ '' standardHalfBall ∨
        ∃ q ∈ (⋃ k, T' k) ∩ standardHalfBall, Φ q = p := fun p hp => by
      obtain ⟨k, hk | ⟨q, hq, rfl⟩⟩ := mem_iUnion.1 hp
      · exact Or.inl ⟨mem_iUnion.2 ⟨k, hk.1⟩, hk.2⟩
      · exact Or.inr ⟨q, ⟨mem_iUnion.2 ⟨k, hq.1⟩, hq.2⟩, rfl⟩
    intro p hp q hq hpq he
    rcases hcase p hp with hp' | ⟨p, hp', rfl⟩ <;> rcases hcase q hq with hq' | ⟨q, hq', rfl⟩
    · obtain ⟨nC, nE, c, e, s, h1, -, -, hs⟩ := W.exists_param
      obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro (mem_iUnion.1 hp'.1) (mem_iUnion.1 hq'.1)
      rw [hs] at hk hl
      obtain ⟨⟨hpb, x, rfl, -⟩, hqb, y, rfl, -⟩ := And.intro hk hl
      rw [h1.2.2.2.2.2.2.1 x y hpb hqb hpq he]
    · exact absurd he (hold q hq' p hp'.1 hp'.2 hpq)
    · exact absurd he.symm (hold p hp' q hq'.1 hq'.2 hpq.symm)
    · exact congrArg Φ (hnew p hp' q hq' ((strictMono_of_deriv_pos hf.2).injective he))
  obtain ⟨W', h1, h2, h3⟩ := exists_framedWeb hcompact hat hfinV hfinT hsubV hsubT hheight
  refine ⟨W', ⟨?_, ?_, fun k => ?_⟩, ?_, ?_, fun k => ?_⟩
  · rw [h1]
    refine Set.ext fun x => ⟨fun h4 => h4.1.resolve_left fun h5 => h5.2 h4.2, fun h4 =>
      ⟨Or.inr h4, ?_⟩⟩
    obtain ⟨y, hy, rfl⟩ := h4
    exact ⟨y.1, hy.2, rfl⟩
  · rw [h2]
    exact Set.ext fun x => ⟨fun h4 => h4.1.resolve_left fun h5 => h5.2 h4.2, fun h4 =>
      ⟨Or.inr h4, image_mono inter_subset_right h4⟩⟩
  · rw [h3]
    exact Set.ext fun x => ⟨fun h4 => h4.1.resolve_left fun h5 => h5.2 h4.2, fun h4 =>
      ⟨Or.inr h4, image_mono inter_subset_right h4⟩⟩
  · rw [h1]
    refine Set.ext fun x => ⟨fun h4 => ⟨Or.inl h4, h4.2⟩, fun h4 => h4.1.resolve_right ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact h4.2 ⟨y.1, hy.2, rfl⟩
  · rw [h2]
    exact Set.ext fun x => ⟨fun h4 => ⟨Or.inl h4, h4.2⟩, fun h4 => h4.1.resolve_right fun h5 =>
      h4.2 (image_mono inter_subset_right h5)⟩
  · rw [h3]
    exact Set.ext fun x => ⟨fun h4 => ⟨Or.inl h4, h4.2⟩, fun h4 => h4.1.resolve_right fun h5 =>
      h4.2 (image_mono inter_subset_right h5)⟩

end FurtherTheorems.SLnInjective
