/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BottomWord
import Canon.Lemmas.FurtherTheorems.SLnInjective.BoxTangle
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceBox
import Canon.Lemmas.FurtherTheorems.SLnInjective.FilledLift
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionPort

/-!
# Webs in standard position are given by tangles over the faces

A web in standard position is isotopic to one which over every face is a framed tangle plugged into
the box.

## Main results

* `FurtherTheorems.SLnInjective.IsPlaced.exists_isFilled`: the web with given tangles over the faces.
-/

open Set Filter Topology Bundle Skein TangleB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {n : ℕ}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {v : F → List Bool}
  {W W' : FramedWeb (𝓡∂ 2) S n}

/-- The window of a port does not meet the part of a face at a larger distance from the edges. -/
theorem IsFaceCharts.apply_ne_of_mem_portWindow (hk : IsFaceCharts o lam κ) {f g : F} {k : Fin 3}
    {δ : ℝ} (hδ : δ ≤ 1 / 2) {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ portWindow k δ)
    (hb : 0 ≤ p 0 ∨ ¬ lam.IsBoundaryEdge (lam.side f k)) (hq : δ ≤ q 0) : κ f p ≠ κ g q := by
  intro h
  have hp0 : |p 0| < δ := hp.1
  have hq0 : 0 < q 0 := (abs_nonneg _).trans_lt (hp0.trans_le hq)
  have hpk : |p 1 - portPlace k| < 1 / 2 := hp.2.trans (by norm_num)
  have key : ∀ {g' : F} {p' : EuclideanSpace ℝ (Fin 2)}, 0 < p' 0 → p' 0 < δ →
      κ g' p' ≠ κ g q := by
    intro g' p' h0 h1 he
    obtain rfl := hk.eq_of_apply_eq h0 hq0 he
    obtain rfl := hk.injOn g' h0 hq0 he
    exact h1.not_ge hq
  rcases lt_trichotomy (p 0) 0 with h0 | h0 | h0
  · obtain ⟨g', l, hne, hs⟩ := exists_second_side (hb.resolve_left h0.not_ge)
    have h1 := hk.glued f k g' l hne hs (p 0) (abs_lt.1 (hp0.trans_le hδ)) (p 1 - portPlace k)
      (abs_lt.1 hpk)
    have h2 : !₂[p 0, portPlace k + (p 1 - portPlace k)] = p := by
      ext i
      fin_cases i
      · rfl
      · simp
    rw [h2] at h1
    refine key (g' := g') ?_ ?_ (h1.symm.trans h)
    · show 0 < -p 0
      linarith
    · show -p 0 < δ
      linarith [(abs_lt.1 hp0).1]
  · exact hk.apply_notMem_edgeSet g _ hq0 (h ▸ hk.apply_mem_edgeSet_of_eq_zero f h0 hpk)
  · exact key h0 (abs_lt.1 hp0).2 h

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Webs with the same framed points off a set have the same framed points in its complement. -/
theorem inter_pairsOver_eq_of_disjoint {A A' : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))}
    {B U : Set (S × ℝ)} (h : A' \ pairsOver U = A \ pairsOver U) (hB : Disjoint B U) :
    A' ∩ pairsOver B = A ∩ pairsOver B := by
  have key : ∀ {A A' : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))},
      A' \ pairsOver U = A \ pairsOver U → A' ∩ pairsOver B ⊆ A := fun h x hx =>
    (h.subset ⟨hx.1, fun hU => disjoint_left.1 hB hx.2 hU⟩).1
  exact Subset.antisymm (fun x hx => ⟨key h hx, hx.2⟩) fun x hx => ⟨key h.symm hx, hx.2⟩

/-- A web with the same points as a web in standard position and with the same framing at the
bottom is in standard position. -/
theorem IsPlaced.congr (hk : IsFaceCharts o lam κ) (h : IsPlaced lam κ ε w v W)
    (hv : W'.vertices = W.vertices) (hs : W'.states = W.states) (hc : W'.carrier = W.carrier)
    (hfr : W'.frames \ pairsOver (⋃ f, thickChart (κ f) (ε f) '' {p | 3 / 16 ≤ p 0}) =
      W.frames \ pairsOver (⋃ f, thickChart (κ f) (ε f) '' {p | 3 / 16 ≤ p 0})) :
    IsPlaced lam κ ε w v W' where
  boundary := by
    refine ⟨fun f k hb => ?_, fun p hp => h.boundary.ends p (hc ▸ hp)⟩
    rw [← h.boundary.picture f k hb]
    refine inter_pairsOver_eq_of_disjoint hfr (disjoint_left.2 ?_)
    rintro _ ⟨p, hp, rfl⟩ hU
    obtain ⟨g, q, hq, hqp⟩ := mem_iUnion.1 hU
    exact hk.apply_ne_of_mem_portWindow (q := !₂[q 0, q 1]) (by norm_num) hp (.inl p.1.2) hq
      (congrArg Prod.fst hqp).symm
  interior := by
    refine ⟨fun f k hb => ?_, fun p hp => h.interior.crossings p (hc ▸ hp)⟩
    have h1 := h.interior.picture f k hb
    refine ⟨?_, hv ▸ h1.2.1, hs ▸ h1.2.2⟩
    rw [← h1.1]
    refine inter_pairsOver_eq_of_disjoint hfr (disjoint_left.2 ?_)
    rintro _ ⟨p, hp, rfl⟩ hU
    obtain ⟨g, q, hq, hqp⟩ := mem_iUnion.1 hU
    exact hk.apply_ne_of_mem_portWindow (q := !₂[q 0, q 1]) (by norm_num) hp (.inr hb) hq
      (congrArg Prod.fst hqp).symm
  bottom f := by
    have h1 := h.bottom f
    refine ⟨?_, hv ▸ h1.2.1, hs ▸ h1.2.2⟩
    rw [← h1.1]
    refine inter_pairsOver_eq_of_disjoint hfr (disjoint_left.2 ?_)
    rintro _ ⟨p, hp, rfl⟩ hU
    obtain ⟨g, q, hq, hqp⟩ := mem_iUnion.1 hU
    have hq' : 3 / 16 ≤ q 0 := hq
    have hq0 : 0 < q 0 := by linarith
    obtain rfl := hk.eq_of_apply_eq (p := !₂[q 0, q 1]) (q := !₂[p 0, p 1]) hq0 hp.1
      (congrArg Prod.fst hqp)
    obtain rfl := hk.injOn_thickChart g (ε g) hq0 hp.1 hqp
    exact hp.2.not_ge hq'
  vertices f p hp := hv ▸ h.vertices f p hp
  region f p hp hpW := h.region f p hp (hc ▸ hpW)

/-- Near the bottom of the box over a face a web in standard position is vertical, on the bottom
line, with upward framing. -/
theorem IsFaceCharts.exists_eq_of_mem_frames (hk : IsFaceCharts o lam κ) {f : F} {c : ℝ}
    {w : Fin 3 → List Bool} {v : List Bool} {V : Set (EuclideanSpace ℝ (Fin 3))}
    {ε : Fin 3 → ℝ} (hb : W.HasPicture (thickChart (κ f) ε) {p | p 0 ∈ Ioo 0 c}
      (bottomPicture n w v) V fun _ => ∅)
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ W.frames)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 ≤ q 0) (hqc : q 0 + 1 / 8 < c)
    (hxq : x.1 = boxChart (κ f) ε q) :
    q 2 = 0 ∧ ∃ (b : Bool), ∃ y ∈ upRay q (dirSign b • !₂[1, 0, 0]),
      x = tangentPairMap (boxChart (κ f) ε) y := by
  set p : EuclideanSpace ℝ (Fin 3) := !₂[q 0 + 1 / 8, q 1 + 3, q 2] with hp
  have hp0 : 0 < p 0 := by
    show 0 < q 0 + 1 / 8
    linarith
  rw [boxChart_of_nonneg _ _ hq, ← hp] at hxq
  have hxp : x.1 ∈ thickChart (κ f) ε '' {p | p 0 ∈ Ioo 0 c} := ⟨p, ⟨hp0, hqc⟩, hxq.symm⟩
  obtain ⟨y, ⟨hy, hyc⟩, rfl⟩ := hb.1.subset ⟨hx, hxp⟩
  have hyp : y.1 = p := hk.injOn_thickChart f ε hyc.1 hp0 hxq
  obtain ⟨a, b, hya, -⟩ := exists_vertical hy (.inr (by
    rw [hyp]
    show 1 / 8 ≤ q 0 + 1 / 8
    linarith))
  obtain ⟨α, β, γ, hα, hβ, hy'⟩ := hya
  have h2 : q 2 = 0 := by
    have h3 : y.1 2 = 0 := congrArg (fun z : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
      z.1 2) hy'
    rwa [hyp] at h3
  refine ⟨h2, b, _, ⟨α, β, γ, hα, hβ, rfl⟩, ?_⟩
  rw [hk.tangentPairMap_boxChart f ε hq, ← hp]
  obtain ⟨p', u, v⟩ := y
  obtain rfl : p' = p := hyp
  exact congrArg (tangentPairMap (thickChart (κ f) ε)) (tangentPair_ext rfl
    (congrArg (fun z : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => z.2.1) hy')
    (congrArg (fun z : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => z.2.2) hy'))

/-- The coordinates of the framed points near the bottom of the box over a face. -/
theorem IsFaceCharts.coord_of_mem_frames (hk : IsFaceCharts o lam κ) {f : F} {c : ℝ}
    {w : Fin 3 → List Bool} {v : List Bool} {V : Set (EuclideanSpace ℝ (Fin 3))}
    {ε : Fin 3 → ℝ} (hb : W.HasPicture (thickChart (κ f) ε) {p | p 0 ∈ Ioo 0 c}
      (bottomPicture n w v) V fun _ => ∅)
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ W.frames)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 ≤ q 0) (hqc : q 0 + 1 / 8 < c)
    (hxq : x.1 = boxChart (κ f) ε q) :
    boxInv (boxChart (κ f) ε) x.1 2 = 0 ∧ HasFraming (boxChart (κ f) ε) x upVector ∧
      boxVec (boxChart (κ f) ε) ⟨x.1, x.2.1⟩ 1 = 0 ∧
        boxVec (boxChart (κ f) ε) ⟨x.1, x.2.1⟩ 2 = 0 := by
  obtain ⟨h2, b, _, ⟨α, β, γ, hα, hβ, rfl⟩, rfl⟩ := hk.exists_eq_of_mem_frames hb hx hq hqc hxq
  have hφ := hk.isBoxCoord f ε
  have h3 : boxVec (boxChart (κ f) ε) ⟨boxChart (κ f) ε q, mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (boxChart (κ f) ε) q (α • dirSign b • !₂[1, 0, 0])⟩ = α • dirSign b • !₂[1, 0, 0] :=
    hφ.boxVec_mfderiv q _
  have h4 : boxVec (boxChart (κ f) ε) ⟨boxChart (κ f) ε q, mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (boxChart (κ f) ε) q (β • upVector + γ • dirSign b • !₂[1, 0, 0])⟩ =
        β • upVector + γ • dirSign b • !₂[1, 0, 0] :=
    hφ.boxVec_mfderiv q _
  refine ⟨(congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) (hφ.boxInv_apply q)).trans h2,
    ⟨β, γ / α, hβ, h4.trans ?_⟩, (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h3).trans ?_,
    (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h3).trans ?_⟩
  · refine congrArg (β • upVector + ·) (Eq.trans ?_ (congrArg ((γ / α) • ·) h3.symm))
    rw [smul_smul (γ / α), div_mul_cancel₀ _ hα.ne']
  · simp
  · simp

/-- The framing of a web in standard position is made smooth over finitely many faces. -/
theorem exists_fields [T2Space S] (hk : IsFaceCharts o lam κ)
    (hb : ∀ f, W.HasPicture (thickChart (κ f) (ε f)) {p | p 0 ∈ Ioo (0 : ℝ) (1 / 4)}
      (bottomPicture n (w f) (v f)) (bottomVertices (v f)) fun _ => ∅)
    (hv : ∀ f q, 0 ≤ q 0 → boxChart (κ f) (ε f) q ∉ W.vertices) (s : Finset F) :
    ∃ (X : F → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (W' : FramedWeb (𝓡∂ 2) S n),
      W.Isotopic W' ∧ W'.vertices = W.vertices ∧ W'.states = W.states ∧ W'.carrier = W.carrier ∧
      W'.frames \ pairsOver (⋃ f ∈ s, boxChart (κ f) (ε f) '' {q | 1 / 16 < q 0}) =
        W.frames \ pairsOver (⋃ f ∈ s, boxChart (κ f) (ε f) '' {q | 1 / 16 < q 0}) ∧
      ∀ f ∈ s, ContDiff ℝ ∞ (X f) ∧ (∀ q, q 0 ≤ 1 / 16 → X f q = upVector) ∧
        ∀ x ∈ W'.frames, x.1 ∈ boxChart (κ f) (ε f) '' {q | 0 ≤ q 0} →
          HasFraming (boxChart (κ f) (ε f)) x (X f (boxInv (boxChart (κ f) (ε f)) x.1)) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨fun _ _ => 0, W, .refl _, rfl, rfl, rfl, rfl, by simp⟩
  | insert g s hg ih =>
    obtain ⟨X, W₁, h1, h2, h3, h4, h5, h6⟩ := ih
    have hdis : ∀ f ∈ s, Disjoint (range (boxChart (κ g) (ε g))) (range (boxChart (κ f) (ε f))) :=
      fun f hf => hk.disjoint_range_boxChart (fun h : g = f => hg (h ▸ hf)) _ _
    have h7 : ∀ x ∈ W₁.frames, x.1 ∈ range (boxChart (κ g) (ε g)) → x ∈ W.frames := by
      intro x hx hxg
      refine (h5.subset ⟨hx, fun hU => ?_⟩).1
      obtain ⟨f, hf, q, -, hq⟩ := mem_iUnion₂.1 hU
      exact disjoint_left.1 (hdis f hf) hxg ⟨q, hq⟩
    obtain ⟨Y, W₂, hY, hYu, hdef, hv₂, hs₂, hc₂, hfr₂, hY₂⟩ := exists_deformation_field
      (hk.isBoxCoord g (ε g)) W₁ (δ := 1 / 8) (by norm_num) (fun q hq => h2 ▸ hv g q hq)
      fun x hx hxg => by
        obtain ⟨q, hq, hqx⟩ := hxg
        exact (hk.coord_of_mem_frames (hb g) (h7 x hx ⟨q, hqx⟩) hq.1 (by linarith [hq.2])
          hqx.symm).2.1
    refine ⟨Function.update X g Y, W₂, h1.trans _ _ _ (.rel _ _ hdef), hv₂.trans h2, hs₂.trans h3,
      hc₂.trans h4, ?_, fun f hf => ?_⟩
    · have h8 : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), x ∉ pairsOver
          (⋃ f ∈ insert g s, boxChart (κ f) (ε f) '' {q | 1 / 16 < q 0}) →
          (x ∈ W₂.frames ↔ x ∈ W.frames) := by
        intro x hx
        have hxg : x ∉ pairsOver (boxChart (κ g) (ε g) '' {q | 1 / 8 / 2 < q 0}) := by
          rintro ⟨q, hq, hqx⟩
          have hq' : 1 / 8 / 2 < q 0 := hq
          refine hx (mem_iUnion₂.2 ⟨g, Finset.mem_insert_self g s, q, ?_, hqx⟩)
          show 1 / 16 < q 0
          linarith
        have hxs : x ∉ pairsOver (⋃ f ∈ s, boxChart (κ f) (ε f) '' {q | 1 / 16 < q 0}) := by
          intro h
          obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 h
          exact hx (mem_iUnion₂.2 ⟨f, Finset.mem_insert_of_mem hf, hxf⟩)
        exact ⟨fun h => (h5.subset ⟨(hfr₂.subset ⟨h, hxg⟩).1, hxs⟩).1,
          fun h => (hfr₂.superset ⟨(h5.superset ⟨h, hxs⟩).1, hxg⟩).1⟩
      exact Subset.antisymm (fun x hx => ⟨(h8 x hx.2).1 hx.1, hx.2⟩)
        fun x hx => ⟨(h8 x hx.2).2 hx.1, hx.2⟩
    · by_cases hfg : f = g
      · subst hfg
        rw [Function.update_self]
        exact ⟨hY, fun q hq => hYu q (hq.trans (by norm_num)), hY₂⟩
      · have hfs := Finset.mem_of_mem_insert_of_ne hf hfg
        rw [Function.update_of_ne hfg]
        refine ⟨(h6 f hfs).1, (h6 f hfs).2.1, fun x hx hxf => (h6 f hfs).2.2 x ?_ hxf⟩
        refine (hfr₂.subset ⟨hx, fun hxg => ?_⟩).1
        exact disjoint_left.1 (hdis f hfs) (image_subset_range _ _ hxg) (image_subset_range _ _ hxf)

/-- Over the bottom of the boxes a web in standard position has no vertices. -/
theorem IsPlaced.boxChart_notMem_vertices (hk : IsFaceCharts o lam κ)
    (h : IsPlaced lam κ ε w v W) (f : F) {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 ≤ q 0) :
    boxChart (κ f) (ε f) q ∉ W.vertices := by
  rw [boxChart_of_nonneg _ _ hq]
  intro hW
  by_cases hq' : 3 / 16 ≤ q 0 + 1 / 8
  · exact h.vertices f _ hq' hW
  · have h0 : 0 < q 0 + 1 / 8 := by linarith
    obtain ⟨p, ⟨⟨i, -, hp⟩, hp'⟩, hpq⟩ := (h.bottom f).2.1.subset
      ⟨hW, _, ⟨h0, not_le.1 hq'⟩, rfl⟩
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0)
      (hk.injOn_thickChart f (ε f) hp'.1 h0 hpq)
    rw [hp] at h1
    have h2 : (1 / 16 : ℝ) = q 0 + 1 / 8 := h1
    linarith

/-- **A web in standard position is given by tangles over the faces**, up to isotopy. -/
theorem IsPlaced.exists_isFilled [Finite F] [T2Space S] (hk : IsFaceCharts o lam κ)
    (h : IsPlaced lam κ ε w v W)
    (hb : ∀ f, W.HasPicture (thickChart (κ f) (ε f)) {p | p 0 ∈ Ioo (0 : ℝ) (1 / 4)}
      (bottomPicture n (w f) (v f)) (bottomVertices (v f)) fun _ => ∅) (hs : HasHighestStates W) :
    ∃ (x : ∀ f, FaceTangle n (portWord (w f))) (W' : FramedWeb (𝓡∂ 2) S n),
      W.Isotopic W' ∧ IsFilled lam κ ε w x W' := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨X, W', hiso, hv', hs', hc', hfr, hX⟩ := exists_fields hk hb
    (fun f q hq => h.boxChart_notMem_vertices hk f hq) Finset.univ
  have h' : IsPlaced lam κ ε w v W' := by
    refine h.congr hk hv' hs' hc' ?_
    have h1 : (⋃ f ∈ Finset.univ, boxChart (κ f) (ε f) '' {q | 1 / 16 < q 0}) ⊆
        ⋃ f, thickChart (κ f) (ε f) '' {p | 3 / 16 ≤ p 0} := by
      refine iUnion₂_subset fun f _ => ?_
      rintro _ ⟨q, hq, rfl⟩
      have hq' : 1 / 16 < q 0 := hq
      rw [boxChart_of_nonneg _ _ (by linarith)]
      refine mem_iUnion.2 ⟨f, _, ?_, rfl⟩
      show 3 / 16 ≤ q 0 + 1 / 8
      linarith
    exact Subset.antisymm
      (fun x hx => ⟨(hfr.subset ⟨hx.1, fun hU => hx.2 (h1 hU)⟩).1, hx.2⟩)
      fun x hx => ⟨(hfr.superset ⟨hx.1, fun hU => hx.2 (h1 hU)⟩).1, hx.2⟩
  have hT : ∀ f, ∃ (a c : ℕ) (T : FramedTangleB a c), IsPlain T ∧ T.topWord = [] ∧
      IsPlugged (boxChart (κ f) (ε f)) T W' ∧
        ∀ q, 0 ≤ q 0 → boxChart (κ f) (ε f) q ∈ W'.carrier → q ∈ tangleBox T.width T.height := by
    intro f
    have hφ := hk.isBoxCoord f (ε f)
    obtain ⟨hXs, hXu, hXf⟩ := hX f (Finset.mem_univ f)
    refine exists_isPlugged hφ W' hXs (δ := 1 / 16) (by norm_num) (fun p hp => ?_)
      (fun p hp h0 => ?_) (fun x hx h0 => ?_) fun x hx h0 h1 => ?_
    · by_contra! h0
      obtain ⟨q, rfl⟩ := mem_range_of_boxHeight h0
      rw [hφ.boxHeight_apply] at h0
      exact h'.boxChart_notMem_vertices hk f h0 hp
    · obtain ⟨q, rfl⟩ := mem_range_of_boxHeight h0
      rw [hφ.boxHeight_apply] at h0
      rw [boxChart_of_nonneg _ _ h0] at hp
      have h1 := h'.region f _ (show 0 < q 0 + 1 / 8 by linarith) hp
      rw [hφ.boxInv_apply]
      have h2 : q 1 + 3 < 3 := h1.2
      exact ⟨by linarith, h1.1⟩
    · obtain ⟨q, hq⟩ := mem_range_of_boxHeight h0
      rw [← hq, hφ.boxHeight_apply] at h0
      exact hXf x hx ⟨q, h0, hq⟩
    · obtain ⟨q, hq⟩ := mem_range_of_boxHeight h0
      rw [← hq, hφ.boxHeight_apply] at h0 h1
      obtain ⟨h2, -, h3, h4⟩ := hk.coord_of_mem_frames (h'.bottom f) hx h0 (by linarith) hq.symm
      refine ⟨h2, hXu _ ?_, h3, h4⟩
      rw [← hq, hφ.boxInv_apply]
      exact h1.le
  choose a c T hplain htop hplug hbox using hT
  have hends : ∀ f, (T f).HasEnds (portWord (w f) ++ fans n ((v f).map not)) [] := fun f =>
    ⟨(hplug f).botWord_eq hk (h'.bottom f) (hbox f), htop f⟩
  refine ⟨fun f => ⟨(v f).map not, FramedHom.mk (T f) (hends f)⟩, W', hiso, ?_, ?_, fun f =>
    ⟨a f, c f, T f, FramedHom.isClassOf_mk (T f) (hends f), hplain f, hplug f, hbox f⟩⟩
  · convert h' using 2 with f
    rw [List.map_map, show not ∘ not = id from funext Bool.not_not, List.map_id]
  · exact fun k hk => hs' ▸ hs k hk

end FurtherTheorems.SLnInjective
