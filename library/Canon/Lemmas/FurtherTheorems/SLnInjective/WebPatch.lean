/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionPull
import Canon.Lemmas.FurtherTheorems.SLnInjective.WebGluing

/-!
# A part of a web in another web

## Main results

* `FurtherTheorems.SLnInjective.exists_patched`: if two webs are the same near the frontier of a closed
  set, then there is a web which is one of them in this set and the other one outside.
* `FurtherTheorems.SLnInjective.IsOrientedChart.exists_hasPicture`: the same for pictures in a chart.
-/

open Set Filter Skein Skein.WebPicture
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ}

/-- **A part of a web in another web.**  Over the interior of the surface let the closed set `D` be
in the open set `O`.  If the webs `W` and `V` are the same in `O` outside `D`, then there is a web
which is `V` in `O` and is `W` outside `D`. -/
theorem exists_patched [T2Space S] {O D : Set (S × ℝ)} (hO : IsOpen O) (hD : IsClosed D)
    (hDO : D ⊆ O) (hint : ∀ p ∈ O, p.1 ∈ I.interior S) (W V : FramedWeb I S n)
    (hfr : W.frames ∩ pairsOver (O \ D) = V.frames ∩ pairsOver (O \ D))
    (hv : W.vertices ∩ (O \ D) = V.vertices ∩ (O \ D)) :
    ∃ W' : FramedWeb I S n, FramedWeb.AgreeOutside D W W' ∧
      W'.frames ∩ pairsOver O = V.frames ∩ pairsOver O ∧
      W'.vertices ∩ O = V.vertices ∩ O := by
  have hbd : ∀ (U : FramedWeb I S n) (k : Fin n), ∀ p ∈ O, p ∉ U.states k := fun U k p hp hpU =>
    disjoint_left.1 (I.disjoint_interior_boundary (M := S)) (hint p hp) (U.states_subset hpU).2
  set N : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
    (W.frames \ pairsOver D) ∪ (V.frames ∩ pairsOver O) with hN
  set X : Set (S × ℝ) := (W.vertices \ D) ∪ (V.vertices ∩ O) with hX
  have hNV : ∀ x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1 ∈ O → (x ∈ N ↔ x ∈ V.frames) :=
    fun x hx => ⟨fun h => h.elim (fun h => (hfr.subset ⟨h.1, hx, h.2⟩).1) And.left,
      fun h => .inr ⟨h, hx⟩⟩
  have hNW : ∀ x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1 ∉ D → (x ∈ N ↔ x ∈ W.frames) :=
    fun x hx => ⟨fun h => h.elim And.left fun h => (hfr.superset ⟨h.1, h.2, hx⟩).1,
      fun h => .inl ⟨h, hx⟩⟩
  have hXV : ∀ p ∈ O, (p ∈ X ↔ p ∈ V.vertices) := fun p hp =>
    ⟨fun h => h.elim (fun h => (hv.subset ⟨h.1, hp, h.2⟩).1) And.left, fun h => .inr ⟨h, hp⟩⟩
  have hXW : ∀ p ∉ D, (p ∈ X ↔ p ∈ W.vertices) := fun p hp =>
    ⟨fun h => h.elim And.left fun h => (hv.superset ⟨h.1, h.2, hp⟩).1, fun h => .inl ⟨h, hp⟩⟩
  have hcV : ∀ p ∈ O, (p ∈ Sigma.fst '' N ↔ p ∈ V.carrier) := fun p hp =>
    ⟨fun ⟨x, hx, h⟩ => ⟨x, (hNV x (h ▸ hp)).1 hx, h⟩,
      fun ⟨x, hx, h⟩ => ⟨x, (hNV x (h ▸ hp)).2 hx, h⟩⟩
  have hcW : ∀ p ∉ D, (p ∈ Sigma.fst '' N ↔ p ∈ W.carrier) := fun p hp =>
    ⟨fun ⟨x, hx, h⟩ => ⟨x, (hNW x (h ▸ hp)).1 hx, h⟩,
      fun ⟨x, hx, h⟩ => ⟨x, (hNW x (h ▸ hp)).2 hx, h⟩⟩
  have hcase : ∀ p, p ∈ O ∨ p ∉ D := fun p => or_iff_not_imp_left.2 fun h h' => h (hDO h')
  have hoW := (isCompact_carrier W).isClosed.isOpen_compl
  have hoV := (isCompact_carrier V).isClosed.isOpen_compl
  have hcompact : IsCompact (Sigma.fst '' N) := by
    refine ((isCompact_carrier W).union (isCompact_carrier V)).of_isClosed_subset ?_ fun p hp => ?_
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
      rcases hcase p with h | h
      · filter_upwards [hO.mem_nhds h, hoV.mem_nhds fun h' => hp ((hcV p h).2 h')] with q hq hqV
          using fun h' => hqV ((hcV q hq).1 h')
      · filter_upwards [hD.isOpen_compl.mem_nhds h, hoW.mem_nhds fun h' => hp ((hcW p h).2 h')]
          with q hq hqW using fun h' => hqW ((hcW q hq).1 h')
    · rcases hcase p with h | h
      exacts [.inr ((hcV p h).1 hp), .inl ((hcW p h).1 hp)]
  obtain ⟨W', h1, h2, h3⟩ := exists_framedWeb_of_agreeNear (V := X) (T := W.states) hcompact
    (fun p hp => by
      rcases hcase p with h | h
      exacts [(hcV p h).2 (V.vertices_subset_carrier ((hXV p h).1 hp)),
        (hcW p h).2 (W.vertices_subset_carrier ((hXW p h).1 hp))])
    (fun k p hp => (hcW p fun h => hbd W k p (hDO h) hp).2 (W.states_subset_carrier k hp))
    (fun p _ => by
      rcases hcase p with h | h
      · exact ⟨V, by filter_upwards [hO.mem_nhds h] with q hq x hx using (hNV x (hx ▸ hq)).symm,
          by filter_upwards [hO.mem_nhds h] with q hq using (hXV q hq).symm,
          fun k => by filter_upwards [hO.mem_nhds h] with q hq using
            iff_of_false (hbd V k q hq) (hbd W k q hq)⟩
      · exact ⟨W, by filter_upwards [hD.isOpen_compl.mem_nhds h] with q hq x hx using
            (hNW x (hx ▸ hq)).symm,
          by filter_upwards [hD.isOpen_compl.mem_nhds h] with q hq using (hXW q hq).symm,
          fun k => .of_forall fun q => Iff.rfl⟩)
    (fun p hp q hq hpq he => by
      obtain ⟨nC, nE, c, e, s, h1, -, -, hs⟩ := W.exists_param
      obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro (mem_iUnion.1 hp) (mem_iUnion.1 hq)
      rw [hs] at hk hl
      obtain ⟨⟨hpb, x, rfl, -⟩, hqb, y, rfl, -⟩ := And.intro hk hl
      rw [h1.2.2.2.2.2.2.1 x y hpb hqb hpq he])
  refine ⟨W', ⟨?_, ?_, fun k => by rw [h3]⟩, ?_, ?_⟩
  · rw [h1]
    exact Set.ext fun x => ⟨fun h => ⟨(hNW x h.2).2 h.1, h.2⟩, fun h => ⟨(hNW x h.2).1 h.1, h.2⟩⟩
  · rw [h2]
    exact Set.ext fun p => ⟨fun h => ⟨(hXW p h.2).2 h.1, h.2⟩, fun h => ⟨(hXW p h.2).1 h.1, h.2⟩⟩
  · rw [h1]
    exact Set.ext fun x => ⟨fun h => ⟨(hNV x h.2).1 h.1, h.2⟩, fun h => ⟨(hNV x h.2).2 h.1, h.2⟩⟩
  · rw [h2]
    exact Set.ext fun p => ⟨fun h => ⟨(hXV p h.2).1 h.1, h.2⟩, fun h => ⟨(hXV p h.2).2 h.1, h.2⟩⟩

/-- **A picture in an oriented chart may be changed** in a compact set. -/
theorem IsOrientedChart.exists_hasPicture {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {φ : Space → S × ℝ} {Q C V V' : Set Space}
    (h : IsOrientedChart o φ Q) (hC : IsCompact C) (hCQ : C ⊆ Q)
    {A A' : Set (TangentPair (𝓡 3) Space)} {W W' : FramedWeb (𝓡∂ 2) S n}
    (hW : W.HasPicture φ Q A V fun _ => ∅) (hW' : W'.HasPicture φ Q A' V' fun _ => ∅)
    (hA : ∀ y, y.1 ∉ C → (y ∈ A ↔ y ∈ A')) (hV : ∀ p, p ∉ C → (p ∈ V ↔ p ∈ V')) :
    ∃ U : FramedWeb (𝓡∂ 2) S n,
      FramedWeb.AgreeOutside (φ '' C) W U ∧ U.HasPicture φ Q A' V' fun _ => ∅ := by
  have key : ∀ {W W' : FramedWeb (𝓡∂ 2) S n} {A A' : Set (TangentPair (𝓡 3) Space)}
      {V V' : Set Space}, W.HasPicture φ Q A V (fun _ => ∅) →
      W'.HasPicture φ Q A' V' (fun _ => ∅) → (∀ y, y.1 ∉ C → y ∈ A → y ∈ A') →
      (∀ p, p ∉ C → p ∈ V → p ∈ V') → W.frames ∩ pairsOver (φ '' Q \ φ '' C) ⊆ W'.frames ∧
        W.vertices ∩ (φ '' Q \ φ '' C) ⊆ W'.vertices := by
    intro W W' A A' V V' hW hW' hA hV
    constructor
    · rintro x ⟨hx, hxQ, hxC⟩
      obtain ⟨y, ⟨hy, hyQ⟩, rfl⟩ := hW.1.subset ⟨hx, hxQ⟩
      exact (hW'.1.superset ⟨y, ⟨hA y (fun hC => hxC ⟨_, hC, rfl⟩) hy, hyQ⟩, rfl⟩).1
    · rintro x ⟨hx, hxQ, hxC⟩
      obtain ⟨p, ⟨hp, hpQ⟩, rfl⟩ := hW.2.1.subset ⟨hx, hxQ⟩
      exact (hW'.2.1.superset ⟨p, ⟨hV p (fun hC => hxC ⟨_, hC, rfl⟩) hp, hpQ⟩, rfl⟩).1
  have h1 := key hW hW' (fun y hy => (hA y hy).1) fun p hp => (hV p hp).1
  have h2 := key hW' hW (fun y hy => (hA y hy).2) fun p hp => (hV p hp).2
  have hint : ∀ p ∈ φ '' Q, p.1 ∈ (𝓡∂ 2).interior S := by
    rintro _ ⟨p, hp, rfl⟩
    exact h.fst_mem_interior hp
  obtain ⟨U, hU, hfr, hv⟩ := exists_patched (h.isOpen_image h.isOpen subset_rfl)
    (hC.image_of_continuousOn (h.contMDiffOn.continuousOn.mono hCQ)).isClosed (image_mono hCQ)
    hint W W' (subset_antisymm (fun x hx => ⟨h1.1 hx, hx.2⟩) fun x hx => ⟨h2.1 hx, hx.2⟩)
    (subset_antisymm (fun x hx => ⟨h1.2 hx, hx.2⟩) fun x hx => ⟨h2.2 hx, hx.2⟩)
  refine ⟨U, hU, hfr.trans hW'.1, hv.trans hW'.2.1, fun k => ?_⟩
  rw [empty_inter, image_empty, eq_empty_iff_forall_notMem]
  exact fun p hp => disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) (hint p hp.2)
    (U.states_subset hp.1).2

end FurtherTheorems.SLnInjective
