/-
Marked connections over a part of a bifold.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.FurtherProofs.FoamMaps.Joined
import Canon.Lemmas.FurtherProofs.FoamMaps.PartMap
import Canon.Lemmas.FurtherProofs.FoamMaps.PulledLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceSlices

/-!
# Marked connections over a part of a bifold

A marked connection over a bifold restricts to each part of it.

## Main results

* `FurtherProofs.FoamMaps.IsPart.exists_isMarkedPart`: the restriction.
* `FurtherProofs.FoamMaps.IsMarkedPart.isMarkedPullBack`,
  `FurtherProofs.FoamMaps.IsMarkedPart.isMarkedPullBack_comp`: products on the part.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.BifoldConnection
open FurtherProofs.Orbifold.Official (IsPiece)

noncomputable section

namespace FurtherProofs.FoamMaps.IsPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {S : Set W} {A : BifoldAtlas n I W S} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W'] {S' : Set W'}
  {A' : BifoldAtlas n I' W' S'} {j : W' → W} {k : A'.Index → A.Index} (h : IsPart A' A j k)
include h

theorem chart_eq_iff {i l : A'.Index} {x y : Coord n} (hx : x ∈ A'.domain i)
    (hy : y ∈ A'.domain l) :
    A.chart (k i) x = A.chart (k l) y ↔ A'.chart i x = A'.chart l y := by
  rw [h.chart_eq i hx, h.chart_eq l hy, h.injective.eq_iff]

/-- The bundle on the part. -/
def bundle (P : BifoldBundle A) : BifoldBundle A' where
  transition i l := P.transition (k i) (k l)
  isRotation _ _ x y hx hy e := P.isRotation _ _ x y (h.isRegularPoint_iff.2 hx)
    (h.isRegularPoint_iff.2 hy) ((h.chart_eq_iff hx.1 hy.1).2 e)
  transition_self i x hx := P.transition_self _ x (h.isRegularPoint_iff.2 hx)
  transition_comp _ _ _ x y z hx hy hz e e' := P.transition_comp _ _ _ x y z
    (h.isRegularPoint_iff.2 hx) (h.isRegularPoint_iff.2 hy) (h.isRegularPoint_iff.2 hz)
      ((h.chart_eq_iff hx.1 hy.1).2 e) ((h.chart_eq_iff hy.1 hz.1).2 e')
  exists_extension i _ U ψ hψ := by
    obtain ⟨f, hf, hf'⟩ := P.exists_extension _ _ U ψ (h.isLift hψ)
    exact ⟨f, hf, fun r hr hr' => hf' r hr (h.axes_eq i ▸ hr')⟩
  nontrivial_action i x hx s hs hs1 hsx hst U f hU hxU hf hf' := by
    have h1 := P.nontrivial_action (k i) x (h.domain_eq i ▸ hx) s
    rw [h.axes_eq] at h1
    exact h1 hs hs1 hsx hst U f hU hxU hf fun r hr hr' => hf' r hr (h.isRegularPoint_iff.1 hr')

/-- The connection on the part. -/
theorem isConnection {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B) :
    (h.bundle P).IsConnection fun i => B (k i) :=
  ⟨fun i μ => h.domain_eq i ▸ hB.1 (k i) μ, fun i x hx => hB.2.1 (k i) x (h.domain_eq i ▸ hx),
    fun i => hB.2.2.1 (k i), fun i _ U ψ hψ r hr hf => hB.2.2.2 _ _ U ψ (h.isLift hψ) r hr
      (h.axes_eq i ▸ hf)⟩

/-- Lifts over the part are lifts over the bifold. -/
private theorem exists_push [Nonempty A'.Index] {P : BifoldBundle A} {N : Set W'}
    (K : SpinLift (h.bundle P) N) : ∃ (K' : SpinLift P (j '' N))
      (a : A.Index × Set (Coord n) → A'.Index × Set (Coord n)),
        K'.IsPulled K a (fun _ => id) ∧ ∀ q ∈ K'.pieces, k (a q).1 = q.1 ∧ (a q).2 = q.2 := by
  choose! a ha using fun (q : A.Index × Set (Coord n))
    (hq : q ∈ (fun p : A'.Index × Set (Coord n) => (k p.1, p.2)) '' K.pieces) => hq
  have h1 {q} (hq : q ∈ (fun p : A'.Index × Set (Coord n) => (k p.1, p.2)) '' K.pieces) :
      k (a q).1 = q.1 ∧ (a q).2 = q.2 :=
    ⟨congrArg Prod.fst (ha q hq).2, congrArg Prod.snd (ha q hq).2⟩
  obtain ⟨K', hK', h2⟩ := K.exists_isPulled (P := P) (R := j '' N) (a := a) (e := fun _ => id)
    (s := (fun p : A'.Index × Set (Coord n) => (k p.1, p.2)) '' K.pieces)
    (by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨(K.isOpen_piece p hp).1, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := (K.isOpen_piece p hp).2 x hx
      exact ⟨h.isRegularPoint_iff.2 h1, _, h2, (h.chart_eq _ h1.1).symm⟩)
    (by
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨p, hp, x, hx, rfl⟩ := K.exists_piece m hm
      exact ⟨_, ⟨p, hp, rfl⟩, x, hx, h.chart_eq _ ((K.isOpen_piece p hp).2 x hx).1.1⟩)
    (fun p hp => (ha p hp).1) (fun _ _ => continuousOn_id) (fun p hp x hx => (h1 hp).2.ge hx)
    fun p hp q hq x hx y hy e => by
      rw [← (h1 hp).1, ← (h1 hq).1] at e ⊢
      exact ⟨(h.chart_eq_iff ((K.isOpen_piece _ (ha p hp).1).2 x ((h1 hp).2.ge hx)).1.1
        ((K.isOpen_piece _ (ha q hq).1).2 y ((h1 hq).2.ge hy)).1.1).1 e, rfl⟩
  exact ⟨K', a, h2, fun q hq => h1 (hK' ▸ hq)⟩

/-- **Marked connections** restrict to parts. -/
theorem exists_isMarkedPart {U w : Set W} (c : MarkedConnection A U w) {U' w' : Set W'}
    (hU : j ⁻¹' U = U') (hw : j ⁻¹' w = w')
    (hc : ∀ m, j m ∈ U \ (S ∪ w) → ∃ i D, (k i, D) ∈ c.spin.pieces ∧ ∃ x ∈ D, A'.chart i x = m) :
    ∃ c' : MarkedConnection A' U' w', IsMarkedPart c' c k ∧
      ∀ p, (k p.1, p.2) ∈ c.spin.pieces → p ∈ c'.spin.pieces := by
  subst hU hw
  have hS : j ⁻¹' (U \ (S ∪ w)) = j ⁻¹' U \ (S' ∪ j ⁻¹' w) := by
    rw [preimage_sdiff, preimage_union, h.preimage_eq]
  obtain ⟨K, hK, hK'⟩ := c.spin.exists_isPulled (P := h.bundle c.bundle)
    (R := j ⁻¹' U \ (S' ∪ j ⁻¹' w)) (a := fun p => (k p.1, p.2)) (e := fun _ => id)
    (s := {p | (k p.1, p.2) ∈ c.spin.pieces})
    (fun p hp => ⟨(c.spin.isOpen_piece _ hp).1, fun x hx => by
      obtain ⟨h1, h2⟩ := (c.spin.isOpen_piece _ hp).2 x hx
      have h3 := h.isRegularPoint_iff.1 h1
      rw [h.chart_eq _ h3.1] at h2
      exact ⟨h3, hS.le h2⟩⟩)
    (fun m hm => by
      obtain ⟨i, D, h1, h2⟩ := hc m (hS.ge hm)
      exact ⟨(i, D), h1, h2⟩)
    (fun p hp => hp) (fun _ _ => continuousOn_id) (fun p hp x hx => hx)
    fun p hp q hq x hx y hy e => ⟨(h.chart_eq_iff
      (h.isRegularPoint_iff.1 ((c.spin.isOpen_piece _ hp).2 x hx).1).1
        (h.isRegularPoint_iff.1 ((c.spin.isOpen_piece _ hq).2 y hy).1).1).2 e, rfl⟩
  have h1 : K.IsMarking (j ⁻¹' U) (j ⁻¹' w) := by
    refine ⟨rfl, fun m hm => ?_⟩
    obtain ⟨h0, h0'⟩ := c.isMarking.2 (j m) ⟨hm.1, fun h7 => hm.2 (h.preimage_eq.le h7)⟩
    refine ⟨GaugeAnalysis.Marking.isCodimTwoAt_preimage h.isOpenEmbedding h0 hm.1.1 (h.preimage_eq ▸
      h.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds h0.1),
        fun N hN hmN hNU K₁ hu => ?_⟩
    have : Nonempty A'.Index := (A'.exists_chart m).nonempty
    obtain ⟨K₂, a₂, h2, h2'⟩ := h.exists_push K₁
    obtain ⟨K₃, a₃, h3, h3'⟩ := h.exists_push K
    have h4 : c.spin.IsCompatible K₃ (j '' N \ w) fun _ _ => 1 := by
      refine c.spin.isPulled_refl.isCompatible (h3.trans hK') (isCompatible_refl c.spin
        (T := j '' N \ w)) fun p hp q hq x hx y hy e hm => ?_
      rw [(h3' q hq).1]
      exact ⟨e, hm, rfl⟩
    have h5 : K₃.IsCompatible K₂ (j '' N \ w) fun _ _ => 1 := by
      refine h3.isCompatible h2 hu fun p hp q hq x hx y hy e hm => ?_
      have h4 := ((K.isOpen_piece _ (h3.mem_pieces hp)).2 x (h3.mapsTo hp hx)).1.1
      rw [← (h3' p hp).1, ← (h2' q hq).1] at e ⊢
      rw [← (h3' p hp).1, h.chart_eq _ h4] at hm
      refine ⟨(h.chart_eq_iff h4 ((K₁.isOpen_piece _ (h2.mem_pieces hq)).2 y
        (h2.mapsTo hq hy)).1.1).1 e, ⟨?_, hm.2⟩, rfl⟩
      exact h.injective.mem_set_image.1 hm.1
    have h6 := isCompatible_trans (isBundleIso_refl c.bundle) (by
      rintro _ ⟨⟨m, hm, rfl⟩, hw⟩
      exact ⟨m, ⟨(hNU hm).1, fun h => h.elim (hNU hm).2 hw⟩, rfl⟩) h4 h5
    refine h0' _ (h.isOpenEmbedding.isOpenMap N hN) ⟨m, hmN, rfl⟩ ?_ K₂ (by simpa using h6)
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨(hNU hm).1, fun h7 => (hNU hm).2 (h.preimage_eq.le h7)⟩
  exact ⟨⟨_, _, h.isConnection c.isConnection, K, h1⟩, ⟨fun _ _ _ _ _ _ _ => rfl,
    fun hp => hK.le hp, fun hp hq x hx y hy e => (hK'.lift_eq hp hq hx hy e).symm⟩,
      fun p hp => hK.ge hp⟩

end FurtherProofs.FoamMaps.IsPart

namespace FurtherProofs.FoamMaps.IsMarkedPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {S U w : Set W}
  {A : BifoldAtlas 4 I W S} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W']
  [ChartedSpace H' W'] {S' U' w' : Set W'} {A' : BifoldAtlas 4 I' W' S'} {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {J : ModelWithCorners ℝ E'' H''} {M : Type*} [TopologicalSpace M] [ChartedSpace H'' M]
  {S'' U'' w'' : Set M} {A'' : BifoldAtlas 3 J M S''} {c : MarkedConnection A U w}
  {c' : MarkedConnection A' U' w'} {k : A'.Index → A.Index} {g : BifoldMetric A'}
  {g'' : BifoldMetric A''} {T : Set ℝ} {f : ℝ × M → W'} {l : A''.Index → A'.Index}
  {α : MarkedConnection A'' U'' w''}

private theorem chart_eq (hl : IsPiece g g'' T f l) {i j : A''.Index} {x y : Coord 3}
    (hx : x ∈ A''.domain i) (hy : y ∈ A''.domain j) (e : A''.chart i x = A''.chart j y) {t : ℝ}
    (ht : t ∈ T) : A'.chart (l i) (timeCons t x) = A'.chart (l j) (timeCons t y) := by
  rw [hl.chart_timeCons i ht hx, hl.chart_timeCons j ht hy, e]

/-- **Products on a part** are products for the restriction. -/
theorem isMarkedPullBack (h : IsMarkedPart c' c k)
    (hk : ∀ p, (k p.1, p.2) ∈ c.spin.pieces → p ∈ c'.spin.pieces) (hl : IsPiece g g'' T f l)
    (hα : IsMarkedPullBack c α T fun i => k (l i)) : IsMarkedPullBack c' α T l := by
  refine ⟨fun i j x y hx hy e t ht => ?_, fun p hp => hk _ (hα.2.1 p hp),
    fun p hp q hq x hx y hy e t ht => ?_⟩
  · exact (h.transition_eq _ _ ⟨hl.timeCons_mem ht hx.1, hl.isFree_iff.2 hx.2⟩
      ⟨hl.timeCons_mem ht hy.1, hl.isFree_iff.2 hy.2⟩ (chart_eq hl hx.1 hy.1 e ht)).symm.trans
        (hα.1 i j x y hx hy e t ht)
  · exact (h.lift_eq (hk (l p.1, _) (hα.2.1 p hp)) (hk (l q.1, _) (hα.2.1 q hq)) (timeCons t x)
      ⟨ht, hx⟩ (timeCons t y) ⟨ht, hy⟩ (chart_eq hl ((α.spin.isOpen_piece p hp).2 x hx).1.1
        ((α.spin.isOpen_piece q hq).2 y hy).1.1 e ht)).symm.trans
          (hα.2.2 p hp q hq x hx y hy e t ht)

/-- **Products on a part** are products on the whole. -/
theorem isMarkedPullBack_comp (h : IsMarkedPart c' c k) (hl : IsPiece g g'' T f l)
    (hα : IsMarkedPullBack c' α T l) : IsMarkedPullBack c α T fun i => k (l i) := by
  refine ⟨fun i j x y hx hy e t ht => ?_, fun p hp => h.mem_pieces (hα.2.1 p hp),
    fun p hp q hq x hx y hy e t ht => ?_⟩
  · exact (h.transition_eq _ _ ⟨hl.timeCons_mem ht hx.1, hl.isFree_iff.2 hx.2⟩
      ⟨hl.timeCons_mem ht hy.1, hl.isFree_iff.2 hy.2⟩ (chart_eq hl hx.1 hy.1 e ht)).trans
        (hα.1 i j x y hx hy e t ht)
  · exact (h.lift_eq (hα.2.1 p hp) (hα.2.1 q hq) (timeCons t x) ⟨ht, hx⟩ (timeCons t y) ⟨ht, hy⟩
      (chart_eq hl ((α.spin.isOpen_piece p hp).2 x hx).1.1 ((α.spin.isOpen_piece q hq).2 y hy).1.1
        e ht)).trans (hα.2.2 p hp q hq x hx y hy e t ht)

end FurtherProofs.FoamMaps.IsMarkedPart
