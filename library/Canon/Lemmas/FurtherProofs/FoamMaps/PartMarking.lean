/-
The marking of a bifold bundle over a part of the bifold.
-/
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Monodromy
import Canon.Lemmas.FurtherProofs.FoamMaps.PartMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedLifts
import Canon.Lemmas.TopManifold.FullDimensionClopen

/-!
# Markings over parts of bifolds

A lift of a bifold bundle to determinant one has monodromy `-1` around the dual of the marking at
the points of a part of the bifold, if it has over the part.

## Main results

* `FurtherProofs.FoamMaps.IsPart.isCodimTwoAt`
* `FurtherProofs.FoamMaps.IsPart.not_isCompatible`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis
open GaugeAnalysis.BifoldConnection (isBundleIso_refl isCompatible_trans)
open GaugeAnalysis.MarkedExamples (pieceLift)
open FurtherProofs.Orbifold.Official (exists_isLiftedIso_nhds isCompatible_iff)

noncomputable section

namespace FurtherProofs.FoamMaps

/-- That a set is a submanifold of codimension two is a local property. -/
theorem isCodimTwoAt_congr {n : ℕ} {M : Type*} [TopologicalSpace M] {V V' w w' : Set M} {m : M}
    (h : IsCodimTwoAt n V w m) (hw : ∀ᶠ p in 𝓝 m, p ∈ w ↔ p ∈ w') (hV : V' ∈ 𝓝 m) :
    IsCodimTwoAt n V' w' m := by
  obtain ⟨k, hk, h⟩ := h.2
  obtain ⟨O, hO, hOo, hm⟩ := eventually_nhds_iff.1 hw
  exact ⟨hV, k, hk, h.of_inter_eq hOo hm (Set.ext fun p => and_congr_left (hO p))⟩

namespace IsPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {S U w : Set W} {A : BifoldAtlas n I W S} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W'] {S' U' w' : Set W'}
  {A' : BifoldAtlas n I' W' S'} {j : W' → W} {k : A'.Index → A.Index} (h : IsPart A' A j k)
include h

/-- **The dual is a submanifold** at the points of a part. -/
theorem isCodimTwoAt (c : MarkedConnection A' U' w') (hU : j ⁻¹' U = U') (hw : j ⁻¹' w = w')
    {m : W'} (hm : j m ∈ (w ∩ U) \ S) : IsCodimTwoAt n (U \ S) w (j m) := by
  subst hU hw
  obtain ⟨h1, k, hk, h2⟩ := (c.isMarking.2 m ⟨hm.1, fun h' => hm.2 (h.preimage_eq.superset h')⟩).1
  refine ⟨mem_of_superset (h.isOpenEmbedding.isOpenMap.image_mem_nhds h1) ?_, k, hk,
    .of_isOpenEmbedding h.isOpenEmbedding h2⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨hz.1, fun h' => hz.2 (h.preimage_eq.subset h')⟩

/-- **No lift across the dual** at the points of a part. -/
theorem not_isCompatible {c : MarkedConnection A' U' w'} {P : BifoldBundle A} {R N : Set W}
    {L : SpinLift P R} (hP : ∀ i l, P.transition (k i) (k l) = c.bundle.transition i l)
    (hL : ∀ p ∈ c.spin.pieces, (k p.1, p.2) ∈ L.pieces)
    (hl : ∀ p q, L.lift (k p.1, p.2) (k q.1, q.2) = c.spin.lift p q) (hU : j ⁻¹' U = U')
    (hw : j ⁻¹' w = w') {m : W'} (hm : j m ∈ (w ∩ U) \ S) (hN : IsOpen N) (hmN : j m ∈ N)
    (hNU : N ⊆ U \ S) (L' : SpinLift P N) : ¬ L.IsCompatible L' (N \ w) fun _ _ => 1 := by
  subst hU hw
  intro hc
  have hS {m} (hm : m ∈ S') : j m ∈ S := h.preimage_eq.superset hm
  obtain ⟨i, x, hx, rfl⟩ := exists_isRegularPoint A' fun h' => hm.2 (hS h')
  -- the lift in one piece near the point
  obtain ⟨D, rfl, hxD, -⟩ := BifoldPart.exists_piece (O := ⊤) hx trivial univ_mem
  have hD {y} (hy : y ∈ D.domain) : A.chart (k D.index) y = j (A'.chart D.index y) :=
    h.chart_eq _ (D.isRegularPoint hy).1
  let L₀ := pieceLift P (k D.index) D.isOpen_domain (fun y hy => h.isRegularPoint_iff.2
    (D.isRegularPoint hy)) fun y hy z hz e => D.injOn_chart hy hz (h.injective (by
      rwa [hD hy, hD hz] at e))
  obtain ⟨N₁, u₁, hN₁, hm₁, hu₁⟩ :=
    exists_isLiftedIso_nhds (isBundleIso_refl P) L' L₀ hmN ⟨x, hxD, hD hxD⟩
  obtain ⟨u₀, hu₀⟩ := isCompatible_iff.1 hc
  obtain ⟨u, hu⟩ := isCompatible_iff.1 (isCompatible_trans (T := (N ∩ N₁) \ w) (isBundleIso_refl P)
    (fun z hz => hz.1.1) (isCompatible_iff.2 ⟨u₀, hu₀.mono fun z hz => ⟨hz.1.1, hz.2⟩⟩)
      (isCompatible_iff.2 ⟨u₁, hu₁.mono fun z hz => hz.1.2⟩))
  -- a smaller piece of the part
  obtain ⟨D', hD', hxD', hDD⟩ := BifoldPart.exists_piece
    (O := ⟨_, (hN.inter hN₁).preimage h.isOpenEmbedding.continuous⟩) hx ⟨hmN, hm₁⟩
      (D.isOpen_domain.mem_nhds hxD)
  have h1 {p} (hp : p ∈ c.spin.pieces) {y} (hy : y ∈ p.2) :
      A.chart (k p.1) y = j (A'.chart p.1 y) :=
    h.chart_eq _ ((c.spin.isOpen_piece p hp).2 y hy).1.1
  have h2 {y} (hy : y ∈ D'.domain) : j (A'.chart D.index y) ∈ N ∩ N₁ := hD' ▸ D'.chart_mem hy
  have h3 {p} (hp : p ∈ c.spin.pieces) {y} (hy : y ∈ p.2)
      (h' : A'.chart p.1 y ∈ A'.chart D.index '' D'.domain \ j ⁻¹' w) :
      A.chart (k p.1) y ∈ (N ∩ N₁) \ w := by
    obtain ⟨⟨z, hz, e⟩, h'⟩ := h'
    rw [h1 hp hy]
    exact ⟨e ▸ h2 hz, h'⟩
  refine (c.isMarking.2 _ ⟨hm.1, fun h' => hm.2 (hS h')⟩).2 (A'.chart D.index '' D'.domain)
    (A'.isOpen_image _ _ D'.isOpen_domain fun y hy => (D.isRegularPoint (hDD hy)).1)
      ⟨x, hxD', rfl⟩ ?_ (pieceLift c.bundle D.index D'.isOpen_domain
        (fun y hy => D.isRegularPoint (hDD hy)) (D.injOn_chart.mono hDD)) (isCompatible_iff.2
          ⟨fun p q y z => u (k p.1, p.2) (k D.index, D.domain) y z,
            fun {p q y z} hp hq hy hz e hm => ?_,
              fun {p p' q q' y y' z z'} hp hp' hq hq' hy hy' hz hz' e e' e'' hm => ?_,
                fun {p q V ψ} hp hq hψ => ?_⟩)
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(hNU (h2 hy).1).1, fun h' => (hNU (h2 hy).1).2 (hS h')⟩
  · obtain rfl := mem_singleton_iff.1 hq
    have h4 := hu.liftsRotation (hL p hp) rfl hy (hDD hz) (by rw [h1 hp hy, hD (hDD hz), e])
      (h3 hp hy hm)
    rwa [hP, one_mul] at h4
  · obtain rfl := mem_singleton_iff.1 hq
    obtain rfl := mem_singleton_iff.1 hq'
    have h4 := hu.mul_eq (hL p hp) (hL p' hp') rfl rfl hy hy' (hDD hz) (hDD hz')
      (by rw [h1 hp hy, h1 hp' hy', e]) (by rw [h1 hp hy, hD (hDD hz), e'])
        (by rw [h1 hp hy, hD (hDD hz'), e'']) (h3 hp hy hm)
    rwa [hl] at h4
  · obtain rfl := mem_singleton_iff.1 hq
    exact (hu.continuousOn (hL p hp) rfl (h.isLift hψ)).mono fun r hr =>
      ⟨hr.1, hDD hr.2.1, h3 hp hr.1.2 hr.2.2⟩

end IsPart

end FurtherProofs.FoamMaps
