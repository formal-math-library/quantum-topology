/-
Local cocycles of the middle surface of a flow extend below when they die on the cores.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Proofs.Planar
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeLevelCut
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SlabWalls
import Canon.Lemmas.FurtherProofs.LightFloer.FloerTheory.BorderedSides.Exact

/-!
# Cocycles below a middle surface

A local cocycle of the middle surface of a gradient-like flow with a potential on the core of each
saddle of index one has one off the cores, where the surface is a punctured sphere. So it is, after
a change by a potential, the image of the cocycle of the crossings with thin bands about the cores.
These bands are the traces of slabs, and the slabs have a cocycle on the whole side below.

## Main results

* `FurtherProofs.FloerNaturality.extendsKilled_core`: the extension.
-/

noncomputable section

open Set Function Filter Real Canon Canon.HeegaardFlow.MiddleSurface FloerAnalysis FloerAnalysis.MOV
  FloerTheory.BorderedSides
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

variable {M : Canon.ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface}

/-- **Cocycles that die on the cores extend below.** -/
theorem extendsKilled_core (B : m.SaddleBands) {n : ℕ} (hn : 0 < n) (e : Fin n ≃ H.zeros 1)
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] (hS : Surface.IsOfType S n 0 0)
    (d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ m.surface.carrier) {c : Fin n → Circle → S} (hc : IsSystem ∅ c)
    (hce : ∀ i, d '' range (c i) = (B.core (e i)).range) :
    ExtendsKilled' (fun x => m.collar (d x, 0)) (closure m.lowSide) fun i => range (c i) := by
  classical
  refine ⟨fun x => frontier_subset_closure (m.closure_lowSide.1 ▸ ⟨(d x, 0), ⟨trivial, rfl⟩, rfl⟩),
    fun G _ φ hφ hA => ?_⟩
  obtain ⟨t, ht⟩ := B.exists_isAboveTubes
  have hcc : ∀ i, IsCompact (range (c i)) := fun i =>
    isCompact_range (hc.isSmoothEmbedding i).isEmbedding.continuous
  -- potentials near the cores and off them
  obtain ⟨N, hN, hcN, k, hk⟩ := (Killed.iUnion (fun i => (hcc i).isClosed) hc.disjoint
    hA).exists_isOpen hφ (isCompact_iUnion hcc)
  obtain ⟨u, hu⟩ := FloerTheory.BorderedUniqueness.killed_compl_of_isSystem hn hS hc hφ hA
  have hO : IsOpen (⋃ i, range (c i))ᶜ :=
    (isClosed_iUnion_of_finite fun i => (hcc i).isClosed).isOpen_compl
  have hdo : IsOpenMap d := d.toHomeomorph.isOpenMap
  obtain ⟨r, hr, hr4, hrN⟩ := exists_thin_bands B e (T := (d '' N)ᶜ)
    (hdo N hN).isClosed_compl.isCompact fun i s h => h <| by
      obtain ⟨x, hx, hxs⟩ := (hce i).symm.subset ⟨s, rfl⟩
      exact ⟨x, hcN (mem_iUnion.2 ⟨i, hx⟩), hxs⟩
  -- the slabs
  obtain ⟨W, hW⟩ := exists_slabWalls B ht e hr hr4 isOpen_empty (g := fun _ => (0 : ℝ))
    (continuousOn_empty _) (fun i => empty_disjoint _) (Subset.refl (m.sideBelow t)) (by simp)
  let j : S → m.sideBelow t := fun x => ⟨m.collar (d x, t), m.collar_mem_sideBelow_iff.2 le_rfl⟩
  have hj : Continuous j := (m.isLocalDiffeomorph.contMDiff.continuous.comp
    (d.continuous.prodMk continuous_const)).subtype_mk _
  let W' : Walls S (Option (Fin n)) :=
    { nbhd := fun o => j ⁻¹' W.nbhd o
      coord := fun o => W.coord o ∘ j
      isOpen_nbhd := fun o => (W.isOpen_nbhd o).preimage hj
      pairwise_disjoint := fun o o' h => (W.pairwise_disjoint h).preimage j
      continuousOn_coord := fun o => (W.continuousOn_coord o).comp hj.continuousOn fun _ h => h
      isClosed_wall := W.isClosed_wall.preimage hj }
  have hnone : ∀ x, x ∉ W'.nbhd none := fun x hx => (hW _ (j x).2).1.1 hx
  have hsome : ∀ i x, x ∈ W'.nbhd (some i) ↔ d x ∈ B.band (e i) '' (univ ×ˢ Ioo (-r) r) :=
    fun i x => ((hW _ (j x).2).2.2 i).1
  have hcoord : ∀ i x s v, v ∈ Ioo (-r) r → d x = B.band (e i) (s, v) →
      W'.coord (some i) x = 4 / 3 * arctan v := fun i x s v => ((hW _ (j x).2).2.2 i).2 s v
  have hhalf : ∀ i {pr : ℝ → Prop} {I : Set ℝ}, IsPreconnected I → I ⊆ Ioo (-r) r →
      (∀ v ∈ Ioo (-r) r, pr (4 / 3 * arctan v) ↔ v ∈ I) →
      IsPreconnected {x ∈ W'.nbhd (some i) | pr (W'.coord (some i) x)} := by
    intro i pr I hI hIr hpr
    convert (isPreconnected_univ.prod hI).image (fun q => d.symm (B.band (e i) q))
      (d.symm.continuous.comp (B.isAnnularBand (e i)).contMDiff.continuous).continuousOn using 1
    ext x
    constructor
    · rintro ⟨hx, hp⟩
      obtain ⟨⟨s, v⟩, ⟨-, hv⟩, hq⟩ := (hsome i x).1 hx
      rw [hcoord i x s v hv hq.symm] at hp
      exact ⟨(s, v), ⟨trivial, (hpr v hv).1 hp⟩, by simp [hq]⟩
    · rintro ⟨⟨s, v⟩, ⟨-, hv⟩, rfl⟩
      refine ⟨(hsome i _).2 ⟨(s, v), ⟨trivial, hIr hv⟩, (d.apply_symm_apply _).symm⟩, ?_⟩
      rw [hcoord i _ s v (hIr hv) (d.apply_symm_apply _)]
      exact (hpr v (hIr hv)).2 hv
  have hsign : ∀ v, 4 / 3 * arctan v < 0 ↔ v < 0 := fun v =>
    ⟨fun h => arctan_lt_zero.1 (by linarith), fun h => by linarith [arctan_lt_zero.2 h]⟩
  obtain ⟨h, w, hw⟩ := Walls.exists_factor (W := W') (φ := φ) (u := u) (k := fun _ => k)
    (Option.forall.2 ⟨by
      convert isPreconnected_empty
      exact eq_empty_of_forall_notMem fun x hx => hnone x hx.1, fun i =>
        hhalf i (pr := (· < 0)) (isPreconnected_Ioo (a := -r) (b := 0))
          (Ioo_subset_Ioo_right hr.le) fun v hv => (hsign v).trans ⟨fun h => ⟨hv.1, h⟩, And.right⟩⟩)
    (Option.forall.2 ⟨by
      convert isPreconnected_empty
      exact eq_empty_of_forall_notMem fun x hx => hnone x hx.1, fun i =>
        hhalf i (pr := (0 < ·)) (isPreconnected_Ioo (a := 0) (b := r))
          (Ioo_subset_Ioo_left (by linarith)) fun v hv => ⟨fun h => ⟨by simpa using h, hv.2⟩,
            fun h => by simpa using h.1⟩⟩)
    (fun x hx => by
      have hxc : x ∈ (⋃ i, range (c i))ᶜ := fun hxc => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hxc
        obtain ⟨s, hs⟩ := (hce i).subset (mem_image_of_mem d hi)
        have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
        exact hx (some i) ⟨(hsome i x).2 ⟨(s, 0), ⟨trivial, h0⟩, hs⟩, by
          rw [hcoord i x s 0 h0 hs.symm]
          simp⟩
      have := hu x hxc
      rwa [hO.nhdsWithin_eq hxc] at this)
    (Option.forall.2 ⟨fun x hx => (hnone x hx).elim, fun i x hx => hk x <| by
      obtain ⟨⟨s, v⟩, ⟨-, hv⟩, hq⟩ := (hsome i x).1 hx
      by_contra hxN
      exact disjoint_left.1 (hrN i) (fun ⟨y, hy, hyx⟩ => hxN (d.injective hyx ▸ hy))
        ⟨(s, v), ⟨trivial, by linarith [hv.1], by linarith [hv.2]⟩, hq⟩⟩)
  -- the cocycle of the slabs, moved down by the flow
  let T : closure m.lowSide → m.sideBelow t := fun y => ⟨H.flow t y, by
    rw [m.sideBelow_eq, mem_preimage, H.isFlow.neg_apply]
    exact y.2⟩
  have hT : Continuous T := (H.isFlow.continuous.comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  refine ⟨fun a b => h (W.cocycle (T a) (T b)), w,
    isLocalCocycle_map (isLocalCocycle_comap W.isLocalCocycle hT) h, fun x => ?_⟩
  have hTj : ∀ x hx, T ⟨m.collar (d x, 0), hx⟩ = j x := fun x hx => Subtype.ext (by
    show H.flow t (m.collar (d x, 0)) = m.collar (d x, t)
    rw [m.flow_collar, add_zero])
  filter_upwards [hw x] with y hy
  rw [hTj, hTj, mul_assoc, hy, inv_mul_cancel_left]
  rfl

end FurtherProofs.FloerNaturality

end
