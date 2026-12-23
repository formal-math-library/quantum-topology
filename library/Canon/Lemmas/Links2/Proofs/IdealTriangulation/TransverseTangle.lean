/-
Tangles transverse to an ideal triangulation of a marked surface.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.InteriorEdge
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.LinkPosition
import Canon.Lemmas.Links2.Proofs.StatedTangle.Presentation
import Canon.Lemmas.QuantumTrace.SLn.InteriorEdges
import Canon.Lemmas.Skein.Wall.WallBoxes
import Canon.Lemmas.Surface.NormalCurve.Transverse
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.BackPiece
import Canon.Published2.TransverseTangle

/-!
# Tangles transverse to an ideal triangulation

In the proofs a tangle is a system of framed curves, and it is transverse to an ideal triangulation
of a marked surface when its curves cross the interior edges transversally
(`Canon.IdealTriangulation.IsTransverseTangle`).  Officially a tangle is the set of points of its
bands, and it is transverse when all the lines along the bands of some presentation cross the
interior edges transversally (`Published2.TransverseTangle.IsTransverse`).

## Main results

* `Published2.Links.IdealTriangulation.isTransverseTangle_iff`: the curves of a tangle are
  transverse exactly when the central curves of bands along it are, in the official sense.
* `Published2.Links.IdealTriangulation.exists_isTransverseTangle`: the bands of an officially
  transverse tangle run along some transverse tangle of the proofs.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.IdealTriangulation

open Canon.Skein (times strandPos contMDiffOn_strandPos isOpen_innerTimes innerTimes_subset_times)
open Skein (coreShadow coreDomain bandRect)
open StatedTangle (IsBandsOf)

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- A point of the punctured surface is on the same edge for the two triangulations. -/
private theorem mem_edgeSet_iff {e : Fin T.numEdges} {x : M.punctured} :
    x ∈ (toOfficial T).edgeSet e ↔ (x : M.carrier) ∈ (T.edge e).inner := by
  rw [← image_edgeSet_toOfficial]
  exact Subtype.val_injective.mem_set_image.symm

section Strand

variable {α : Canon.Skein.Tangle M.punctured} {i : Fin α.numLoops ⊕ Fin α.numArcs} {t : ℝ}

/-- **Transverse crossings of a strand.**  Where a strand is over an interior edge, it crosses this
edge transversally in the sense of the proofs exactly when every curve that agrees with its shadow
near this time does so officially. -/
theorem crossesTransversally_strandShadow_iff (ht : t ∈ times i) {e : Fin T.numEdges}
    (he : (T.edge e).IsInterior) (hm : α.strandShadow i t ∈ (T.edge e).inner) {γ : ℝ → M.punctured}
    (hγ : ∀ᶠ s in 𝓝 t, s ∈ times i → γ s = strandPos α i s) :
    T.CrossesTransversally (α.strandShadow i) t e ↔
      Skein.IsTransverseAtB (𝓡∂ 2) ((toOfficial T).edgeSet e) γ t := by
  have hn : times i ∈ 𝓝 t := mem_of_superset ((isOpen_innerTimes i).mem_nhds
    (Canon.IdealTriangulation.mem_innerTimes_of_isInterior ht he hm)) (innerTimes_subset_times i)
  have hev : γ =ᶠ[𝓝 t] strandPos α i := by
    filter_upwards [hγ, hn] with s hs h using hs h
  exact (crossesTransversally_iff T (γ := strandPos α i)
    (((contMDiffOn_strandPos i).contMDiffAt hn).of_le (by simp))
    ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 (he hm)) ((mem_edgeSet_iff T).2 hm)).trans
    ⟨fun h => h.congr_of_eventuallyEq hev, fun h => h.congr_of_eventuallyEq hev.symm⟩

end Strand

/-- A tangle is transverse when its curves are, near the interior edges, central curves of bands
which cross these edges transversally in the official sense. -/
private theorem isTransverseTangle_of_core {α : Canon.Skein.Tangle M.punctured}
    {c : Fin α.numLoops → ℝ × ℝ → M.punctured × ℝ} {a : Fin α.numArcs → ℝ × ℝ → M.punctured × ℝ}
    (hl : ∀ i t, (α.loop i t).proj = c i (t, 0))
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj.1 ∈ (toOfficial T).interiorEdgeSet →
      ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) 1 → (α.arc j s).proj = a j (s, 0))
    (h : ∀ (e : {e // (toOfficial T).IsInteriorEdge e}) i,
      ∀ t ∈ coreDomain α.numLoops α.numArcs i,
        coreShadow c a i t ∈ (toOfficial T).edgeSet e \ (𝓡∂ 2).boundary M.punctured →
          Skein.IsTransverseAtB (𝓡∂ 2) ((toOfficial T).edgeSet e) (coreShadow c a i) t) :
    T.IsTransverseTangle α := by
  intro i t ht e he hm
  have he' := (isInteriorEdge_toOfficial_iff T e).2 he
  have hm' : strandPos α i t ∈ (toOfficial T).edgeSet e := (mem_edgeSet_iff T).2 hm
  have hb : strandPos α i t ∈ (toOfficial T).edgeSet e \ (𝓡∂ 2).boundary M.punctured :=
    ⟨hm', disjoint_left.1 (toOfficial T).disjoint_interiorEdgeSet_boundary
      (mem_iUnion.2 ⟨⟨e, he'⟩, hm'⟩)⟩
  have hγ : ∀ᶠ s in 𝓝 t, s ∈ times i → coreShadow c a i s = strandPos α i s := by
    rcases i with i | j
    · exact Eventually.of_forall fun s _ => congrArg Prod.fst (hl i s).symm
    · filter_upwards [ha j t ht (mem_iUnion.2 ⟨⟨e, he'⟩, hm'⟩)] with s hs h
      exact congrArg Prod.fst (hs h).symm
  refine (crossesTransversally_strandShadow_iff T ht he hm hγ).2 ?_
  have ht' := hγ.self_of_nhds ht
  rcases i with i | j
  · have hper : Function.Periodic (coreShadow c a (.inl i)) 1 := fun s =>
      (congrArg Prod.fst ((hl i (s + 1)).symm.trans
        ((congrArg (fun p => p.proj) (α.isTangleBand.loops.periodic i s)).trans (hl i s))) :)
    refine Skein.IsTransverseAtB.of_sub_int hper ⌊t⌋ (h ⟨e, he'⟩ (.inl i) _
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ ?_)
    have e1 : coreShadow c a (.inl i) (t - ⌊t⌋) = coreShadow c a (.inl i) t := by
      simpa using hper.sub_int_mul_eq (x := t) ⌊t⌋
    rw [e1, ht']
    exact hb
  · exact h ⟨e, he'⟩ (.inr j) t ht (ht' ▸ hb)

/-- **Transverse curves.**  Let the framed curves of a tangle be the central curves of bands.  Then
the tangle is transverse to an ideal triangulation in the sense of the proofs exactly when these
central curves cross the interior edges transversally in the official sense. -/
theorem isTransverseTangle_iff {α : Canon.Skein.Tangle M.punctured}
    {c : Fin α.numLoops → ℝ × ℝ → M.punctured × ℝ} {a : Fin α.numArcs → ℝ × ℝ → M.punctured × ℝ}
    (hl : ∀ i t, (α.loop i t).proj = c i (t, 0))
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj = a j (t, 0)) :
    T.IsTransverseTangle α ↔ ∀ (e : {e // (toOfficial T).IsInteriorEdge e}) i,
      ∀ t ∈ coreDomain α.numLoops α.numArcs i,
        coreShadow c a i t ∈ (toOfficial T).edgeSet e \ (𝓡∂ 2).boundary M.punctured →
          Skein.IsTransverseAtB (𝓡∂ 2) ((toOfficial T).edgeSet e) (coreShadow c a i) t := by
  refine ⟨fun h e i t ht hx => ?_, isTransverseTangle_of_core T hl fun j t _ _ =>
    Eventually.of_forall (ha j)⟩
  have hpos : ∀ s ∈ times i, coreShadow c a i s = strandPos α i s := fun s hs => by
    rcases i with i | j
    exacts [congrArg Prod.fst (hl i s).symm, congrArg Prod.fst (ha j s hs).symm]
  have ht' : t ∈ times i := by
    rcases i with i | j
    exacts [mem_univ t, ht]
  have he := (isInteriorEdge_toOfficial_iff T e).1 e.2
  have hm : α.strandShadow i t ∈ (T.edge e).inner := (mem_edgeSet_iff T).1 (hpos t ht' ▸ hx.1)
  exact (crossesTransversally_strandShadow_iff T ht' he hm (Eventually.of_forall hpos)).1
    (h i t ht' e he hm)

/-- **Transverse tangles.**  Let `K` be a tangle of bands, at heights between `0` and `1`, which run
along some stated tangle.  If `K` is officially transverse to an ideal triangulation, then its bands
run along some stated tangle that is transverse to it in the sense of the proofs. -/
theorem exists_isTransverseTangle {K : Skein.StatedSurfaceTangle (𝓡∂ 2) M.punctured}
    (h01 : ∀ x ∈ K.1.1, x.2 ∈ Ioo (0 : ℝ) 1) (hK : ∃ α, IsBandsOf α K)
    (h : TransverseTangle.IsTransverse (toOfficial T) K) :
    ∃ α, IsBandsOf α K ∧ T.IsTransverseTangle α.toTangle := by
  obtain ⟨n, m, c, a, hp, hset, h⟩ := h
  obtain ⟨α, hα⟩ := hK
  -- the interior edges are away from the ends of the bands
  have hE : ∀ j, IsCompact (bandRect ∩ (fun p => (a j p).1) ⁻¹' (toOfficial T).interiorEdgeSet) :=
    fun j => (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((continuous_fst.comp_continuousOn (hp.1.2.1 j).continuousOn).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_Icc) (toOfficial T).isClosed_interiorEdgeSet)
      inter_subset_left
  have hE' := isCompact_iUnion fun j => (hE j).image continuous_fst
  obtain ⟨δ, hδ, hmin⟩ := hE'.exists_forall_le'
    (f := fun t => min t (1 - t)) (a := 0) (by fun_prop) (by
      rintro t ht
      obtain ⟨j, ⟨p, ⟨hpR, hpE⟩, rfl⟩⟩ := mem_iUnion.1 ht
      have hb := (hp.1.2.2.2.2.1 j p hpR).not.1 fun hb =>
        disjoint_left.1 (toOfficial T).disjoint_interiorEdgeSet_boundary hpE
          (Skein.TangleStack.mem_boundary_prod_real_iff.1 hb)
      push Not at hb
      exact lt_min (lt_of_le_of_ne hpR.1.1 hb.1.symm)
        (sub_pos.2 (lt_of_le_of_ne hpR.1.2 hb.2)))
  obtain ⟨loop, arc, hb, σ, hK', hl, ha⟩ :=
    StatedTangle.exists_isBandsOf_core hα h01 hp hset (half_pos hδ)
  refine ⟨_, hK', isTransverseTangle_of_core T (a := a) hl (fun j t ht he => ?_)
    fun e i t ht hx => ?_⟩
  · obtain ⟨s, hs, e⟩ := (ha j t ht).1
    have hx : (a j (t, s)).1 ∈ (toOfficial T).interiorEdgeSet := e ▸ he
    have hm := hmin t (mem_iUnion.2 ⟨j, (t, s), ⟨⟨ht, hs⟩, hx⟩, rfl⟩)
    filter_upwards [Icc_mem_nhds (a := δ / 2) (b := 1 - δ / 2)
      (by linarith [hm.trans (min_le_left _ _)]) (by linarith [hm.trans (min_le_right _ _)])]
      with s hs hs' using (ha j s hs').2 hs
  · rcases i with i | j
    exacts [(h e).1 i (t, 0) (by norm_num) hx, (h e).2 j (t, 0) ⟨ht, by norm_num⟩ hx]

end Published2.Links.IdealTriangulation
