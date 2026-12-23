/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PlacedPoints
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionEndsPort
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowLegs
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallPicture
import Canon.Lemmas.Skein.SLnCut.EndDirection

/-!
# The ends of a web at the ports of the boundary edges

In standard position at the boundary edges a web has one end for each strand at a port: a tail if
the strand leaves the boundary, and a head if it arrives there.  The heights of the ends increase
or decrease with the places of the strands.

## Main results

* `FurtherTheorems.SLnInjective.HasBoundaryPorts.exists_end`: the end of a strand.
* `FurtherTheorems.SLnInjective.HasBoundaryPorts.exists_replicate`: the directions of the strands, if
  the heights of the ends are sorted by directions.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.WebPicture Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E} {n : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}
  {w : F → Fin 3 → List Bool} {W : FramedWeb (𝓡∂ 2) S n} {f : F} {k : Fin 3} {ι : Type*}
  {p : ι → S × ℝ} {d : ι → Bool} {δ : ℝ}

/-- A function with values `≥ 0` which vanishes at an end of an edge does not decrease into the
edge. -/
theorem endVelocity_nonneg {nC nE : ℕ}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hp : IsWebParam n c e)
    (x : Fin nE × Bool) {g : S × ℝ → ℝ}
    (hg : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g (endFrame e x).proj)
    (hg0 : ∀ q, 0 ≤ g q) (hgx : g (endFrame e x).proj = 0) :
    0 ≤ (bif x.2 then (-1 : ℝ) else 1) * (show ℝ from
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g (endFrame e x).proj (endVelocity e x)) := by
  have hxI : endTime x.2 ∈ Icc (0 : ℝ) 1 := endTime_mem_Icc x.2
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun t => (e x.1 t).proj) (Icc 0 1) (endTime x.2) :=
    ((hp.2.1 x.1).1.1 _ hxI).mdifferentiableWithinAt (by simp)
  have h0 := hasDerivWithinAt_comp_Icc (G := fun t => (e x.1 t).proj) hg hd
  have hmin : IsLocalMinOn (g ∘ fun t => (e x.1 t).proj) (Icc (0 : ℝ) 1) (endTime x.2) :=
    Filter.Eventually.of_forall fun t => le_of_eq_of_le hgx (hg0 _)
  have hseg : segment ℝ (endTime x.2) (endTime x.2 + bif x.2 then -1 else 1) ⊆ Icc 0 1 :=
    (convex_Icc (0 : ℝ) 1).segment_subset hxI (by cases x.2 <;> simp [endTime])
  exact hmin.hasFDerivWithinAt_nonneg h0.hasFDerivWithinAt
    (mem_posTangentConeAt_of_segment_subset hseg)

/-- **The end of a strand at a port** has the direction of the strand. -/
theorem HasBoundaryPorts.exists_end (hk : IsFaceCharts o lam κ) (h : HasBoundaryPorts lam κ ε w δ W)
    (hδ : 0 < δ) (hE : HasEnds W p d) (hb : lam.IsBoundaryEdge (lam.side f k))
    (j : Fin (w f k).length) : ∃ i, p i = (κ f !₂[0, strandPlace k _ j],
      ε f k * (strandPos (w f k).length j / 4)) ∧ d i = (w f k).get j := by
  have hwin : ∀ l : Fin (w f k).length, (halfPoint 0 (strandPlace k _ l)).1 ∈ portWindow k δ :=
    fun l => by
      rw [coe_halfPoint le_rfl]
      exact ⟨by simpa using hδ, by simpa using abs_strandPlace_sub_lt k l⟩
  have h12 : ∀ l : Fin (w f k).length, |strandPlace k _ l - portPlace k| < 1 / 2 := fun l =>
    (abs_strandPlace_sub_lt k l).trans (by norm_num)
  set P : EuclideanHalfSpace 2 × ℝ := (halfPoint 0 (strandPlace k _ j), 0) with hP
  have hP1 : P.1.1 = !₂[0, strandPlace k _ j] := coe_halfPoint le_rfl _
  have hΦP : halfThickChart (κ f) (ε f) P = (κ f !₂[0, strandPlace k _ j],
      ε f k * (strandPos (w f k).length j / 4)) := by
    rw [halfThickChart, hP1]
    simp [hP, strandPlace, heightTilt_port]
  -- the end of the strand
  obtain ⟨y, hy, hyP⟩ := (exists_mem_oriented_framedPoints ((w f k).get j)
    (halfCurve (fun t => t) (fun _ => strandPlace k _ j) fun _ => 0) (Ici 0) P).2
      ⟨0, self_mem_Ici, rfl⟩
  have hyw : y.1.1.1 ∈ portWindow k δ := by
    rw [hyP]
    exact hwin j
  have hyW := ((h.picture f k hb).superset ⟨y, ⟨mem_iUnion.2 ⟨j, hy⟩, hyw⟩, rfl⟩).1
  have hyp : (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart (κ f) (ε f)) y).1 =
      halfThickChart (κ f) (ε f) P := congrArg (halfThickChart (κ f) (ε f)) hyP
  have hbP : (halfThickChart (κ f) (ε f) P).1 ∈ (𝓡∂ 2).boundary S := by
    rw [hΦP]
    exact (hk.mem_boundary_iff hb (by simp) (by simpa using h12 j)).2 (by simp)
  obtain ⟨i, hi⟩ := hE.exists_eq ⟨_, hyW, hyp⟩ hbP
  refine ⟨i, hi.trans hΦP, ?_⟩
  obtain ⟨nC, nE, c, e, s, x, hp, hf, -, -, -, -, hx⟩ := hE
  rw [(hx i).2]
  have hxP : (endFrame e (x i)).proj = halfThickChart (κ f) (ε f) P := (hx i).1.trans hi
  -- the velocity at this end
  have hm : (⟨(endFrame e (x i)).proj, endVelocity e (x i), endFraming e (x i)⟩ :
      TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ W.frames := hf ▸ Or.inr (mem_iUnion.2
    ⟨(x i).1, self_mem_framedPoints (e (x i).1) (endTime_mem_Icc (x i).2)⟩)
  obtain ⟨z, ⟨hz, hzw⟩, hzx⟩ := (h.picture f k hb).subset ⟨hm, P, hwin j, hxP.symm⟩
  have hzP : z.1 = P := eq_of_halfThickChart_eq hk hb (ε := ε f)
    (lt_trans (show |z.1.1.1 1 - portPlace k| < 3 / 8 from hzw.2) (by norm_num))
    (by rw [hP1]; simpa using h12 j) ((congrArg Sigma.fst hzx).trans hxP)
  obtain ⟨l, hl⟩ := mem_iUnion.1 hz
  obtain ⟨t, ht, hzt, a, ha, hv⟩ := exists_of_mem_oriented hl
  have hzt1 : (halfPoint t (strandPlace k _ l)).1 = (halfPoint 0 (strandPlace k _ j)).1 :=
    congrArg (fun q : EuclideanHalfSpace 2 × ℝ => q.1.1) (hzt.symm.trans hzP)
  rw [coe_halfPoint ht, coe_halfPoint le_rfl] at hzt1
  obtain rfl : t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hzt1
  obtain rfl : l = j := strandPos_injective _ (by
    have h1 : strandPlace k _ l = strandPlace k _ j :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hzt1
    simpa [strandPlace] using h1)
  replace hv : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) z.2.1
      ((bif (w f k).get l then a else -a) • ((!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), 0)) :=
    hv.trans (congrArg (_ • ·) (curveVelocity_halfCurve (uniqueDiffOn_Ici 0 0 ht) ht
      (hasDerivWithinAt_id 0 _) (hasDerivWithinAt_const 0 _ _) (hasDerivWithinAt_const 0 _ 0)
        fun u hu => hu))
  -- the distance from the edge near the port
  obtain ⟨ch, hch, -, hPt, hche⟩ := hk.exists_boundaryChart hb (x := P.1) (by simp [hP1])
    (by rw [hP1]; exact abs_lt.1 (by simpa using h12 l))
  have hPs : (halfThickChart (κ f) (ε f) P).1 ∈ ch.source := by
    rw [show (halfThickChart (κ f) (ε f) P).1 = ch.symm P.1 from (hche _ hPt).symm]
    exact ch.map_target hPt
  have hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ fun x : EuclideanHalfSpace 2 => x.1 0 :=
    (contDiff_euclidean.1 contDiff_id 0).contMDiff.comp (HalfPlanes.contMDiff_incl 2)
  set g : S × ℝ → ℝ := fun q => (ch q.1).1 0
  have hgd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) g (halfThickChart (κ f) (ε f) P) :=
    ((hc _).comp _ ((hch.contMDiffAt (ch.open_source.mem_nhds hPs)).comp _
      contMDiffAt_fst)).mdifferentiableAt (by simp)
  have hev : g ∘ halfThickChart (κ f) (ε f) =ᶠ[𝓝 P] fun q => toSpace q 0 := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (ch.open_target.mem_nhds hPt)]
      with q hq
    show (ch (κ f q.1.1)).1 0 = q.1.1 0
    rw [← hche _ hq, ch.right_inv hq]
  have hΦd := (contMDiffAt_halfThickChart (ε := ε f) hk hb (p := P)
    (by rw [hP1]; simpa using h12 l)).mdifferentiableAt (by simp)
  have hD := hasMFDerivAt_unique (hgd.hasMFDerivAt.comp P hΦd.hasMFDerivAt)
    (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      ℝ).hasFDerivAt.hasMFDerivAt.comp P (hasMFDerivAt_toSpace P)).congr_of_eventuallyEq hev)
  have hsign := endVelocity_nonneg hp (x i) (g := g) (hxP ▸ hgd) (fun q => (ch q.1).2) (by
    rw [hxP]
    exact hev.self_of_nhds.trans (by simp [toSpace, hP1]))
  have hval : (show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) g (endFrame e (x i)).proj
      (endVelocity e (x i))) = bif (w f k).get l then a else -a := by
    obtain ⟨q, v, u⟩ := z
    obtain rfl : q = P := hzP
    have h1 : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart (κ f) (ε f)) P v) (endVelocity e (x i)) :=
      (congrArg (fun w : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        (show EuclideanSpace ℝ (Fin 2) × ℝ from w.2.1)) hzx :)
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ => L v) hD
    rw [hxP, ← h1]
    refine Eq.trans h2 ?_
    show v.1 0 = _
    rw [show v = _ from hv]
    simp
  rw [hval] at hsign
  cases hget : (w f k).get l <;> cases hx2 : (x i).2 <;> simp_all <;> linarith

/-- A list in which a later entry differs from an earlier one only if the earlier one is `true`. -/
theorem exists_eq_replicate : ∀ {l : List Bool}, l.Pairwise (fun a b => a ≠ b → a = true) →
    ∃ a b, l = List.replicate a true ++ List.replicate b false
  | [], _ => ⟨0, 0, rfl⟩
  | true :: l, h => by
    obtain ⟨a, b, rfl⟩ := exists_eq_replicate (List.pairwise_cons.1 h).2
    exact ⟨a + 1, b, rfl⟩
  | false :: l, h => ⟨0, l.length + 1, by
    rw [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_inj_right,
      List.eq_replicate_iff]
    exact ⟨rfl, fun c hc => by simpa using (List.pairwise_cons.1 h).1 c hc⟩⟩

/-- **The directions of the strands at a port.**  If the heights of the ends on the wall are sorted
by directions and the strands are tilted in the same way, then the strands that leave the wall come
first. -/
theorem HasBoundaryPorts.exists_replicate (hk : IsFaceCharts o lam κ)
    (h : HasBoundaryPorts lam κ ε w δ W) (hδ : 0 < δ) (hE : HasEnds W p d)
    (hb : lam.IsBoundaryEdge (lam.side f k)) {s : Set S → Bool}
    (hε : ε f k = bif s (lam.edgeSet (lam.side f k)) then 1 else -1)
    (hs : ∀ i j, connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (p j).1 → (p i).2 < (p j).2 → d i ≠ d j →
        d i = s (connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1)) :
    ∃ a b, w f k = List.replicate a true ++ List.replicate b false := by
  refine exists_eq_replicate (List.pairwise_iff_get.2 fun l l' hll hne => ?_)
  obtain ⟨i, hi, hdi⟩ := h.exists_end hk hδ hE hb l
  obtain ⟨i', hi', hdi'⟩ := h.exists_end hk hδ hE hb l'
  have hw : ∀ l : Fin (w f k).length, connectedComponentIn ((𝓡∂ 2).boundary S)
      (κ f !₂[0, strandPlace k _ l]) = lam.edgeSet (lam.side f k) := fun l =>
    IdealTriangulation.connectedComponentIn_boundary_eq hb (hk.mem_edgeSet (by simp)
      (by simpa using (abs_strandPlace_sub_lt k l).trans (by norm_num)))
  have hlt := SLnTriangle.strandPos_lt hll
  rw [← hdi, ← hdi'] at hne
  rw [← hdi]
  cases hse : s (lam.edgeSet (lam.side f k))
  · rw [hse, cond_false] at hε
    have h1 := hs i' i (by rw [hi, hi', hw, hw]) (by rw [hi, hi', hε]; simp; linarith) hne.symm
    rw [hi', hw, hse] at h1
    simpa [h1] using hne
  · rw [hse, cond_true] at hε
    have h1 := hs i i' (by rw [hi, hi', hw, hw]) (by rw [hi, hi', hε]; simp; linarith) hne
    rwa [hi, hw, hse] at h1

end FurtherTheorems.SLnInjective
