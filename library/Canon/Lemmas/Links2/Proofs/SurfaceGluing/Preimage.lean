/-
Inverse images of tangles in the pieces, and bands which cross the cuts.
-/
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.Vertical
import Canon.Lemmas.Skein.Wall.WallBoxes
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Preimage

/-!
# Inverse images of tangles

In the proofs the inverse image of a tangle, made of framed curves, consists of the tangles of the
pieces with the framed points over it.  Officially a tangle consists of bands, and its preimage of
the tangles of the pieces with the points over it.  A framed tangle has an inverse image exactly
when it is upright at the cuts and there are bands along it which cross the cuts; then the preimage
of these bands runs along the inverse image
(`Published2.Links.SurfaceGluing.IsCutBandsOf.exists_bijOn`).  Conversely all bands which cross the
cuts, up to the heights and the directions at their ends, run along a tangle with an inverse image.

## Main results

* `Published2.Links.SurfaceGluing.exists_isPreimage_iff`: the tangles with an inverse image.
* `Published2.Links.SurfaceGluing.CrossesCuts.exists_isPreimage`: bands which cross the cuts.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open Published2.Links.StatedTangle
open scoped Manifold ContDiff Topology

namespace Published2.Links.SurfaceGluing

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The velocity across a band which crosses vertically points upwards. -/
theorem exists_apply_eq {b : ℝ × ℝ → F × ℝ} {D : Set (ℝ × ℝ)} {L : ℝ × ℝ →L[ℝ] Vec3} {W : Set F}
    {t : ℝ} (hL : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel b D (t, 0) L) (hi : Injective L)
    (hD : ∀ s ∈ Icc (-1 : ℝ) 1, (t, s) ∈ D) (h : IsVerticalCrossing (𝓡∂ 2) W b (t, 0)) :
    ∃ k > (0 : ℝ), L (0, 1) = (0, k) := by
  have hn : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) one_pos
  have hι : HasFDerivWithinAt (fun s : ℝ => (t, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ)
    (Icc (-1) 1) 0 := (hasFDerivAt_prodMk_right t 0).hasFDerivWithinAt
  have hg : HasMFDerivAt 𝓘(ℝ) thickeningModel (fun s => b (t, s)) 0
      (L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) :=
    (hL.comp 0 hι.hasMFDerivWithinAt hD).hasMFDerivAt hn
  have h1 : (L (0, 1)).1 = 0 := by
    have h2 : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) (fun s => (b (t, s)).1) 0 0 :=
      (hasMFDerivAt_const _ _).congr_of_eventuallyEq (by
        filter_upwards [hn] with s hs using h.1 s hs)
    exact DFunLike.congr_fun (hasMFDerivAt_unique ((hasMFDerivAt_fst _).comp 0 hg) h2) (1 : ℝ)
  have h3 : HasDerivAt (fun s => (b (t, s)).2) (L (0, 1)).2 0 := by
    have h2 : HasFDerivAt (fun s => (b (t, s)).2) ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ
        (Fin 2)) ℝ).comp (L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 ((hasMFDerivAt_snd _).comp 0 hg)
    exact h2.hasDerivAt
  have h4 : 0 ≤ (L (0, 1)).2 := by
    rw [← h3.deriv, ← derivWithin_of_mem_nhds hn]
    exact h.2.1.monotoneOn.derivWithin_nonneg
  refine ⟨(L (0, 1)).2, h4.lt_of_ne fun h0 => ?_, Prod.ext h1 rfl⟩
  have h5 : ((0, 1) : ℝ × ℝ) = 0 :=
    hi ((Prod.ext h1 h0.symm : L (0, 1) = 0).trans (map_zero L).symm)
  simp at h5

variable {S : MarkedSurface} {G : SurfaceGluing S}

/-- Points of one edge over one point of the surface are equal. -/
theorem eq_of_sameBoundaryEdge {k : Fin G.numPieces} {x y : (G.piece k).punctured}
    (h : SameBoundaryEdge x y) (e : G.proj k x = G.proj k y) : x = y := by
  have hx : x ∈ (𝓡∂ 2).boundary (G.piece k).punctured := connectedComponentIn_nonempty_iff.1 ⟨y, h⟩
  have := (isCutMap G).eq_of_mem_component (sheet G k x) (sheet G k y) e
    ((isPreconnected_connectedComponentIn.image _ (continuous_sheet G k).continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx))
      (image_subset_iff.2 fun z hz => mem_preimage.2
        (mem_boundary_sheet_iff.2 (connectedComponentIn_subset _ _ hz))) (mem_image_of_mem _ h))
  exact eq_of_heq (Sigma.ext_iff.1 this).2

/-- **The tangles with an inverse image** are the upright ones at the cuts with bands along them
which cross the cuts. -/
theorem exists_isPreimage_iff {α : Canon.Skein.StatedTangle S.punctured} :
    (∃ β, G.IsPreimage α.toTangle β) ↔
      (∃ T, IsCutBandsOf G α T) ∧ ∀ w ∈ α.support, w.proj.1 ∉ G.offCut → IsUpright w := by
  constructor
  · rintro ⟨β, hβ⟩
    obtain ⟨b, -, hzero, hadm⟩ := exists_isAdmissible hβ
    refine ⟨exists_isCutBandsOf hβ, fun w hw hx => ?_⟩
    obtain ⟨d, hd⟩ : ∃ d, w.proj.1 ∈ cut G d := mem_iUnion.1 (compl_offCut G ▸ mem_compl hx)
    obtain ⟨c, t, ht, rfl⟩ : ∃ c, ∃ t ∈ times c, α.strands c t = w := by
      rcases hw with hw | hw
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
        exact ⟨.inl i, t, trivial, rfl⟩
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hw
        exact ⟨.inr j, t, ht, rfl⟩
    exact (hadm d).upright c t ht ((hzero d).symm ▸ hd)
  · rintro ⟨⟨T, c, a, hc, -, hl, ha⟩, hup⟩
    obtain ⟨b, hb, hzero⟩ := G.exists_levelBands
    replace hzero : ∀ d, (b d).strip 0 0 = cut G d := hzero
    have hcuts : ∀ x, (∀ d, x ∉ (b d).strip 0 0) → x ∈ G.offCut := fun x hx d hd =>
      hx d ((hzero d).symm ▸ hd)
    have hT := α.toTangle.isTangle_strands
    have hm : ∀ k, ∀ t ∈ times k, α.strands k t ∈ α.support := by
      rintro (i | j) t ht
      exacts [.inl (mem_iUnion.2 ⟨i, t, rfl⟩), .inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)]
    have hB : ∀ k, ∀ t ∈ times k, (α.strands k t).proj ∈ bandSystemSet c a := by
      rintro (i | j) t ht
      · exact .inl ⟨i, t, 0, by simp, (hl i t).1.symm⟩
      · exact .inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by norm_num, zero_le_one⟩, (ha j t ht).1.symm⟩)
    refine exists_isPreimage_of_isAdmissible hb hcuts
      (fun k x y h e _ => eq_of_sameBoundaryEdge h e)
      fun d => ⟨?_, fun k t ht hx => ?_, fun k k' t ht t' ht' hx hx' e => ?_⟩
    · refine isTransverseAt_of_isTransverseAtB hT fun k t ht hx => ?_
      have hin := hT.mem_innerTimes ht ((b d).isInteriorPoint ((b d).strip_subset_range 0 0 hx))
      rw [hzero] at hx ⊢
      rcases k with i | j
      · refine (hc.closed d i (t, 0) (by norm_num) ?_).2.2.congr_of_eventuallyEq
          (.of_forall fun u => congrArg Prod.fst (hl i u).1)
        exact congrArg Prod.fst (hl i t).1 ▸ hx
      · refine (hc.arcs d j (t, 0) ⟨ht, by norm_num, zero_le_one⟩ ?_).2.2.congr_of_eventuallyEq ?_
        · exact congrArg Prod.fst (ha j t ht).1 ▸ hx
        · filter_upwards [isOpen_Ioo.mem_nhds hin] with u hu
          exact congrArg Prod.fst (ha j u (Ioo_subset_Icc_self hu)).1
    · exact hup _ (hm k t ht) fun h => h d (show _ ∈ cut G d from hzero d ▸ hx)
    · exact hT.sameTime_of_proj_eq ht ht' (hc.heights d _ (hB k t ht) _ (hB k' t' ht')
        (hzero d ▸ hx) (hzero d ▸ hx') e)

/-- **Bands which cross the cuts run along a tangle with an inverse image**, when they enter the
surface transversally and their core lines lie between the heights `0` and `1`. -/
theorem CrossesCuts.exists_isPreimage {n m : ℕ} {c : Fin n → ℝ × ℝ → S.punctured × ℝ}
    {a : Fin m → ℝ × ℝ → S.punctured × ℝ} (h : CrossesCuts G c a) (he : EntersAcross a)
    (hh : ∀ p ∈ corePoints c a, p.2 ∈ Ioo (0 : ℝ) 1) {σ : Fin m → Bool → ℤˣ}
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) :
    ∃ α, IsCutBandsOf G α T ∧ ∃ β, G.IsPreimage α.toTangle β := by
  have hp := h.isTangleParam
  have hr : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((t, 0) : ℝ × ℝ) ∈ bandRect := fun ht =>
    ⟨ht, by norm_num, zero_le_one⟩
  have hil := fun i t => hp.1.1.2.2.1 i t 0 (by simp)
  have hia := fun j t ht => hp.1.2.2.1 j (t, 0) (hr ht)
  have hcl : (fun j => arcCurve (clampArc a j)) = fun j => arcCurve (a j) :=
    funext fun j => funext fun t => arcCurve_clampArc a j t
  have ht := isTallTangle_core hp.isTangleGerm_clampArc fun j b => by
    have e : bandVel (clampArc a j) (endTime b, 0) = bandVel (a j) (endTime b, 0) :=
      DFunLike.congr_fun (mfderivWithin_clampArc a j _) ((1 : ℝ), (0 : ℝ))
    exact e ▸ he j b
  rw [hcl] at ht
  have hb : IsTangleBand (fun i => loopCurve (c i)) fun j => arcCurve (a j) :=
    ⟨ht.isMarkedCurves.loops, ht.isMarkedCurves.smooth, ht.isMarkedCurves.injective,
      ht.isMarkedCurves.disjoint, fun i t => hh _ (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)),
      fun j t ht => hh _ (.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)), ht.isMarkedCurves.loop_interior,
      ht.isMarkedCurves.arc_interior, ht.isMarkedCurves.end_boundary, ht.isMarkedCurves.transverse,
      ht.isMarkedCurves.independent, ht.isMarkedCurves.vertical, ht.heights_ne⟩
  have hα : IsCutBandsOf G ⟨⟨n, m, _, _, hb⟩, fun e => σ e.1 e.2⟩ T := by
    refine ⟨c, a, h, hT, fun i t => ?_, fun j t ht' => ?_⟩
    · exact follows_of_smul one_pos rfl (one_smul ℝ _).symm
        (linearIndependent_pair_of_injective (hil i t) (by simp))
    · exact follows_of_smul one_pos rfl (one_smul ℝ _).symm
        (linearIndependent_pair_of_injective (hia j t ht') (by simp))
  refine ⟨_, hα, exists_isPreimage_iff.2 ⟨⟨T, hα⟩, fun w hw hx => ?_⟩⟩
  obtain ⟨d, hd⟩ : ∃ d, w.proj.1 ∈ cut G d := mem_iUnion.1 (compl_offCut G ▸ mem_compl hx)
  rcases hw with hw | hw
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
    exact exists_apply_eq (D := univ) ((hp.1.1.1 i).mdifferentiable (by simp)
      _).hasMFDerivAt.hasMFDerivWithinAt (hil i t) (fun _ _ => trivial)
      (h.closed d i (t, 0) (by norm_num) hd)
  · obtain ⟨j, t, ht', rfl⟩ := mem_iUnion.1 hw
    exact exists_apply_eq ((hp.1.2.1 j).mdifferentiableOn (by simp) _ (hr ht')).hasMFDerivWithinAt
      (hia j t ht') (fun s hs => ⟨ht', hs⟩) (h.arcs d j (t, 0) (hr ht') hd)

end Published2.Links.SurfaceGluing
