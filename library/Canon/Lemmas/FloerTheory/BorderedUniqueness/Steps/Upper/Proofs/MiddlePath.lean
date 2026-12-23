/-
Lemmas only: a regular middle path of two right families that is the complex structure outside
the right core.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.SplitPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.RightSystems
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.GoodPathExists

/-!
# The middle path of two right families

Two families off the fixed side lie in the right piece outside a closed disc about the puncture.
What remains of the glued surface is connected and contains the basepoint, so it is in the region
of the basepoint of the pair.  Hence a regular path of the pair near the complex structure may be
scaled to the complex structure outside the right core, and then its free discs have positive
index.

## Main results

* `FloerTheory.BorderedUniqueness.exists_middlePath`: this path.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FarFloer.Based (AnalyticData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- An open set with closure in the interior of the right core, that holds everything off the fixed
side, and whose complement is connected and contains the basepoint. -/
theorem exists_rightConfiningSet : ∃ U : Set (GluedSurface L H),
    closure U ⊆ interior (rightCore L H) ∧ (fixedSide L H)ᶜ ⊆ U ∧
      IsPreconnected Uᶜ ∧ gluedBasepoint L H ∈ Uᶜ := by
  have hsrc : H.endChart.symm '' closedBall 0 (5 / 12) ⊆ closure H.endChart.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact subset_closure (H.endChart.map_target (mem_endChart_target H
      ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))))
  set U := right L H '' (H.endChart.symm '' closedBall 0 (5 / 12))ᶜ with hU
  -- a point of the neck is off the set when its second radius is at most `5/12`
  have hneck : ∀ {s θ : ℝ}, s ∈ Icc (3 / 20 : ℝ) (1 / 2) → neckAt L H s θ ∉ U := by
    rintro s θ hs ⟨y, hy, he⟩
    have hs' : s ∈ Ioo (1 / 16 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨z, hz, hz', hx, rfl⟩ := (left_eq_right_iff L H (neckAt_mem L H hs')
      (mem_right_of_notMem L H (by norm_num) hy)).1 he.symm
    have hn := norm_neckAt (θ := θ) (show 0 ≤ s by linarith [hs.1])
    rw [← L.endChart.symm.injOn (mem_endChart_target L (hn.trans_lt hs'.2))
      (mem_endChart_target L hz') hx] at hy
    refine hy ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, hn, div_le_iff₀ (by linarith [hs.1])]
    linarith [hs.1]
  -- the left piece outside the disc
  set C := (L.endChart.symm '' ball 0 (1 / 2))ᶜ
  have hC : IsPreconnected C := by
    have h := isPreconnected_outside L (betaSet_radial L) L.connected.2.isPreconnected
    refine h.subset_closure sdiff_subset fun x hx => ?_
    by_cases hb : x ∈ L.betaSet
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hb
      have hxs : x ∉ L.endChart.source := disjoint_left.1 (L.circle_spec.1 j).2 hj
      have ho : IsOpen (L.endChart.symm '' closedBall 0 (1 / 2))ᶜ :=
        (isCompact_disc L (by norm_num)).isClosed.isOpen_compl
      have hd : Dense (L.betaSet)ᶜ :=
        dense_compl_iUnion_range (Diag.isCurveFamily_of_isSmoothEmbedding
          (fun j => (L.circle_spec.1 j).1) L.circle_spec.2.2.1)
      refine closure_mono
        (show (L.endChart.symm '' closedBall 0 (1 / 2))ᶜ ∩ (L.betaSet)ᶜ ⊆ C \ L.betaSet from
          fun y hy => ⟨fun h => hy.1 (image_mono ball_subset_closedBall h), hy.2⟩)
        (hd.open_subset_closure_inter ho
          (notMem_disc L hxs (closedBall_subset_ball (by norm_num))))
    · exact subset_closure ⟨hx, hb⟩
  have hCU : left L H '' C ⊆ Uᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    obtain ⟨z, hz, hz', rfl, rfl⟩ := (left_eq_right_iff L H (mem_piece L H hx)
      (mem_right_of_notMem L H (by norm_num) hy)).1 he.symm
    have h2 : 1 / 2 ≤ ‖z‖ := not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩
    refine hy ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
    linarith
  have hP : IsPreconnected (left L H '' C) :=
    hC.image _ ((left L H).continuousOn.mono fun x hx => mem_piece L H hx)
  have hseg : ∀ r θ : ℝ, r ∈ Icc (3 / 20 : ℝ) (1 / 2) →
      IsPreconnected (left L H '' C ∪ (fun s => neckAt L H s θ) '' Icc r (1 / 2)) ∧
      (fun s => neckAt L H s θ) '' Icc r (1 / 2) ⊆ Uᶜ := fun r θ hr =>
    ⟨IsPreconnected.union _ ⟨_, halfPoint_notMem L θ, rfl⟩ ⟨_, ⟨hr.2, le_rfl⟩, rfl⟩ hP
      (isPreconnected_Icc.image _ ((continuousOn_neckAt L H continuous_const).mono fun s hs =>
        ⟨by linarith [hs.1, hr.1], by linarith [hs.2]⟩)),
      by rintro _ ⟨s, hs, rfl⟩; exact hneck ⟨hr.1.trans hs.1, hs.2⟩⟩
  have hr₀ : (1 / 4 : ℝ) ∈ Icc (3 / 20 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  refine ⟨U, ?_, ?_, isPreconnected_of_forall (gluedBasepoint L H) fun p hp => ?_, hneck hr₀⟩
  · refine (closure_minimal (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
      ?_).trans ?_
    · exact ((H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
        mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl
        |>.isCompact.image_of_continuousOn ((right L H).continuousOn.mono fun y hy =>
          mem_right_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hy))).isClosed
    · rintro _ ⟨y, hy, rfl⟩
      exact right_mem_interior_rightCore L H (notMem_disc_of_ball (by norm_num) hy)
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := not_not.1 hp
    exact ⟨y, fun h => hy (hsrc h), rfl⟩
  · obtain ⟨hB, hBU⟩ := hseg _ 0 hr₀
    have hb : gluedBasepoint L H ∈ (fun s => neckAt L H s 0) '' Icc (1 / 4 : ℝ) (1 / 2) :=
      ⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩
    rcases exists_outer_or_neck L H p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨r, hr, θ, hθ, rfl⟩
    · exact ⟨_, union_subset hCU hBU, .inr hb, .inl ⟨x, hx, rfl⟩, hB⟩
    · exact absurd ⟨y, notMem_disc_of_ball (by norm_num) hy, rfl⟩ hp
    · have h : 3 / 20 ≤ r := by
        by_contra hlt
        refine hp ⟨_, fun h => ?_, (left_symm_eq_right L H ?_ ?_).symm⟩
        · obtain ⟨w, hw, hwe⟩ := h
          have hn : ‖1 / (16 * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ = 1 / (16 * r) := by
            rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat,
              norm_neckAt (by linarith [hr.1])]
          rw [mem_closedBall_zero_iff] at hw
          have hb2 : 1 / (16 * r) < 1 := by rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1]
          rw [H.endChart.symm.injOn (mem_endChart_target H (hw.trans_lt (by norm_num)))
            (mem_endChart_target H (hn ▸ hb2)) hwe, hn, div_le_iff₀ (by linarith [hr.1])] at hw
          linarith
        · rw [norm_neckAt (by linarith [hr.1])]; linarith [hr.1]
        · rw [norm_neckAt (by linarith [hr.1])]; linarith [hr.2]
      obtain ⟨hS, hSU⟩ := hseg r θ ⟨h, hr.2.le⟩
      exact ⟨(left L H '' C ∪ _) ∪ (left L H '' C ∪ _),
        union_subset (union_subset hCU hBU) (union_subset hCU hSU), .inl (.inr hb),
        .inr (.inr ⟨r, ⟨le_rfl, hr.2.le⟩, rfl⟩),
        IsPreconnected.union _ (.inl ⟨_, halfPoint_notMem L 0, rfl⟩)
          (.inl ⟨_, halfPoint_notMem L 0, rfl⟩) hB hS⟩

variable {L H}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **The middle path.**  For two families off the fixed side there is, as near the complex
structure as wanted, a path of their data that is the complex structure outside the right core and
whose free non-constant discs have index at least one. -/
theorem exists_middlePath {a a' : Fin H.genus → Circle → GluedSurface L H}
    (ha : Disjoint (fixedSide L H) (circleSet a)) (ha' : Disjoint (fixedSide L H) (circleSet a'))
    {hca : IsDiagramFamily (cappedBased L H 0) a} {hca' : IsDiagramFamily (cappedBased L H 0) a'}
    {hcxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) a a'}
    (hadm : (withCircles hca hca' hcxx).IsAdmissible)
    (A : AnalyticData (withCircles hca hca' hcxx))
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))) :
    ∃ Jm ∈ O, A.IsPath Jm ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (∃ p ∈ points x, p ∉ rightCore L H) →
        ∀ w : Fin H.genus → ℂ, Jm s x w = Complex.I • w) ∧
      ∀ (g g' : (withCircles hca hca' hcxx).Generator)
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ a')) g.1 g'.1),
        IsWFree (range ∘ a) (range ∘ a') (cappedBased L H 0).w φ →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) Jm (torus (range ∘ a)) (torus (range ∘ a'))
          g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
        ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ a) (range ∘ a') φ ν := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨U, hUC, hfU, hUc, hwU⟩ := exists_rightConfiningSet L H
  let D := withCircles hca hca' hcxx
  have hin : ∀ {c : Fin H.genus → Circle → GluedSurface L H},
      Disjoint (fixedSide L H) (circleSet c) → circleSet c ⊆ U := fun hc p hp =>
    hfU fun h => disjoint_left.1 hc h hp
  have hout : Uᶜ ⊆ closure D.baseRegion := fun p hp => subset_closure <| mem_iUnion.2 ⟨0,
    hUc.subset_connectedComponentIn hwU (fun q hq => fun h => hq (h.elim (fun h => hin ha h)
      fun h => hin ha' h)) hp⟩
  obtain ⟨ρ, O', hρ, hρI, hO', hFO, hρ1, hρ0⟩ :=
    exists_tupleCutoff (d := H.genus) (F := closure U) isClosed_closure isOpen_interior hUC
  have hregev := mem_inf_principal.1 (eventually_scaledPath_regular A hadm hp hp' hρ hρI hO' hρ1
    ((discValues_subset_of_baseRegion (fun k => (subset_iUnion _ k).trans (hin ha')) hout).trans
      hFO))
  obtain ⟨K, ⟨hKO, hKR⟩, hKpath, hKreg⟩ := A.exists_generic_near_complexStructure
    (A.holdsForGenericPath_isHatRegular hp hp')
    (inter_mem (setOf_scaledPath_mem A.toNearlySymmetricData hρ hρI hO) hregev)
  obtain ⟨hJ, hJR⟩ := hKR hKpath
  set Jm := Scaling.scaledPath (fun _ => ρ) K
  have hne : ∀ {J} {x y : D.Generator} {φ} {u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace D.Surface D.d)},
      u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (FarFloer.Based.TR.lowerTorus D)
        (FarFloer.Based.TR.upperTorus D) x.1 y.1 φ →
      ((∃ z, u z ≠ x.1) ↔ ∃ z z', u z ≠ u z') := fun hu => by
    refine ⟨fun ⟨z, hz⟩ => ⟨z, ⟨-Complex.I, by simp⟩, fun h => hz ?_⟩, fun ⟨z, z', h⟩ => ?_⟩
    · exact h.trans (hu.2.choose.1 _ rfl)
    · by_contra! hc
      exact h ((hc z).trans (hc z').symm)
  have hreg : D.IsHatRegular 4 Jm := fun x y φ hφ u hu hz =>
    hJR x y φ hφ u hu (fun v hv hv' => hKreg x y φ hφ v hv ((hne hv).2 hv')) ((hne hu).1 hz)
  refine ⟨Jm, hKO hKpath, hJ, fun t _ x hx v => ?_, fun g g' φ hφ u hu hu' => ?_⟩
  · obtain ⟨q, hq, hqC⟩ := hx
    show Scaling.scaleToI (ρ x) (Scaling.modelMap (K t x)) v = _
    rw [hρ0 x ⟨q, hq, fun h => hqC (interior_subset h)⟩, Scaling.scaleToI_zero]
    rfl
  · obtain ⟨ν, hν, -⟩ := FarFloer.Based.TR.existsUnique_isMaslovIndex (D := D) φ
    exact ⟨ν, A.one_le_index_of_isHatRegular hp hp' hJ hreg hφ hu hu' hν, hν⟩

end FloerTheory.BorderedUniqueness

end
