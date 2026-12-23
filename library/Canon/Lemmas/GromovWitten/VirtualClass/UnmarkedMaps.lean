/-
Maps between the curves of a model family, without regard to the marks.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.MarkTranslation
import Canon.Lemmas.GromovWitten.Tangent.MarkConvergence
import Canon.Lemmas.GromovWitten.VirtualClass.DiscExtension
import Canon.Lemmas.GromovWitten.VirtualClass.NodalConvergence

/-!
# Near maps of the curves of a model family

The curves of a model family near its centre are nearly within the central curve as nodal curves
without marks, by maps that are the identity on the test set and on the discs round the marks.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.exists_unmarked_maps`.
-/

open Function Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

open GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}

/-- **Model curves without marks** are nearly within a model curve, outside every radius larger than
that of the maps. -/
theorem IsModelMove.isNearlyWithinBy_unmarked {w₀ w : Param F.crit C.nodes n} {r ε : ℝ}
    {G : Cut F.crit C.nodes → ℂ ≃ₜ ℂ} {Φ : C.carrier → C.carrier} (hM : F.IsModelMove w₀ w r ε G Φ)
    {hw₀ : ‖w₀‖ < 1 / 8} {D₀ : StableNodalCurve g n} {e₀ : F.Carrier w₀ hw₀ ≃ₜ D₀.carrier}
    {ι₀ : Fin D₀.nodes ≃ F.keptNode w₀} (hD₀ : F.IsModelCurve w₀ hw₀ D₀ e₀ ι₀) {hw : ‖w‖ < 1 / 8}
    {D : StableNodalCurve g n} {e : F.Carrier w hw ≃ₜ D.carrier} {ι : Fin D.nodes ≃ F.keptNode w}
    (hD : F.IsModelCurve w hw D e ι) {r' : ℝ} (hlt : r < r') (hr' : r' ≤ 1 / 2) :
    (toNodalCurve D).unmarked.IsNearlyWithinBy (Sum.elim hD₀.branchCoord Fin.elim0) r' ε
      fun x => e (F.modelMap w₀ hw₀ w hw G Φ (e₀.symm x)) := by
  have := D₀.compactSpace
  set h : D₀.carrier → D.carrier := fun x => e (F.modelMap w₀ hw₀ w hw G Φ (e₀.symm x))
  set z := hD₀.branchCoord
  obtain ⟨hs₀, hinj₀, -⟩ := hM.necks hD₀ hD
  obtain ⟨hs, -, hbranch, -, hneck, hneckd, hcover⟩ := (hM.mono hlt.le hr').necks hD₀ hD
  have hcore : Moduli.core (Sum.elim z Fin.elim0) r' = Moduli.core z r' :=
    Set.ext fun x => ⟨fun hx p => hx (.inl p), fun hx => Sum.forall.2 ⟨hx, fun i => i.elim0⟩⟩
  have hU : IsOpen (⋃ p, (z p).symm '' closedBall 0 r)ᶜ :=
    (isClosed_iUnion_of_finite fun p => ((isCompact_closedBall _ _).image_of_continuousOn
      ((z p).continuousOn_symm.mono ((closedBall_subset_closedBall
        (hM.radius_le.trans (by norm_num))).trans (hD₀.branchCoord_spec p).1))).isClosed
          ).isOpen_compl
  have hUc : (⋃ p, (z p).symm '' closedBall 0 r)ᶜ ⊆ Moduli.core z r :=
    fun x hx p hp => hx (mem_iUnion.2 ⟨p, image_mono ball_subset_closedBall hp⟩)
  refine ⟨_, fun l => e '' F.neckSet w hw r' (ι₀ l).1, Fin.elim0, hU, ?_,
    fun x hx => (hs₀ x (hUc hx)).1.contMDiffWithinAt, hinj₀.mono hUc, ?_, ?_, fun l => ⟨?_, ?_⟩,
    fun i => i.elim0, ?_, ?_⟩
  · rw [hcore]
    intro x hx hx'
    obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hx'
    exact hx p ⟨u, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hu).trans_lt hlt), rfl⟩
  · rw [hcore]
    exact fun x hx => (hs x hx).2 x rfl
  · rw [hcore]
    refine hbranch.mono_right (union_subset ?_ (range_subset_iff.2 fun i => i.elim0))
    exact (toNodalCurve_branchSet D).subset
  · exact (hneck l).1.toNodalCurve.unmarked
  · rw [hcore]
    exact (hneck l).2
  · rintro (l | i) (l' | j) hne
    · exact hneckd fun e' => hne (congrArg Sum.inl e')
    exacts [j.elim0, i.elim0, i.elim0]
  · rw [hcore]
    exact eq_univ_of_subset subset_union_left hcover

variable (F) in
/-- **Near maps without the marks.**  The curves of a model family near its centre are nearly within
the central curve, marks forgotten, by maps that are the identity on the test set and, in the
coordinates centred at the marks, on the discs round them. -/
theorem exists_unmarked_maps (hN : ∃ f P r, F.Normalises f P r) :
    ∃ z, IsCoordinateSystem (Moduli.specialPoint (F.curveFamily hN 0)) z ∧
      (∀ i, ∀ u : ℂ, ‖u‖ ≤ 1 → (z (.inr i)).symm u = familyPatch F hN i 0 (u / 4)) ∧
      ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ ε > 0, ∀ᶠ a in 𝓝 (0 : Fin F.paramDim → ℂ),
        ∃ h : (F.curveFamily hN 0).carrier → (F.curveFamily hN a).carrier,
          (toNodalCurve (F.curveFamily hN a)).unmarked.IsNearlyWithinBy
            (Sum.elim (fun p => z (.inl p)) Fin.elim0) r ε h ∧
          (∀ x ∈ F.testSet (3 / 2),
            h (F.corePoint (F.familyParam 0) (F.norm_familyParam_lt 0) x) =
              F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x) ∧
          ∀ i, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 4 → h (familyPatch F hN i 0 ζ) = familyPatch F hN i a ζ := by
  have hw₀ := F.norm_familyParam_lt 0
  have hD₀ := isModelCurve_curve hN hw₀
  have h0 : F.familyParam 0 = 0 := by rw [F.familyParam_eq (by simp), map_zero]
  have hlim : Tendsto F.familyParam (𝓝 0) (𝓝 (F.familyParam 0)) := by
    rw [F.familyParam_eq (by simp)]
    exact (F.paramEquiv.continuous.tendsto 0).congr'
      (F.eventually_familyParam.mono fun _ => Eq.symm)
  obtain ⟨hz, hzd⟩ := hD₀.isCoordinateSystem_modelCoord
  let s : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ 4 (by norm_num)
  let z : (Fin (F.curveFamily hN 0).nodes × Bool) ⊕ Fin n →
      OpenPartialHomeomorph (F.curveFamily hN 0).carrier ℂ :=
    Sum.elim hD₀.branchCoord fun i => (hD₀.modelCoord (.inr i)).trans s.toOpenPartialHomeomorph
  have hs : ∀ u, s.symm u = u / 4 := fun u => by
    rw [Homeomorph.symm_apply_eq]
    exact (mul_div_cancel₀ u (by norm_num : (4 : ℂ) ≠ 0)).symm
  have hzs : ∀ i, ∀ u : ℂ, ‖u‖ ≤ 1 → (z (.inr i)).symm u = familyPatch F hN i 0 (u / 4) := by
    intro i u hu
    have hu' : ‖u / 4‖ ≤ 1 := by
      rw [norm_div]
      norm_num
      linarith
    obtain ⟨h1, h2, -⟩ := IsModelCurve.markCoord_mem hw₀ i hu'
    change (hD₀.modelCoord (.inr i)).symm (s.symm u) = _
    rw [hs, hD₀.modelCoord_inr_symm, familyPatch, discPoint_eq hw₀ h1, F.corePatch_apply _ _ h2]
    rfl
  have hsub : ∀ t, (z t).symm '' closedBall 0 1 ⊆ (hD₀.modelCoord t).symm '' closedBall 0 1 := by
    rintro (p | i)
    · exact Subset.rfl
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨s.symm u, ?_, rfl⟩
      rw [hs, mem_closedBall_zero_iff, norm_div]
      norm_num
      linarith [mem_closedBall_zero_iff.1 hu]
  refine ⟨z, ⟨?_, fun t t' hne => (hzd hne).mono (hsub t) (hsub t')⟩, hzs, fun r hr ε hε => ?_⟩
  · rintro (p | i)
    · exact hz (.inl p)
    · obtain ⟨h1, h2, h3, h4⟩ := hz (.inr i)
      refine ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ⟨h2, trivial⟩, ?_, ?_⟩
      · exact ((contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn
          (contMDiffOn_of_mem_maximalAtlas h1)).mono inter_subset_left
      · exact (contMDiffOn_symm_of_mem_maximalAtlas h1).comp
          (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun u hu => hu.2
      · exact (congrArg (4 * ·) h3).trans (mul_zero _)
      · refine fun u hu => ⟨trivial, h4 ?_⟩
        change s.symm u ∈ _
        rw [hs, mem_closedBall_zero_iff, norm_div]
        norm_num
        linarith [mem_closedBall_zero_iff.1 hu]
  filter_upwards [hlim.eventually (eventually_isModelMove_translate hw₀ (half_pos hr.1)
    (by linarith [hr.2]) hε)] with a ⟨G, Φ, hM, hΦ⟩
  refine ⟨_, hM.isNearlyWithinBy_unmarked hD₀ (isModelCurve_curve hN (F.norm_familyParam_lt a))
    (half_lt_self hr.1) hr.2, fun x hx => ?_, fun i ζ hζ => ?_⟩
  · have hc := F.testSet_subset_core (by norm_num) hx
    rw [F.corePoint_eq _ hc, F.corePoint_eq _ hc]
    exact hM.modelMap_ofCore hc (F.testSet_off_collars hx).1 (F.testSet_off_collars hx).2
  · obtain ⟨hsub, hdis⟩ := F.markDisc_subset i
    have h0i : (F.familyParam 0).2.2 i = 0 := by rw [h0]; rfl
    have hm : (F.coord (.inr i)).symm ζ ∈ F.markDisc i :=
      ⟨ζ, mem_closedBall_zero_iff.2 (hζ.trans (by norm_num)), rfl⟩
    have hc := (hM.core_mem_iff ((F.coord (.inr i)).symm ζ)).1.2 (hsub hm)
    have hΦ' := hΦ i ζ hζ
    rw [h0i, sub_zero, add_comm] at hΦ'
    rw [hΦ'] at hc
    rw [familyPatch, familyPatch, discPoint, discPoint, h0i, zero_add, F.corePoint_eq _ (hsub hm),
      F.corePoint_eq _ hc, ← F.corePatch_apply _ _ (hsub hm), ← F.corePatch_apply _ _ hc]
    refine (hM.modelMap_core (hsub hm) fun s hs => absurd hs (disjoint_left.1 (hdis s) hm)).trans ?_
    rw [hΦ']

end StableMappingClass.Moduli.CoverDiscs
