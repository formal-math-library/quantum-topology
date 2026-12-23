/-
A smooth map between the regions under two arcs of the half plane with the same ends.
-/
import Canon.Lemmas.FurtherTheory.CurveFloer.CornerCurve
import Canon.Lemmas.FurtherTheory.CurveFloer.LineGerm

/-!
# Maps between regions under arcs

The regions under two arcs of the half plane with the same ends are smooth discs with two corners.
There is a map of one onto the other which is smooth near the closed region, keeps the orientation
and takes the arc to the arc.

## Main results

* `FurtherTheory.CurveFloer.exists_cellMap_arcs`.
-/

open Complex Set Filter Function FloerAnalysis.CPT Jordan
open scoped Topology ContDiff

noncomputable section

namespace FurtherTheory.CurveFloer

/-- The points of the lower half plane accumulate at each point of the axis. -/
theorem frequently_im_neg (a : ℝ) : ∃ᶠ z in 𝓝 (a : ℂ), z.im < 0 := by
  have h : (a : ℂ) ∈ closure {z : ℂ | z.im < 0} := by
    rw [closure_setOfPred_im_lt]
    exact (ofReal_im a).le
  exact mem_closure_iff_frequently.1 h

variable {u u' : ℝ → ℂ} {s t s' t' : ℝ}

/-- **The map between the regions under two arcs with the same ends.** -/
theorem exists_cellMap_arcs (hu : IsUpperArc u s t) (hu' : IsUpperArc u' s' t') (hs : u' s' = u s)
    (ht : u' t' = u t) (hlt : (u s).re < (u t).re) :
    ∃ G, IsCellMap (upperCurve u s t) (upperCurve u' s' t') G ∧ G (u s) = u s ∧ G (u t) = u t ∧
      G '' (u '' uIcc s t) = u' '' uIcc s' t' ∧
      ∀ z ∈ segment ℝ (u t) (u s), G z ∈ segment ℝ (u t) (u s) := by
  set a := (u s).re with ha
  set b := (u t).re with hb
  have hus : u s = (a : ℂ) := Complex.ext (by simp [ha]) (by simp [hu.start_im])
  have hut : u t = (b : ℂ) := Complex.ext (by simp [hb]) (by simp [hu.end_im])
  obtain ⟨F, v, hF⟩ := exists_isCornerMap hlt.ne
  obtain ⟨H, γ, hH, hHs, hHd, hax, hsign, hγ, hγi, hr, hsm, hfl, hfr, hout⟩ :=
    hu.exists_flattened hlt hF
  obtain ⟨H', γ', hH', hHs', hHd', hax', hsign', hγ', hγi', hr', hsm', hfl', hfr', hout'⟩ :=
    hu'.exists_flattened (by rw [hs, ht]; exact hlt) (by rw [hs, ht]; exact hF)
  rw [hs] at hfl'
  rw [ht] at hfr'
  have htend : ∀ {P : ℂ}, F P = P → Tendsto F (𝓝 P) (𝓝 P) := fun {P} h => by
    have := F.continuous.tendsto P
    rwa [h] at this
  have hfreq : ∀ {P : ℝ}, F P = P →
      ∃ᶠ z in 𝓝 (P : ℂ), z ∈ outside (range γ) ∧ z ∈ outside (range γ') := fun {P} h =>
    (htend h).frequently ((frequently_im_neg P).mono fun z hz => ⟨hout z hz, hout' z hz⟩)
  obtain ⟨Φ, hΦ, hid⟩ := exists_cellMap_eq_near hγ hγi hsm hγ' hγi' hsm'
    (P := fun i => if i then (a : ℂ) else b) (u := v) (by simpa using hlt.ne) hF.norm_normal
    (by
      rintro (_ | _)
      · simpa [hut] using hfr
      · simpa [hus] using hfl)
    (by
      rintro (_ | _)
      · simpa [hut] using hfr'
      · simpa [hus] using hfl')
    (by
      rintro (_ | _)
      · simpa using hfreq hF.apply_right
      · simpa using hfreq hF.apply_left)
  have hida : Φ =ᶠ[𝓝 (a : ℂ)] id := by simpa using hid true
  have hidb : Φ =ᶠ[𝓝 (b : ℂ)] id := by simpa using hid false
  set J := upperCurve u s t
  set J' := upperCurve u' s' t'
  have hJ : IsJordanCurve J := hu.isJordanCurve
  have hJγ : IsJordanCurve (range γ) := ⟨γ, hγ, hγi, rfl⟩
  set K : ℂ ≃ₜ ℂ := H.symm.trans F with hK
  set K' : ℂ ≃ₜ ℂ := H'.symm.trans F with hK'
  have hHf : ∀ {w : ℂ}, w.im = 0 → H.symm w = w := fun {w} hw => H.symm_apply_eq.2 (hax w hw).symm
  have hHf' : ∀ {w : ℂ}, w.im = 0 → H'.symm w = w := fun {w} hw =>
    H'.symm_apply_eq.2 (hax' w hw).symm
  have hKa : K a = a := by rw [hK, Homeomorph.trans_apply, hHf (ofReal_im a), hF.apply_left]
  have hKb : K b = b := by rw [hK, Homeomorph.trans_apply, hHf (ofReal_im b), hF.apply_right]
  have hKa' : K' a = a := by rw [hK', Homeomorph.trans_apply, hHf' (ofReal_im a), hF.apply_left]
  have hKb' : K' b = b := by rw [hK', Homeomorph.trans_apply, hHf' (ofReal_im b), hF.apply_right]
  -- the two homeomorphisms are smooth off the corners
  have hsmooth : ∀ {H : ℂ ≃ₜ ℂ}, ContDiff ℝ ∞ H → ContDiff ℝ ∞ H.symm →
      (∀ {w : ℂ}, w.im = 0 → H.symm w = w) → ∀ z : ℂ, z ≠ a → z ≠ b →
      ContDiffAt ℝ ∞ (H.symm.trans F) z ∧ ContDiffAt ℝ ∞ (H.symm.trans F).symm (H.symm.trans F z) :=
    fun {H} h1 h2 h3 z hza hzb => by
      have h4 := hF.contDiffAt (H.symm z)
        (fun h => hza (H.symm.injective (h.trans (h3 (ofReal_im a)).symm)))
        (fun h => hzb (H.symm.injective (h.trans (h3 (ofReal_im b)).symm)))
      exact ⟨h4.1.comp z h2.contDiffAt, h1.contDiffAt.comp _ h4.2⟩
  have hKs := hsmooth hH hHs hHf
  have hKs' := hsmooth hH' hHs' hHf'
  obtain ⟨V, hVo, hJV, hVs, hVi, hVd⟩ := hΦ.exists_isOpen hJγ
  have hcell : cell (range γ) = K '' cell J := by rw [hr, cell_image]
  set G : ℂ → ℂ := fun z => K'.symm (Φ (K z)) with hG
  -- near the corners the map is the composite of two diffeomorphisms
  have hcorner : ∀ {P : ℂ}, K P = P → Φ =ᶠ[𝓝 P] id → G =ᶠ[𝓝 P] H' ∘ H.symm := fun {P} h1 h2 => by
    have h3 : Tendsto K (𝓝 P) (𝓝 P) := by
      have := K.continuous.tendsto P
      rwa [h1] at this
    filter_upwards [h3.eventually h2] with z hz
    have h4 : G z = K'.symm (K z) := congrArg K'.symm hz
    rw [h4]
    show H' (F.symm (F (H.symm z))) = H' (H.symm z)
    rw [F.symm_apply_apply]
  have hGa := hcorner hKa hida
  have hGb := hcorner hKb hidb
  have haJ : (a : ℂ) ∈ J := hus ▸ .inl (mem_image_of_mem u left_mem_uIcc)
  have hbJ : (b : ℂ) ∈ J := hut ▸ .inl (mem_image_of_mem u right_mem_uIcc)
  have hcV : ∀ z ∈ cell J, K z ∈ V := fun z hz => hJV (hcell ▸ mem_image_of_mem K hz)
  have haV : (a : ℂ) ∈ V := hKa ▸ hcV a (subset_cell J haJ)
  have hbV : (b : ℂ) ∈ V := hKb ▸ hcV b (subset_cell J hbJ)
  have hcomp : ContDiff ℝ ∞ (H' ∘ H.symm) := hH'.comp hHs
  -- smoothness, with the determinant
  have hGs : ∀ z ∈ K ⁻¹' V, ContDiffAt ℝ ∞ G z ∧ planeDet (fderiv ℝ G z) ≠ 0 := fun z hz => by
    have hHd0 : planeDet (fderiv ℝ (H' ∘ H.symm) z) ≠ 0 := by
      rw [planeDet_fderiv_comp (hH'.differentiable (by simp) _) (hHs.differentiable (by simp) _)]
      refine mul_ne_zero (hHd' _).ne' ?_
      exact (planeDet_ne_zero_of_smooth H.symm ⟨hHs.contDiffAt, hH.contDiffAt⟩).1
    by_cases hza : z = a
    · rw [hza] at hHd0 ⊢
      exact ⟨hcomp.contDiffAt.congr_of_eventuallyEq hGa, by rwa [hGa.fderiv_eq]⟩
    by_cases hzb : z = b
    · rw [hzb] at hHd0 ⊢
      exact ⟨hcomp.contDiffAt.congr_of_eventuallyEq hGb, by rwa [hGb.fderiv_eq]⟩
    have h1 := hKs z hza hzb
    have h2 : ContDiffAt ℝ ∞ Φ (K z) := hVs.contDiffAt (hVo.mem_nhds hz)
    have h3 : Φ (K z) ≠ a := fun h => hza (K.injective
      ((hVi hz haV (h.trans hida.self_of_nhds.symm)).trans hKa.symm))
    have h4 : Φ (K z) ≠ b := fun h => hzb (K.injective
      ((hVi hz hbV (h.trans hidb.self_of_nhds.symm)).trans hKb.symm))
    have h5 := hKs' (K'.symm (Φ (K z))) (fun h => h3 ((K'.symm_apply_eq.1 h).trans hKa'))
      (fun h => h4 ((K'.symm_apply_eq.1 h).trans hKb'))
    have h6 : ContDiffAt ℝ ∞ K'.symm (Φ (K z)) := by
      have := h5.2
      rwa [← hK', K'.apply_symm_apply] at this
    have h7 : planeDet (fderiv ℝ K'.symm (Φ (K z))) ≠ 0 := by
      have := (planeDet_ne_zero_of_smooth K' h5).2
      rwa [K'.apply_symm_apply] at this
    refine ⟨h6.comp z (h2.comp z h1.1), ?_⟩
    rw [show G = K'.symm ∘ (Φ ∘ K) from rfl,
      planeDet_fderiv_comp (F := K'.symm) (G := Φ ∘ K) (h6.differentiableAt (by simp))
        ((h2.comp z h1.1).differentiableAt (by simp)),
      planeDet_fderiv_comp (h2.differentiableAt (by simp)) (h1.1.differentiableAt (by simp))]
    exact mul_ne_zero h7 (mul_ne_zero (hVd _ hz).ne' (planeDet_ne_zero_of_smooth K h1).1)
  have hO : IsOpen (K ⁻¹' V) := hVo.preimage K.continuous
  have hGon : ContDiffOn ℝ ∞ G (K ⁻¹' V) := fun z hz => (hGs z hz).1.contDiffWithinAt
  -- the determinant is positive at a corner
  have hpos : ∀ z ∈ cell J, 0 < planeDet (fderiv ℝ G z) := fun z hz => by
    have hconn : IsPreconnected (cell J) :=
      hJ.cell_eq_closure ▸ hJ.isConnected_inside.isPreconnected.closure
    have hcont : ContinuousOn (fun z => planeDet (fderiv ℝ G z)) (cell J) :=
      (continuous_planeDet.comp_continuousOn
        (hGon.continuousOn_fderiv_of_isOpen hO (by simp))).mono hcV
    have h0 : 0 < planeDet (fderiv ℝ G a) := by
      rw [hGa.fderiv_eq, planeDet_fderiv_comp (hH'.differentiable (by simp) _)
        (hHs.differentiable (by simp) _)]
      refine mul_pos (hHd' _) ?_
      have h1 := planeDet_fderiv_comp (F := H) (G := H.symm) (z := a)
        (hH.differentiable (by simp) _) (hHs.differentiable (by simp) _)
      rw [show ⇑H ∘ ⇑H.symm = id from funext H.apply_symm_apply, fderiv_id, planeDet_id] at h1
      exact pos_of_mul_pos_right (h1 ▸ one_pos) (hHd _).le
    by_contra h
    obtain ⟨w, hw, hw0⟩ :=
      hconn.intermediate_value hz (subset_cell J haJ) hcont ⟨not_lt.1 h, h0.le⟩
    exact (hGs w (hcV w hw)).2 hw0
  have hGi : InjOn G (cell J) := fun z hz w hw h =>
    K.injective (hVi (hcV z hz) (hcV w hw) (K'.symm.injective h))
  have hGJ : G '' J = J' := by
    rw [show G = K'.symm ∘ (Φ ∘ K) from rfl, image_comp, image_comp, ← hr, hΦ.image_eq, hr',
      ← image_comp]
    simp
  have hGaa : G a = a := by
    rw [hGa.self_of_nhds, comp_apply, hHf (ofReal_im a), hax' _ (ofReal_im a)]
  have hGbb : G b = b := by
    rw [hGb.self_of_nhds, comp_apply, hHf (ofReal_im b), hax' _ (ofReal_im b)]
  -- a connected part of the curve off the corners stays on the axis or off it
  have hends : ∀ {z}, z ∈ J → z ≠ a → z ≠ b → G z ∈ J' ∧ G z ≠ a ∧ G z ≠ b := fun {z} hz h1 h2 =>
    ⟨hGJ ▸ mem_image_of_mem G hz,
      fun h => h1 (hGi (subset_cell J hz) (subset_cell J haJ) (h.trans hGaa.symm)),
      fun h => h2 (hGi (subset_cell J hz) (subset_cell J hbJ) (h.trans hGbb.symm))⟩
  have hax0 : ∀ {z}, z ∈ J' → z ≠ a → z ≠ b → z.im = 0 → z ∉ u' '' uIcc s' t' :=
    fun {z} _ h1 h2 h0 h => by
      rcases hu'.eq_or_eq_of_im h h0 with h3 | h3
      · exact h1 (h3.trans (hs.trans hus))
      · exact h2 (h3.trans (ht.trans hut))
  have hsep : ∀ S : Set ℂ, IsPreconnected S → S ⊆ J → (a : ℂ) ∉ S → (b : ℂ) ∉ S →
      (∀ z ∈ S, 0 < (G z).im) ∨ ∀ z ∈ S, (G z).im = 0 := fun S hS hSJ haS hbS => by
    by_contra! hcon
    obtain ⟨⟨z, hz, hz0⟩, w, hw, hw0⟩ := hcon
    have hmem : ∀ x ∈ S, G x ∈ J' ∧ G x ≠ a ∧ G x ≠ b := fun x hx =>
      hends (hSJ hx) (fun h => haS (h ▸ hx)) fun h => hbS (h ▸ hx)
    have him : ∀ x ∈ S, 0 ≤ (G x).im := fun x hx => hu'.upperCurve_subset (hmem x hx).1
    obtain ⟨_, ⟨x, hx, rfl⟩, hx1, hx2⟩ := hS.image G (fun x hx =>
        (hGs x (hcV x (subset_cell J (hSJ hx)))).1.continuousAt.continuousWithinAt)
      {x | 0 < x.im} (u' '' uIcc s' t')ᶜ (isOpen_lt continuous_const continuous_im)
      (isCompact_uIcc.image hu'.contDiff.continuous).isClosed.isOpen_compl
      (by
        rintro _ ⟨x, hx, rfl⟩
        rcases (him x hx).eq_or_lt with h | h
        · exact .inr (hax0 (hmem x hx).1 (hmem x hx).2.1 (hmem x hx).2.2 h.symm)
        · exact .inl h)
      ⟨G w, mem_image_of_mem G hw, lt_of_le_of_ne (him w hw) hw0.symm⟩
      ⟨G z, mem_image_of_mem G hz, hax0 (hmem z hz).1 (hmem z hz).2.1 (hmem z hz).2.2
        (le_antisymm hz0 (him z hz))⟩
    exact hx2 ((hu'.mem_upperCurve_of_im_pos hx1).1 (hmem x hx).1)
  have hsign2 : ∀ z, SignType.sign (H' (H.symm z)).im = SignType.sign z.im := fun z => by
    rw [hsign', ← hsign, H.apply_symm_apply]
  -- the inner points of the arc stay off the axis
  have harc : ∀ τ ∈ uIoo s t, 0 < (G (u τ)).im := by
    have h1 := hsep (u '' uIoo s t) (isPreconnected_Ioo.image u hu.contDiff.continuous.continuousOn)
      ((image_mono uIoo_subset_uIcc_self).trans subset_union_left)
      (fun ⟨τ, hτ, h⟩ => (hu.im_pos τ hτ).ne' (by rw [h, ofReal_im]))
      fun ⟨τ, hτ, h⟩ => (hu.im_pos τ hτ).ne' (by rw [h, ofReal_im])
    rcases h1 with h1 | h1
    · exact fun τ hτ => h1 _ (mem_image_of_mem u hτ)
    exfalso
    have h2 : ∃ᶠ τ in 𝓝 s, τ ∈ uIoo s t := mem_closure_iff_frequently.1 (by
      rw [uIoo, closure_Ioo (min_lt_max.2 hu.ne).ne]
      exact left_mem_uIcc)
    have h3 : Tendsto u (𝓝 s) (𝓝 a) := hus ▸ hu.contDiff.continuous.tendsto s
    obtain ⟨τ, h4, h5⟩ := (h2.and_eventually (h3.eventually hGa)).exists
    have h6 := h1 _ (mem_image_of_mem u h4)
    have h7 := hsign2 (u τ)
    rw [h5, comp_apply] at h6
    rw [h6, sign_zero, sign_pos (hu.im_pos τ h4)] at h7
    exact absurd h7 (by decide)
  -- the inner points of the interval stay on the axis
  have hseg : ∀ r ∈ Ioo a b, (G (r : ℂ)).im = 0 := by
    have hmemJ : ∀ r ∈ Ioo a b, (r : ℂ) ∈ J := fun r hr =>
      (hu.mem_upperCurve_of_im_eq (ofReal_im r)).2 (Icc_subset_uIcc (Ioo_subset_Icc_self hr))
    have h1 := hsep (ofReal '' Ioo a b) (isPreconnected_Ioo.image _ continuous_ofReal.continuousOn)
      (by
        rintro _ ⟨r, hr, rfl⟩
        exact hmemJ r hr)
      (fun ⟨r, hr, h⟩ => hr.1.ne' (ofReal_injective h))
      fun ⟨r, hr, h⟩ => hr.2.ne (ofReal_injective h)
    rcases h1 with h1 | h1
    swap
    · exact fun r hr => h1 _ (mem_image_of_mem _ hr)
    exfalso
    have h3 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] a) (𝓝 a) :=
      (continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds
    obtain ⟨r, h4, h5⟩ := ((h3.eventually hGa).and (Ioo_mem_nhdsGT hlt)).exists
    have h6 := h1 _ (mem_image_of_mem _ h5)
    rw [h4, comp_apply, hHf (ofReal_im r), hax' _ (ofReal_im r), ofReal_im] at h6
    exact lt_irrefl _ h6
  have hsegJ : ∀ z ∈ segment ℝ (u t) (u s), (G z).im = 0 := fun z hz => by
    obtain ⟨h0, h1⟩ := (mem_segment_iff hu.end_im hu.start_im).1 hz
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [hz']
    rcases eq_or_eq_or_mem_uIoo h1 with h2 | h2 | h2
    · rw [h2, ← hb, hGbb, ofReal_im]
    · rw [h2, ← ha, hGaa, ofReal_im]
    · exact hseg _ (uIoo_of_gt hlt ▸ h2)
  refine ⟨G, ⟨⟨K ⁻¹' V, hO, hcV, hGon⟩, hGi, hpos, hGJ⟩, hus ▸ hGaa, hut ▸ hGbb,
    Subset.antisymm ?_ fun w hw => ?_, fun z hz => ?_⟩
  · rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    rcases eq_or_eq_or_mem_uIoo hτ with rfl | rfl | hi
    · rw [hus, hGaa, ← hus, ← hs]
      exact mem_image_of_mem u' left_mem_uIcc
    · rw [hut, hGbb, ← hut, ← ht]
      exact mem_image_of_mem u' right_mem_uIcc
    · exact (hu'.mem_upperCurve_of_im_pos (harc τ hi)).1
        (hGJ.subset (mem_image_of_mem G (.inl (mem_image_of_mem u hτ))))
  · obtain ⟨z, hz, rfl⟩ : w ∈ G '' J := hGJ ▸ .inl hw
    rcases hz with hz | hz
    · exact mem_image_of_mem G hz
    · rcases hu'.eq_or_eq_of_im hw (hsegJ z hz) with h | h
      · rw [h, hs, hus, ← hGaa, ← hus]
        exact mem_image_of_mem G (mem_image_of_mem u left_mem_uIcc)
      · rw [h, ht, hut, ← hGbb, ← hut]
        exact mem_image_of_mem G (mem_image_of_mem u right_mem_uIcc)
  · have h1 : G z ∈ J' := hGJ ▸ mem_image_of_mem G (.inr hz)
    have h2 := (hu'.mem_upperCurve_of_im_eq (hsegJ z hz)).1 h1
    rw [hs, ht, uIcc_comm] at h2
    exact (mem_segment_iff hu.end_im hu.start_im).2 ⟨hsegJ z hz, h2⟩

end FurtherTheory.CurveFloer
