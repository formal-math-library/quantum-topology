/-
A model of a lune gives an immersed lens.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LensChart
import Canon.Lemmas.FurtherTheory.CurveFloer.HalfDisc
import Canon.Lemmas.FurtherTheory.CurveFloer.LuneModel

/-!
# Immersed lenses from models of lunes

The region under the arc of a model of a lune is the image of a half disc.  The chart from the lens
to the half disc, this map and the immersion of the model together are an immersed lens: its lower
side runs along the axis and its upper side along the line.

## Main results

* `FurtherTheory.CurveFloer.exists_timeFunction`: smooth left inverses of embedded arcs.
* `FurtherTheory.CurveFloer.IsLuneModel.exists_immersedLens`: the immersed lens of a model.
-/

open Complex Set Filter FloerAnalysis.CPT BorderedFloer BorderedFloer.CurveFloer
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.CurveFloer

/-- An arc embedded on an interval has a smooth left inverse there. -/
theorem exists_timeFunction {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {a b : ℝ}
    (hinj : InjOn u (uIcc a b)) (hd : ∀ τ ∈ uIcc a b, deriv u τ ≠ 0) :
    ∃ L : ℂ → ℝ, ContDiff ℝ ∞ L ∧ ∀ τ ∈ uIcc a b, L (u τ) = τ := by
  set I := uIcc a b with hI
  let T : ℂ → Set ℝ := fun y => {w | ∀ τ ∈ I, u τ = y → w = τ}
  have hT : ∀ y, Convex ℝ (T y) := fun y w hw w' hw' p q _ _ hpq τ hτ hy => by
    rw [hw τ hτ hy, hw' τ hτ hy, ← add_smul, hpq, one_smul]
  obtain ⟨L, hL⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℂ) (n := (⊤ : ℕ∞)) hT
    fun y => by
      by_cases hy : y ∈ u '' I
      · obtain ⟨τ₀, hτ₀, rfl⟩ := hy
        -- the coordinate along the velocity at this time
        set q : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
          (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (deriv u τ₀))) with hq
        have hqd : q (deriv u τ₀) ≠ 0 := by
          have h0 := (normSq_pos.2 (hd τ₀ hτ₀)).ne'
          simpa [hq, normSq_apply] using h0
        have hg : ContDiff ℝ ∞ (q ∘ u) := q.contDiff.comp hu
        have hgd : HasDerivAt (q ∘ u) (q (deriv u τ₀)) τ₀ :=
          q.hasFDerivAt.comp_hasDerivAt τ₀ (hu.differentiable (by simp) τ₀).hasDerivAt
        have hgf := hgd.hasFDerivAt_equiv hqd
        set e := hg.contDiffAt.toOpenPartialHomeomorph (q ∘ u) hgf (by simp) with he
        have hsrc : τ₀ ∈ e.source :=
          hg.contDiffAt.mem_toOpenPartialHomeomorph_source hgf (by simp)
        set V : Set ℝ := e.target ∩ e.symm ⁻¹' {σ | deriv (q ∘ u) σ ≠ 0} with hV
        have hVo : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target
          (isOpen_ne_fun (hg.continuous_deriv (by simp)) continuous_const)
        have hVs : ContDiffOn ℝ ∞ e.symm V := fun y hy => by
          have hσ := (hg.differentiable (by simp) (e.symm y)).hasDerivAt
          exact (e.contDiffAt_symm hy.1 (hσ.hasFDerivAt_equiv hy.2)
            hg.contDiffAt).contDiffWithinAt
        have hcl : IsClosed (u '' (I \ e.source)) :=
          ((isCompact_uIcc.diff e.open_source).image hu.continuous).isClosed
        have hmemV : q (u τ₀) ∈ V := by
          refine ⟨e.map_source hsrc, ?_⟩
          show deriv (q ∘ u) (e.symm (e τ₀)) ≠ 0
          rw [e.left_inv hsrc, hgd.deriv]
          exact hqd
        refine ⟨q ⁻¹' V ∩ (u '' (I \ e.source))ᶜ,
          inter_mem (q.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hmemV))
            (hcl.isOpen_compl.mem_nhds fun ⟨σ, hσ, hσu⟩ => hσ.2 (hinj hσ.1 hτ₀ hσu ▸ hsrc)),
          fun y => e.symm (q y),
          (hVs.comp q.contDiff.contDiffOn fun y hy => hy.1).contMDiffOn, ?_⟩
        rintro z ⟨-, hz⟩ τ hτ rfl
        by_cases hτ' : τ ∈ e.source
        · exact e.left_inv hτ'
        · exact absurd ⟨τ, ⟨hτ, hτ'⟩, rfl⟩ hz
      · exact ⟨(u '' I)ᶜ, ((isCompact_uIcc.image hu.continuous).isClosed.isOpen_compl).mem_nhds hy,
          fun _ => 0, contMDiffOn_const, fun z hz τ hτ hτz => absurd ⟨τ, hτ, hτz⟩ hz⟩
  exact ⟨L, contMDiff_iff_contDiff.1 L.contMDiff, fun τ hτ => hL _ τ hτ rfl⟩

variable {ℓ : ℝ → ℂ} {s t : ℝ} {u : ℝ → ℂ} {f : ℂ → ℂ} {R : Set ℂ}

/-- A model of a lune gives an immersed lens whose lower side runs along the axis and whose upper
side runs along the line, inside each closed convex set that contains the arc of the line. -/
theorem IsLuneModel.exists_immersedLens (hM : IsLuneModel ℓ s t u f R)
    (hℓ : IsTransverseLine ℓ) :
    ∃ (K : ℂ → ℂ) (φ ψ : ℝ → ℝ), ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      φ (-1) = (ℓ s).re ∧ φ 1 = (ℓ t).re ∧ ψ (-1) = s ∧ ψ 1 = t ∧
      (∀ z ∈ lensC, 0 < planeDet (fderiv ℝ K z) ∧
        ∀ C : Set ℂ, Convex ℝ C → IsClosed C → ℓ '' uIcc s t ⊆ C → K z ∈ C) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1,
        K (lensBot x) = (φ x : ℂ) ∧ K (lensTop x) = ℓ (ψ x) := by
  have hst : s ≠ t := fun h => hM.re_lt.ne (by rw [h])
  have hus : u s = ((ℓ s).re : ℂ) := by
    rw [hM.arc_eq_start.self_of_nhds]
    exact Complex.ext (by simp) (by simp [hM.start_im])
  have hut : u t = ((ℓ t).re : ℂ) := by
    rw [hM.arc_eq_end.self_of_nhds]
    exact Complex.ext (by simp) (by simp [hM.end_im])
  have harc : IsUpperArc u s t := by
    refine ⟨hM.contDiff_arc, hM.injOn_arc, hM.deriv_arc_ne, hM.arc_im_pos, hst, by simp [hus],
      by simp [hut], ?_, ?_⟩
    · rw [hM.arc_eq_start.deriv_eq]
      exact hℓ.transverse s hM.start_im
    · rw [hM.arc_eq_end.deriv_eq]
      exact hℓ.transverse t hM.end_im
  set m : ℝ := ((ℓ s).re + (ℓ t).re) / 2 with hm
  set c : ℝ := ((ℓ t).re - (ℓ s).re) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith [hM.re_lt]
  obtain ⟨G, hG, hGs, hGt, hGD⟩ := harc.exists_halfDiscMap (m := m) (c := c)
    (by simpa [hus, hut] using hM.re_lt) (by simp [hus, hut, hm]) (by simp [hus, hut, hc])
  -- the half disc goes into the region
  set S : Set ℂ := closedUpper ∩ Metric.ball (m : ℂ) c with hSdef
  have hSpre : IsPreconnected (G '' S) :=
    (((convex_halfSpace_ge (f := fun z : ℂ => z.im) ⟨fun _ _ => by simp, fun _ _ => by simp⟩
      0).inter (convex_ball _ _)).isPreconnected).image G hG.continuous.continuousOn
  have hSD : ∀ w ∈ S, 0 ≤ w.im ∧ ‖w - m‖ < c := fun w hw => ⟨hw.1, mem_ball_iff_norm.1 hw.2⟩
  have hSno : ∀ z ∈ G '' S, z ∉ u '' uIcc s t := by
    rintro _ ⟨w, hw, rfl⟩ hmem
    have h := hSD w hw
    exact h.2.ne ((hGD w h.1 h.2.le).2.2.2.1 hmem)
  have hnhds : ∀ v ∈ R, v ∉ u '' uIcc s t → v ∈ interior (R ∪ closedUpperᶜ) := fun v hvR hvu => by
    obtain ⟨O, hOo, hvO, hO⟩ := mem_nhdsWithin.1 (hM.mem_nhds v hvR hvu)
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset (hOo.mem_nhds hvO) fun x hx => ?_)
    by_cases hxu : x ∈ closedUpper
    exacts [.inl (hO ⟨hx, hxu⟩), .inr hxu]
  have hSR : G '' S ⊆ R := fun z hz => by
    by_contra hzR
    have hmS : (m : ℂ) ∈ S := ⟨(ofReal_im m).ge, Metric.mem_ball_self hc0⟩
    have hGm := (hGD m (ofReal_im m).ge (by simpa using hc0.le)).2.2.1 (ofReal_im m)
    rw [hus, hut, ofReal_re, ofReal_re] at hGm
    obtain ⟨v, hvS, hv1, hv2⟩ := hSpre (interior (R ∪ closedUpperᶜ)) Rᶜ isOpen_interior
      hM.isCompact.isClosed.isOpen_compl
      (fun v hv => by
        by_cases hvR : v ∈ R
        exacts [.inl (hnhds v hvR (hSno v hv)), .inr hvR])
      ⟨G m, mem_image_of_mem G hmS, hnhds _ ((hM.mem_axis _ hGm.1).2 hGm.2)
        (hSno _ (mem_image_of_mem G hmS))⟩
      ⟨z, hz, hzR⟩
    obtain ⟨w, hw, rfl⟩ := hvS
    exact (interior_subset hv1).elim hv2 fun h => h (hGD w (hSD w hw).1 (hSD w hw).2.le).2.1
  have hdiscR : ∀ w : ℂ, 0 ≤ w.im → ‖w - m‖ ≤ c → G w ∈ R := fun w hwi hwn => by
    rcases hwn.eq_or_lt with he | hlt
    · exact hM.image_subset ((hGD w hwi hwn).2.2.2.2 he)
    · exact hSR ⟨w, ⟨hwi, mem_ball_iff_norm.2 hlt⟩, rfl⟩
  -- the chart from the lens
  obtain ⟨Γ, hΓs, hΓeq⟩ := exists_contDiff_eq_near isCompact_lensC isOpen_lensDomain
    (fun z hz => (lensC_bounds hz).1) (φ := fun v => (m : ℂ) + (c : ℂ) * lensToHalfDisc v)
    fun z hz => contDiffAt_const.add (contDiffAt_const.mul
      (contDiffOn_lensToHalfDisc.contDiffAt (isOpen_lensDomain.mem_nhds hz)))
  have hΓmem : ∀ z ∈ lensC, 0 ≤ (Γ z).im ∧ ‖Γ z - m‖ ≤ c := fun z hz => by
    obtain ⟨h1, h2⟩ := lensToHalfDisc_mem hz
    rw [(hΓeq z hz).self_of_nhds]
    refine ⟨by simp [mul_nonneg hc0.le h1], ?_⟩
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hc0.le]
    exact mul_le_of_le_one_right hc0.le h2
  obtain ⟨L, hLs, hL⟩ := exists_timeFunction hM.contDiff_arc hM.injOn_arc hM.deriv_arc_ne
  have hh : ContDiff ℝ ∞ lensHeight := by unfold lensHeight; fun_prop
  have hlows : ContDiff ℝ ∞ lensBot := Complex.ofRealCLM.contDiff.sub
    ((Complex.ofRealCLM.contDiff.comp hh).mul contDiff_const)
  have hhighs : ContDiff ℝ ∞ lensTop := Complex.ofRealCLM.contDiff.add
    ((Complex.ofRealCLM.contDiff.comp hh).mul contDiff_const)
  have hK : ContDiff ℝ ∞ (f ∘ G ∘ Γ) := hM.contDiff_map.comp (hG.comp hΓs)
  -- the corners
  have hcorner : Γ (-1) = ((ℓ s).re : ℂ) ∧ Γ 1 = ((ℓ t).re : ℂ) := by
    have hl : (-1 : ℂ) ∈ lensC ∧ (1 : ℂ) ∈ lensC := by
      constructor <;> simp [lensC, lensHeight]
    obtain ⟨h1, h2⟩ := lensToHalfDisc_corners
    rw [(hΓeq _ hl.1).self_of_nhds, (hΓeq _ hl.2).self_of_nhds]
    simp only [h1, h2, hc, hm]
    constructor <;> push_cast <;> ring
  -- the diameter goes to the interval, where the model is the identity
  have hidax : ∀ w : ℂ, w.im = 0 → ‖w - m‖ ≤ c → f (G w) = G w ∧ (G w).im = 0 := fun w hw hwn => by
    have h := (hGD w hw.ge hwn).2.2.1 hw
    rw [hus, hut, ofReal_re, ofReal_re] at h
    exact ⟨hM.map_eq_self.self_of_nhdsSet _ h, h.1⟩
  rw [← hus, ← hut] at hcorner
  have hfs : f (u s) = u s := by
    rw [hM.map_arc s left_mem_uIcc, hM.arc_eq_start.self_of_nhds]
  have hft : f (u t) = u t := by
    rw [hM.map_arc t right_mem_uIcc, hM.arc_eq_end.self_of_nhds]
  have hlh : lensBot (-1) = -1 ∧ lensBot 1 = 1 ∧ lensTop (-1) = -1 ∧ lensTop 1 = 1 := by
    simp [lensBot, lensTop, lensHeight]
  refine ⟨f ∘ G ∘ Γ, fun x => (f (G (Γ (lensBot x)))).re, fun x => L (G (Γ (lensTop x))),
    hK, Complex.reCLM.contDiff.comp (hK.comp hlows), hLs.comp ((hG.comp hΓs).comp hhighs),
    ?_, ?_, ?_, ?_, fun z hz => ⟨?_, fun C hC hCcl hsub => ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · simp only [hlh.1, hcorner.1, hGs, hfs]
    rw [hus, ofReal_re]
  · simp only [hlh.2.1, hcorner.2, hGt, hft]
    rw [hut, ofReal_re]
  · simp only [hlh.2.2.1, hcorner.1, hGs]
    exact hL s left_mem_uIcc
  · simp only [hlh.2.2.2, hcorner.2, hGt]
    exact hL t right_mem_uIcc
  · have hGR := hdiscR _ (hΓmem z hz).1 (hΓmem z hz).2
    rw [planeDet_fderiv_comp (F := f) (G := G ∘ Γ) (hM.contDiff_map.differentiable (by simp) _)
        ((hG.comp hΓs).differentiable (by simp) _),
      planeDet_fderiv_comp (hG.differentiable (by simp) _) (hΓs.differentiable (by simp) _),
      (hΓeq z hz).fderiv_eq]
    refine mul_pos (hM.planeDet_pos _ hGR)
      (mul_pos (hGD _ (hΓmem z hz).1 (hΓmem z hz).2).1 ?_)
    have hdiff := (contDiffOn_lensToHalfDisc.contDiffAt
      (isOpen_lensDomain.mem_nhds (lensC_bounds hz).1)).differentiableAt (by simp)
    have hder : HasFDerivAt (fun v => (m : ℂ) + (c : ℂ) * lensToHalfDisc v)
        ((c : ℂ) • fderiv ℝ lensToHalfDisc z) z :=
      (hdiff.hasFDerivAt.const_mul (c : ℂ)).const_add _
    have hp := planeDet_lensToHalfDisc_pos (lensC_bounds hz).1
    rw [hder.fderiv]
    have he : planeDet ((c : ℂ) • fderiv ℝ lensToHalfDisc z) =
        c ^ 2 * planeDet (fderiv ℝ lensToHalfDisc z) := by
      simp [planeDet]
      ring
    rw [he]
    positivity
  · exact hM.map_subset C hC hCcl hsub
      (mem_image_of_mem f (hdiscR _ (hΓmem z hz).1 (hΓmem z hz).2))
  · have h1 := lensBot_mem hx
    have h2 : (Γ (lensBot x)).im = 0 := by
      rw [(hΓeq _ h1).self_of_nhds]
      simp [lensToHalfDisc_lower hx]
    obtain ⟨h3, h4⟩ := hidax _ h2 (hΓmem _ h1).2
    simp only [Function.comp_apply, h3]
    exact Complex.ext (by simp) (by simp [h4])
  · have h1 := lensTop_mem hx
    have h2 : ‖Γ (lensTop x) - m‖ = c := by
      rw [(hΓeq _ h1).self_of_nhds, add_sub_cancel_left, norm_mul, norm_real,
        Real.norm_of_nonneg hc0.le, lensToHalfDisc_upper hx, mul_one]
    obtain ⟨τ, hτ, hv⟩ := (hGD _ (hΓmem _ h1).1 h2.le).2.2.2.2 h2
    simp only [Function.comp_apply]
    rw [← hv, hL τ hτ, hM.map_arc τ hτ]

end FurtherTheory.CurveFloer
