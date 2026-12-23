/-
Sections on the strip of a rectangle under the turn.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Jets
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical

/-!
# The turn on the sections

Take an automorphism of the open strip which keeps two weights, is continuous up to the edges off
the punctures, keeps the edges, and is a smooth function of the point of the half plane off the
punctures.  A part of a section in a chart of the one strip is, after the change and in a chart of
the other, the part moved by a biholomorphism of the open strip with a cutoff that is smooth on
the whole plane.  So such a change, the turn in particular, carries sections to sections.

## Main results

* `FloerTheory.RectangleSigns.mapsTo_turnStrip_puncturedStrip`: the turn up to the edges.
* `FloerTheory.RectangleSigns.changeJets_mem`: such changes keep the sections.
* `FloerTheory.RectangleSigns.changeJets_turn_mem`: the turn keeps the sections.
-/

open Complex Set MeasureTheory Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured
open scoped Real ENNReal NNReal Topology ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {k : ℝ}

/-- Off the puncture at a height the point of the half plane there is not one. -/
theorem cornerExp_ne_one_of_mem {C : Finset ℝ} {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) {c : ℝ}
    (hc : c ∈ C) : cornerExp c (equivRealProdCLM.symm x) ≠ 1 :=
  fun e => hx.2 c hc (by simp [cornerSize, e])

/-- **The turn carries the strip without the punctures to that of the dual height.** -/
theorem mapsTo_turnStrip_puncturedStrip (hk : 0 < k) :
    MapsTo (holoMap (turnStrip k)) (puncturedStrip ({0, k} : Finset ℝ))
      (puncturedStrip ({0, dualHeight k} : Finset ℝ)) := by
  intro x hx
  have hE : cornerExp k (equivRealProdCLM.symm x) ≠ 1 := cornerExp_ne_one_of_mem hx (by simp)
  have h0 : cornerExp k (equivRealProdCLM.symm x) ≠ 0 := Complex.exp_ne_zero _
  have hre : (equivRealProdCLM.symm x - k * I).re ∈ Icc (0 : ℝ) 1 := by
    simpa [equivRealProdCLM_symm_apply] using hx.1.1
  refine ⟨⟨by simpa [holoMap, turnStrip, equivRealProdCLM_apply] using
    (re_cornerInv (c := 0) hre).1, trivial⟩, fun c hc h => ?_⟩
  rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerSize, normSq_eq_zero, sub_eq_zero,
    cornerExp_eq_mul, cornerExp_zero_turnStrip hE] at h
  rcases Finset.mem_insert.1 hc with rfl | hc
  · simp at h
    exact h0 h
  · rw [Finset.mem_singleton] at hc
    subst hc
    refine cornerExp_ne_one_of_mem hx (c := 0) (by simp) ?_
    have hd : (Real.exp (π * dualHeight k) : ℂ) * (1 - (Real.exp (-(π * k)) : ℂ)) = 1 := by
      rw [← ofReal_one, ← ofReal_sub, ← exp_neg_dualHeight hk, ← ofReal_mul, ← Real.exp_add]
      simp
    have hw : cornerExp 0 (equivRealProdCLM.symm x) =
        (Real.exp (-(π * k)) : ℂ) * cornerExp k (equivRealProdCLM.symm x) := by
      rw [cornerExp_eq_mul k, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
      simp
    rw [hw]
    field_simp at h
    linear_combination (1 - (Real.exp (-(π * k)) : ℂ)) * h -
      (cornerExp k (equivRealProdCLM.symm x) - 1) * hd

/-- The turn is continuous there. -/
theorem continuousOn_holoMap_turnStrip (k : ℝ) :
    ContinuousOn (holoMap (turnStrip k)) (puncturedStrip ({0, k} : Finset ℝ)) := by
  refine equivRealProdCLM.continuous.comp_continuousOn (continuousOn_cornerInv.comp
    (f := fun x : ℝ × ℝ => equivRealProdCLM.symm x - k * I) (by fun_prop) fun x hx => ?_)
  refine ⟨by simpa [equivRealProdCLM_symm_apply] using hx.1.1, ?_⟩
  rw [cexp_neg_eq_inv_cornerExp, ne_eq, inv_eq_one]
  exact cornerExp_ne_one_of_mem hx (by simp)

/-- It carries edge points to edge points. -/
theorem turnStrip_edge (k : ℝ) {x : ℝ × ℝ} (he : x.1 = 0 ∨ x.1 = 1) :
    (holoMap (turnStrip k) x).1 = 0 ∨ (holoMap (turnStrip k) x).1 = 1 := by
  have hre : (equivRealProdCLM.symm x - k * I).re = x.1 := by simp [equivRealProdCLM_symm_apply]
  have h := (re_cornerInv (c := 0) (w := equivRealProdCLM.symm x - k * I)
    (by rcases he with e | e <;> simp [hre, e])).2 (by rwa [hre])
  simpa [holoMap, turnStrip, equivRealProdCLM_apply] using h

/-- A holomorphic automorphism of the open strip. -/
structure IsStripAut (T T' S : ℂ → ℂ) : Prop where
  hasDerivAt : ∀ w ∈ complexStrip, HasDerivAt T (T' w) w
  differentiableOn_inv : DifferentiableOn ℂ S complexStrip
  mapsTo : MapsTo T complexStrip complexStrip
  mapsTo_inv : MapsTo S complexStrip complexStrip
  left_inv : LeftInvOn S T complexStrip
  right_inv : LeftInvOn T S complexStrip

/-- The turn. -/
theorem isStripAut_turnStrip (k : ℝ) : IsStripAut (turnStrip k) (turnDeriv k) (turnBack k) :=
  ⟨fun _ => hasDerivAt_turnStrip,
    fun _ hw => (hasDerivAt_turnBack hw).differentiableAt.differentiableWithinAt,
    mapsTo_turnStrip, mapsTo_turnBack, turnBack_turnStrip, turnStrip_turnBack⟩

/-- The identity. -/
theorem isStripAut_id : IsStripAut id (fun _ => 1) id :=
  ⟨fun w _ => hasDerivAt_id w, differentiableOn_id, mapsTo_id _, mapsTo_id _, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- The coordinate at a puncture. -/
theorem isStripAut_cornerMap (c : ℝ) :
    IsStripAut (cornerMap c) (cornerDeriv c) (cornerInv c) :=
  ⟨fun _ => hasDerivAt_cornerMap,
    fun _ hw => (hasDerivAt_cornerInv hw).differentiableAt.differentiableWithinAt,
    mapsTo_cornerMap, mapsTo_cornerInv, cornerInv_cornerMap, cornerMap_cornerInv⟩

/-- Its inverse. -/
theorem isStripAut_cornerInv (c : ℝ) :
    IsStripAut (cornerInv c) (deriv (cornerInv c)) (cornerMap c) :=
  ⟨fun _ hw => (hasDerivAt_cornerInv hw).differentiableAt.hasDerivAt,
    fun _ hz => (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt,
    mapsTo_cornerInv, mapsTo_cornerMap, cornerMap_cornerInv, cornerInv_cornerMap⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {R : Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A part in a chart of the second strip, moved by the change into a chart of the first, is of
class `W^{1,p}` there with values in `R` on the edges. -/
theorem mem_chartSpace_change {η η' : Lp (V × V × V) p (volume.restrict strip)}
    (hη : η ∈ chartSpace R p) {C C' : Finset ℝ} {T T' S : ℂ → ℂ} (hT : IsStripAut T T' S)
    (hTc : ContinuousOn (holoMap T) (puncturedStrip C))
    (hTm : MapsTo (holoMap T) (puncturedStrip C) (puncturedStrip C'))
    (hTe : ∀ x : ℝ × ℝ, x.1 = 0 ∨ x.1 = 1 → (holoMap T x).1 = 0 ∨ (holoMap T x).1 = 1)
    {P P' Pi Q Q' Qi : ℂ → ℂ} (hP : IsStripAut P P' Pi)
    (hPc : ContinuousOn (holoMap P) (puncturedStrip C'))
    (hPm : MapsTo (holoMap P) (puncturedStrip C') strip)
    (hPe : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → (holoMap P x).1 = 0 ∨ (holoMap P x).1 = 1)
    (hQ : IsStripAut Q Q' Qi) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hQc : ContinuousOn (holoMap Q) (O ∩ strip))
    (hQm : MapsTo (holoMap Q) (O ∩ strip) (puncturedStrip C))
    (hQe : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → (holoMap Q x).1 = 0 ∨ (holoMap Q x).1 = 1)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψO : tsupport ψ ∩ strip ⊆ O) {F : ℝ × ℝ → ℂ}
    (hF : ∀ y, (ψ =ᶠ[𝓝 y] fun _ => 0) ∨ ContDiffAt ℝ ∞ F y)
    (hFQ : ∀ y ∈ interior strip, F y = cornerExp 0 (T (Q (equivRealProdCLM.symm y))))
    {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {Θ : ℂ → ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hθΘ : ∀ x, θ x = Θ (cornerExp 0 (equivRealProdCLM.symm x)))
    (hη' : ∀ᵐ y ∂volume.restrict strip, η' y =
      jetPull (ψ y) (fderiv ℝ ψ y) (Q' (equivRealProdCLM.symm y) * unscale C (holoMap Q y))
        (jetPull 1 0 (changeFactor C C' T T' (holoMap Q y))
          (jetPull (θ (holoMap T (holoMap Q y)))
            (scale C' (holoMap T (holoMap Q y)) • fderiv ℝ θ (holoMap T (holoMap Q y)))
            (scale C' (holoMap T (holoMap Q y)) *
              P' (equivRealProdCLM.symm (holoMap T (holoMap Q y))))
            (η (holoMap P (holoMap T (holoMap Q y))))))) :
    η' ∈ chartSpace R p := by
  set U : ℂ → ℂ := fun w => P (T (Q w)) with hUdef
  set H : ℝ × ℝ → ℝ := fun y => ψ y * Θ (F y) with hHdef
  have hTz : ∀ w ∈ complexStrip,
      HasDerivAt U (P' (T (Q w)) * (T' (Q w) * Q' w)) w := fun w hw =>
    (hP.hasDerivAt _ (hT.mapsTo (hQ.mapsTo hw))).comp w
      ((hT.hasDerivAt _ (hQ.mapsTo hw)).comp w (hQ.hasDerivAt w hw))
  have hTh : ∀ x, holoMap U x = holoMap P (holoMap T (holoMap Q x)) := fun x => by
    simp only [holoMap, U, ContinuousLinearEquiv.symm_apply_apply]
  have hH : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.2 fun y => by
    rcases hF y with h0 | h0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with z hz
      simp [H, hz]
    · exact hψ.contDiffAt.mul (hΘ.contDiffAt.comp y h0)
  have hHψ : tsupport H ⊆ tsupport ψ :=
    closure_mono fun y hy => left_ne_zero_of_mul (show ψ y * _ ≠ 0 from hy)
  refine mem_stripBoundarySpace_transfer hη (T := U)
    (S := fun w => Qi (S (Pi w))) (fun w hw => (hTz w hw).differentiableAt.differentiableWithinAt)
    ?_ (fun w hw => hP.mapsTo (hT.mapsTo (hQ.mapsTo hw)))
    (fun w hw => hQ.mapsTo_inv (hT.mapsTo_inv (hP.mapsTo_inv hw))) (fun w hw => ?_)
    (fun w hw => ?_) hO ?_ ?_ ?_ hH ((inter_subset_inter_left _ hHψ).trans hψO) ?_
  · exact hQ.differentiableOn_inv.comp
      (hT.differentiableOn_inv.comp hP.differentiableOn_inv hP.mapsTo_inv)
      fun w hw => hT.mapsTo_inv (hP.mapsTo_inv hw)
  · show Qi (S (Pi (P (T (Q w))))) = w
    rw [hP.left_inv (hT.mapsTo (hQ.mapsTo hw)), hT.left_inv (hQ.mapsTo hw), hQ.left_inv hw]
  · show P (T (Q (Qi (S (Pi w))))) = w
    rw [hQ.right_inv (hT.mapsTo_inv (hP.mapsTo_inv hw)), hT.right_inv (hP.mapsTo_inv hw),
      hP.right_inv hw]
  · exact ((hPc.comp (hTc.comp hQc hQm) fun x hx => hTm (hQm hx))).congr fun x _ => hTh x
  · exact fun x hx => hTh x ▸ hPm (hTm (hQm hx))
  · intro x hx he
    rw [hTh]
    exact hPe _ (puncturedStrip_subset (hTm (hQm hx))) (hTe _ (hQe x hx.2 he))
  filter_upwards [hη', ae_restrict_mem_interior] with y hy hys
  have hw := mem_interior_strip_iff.1 hys
  have hG : HasDerivAt (fun w => T (Q w))
      (T' (Q (equivRealProdCLM.symm y)) * Q' (equivRealProdCLM.symm y))
      (equivRealProdCLM.symm y) :=
    (hT.hasDerivAt _ (hQ.mapsTo hw)).comp _ (hQ.hasDerivAt _ hw)
  have hGh : ∀ z, holoMap (fun w => T (Q w)) z = holoMap T (holoMap Q z) := fun z => by
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
  have hev : H =ᶠ[𝓝 y] fun z => ψ z * θ (holoMap (fun w => T (Q w)) z) := by
    filter_upwards [isOpen_interior.mem_nhds hys] with z hz
    simp only [H, hθΘ, holoMap, ContinuousLinearEquiv.symm_apply_apply, hFQ z hz]
  rw [hy, hTh, (hTz _ hw).deriv, hev.eq_of_nhds, hev.fderiv_eq,
    (((hψ.differentiable (by simp)) y).hasFDerivAt.fun_mul
      (hasFDerivAt_comp_holoMap hθ hG)).fderiv, hGh]
  set x := holoMap Q y
  set x' := holoMap T x
  have hfac : changeFactor C C' T T' x =
      (scale C x : ℂ) * (T' (Q (equivRealProdCLM.symm y)) * unscale C' x') := by
    have hx : equivRealProdCLM.symm x = Q (equivRealProdCLM.symm y) := by
      simp only [x, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [changeFactor, hx]
    push_cast
    ring
  have hx' : equivRealProdCLM.symm x' = T (Q (equivRealProdCLM.symm y)) := by
    simp only [x', x, holoMap, ContinuousLinearEquiv.symm_apply_apply]
  rw [hfac, show (0 : ℝ × ℝ →L[ℝ] ℝ) = scale C x • 0 from (smul_zero _).symm,
    ← ContinuousLinearMap.comp_apply, jetPull_comp_unscale (scale_spec _ x).2.2, mul_one,
    ContinuousLinearMap.zero_comp, smul_zero, zero_add, one_smul, ← mul_assoc,
    ← ContinuousLinearMap.comp_apply, jetPull_comp_unscale (scale_spec _ x').2.2, hx']
  congr 1
  refine congrArg₂ (jetPull _) ?_ (by ring)
  rw [mul_comm (T' _)]

/-- The cutoffs are functions of the point of the half plane. -/
theorem punctureCut_eq_halfPlane (P : ℝ → ℝ) (c : ℝ) (x : ℝ × ℝ) :
    punctureCut P c x =
      P (normSq ((Real.exp (π * c) : ℂ) * cornerExp 0 (equivRealProdCLM.symm x) - 1)) := by
  rw [punctureCut, cornerSize, cornerExp_eq_mul]

/-- These functions are smooth on the plane. -/
theorem contDiff_cut_halfPlane {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (c : ℝ) :
    ContDiff ℝ ∞ fun w : ℂ => P (normSq ((Real.exp (π * c) : ℂ) * w - 1)) := by
  have h : ContDiff ℝ ∞ fun w : ℂ => (Real.exp (π * c) : ℂ) * w - 1 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  simp only [normSq_apply]
  exact hP.comp (((reCLM.contDiff.comp h).mul (reCLM.contDiff.comp h)).add
    ((imCLM.contDiff.comp h).mul (imCLM.contDiff.comp h)))

/-- An extension from one chart of the second strip, changed, is a section. -/
theorem changeJets_extend_mem {η : Lp (V × V × V) p (volume.restrict strip)}
    (hη : η ∈ chartSpace R p) {C C' : Finset ℝ} {T T' S : ℂ → ℂ}
    (h : IsWeightChange C C' T T') (hT : IsStripAut T T' S)
    (hTc : ContinuousOn (holoMap T) (puncturedStrip C))
    (hTm : MapsTo (holoMap T) (puncturedStrip C) (puncturedStrip C'))
    (hTe : ∀ x : ℝ × ℝ, x.1 = 0 ∨ x.1 = 1 → (holoMap T x).1 = 0 ∨ (holoMap T x).1 = 1)
    (hC : IsSpaced C) {Γ : ℂ → ℂ}
    (hΓ : ∀ w : ℂ, w ≠ 0 → (∀ c ∈ C, (Real.exp (π * c) : ℂ) * w ≠ 1) → ContDiffAt ℝ ∞ Γ w)
    (hΓT : ∀ z ∈ complexStrip, cornerExp 0 (T z) = Γ (cornerExp 0 z))
    {P P' Pi : ℂ → ℂ} (hP : IsStripAut P P' Pi)
    (hPc : ContinuousOn (holoMap P) (puncturedStrip C'))
    (hPm : MapsTo (holoMap P) (puncturedStrip C') strip)
    (hPe : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → (holoMap P x).1 = 0 ∨ (holoMap P x).1 = 1)
    {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {Θ : ℂ → ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hθΘ : ∀ x, θ x = Θ (cornerExp 0 (equivRealProdCLM.symm x)))
    {ζ : Lp (V × V × V) p (puncturedMeasure C')}
    (hζ : ζ =ᵐ[puncturedMeasure C'] fun x =>
      jetPull (θ x) (scale C' x • fderiv ℝ θ x) (scale C' x * P' (equivRealProdCLM.symm x))
        (η (holoMap P x))) :
    changeJets h ζ ∈ puncturedSpace R hC p := by
  have hval : ∀ᵐ x ∂volume.restrict strip, changeJets h ζ x =
      jetPull 1 0 (changeFactor C C' T T' x)
        (jetPull (θ (holoMap T x))
          (scale C' (holoMap T x) • fderiv ℝ θ (holoMap T x))
          (scale C' (holoMap T x) * P' (equivRealProdCLM.symm (holoMap T x)))
          (η (holoMap P (holoMap T x)))) := by
    refine (absolutelyContinuous_puncturedMeasure (C := C)).ae_le ?_
    filter_upwards [coeFn_changeJets h ζ, h.ae_comp hζ] with x h₁ h₂
    rw [h₁, h₂]
  refine mem_puncturedSpace.2 ⟨?_, fun c => ?_⟩
  · have hid : ∀ x : ℝ × ℝ, holoMap id x = x := fun x => by simp [holoMap]
    have hcut : ∀ y : ℝ × ℝ, ∀ c ∈ C, cornerSize c (equivRealProdCLM.symm y) = 0 →
        mainCut inner C =ᶠ[𝓝 y] fun _ => 0 := fun y c hc h0 =>
      mainCut_eventually_eq_zero hC (a := 1 / 32) (b := 1 / 16) (by norm_num) (by norm_num) hc
        (show cornerSize c (equivRealProdCLM.symm y) < 1 / 32 by rw [h0]; norm_num)
    refine mem_chartSpace_change hη hT hTc hTm hTe hP hPc hPm hPe isStripAut_id
      (O := ⋂ c ∈ C, {x | cornerSize c (equivRealProdCLM.symm x) ≠ 0})
      (isOpen_biInter_finset fun c _ =>
        isOpen_ne_fun (contDiff_cornerSize c).continuous continuous_const)
      ?_ ?_ (fun x _ h => by rwa [hid]) (contDiff_mainCut (P := inner) (contDiff_profile _ _) C) ?_
      (F := fun y => Γ (cornerExp 0 (equivRealProdCLM.symm y))) (fun y => ?_) (fun y hy => ?_)
      hθ hΘ hθΘ ?_
    · exact ContinuousOn.congr continuousOn_id fun x _ => hid x
    · intro x hx
      rw [hid]
      exact ⟨hx.2, fun c hc => mem_iInter₂.1 hx.1 c hc⟩
    · rintro y ⟨hy, -⟩
      exact mem_iInter₂.2 fun c hc h0 =>
        notMem_tsupport_iff_eventuallyEq.2 (hcut y c hc h0) hy
    · by_cases hy : ∃ c ∈ C, cornerSize c (equivRealProdCLM.symm y) = 0
      · obtain ⟨c, hc, h0⟩ := hy
        exact Or.inl (hcut y c hc h0)
      · push Not at hy
        have hE : ContDiff ℂ ∞ fun z : ℂ => cornerExp 0 z :=
          (contDiff_const.mul (contDiff_id.sub contDiff_const)).cexp
        refine Or.inr ((hΓ _ (Complex.exp_ne_zero _) fun c hc e => hy c hc ?_).comp y
          ((hE.restrict_scalars ℝ).comp equivRealProdCLM.symm.contDiff).contDiffAt)
        have e' : (Real.exp (π * c) : ℂ) * cornerExp 0 (equivRealProdCLM.symm y) = 1 := e
        rw [cornerSize, cornerExp_eq_mul, e', sub_self, map_zero]
    · exact (hΓT _ (mem_interior_strip_iff.1 hy)).symm
    filter_upwards [coeFn_mainRestrict hC (changeJets h ζ), hval] with x h₁ h₂
    rw [h₁, h₂, hid, mainRestrictField]
  · have hinv := isStripAut_cornerInv (c : ℝ)
    set e : ℝ × ℝ → ℂ := fun y => cexp (-(π * I * equivRealProdCLM.symm y)) with he
    have hec : Continuous e := by fun_prop
    have hEd : ∀ (d : ℝ) (y : ℝ × ℝ), e y ≠ 1 →
        cornerExp d (cornerInv c (equivRealProdCLM.symm y)) =
          (Real.exp (π * (d - c)) : ℂ) * (1 - e y) := fun d y h => by
      rw [cornerExp_eq_mul, show cornerExp 0 (cornerInv c (equivRealProdCLM.symm y)) =
        (Real.exp (-(π * c)) : ℂ) * cornerExp c (cornerInv c (equivRealProdCLM.symm y)) by
          rw [cornerExp_eq_mul (c : ℝ), ← mul_assoc, ← ofReal_mul, ← Real.exp_add]; simp,
        cornerExp_cornerInv h, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
      simp only [e]
      ring_nf
    have hψ0 : ∀ y, 1 / 16 < Real.exp (2 * π * y.2) →
        endCut inner =ᶠ[𝓝 y] fun _ => 0 := fun y hy =>
      endCut_eventually_eq_zero (a := 1 / 32) (b := 1 / 16) (by norm_num) hy
    have hnorm : ∀ y : ℝ × ℝ, Real.exp (2 * π * y.2) = normSq (e y) := fun y => by
      rw [normSq_eq_norm_sq, Complex.norm_exp, sq, ← Real.exp_add]
      congr 1
      simp [equivRealProdCLM_symm_apply]
      ring
    have hone : ∀ y : ℝ × ℝ, e y = 1 → endCut inner =ᶠ[𝓝 y] fun _ => 0 := fun y h1 =>
      hψ0 y (by rw [hnorm, h1]; norm_num)
    have hhit : ∀ (y : ℝ × ℝ), ∀ d ∈ C, (Real.exp (π * (d - c)) : ℂ) * (1 - e y) = 1 →
        endCut inner =ᶠ[𝓝 y] fun _ => 0 := fun y d hd h1 => hψ0 y <| by
      have hey : e y = 1 - (Real.exp (π * (c - d)) : ℂ) := by
        have h2 : (Real.exp (π * (c - d)) : ℂ) * (Real.exp (π * (d - c)) : ℂ) = 1 := by
          rw [← ofReal_mul, ← Real.exp_add]
          ring_nf
          simp
        linear_combination (-(Real.exp (π * (c - d)) : ℂ)) * h1 + (1 - e y) * h2
      have hne : d ≠ c := fun h => by
        rw [h] at hey
        exact Complex.exp_ne_zero _ (hey.trans (by simp))
      have hle := hC.le_cornerSize hd c.2 hne (z := (d : ℂ) * I) (by simp [cornerSize, cornerExp])
      have hE : cornerExp (c : ℝ) ((d : ℂ) * I) = (Real.exp (π * (c - d)) : ℂ) := by
        rw [cornerExp, ofReal_exp]
        congr 1
        push_cast
        linear_combination ((π : ℂ) * (d - c)) * I_mul_I
      rw [cornerSize, hE, ← normSq_neg, neg_sub, ← hey, ← hnorm] at hle
      linarith
    refine mem_chartSpace_change hη hT hTc hTm hTe hP hPc hPm hPe hinv
      (O := {y | e y ≠ 1} ∩ ⋂ d ∈ C, {y | (Real.exp (π * (d - c)) : ℂ) * (1 - e y) ≠ 1})
      ((isOpen_ne_fun hec continuous_const).inter (isOpen_biInter_finset fun d _ =>
        isOpen_ne_fun (continuous_const.mul (continuous_const.sub hec)) continuous_const))
      ?_ ?_ ?_ (contDiff_endCut (P := inner) (contDiff_profile _ _)) ?_
      (F := fun y => Γ ((Real.exp (π * (0 - c)) : ℂ) * (1 - e y))) (fun y => ?_) (fun y hy => ?_)
      hθ hΘ hθΘ ?_
    · exact equivRealProdCLM.continuous.comp_continuousOn (continuousOn_cornerInv.comp
        equivRealProdCLM.symm.continuous.continuousOn fun y hy =>
          ⟨by simpa [strip, equivRealProdCLM_symm_apply] using hy.2.1, hy.1.1⟩)
    · rintro y ⟨⟨h1, h2⟩, hs⟩
      refine ⟨⟨by simpa [holoMap, equivRealProdCLM_apply] using
        (re_cornerInv (c := (c : ℝ)) (w := equivRealProdCLM.symm y)
          (by simpa [equivRealProdCLM_symm_apply] using hs.1)).1, trivial⟩, fun d hd h0 => ?_⟩
      rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerSize, normSq_eq_zero, sub_eq_zero,
        hEd d y h1] at h0
      exact mem_iInter₂.1 h2 d hd h0
    · intro y hy hedge
      simpa [holoMap, equivRealProdCLM_apply] using
        (re_cornerInv (c := (c : ℝ)) (w := equivRealProdCLM.symm y)
          (by simpa [equivRealProdCLM_symm_apply] using hy.1)).2
          (by simpa [equivRealProdCLM_symm_apply] using hedge)
    · rintro y ⟨hy, -⟩
      exact ⟨fun h1 => notMem_tsupport_iff_eventuallyEq.2 (hone y h1) hy,
        mem_iInter₂.2 fun d hd h1 => notMem_tsupport_iff_eventuallyEq.2 (hhit y d hd h1) hy⟩
    · by_cases h1 : e y = 1
      · exact Or.inl (hone y h1)
      by_cases h2 : ∃ d ∈ C, (Real.exp (π * (d - c)) : ℂ) * (1 - e y) = 1
      · obtain ⟨d, hd, h2⟩ := h2
        exact Or.inl (hhit y d hd h2)
      push Not at h2
      refine Or.inr ((hΓ _ (mul_ne_zero (ofReal_ne_zero.2 (Real.exp_pos _).ne')
        (sub_ne_zero.2 (Ne.symm h1))) fun d hd e' => h2 d hd ?_).comp y ?_)
      · refine Eq.trans ?_ e'
        rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add]
        ring_nf
      · have : ContDiff ℂ ∞ fun z : ℂ =>
            (Real.exp (π * (0 - c)) : ℂ) * (1 - cexp (-(π * I * z))) :=
          contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id).neg.cexp)
        exact ((this.restrict_scalars ℝ).comp equivRealProdCLM.symm.contDiff).contDiffAt
    · have hy' := mem_interior_strip_iff.1 hy
      rw [← hEd 0 y (exp_neg_ne_one hy')]
      exact (hΓT _ (mapsTo_cornerInv hy')).symm
    filter_upwards [coeFn_cornerRestrict hC c (changeJets h ζ),
      ae_comp_holoMap (isStripAut_cornerInv (c : ℝ)).differentiableOn_inv mapsTo_cornerInv
        cornerMap_cornerInv hval] with y h₁ h₂
    rw [h₁, h₂, cornerRestrictField]

/-- **Changes that are smooth on the half plane carry sections to sections.** -/
theorem changeJets_mem {C C' : Finset ℝ} {T T' S : ℂ → ℂ} (h : IsWeightChange C C' T T')
    (hT : IsStripAut T T' S) (hTc : ContinuousOn (holoMap T) (puncturedStrip C))
    (hTm : MapsTo (holoMap T) (puncturedStrip C) (puncturedStrip C'))
    (hTe : ∀ x : ℝ × ℝ, x.1 = 0 ∨ x.1 = 1 → (holoMap T x).1 = 0 ∨ (holoMap T x).1 = 1)
    (hC : IsSpaced C) (hC' : IsSpaced C') {Γ : ℂ → ℂ}
    (hΓ : ∀ w : ℂ, w ≠ 0 → (∀ c ∈ C, (Real.exp (π * c) : ℂ) * w ≠ 1) → ContDiffAt ℝ ∞ Γ w)
    (hΓT : ∀ z ∈ complexStrip, cornerExp 0 (T z) = Γ (cornerExp 0 z))
    {ξ : Lp (V × V × V) p (puncturedMeasure C')} (hξ : ξ ∈ puncturedSpace R hC' p) :
    changeJets h ξ ∈ puncturedSpace R hC p := by
  obtain ⟨hmain, hcorner⟩ := mem_puncturedSpace.1 hξ
  rw [← extend_restrict hC' ξ, map_add, map_sum]
  refine add_mem ?_ (sum_mem fun c _ => ?_)
  · refine changeJets_extend_mem hmain h hT hTc hTm hTe hC hΓ hΓT isStripAut_id ?_ ?_ ?_
      (contDiff_mainCut (P := hole) (contDiff_profile _ _) C')
      (Θ := fun w => 1 - ∑ c ∈ C', hole (normSq ((Real.exp (π * c) : ℂ) * w - 1)))
      (contDiff_const.sub (ContDiff.sum fun c _ => contDiff_cut_halfPlane (contDiff_profile _ _) c))
      (fun x => by simp only [mainCut, punctureCut_eq_halfPlane]) ?_
    · exact ContinuousOn.congr continuousOn_id fun x _ => by simp [holoMap]
    · exact fun x hx => by simpa [holoMap] using hx.1
    · exact fun x _ h => by simpa [holoMap] using h
    filter_upwards [coeFn_mainExtend hC' (mainRestrict hC' ξ)] with x hx
    rw [hx, mainExtendField]
    simp [holoMap]
  · refine changeJets_extend_mem (hcorner c) h hT hTc hTm hTe hC hΓ hΓT
      (isStripAut_cornerMap (c : ℝ)) (continuousOn_holoMap_cornerMap c.2)
      (mapsTo_holoMap_cornerMap.mono_left puncturedStrip_subset)
      ?_ (contDiff_punctureCut (P := outer) (contDiff_profile _ _) _)
      (contDiff_cut_halfPlane (P := outer) (contDiff_profile _ _) c)
      (punctureCut_eq_halfPlane _ _) ?_
    · intro x hx he
      simpa [holoMap, equivRealProdCLM_apply] using
        re_cornerMap_eq_zero_or_one (c := (c : ℝ)) (z := equivRealProdCLM.symm x)
          (by simpa [equivRealProdCLM_symm_apply] using he)
    filter_upwards [coeFn_cornerExtend hC' c (cornerRestrict hC' c ξ)] with x hx
    rw [hx, cornerExtendField]

/-- **The turn carries sections to sections.** -/
theorem changeJets_turn_mem (hk : 0 < k) (hC : IsSpaced ({0, k} : Finset ℝ))
    (hC' : IsSpaced ({0, dualHeight k} : Finset ℝ))
    {ξ : Lp (V × V × V) p (puncturedMeasure ({0, dualHeight k} : Finset ℝ))}
    (hξ : ξ ∈ puncturedSpace R hC' p) :
    changeJets (isWeightChange_turnStrip hk) ξ ∈ puncturedSpace R hC p := by
  refine changeJets_mem _ (isStripAut_turnStrip k) (continuousOn_holoMap_turnStrip k)
    (mapsTo_turnStrip_puncturedStrip hk) (fun _ => turnStrip_edge k) hC hC'
    (Γ := fun w => 1 - ((Real.exp (π * k) : ℂ) * w)⁻¹) (fun w hw _ => ?_) (fun z hz => ?_) hξ
  · exact contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_id).inv
      (mul_ne_zero (ofReal_ne_zero.2 (Real.exp_pos _).ne') hw))
  · rw [cornerExp_zero_turnStrip (sub_ne_zero.1 (cornerExp_sub_one_ne_zero hz)),
      ← cornerExp_eq_mul]

end FloerTheory.RectangleSigns

end
