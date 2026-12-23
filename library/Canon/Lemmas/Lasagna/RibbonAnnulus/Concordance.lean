/-
Ribbon annuli in the shell as reversed ribbon concordances.
-/
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Lasagna.RibbonAnnulus
import Canon.Lemmas.Lasagna.Twist.Saddle.Critical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Ribbon annuli as reversed ribbon concordances

If the shell of a link cobordism is a ribbon annulus, the reverse of the cobordism is a ribbon
concordance: its surface is an annulus that meets both ends, and in the parameters of the annulus
its time is a decreasing smooth function of the squared radius, so it is Morse without maxima.

## Main results

* `Lasagna.nonempty_homeomorph_annulus`: an annulus is a circle times an interval.
* `Lasagna.exists_contDiffAt_factor`: smooth maps into an embedded compact piece lift smoothly.
* `Lasagna.Diagram.IsShellOf.isRibbonConcordance_reverse`: the concordance.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Space times time. -/
private abbrev E31 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- A closed annulus of the plane is compact. -/
theorem isCompact_annulus (a b : ℝ) : IsCompact {w : ℂ | ‖w‖ ∈ Icc a b} :=
  (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    fun _ hw => mem_closedBall_zero_iff.2 hw.2

/-- A closed annulus of the plane is a circle times an interval. -/
theorem nonempty_homeomorph_annulus {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Nonempty ({w : ℂ | ‖w‖ ∈ Icc a b} ≃ₜ Circle × unitInterval) := by
  have hpos : ∀ s : unitInterval, 0 < a + (s : ℝ) * (b - a) := fun s =>
    add_pos_of_pos_of_nonneg ha (mul_nonneg s.2.1 (sub_pos.2 hab).le)
  have hn : ∀ p : Circle × unitInterval,
      ‖((a + (p.2 : ℝ) * (b - a) : ℝ) : ℂ) * (p.1 : ℂ)‖ = a + (p.2 : ℝ) * (b - a) := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hpos p.2).le]
  let f : Circle × unitInterval → {w : ℂ | ‖w‖ ∈ Icc a b} := fun p =>
    ⟨((a + (p.2 : ℝ) * (b - a) : ℝ) : ℂ) * (p.1 : ℂ), by
      show ‖_‖ ∈ Icc a b
      rw [hn]
      exact ⟨le_add_of_nonneg_right (mul_nonneg p.2.2.1 (sub_pos.2 hab).le),
        by nlinarith [p.2.2.2]⟩⟩
  have hf : Continuous f := Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp (continuous_const.add
      ((continuous_subtype_val.comp continuous_snd).mul continuous_const))).mul
        (continuous_subtype_val.comp continuous_fst)) _
  refine ⟨(hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨?_, ?_⟩)).symm⟩
  · rintro ⟨z, s⟩ ⟨z', s'⟩ h
    have e : ((a + (s : ℝ) * (b - a) : ℝ) : ℂ) * (z : ℂ) =
        ((a + (s' : ℝ) * (b - a) : ℝ) : ℂ) * (z' : ℂ) := congrArg Subtype.val h
    have es : a + (s : ℝ) * (b - a) = a + (s' : ℝ) * (b - a) :=
      (hn (z, s)).symm.trans ((congrArg norm e).trans (hn (z', s')))
    obtain rfl : s = s' :=
      Subtype.ext (mul_right_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel es))
    exact Prod.ext (Circle.coe_injective
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hpos s).ne') e)) rfl
  · rintro ⟨w, hw⟩
    refine ⟨(Circle.exp w.arg, ⟨(‖w‖ - a) / (b - a), div_nonneg (sub_nonneg.2 hw.1)
      (sub_pos.2 hab).le, (div_le_one (sub_pos.2 hab)).2 (by linarith [hw.2])⟩), Subtype.ext ?_⟩
    show ((a + (‖w‖ - a) / (b - a) * (b - a) : ℝ) : ℂ) * (Circle.exp w.arg : ℂ) = w
    rw [div_mul_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel, Circle.coe_exp,
      Complex.norm_mul_exp_arg_mul_I]

/-- **Smooth maps into an embedded compact piece lift smoothly.**  A smooth map into the image of
a compact set under an injective smooth map factors, near a parameter where that map is an
immersion, through a smooth map into the set. -/
theorem exists_contDiffAt_factor {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Γ : ℂ → E} {A : Set ℂ}
    (hA : IsCompact A) (hinj : InjOn Γ A) (hsm : ∀ w ∈ A, ContDiffAt ℝ ∞ Γ w) {y : P → E} {q : P}
    (hy : ContDiffAt ℝ ∞ y q) (hmem : ∀ᶠ r in 𝓝 q, y r ∈ Γ '' A) {w₀ : ℂ} (hw₀ : w₀ ∈ A)
    (he : Γ w₀ = y q) (hi : Injective (fderiv ℝ Γ w₀)) :
    ∃ w : P → ℂ, ContDiffAt ℝ ∞ w q ∧ w q = w₀ ∧ ∀ᶠ r in 𝓝 q, w r ∈ A ∧ Γ (w r) = y r := by
  classical
  have hc : ContinuousOn Γ A := fun w hw => (hsm w hw).continuousAt.continuousWithinAt
  let v : P → ℂ := fun r => if h : y r ∈ Γ '' A then h.choose else w₀
  have hv : ∀ᶠ r in 𝓝 q, v r ∈ A ∧ Γ (v r) = y r := hmem.mono fun r hr => by
    simp only [v, dif_pos hr]
    exact hr.choose_spec
  have hvq : v q = w₀ := hinj hv.self_of_nhds.1 hw₀ (hv.self_of_nhds.2.trans he.symm)
  -- the lift is continuous
  have hvc : Tendsto v (𝓝 q) (𝓝 w₀) := by
    refine tendsto_def.2 fun U hU => ?_
    obtain ⟨O, hOU, hO, hwO⟩ := _root_.mem_nhds_iff.1 hU
    have hK : IsClosed (Γ '' (A \ O)) :=
      ((hA.diff hO).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
    have hq : y q ∉ Γ '' (A \ O) := fun ⟨z, hz, e⟩ =>
      hz.2 (hinj hz.1 hw₀ (e.trans he.symm) ▸ hwO)
    filter_upwards [hv, hy.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hq)]
      with r hr hr'
    exact hOU (by_contra fun h => hr' ⟨v r, ⟨hr.1, h⟩, hr.2⟩)
  -- a local inverse on the plane
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ Γ w₀ : ℂ →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot.2 hi)
  let L' : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap L
  have hH : ContDiffAt ℝ ∞ (L' ∘ Γ) w₀ := L'.contDiff.contDiffAt.comp w₀ (hsm w₀ hw₀)
  have hH' : HasFDerivAt (L' ∘ Γ) ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      w₀ :=
    (L'.hasFDerivAt.comp w₀ ((hsm w₀ hw₀).differentiableAt (by simp)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun z => LinearMap.congr_fun hL z)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨fun r => hH.localInverse hH' hn (L' (y r)), ?_, ?_, ?_⟩
  · refine ContDiffAt.comp q ?_ (L'.contDiff.contDiffAt.comp q hy)
    show ContDiffAt ℝ ∞ (hH.localInverse hH' hn) (L' (y q))
    rw [← he]
    exact hH.to_localInverse hH' hn
  · show hH.localInverse hH' hn (L' (y q)) = w₀
    rw [← he]
    exact hH.localInverse_apply_image hH' hn
  · filter_upwards [hv, hvc.eventually (hH.hasStrictFDerivAt' hH' hn).eventually_left_inverse]
      with r hr hr'
    have e : hH.localInverse hH' hn (L' (y r)) = v r := by
      rw [← hr.2]
      exact hr'
    rw [e]
    exact hr

namespace Diagram.IsShellOf

variable {K M : SphereLink} {m m' : ℕ} {X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {Y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism X Y}
  {E : Diagram (fun _ : Unit => K) M}

/-- The surface of a cobordism is homeomorphic to that of its shell. -/
theorem nonempty_homeomorph_carrier (hS : E.IsShellOf S) :
    Nonempty (S.surface ≃ₜ E.surface.carrier) := by
  have : CompactSpace S.surface := isCompact_iff_compactSpace.1 S.isCompact'
  let f : S.surface → E.surface.carrier := fun q =>
    ⟨shellPoint q, hS.2.symm ▸ mem_image_of_mem _ q.2⟩
  have hf : Bijective f := ⟨fun p q h => Subtype.ext (injOn_shellPoint
      (show -1 < (p : E31).2 by linarith [p.2.2.1]) (show -1 < (q : E31).2 by linarith [q.2.2.1])
      (congrArg Subtype.val h)),
    fun y => by
      obtain ⟨q, hq, e⟩ := hS.2.subset y.2
      exact ⟨⟨q, hq⟩, Subtype.ext e⟩⟩
  have hfc : Continuous f :=
    (contDiff_shellPoint.continuous.comp continuous_subtype_val).subtype_mk _
  exact ⟨hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)⟩

/-- **A ribbon annulus is the shell of a reversed ribbon concordance.** -/
theorem isRibbonConcordance_reverse (hS : E.IsShellOf S) (hE : E.IsRibbonAnnulus) :
    S.reverse.IsRibbonConcordance := by
  obtain ⟨r, -, hb, -, a, b, Γ, ha, hab, hcar, hinj, hout, hin, hΓ⟩ := hE
  -- the radius of the ball
  obtain rfl : r = 1 / 2 := by
    have he : (EuclideanSpace.single 0 1 : E4) ∈ closedBall (0 : E4) 1 := by simp
    have h := (hb _ he).symm.trans (hS.1 _ he)
    simpa using congrArg (fun v : E4 => v 0) h
  set A := {w : ℂ | ‖w‖ ∈ Icc a b}
  have hc : ContinuousOn Γ A := fun w hw => (hΓ w hw).1.continuousAt.continuousWithinAt
  obtain ⟨e₀⟩ := hS.nonempty_homeomorph_carrier
  refine ⟨fun p hp => ?_, fun V φ hφ q hq hcrit => ?_⟩
  · -- one annulus, which meets both ends
    obtain ⟨e₁⟩ := nonempty_homeomorph_annulus ha hab
    have : CompactSpace A := isCompact_iff_compactSpace.1 (isCompact_annulus a b)
    let g : A → E.surface.carrier := fun w => ⟨Γ w, hcar.symm ▸ mem_image_of_mem _ w.2⟩
    have hg : Bijective g := ⟨fun w z h => Subtype.ext (hinj w.2 z.2 (congrArg Subtype.val h)),
      fun y => by
        obtain ⟨w, hw, e⟩ := hcar.subset y.2
        exact ⟨⟨w, hw⟩, Subtype.ext e⟩⟩
    have hgc : Continuous g := (hc.comp_continuous continuous_subtype_val
      fun w => w.2).subtype_mk _
    let e₂ : S.reverse.surface ≃ₜ S.surface :=
      ((Knot.timeFlip.image S.surface).trans
        (Homeomorph.setCongr S.reverse_surface.symm)).symm
    let e : S.reverse.surface ≃ₜ Circle × unitInterval := e₂.trans (e₀.trans
      ((hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)).symm.trans e₁))
    have hpre : IsPreconnected S.reverse.surface := by
      have : ConnectedSpace S.reverse.surface := e.symm.surjective.connectedSpace e.symm.continuous
      exact isPreconnected_iff_preconnectedSpace.2 inferInstance
    have hall : connectedComponentIn S.reverse.surface p = S.reverse.surface :=
      (connectedComponentIn_subset _ _).antisymm
        (hpre.subset_connectedComponentIn hp Subset.rfl)
    have hend : ∀ (w : ℂ) (c : ℝ), w ∈ A → ‖Γ w‖ = (1 + c) / 2 →
        ∃ x ∈ S.reverse.surface, x.2 = 1 - c := fun w c hw hn => by
      obtain ⟨x, hx, e⟩ : Γ w ∈ shellPoint '' S.surface :=
        hS.2 ▸ hcar.symm ▸ mem_image_of_mem _ hw
      refine ⟨Knot.timeFlip x, by rw [S.reverse_surface]; exact mem_image_of_mem _ hx, ?_⟩
      rw [← e, norm_shellPoint (by linarith [hx.2.1])] at hn
      show (Knot.timeFlip x).2 = _
      rw [Knot.timeFlip_apply]
      show 1 - x.2 = 1 - c
      linarith
    rw [hall]
    have hwa : ‖((a : ℝ) : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hwb : ‖((b : ℝ) : ℂ)‖ = b := by
      rw [Complex.norm_real, Real.norm_of_nonneg (ha.trans hab).le]
    refine ⟨⟨e⟩, ?_, ?_⟩
    · obtain ⟨x, hx, h⟩ := hend (a : ℂ) 1 (show _ ∈ Icc a b by rw [hwa]; exact ⟨le_rfl, hab.le⟩)
        (by rw [hout _ hwa]; norm_num)
      exact ⟨x, hx, h.trans (sub_self 1)⟩
    · obtain ⟨x, hx, h⟩ := hend (b : ℂ) 0 (show _ ∈ Icc a b by rw [hwb]; exact ⟨hab.le, le_rfl⟩)
        (by rw [hin _ hwb]; norm_num)
      exact ⟨x, hx, h.trans (sub_zero 1)⟩
  -- the time is Morse without maxima
  have ht := snd_mem_Ioo_of_fderiv_eq_zero hφ hq hcrit
  set y : ℝ × ℝ → E4 := fun s => shellPoint (Knot.timeFlip (φ s))
  have hev : ∀ᶠ s in 𝓝 q, y s ∈ Γ '' A ∧ ‖y s‖ = 1 - (φ s).2 / 2 := by
    filter_upwards [eventually_mem_surface hφ hq ht] with s hs
    have hmem : Knot.timeFlip (φ s) ∈ S.surface := by
      obtain ⟨x, hx, e⟩ := S.reverse_surface.subset hs.2.1
      rwa [← e, Knot.timeFlip_timeFlip]
    refine ⟨hcar ▸ hS.2.symm ▸ mem_image_of_mem _ hmem, ?_⟩
    rw [norm_shellPoint (by linarith [hmem.2.1]), Knot.timeFlip_apply]
    ring
  obtain ⟨w₀, hw₀, he⟩ := hev.self_of_nhds.1
  have hφq : ContDiffAt ℝ ∞ φ q := hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)
  have hy : ContDiffAt ℝ ∞ y q :=
    (contDiff_shellPoint.comp Knot.contDiff_timeFlip).contDiffAt.comp q hφq
  obtain ⟨hΓ₀, hiΓ, hM⟩ := hΓ w₀ hw₀
  obtain ⟨w, hw, hwq, hwev⟩ := exists_contDiffAt_factor (isCompact_annulus a b) hinj
    (fun z hz => (hΓ z hz).1) hy (hev.mono fun _ h => h.1) hw₀ he hiΓ
  set G : ℂ → ℝ := fun z => ‖Γ z‖ ^ 2
  have hG : ContDiffAt ℝ ∞ G w₀ := hΓ₀.norm_sq ℝ
  set T := fun s => (φ s).2
  have hT : ContDiffAt ℝ ∞ T q := contDiff_snd.contDiffAt.comp q hφq
  -- the squared radius is a function of the time
  have hrel : (G ∘ w) =ᶠ[𝓝 q] fun s => (1 - T s / 2) ^ 2 := by
    filter_upwards [hev, hwev] with s hs hs'
    show ‖Γ (w s)‖ ^ 2 = _
    rw [hs'.2, hs.2]
  have hdw : Injective (fderiv ℝ w q) := by
    have h1 : fderiv ℝ (Γ ∘ w) q = fderiv ℝ y q :=
      EventuallyEq.fderiv_eq (hwev.mono fun s hs => hs.2)
    rw [fderiv_comp q (hwq ▸ hΓ₀.differentiableAt (by simp)) (hw.differentiableAt (by simp))]
      at h1
    have h2 : Injective (fderiv ℝ y q) := by
      show Injective (fderiv ℝ (shellPoint ∘ (Knot.timeFlip ∘ φ)) q)
      rw [fderiv_comp q (contDiff_shellPoint.differentiable (by simp) _)
          ((Knot.contDiff_timeFlip.contDiffAt.comp q hφq).differentiableAt (by simp)),
        fderiv_comp q (Knot.contDiff_timeFlip.differentiable (by simp) _)
          (hφq.differentiableAt (by simp))]
      intro u v h
      simp only [ContinuousLinearMap.comp_apply] at h
      have hlt : -1 < (Knot.timeFlip (φ q)).2 := by
        rw [Knot.timeFlip_apply]
        show -1 < 1 - (φ q).2
        linarith [ht.2]
      have h' := injective_fderiv_shellPoint hlt h
      rw [Knot.fderiv_timeFlip] at h'
      refine hφ.injective_fderiv hq (Prod.ext ?_ ?_)
      · simpa using congrArg Prod.fst h'
      · simpa using congrArg Prod.snd h'
    rw [← h1] at h2
    exact fun u v h => h2 (by simp only [ContinuousLinearMap.comp_apply, h])
  have hsurj : Surjective (fderiv ℝ w q) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℝ w q).toLinearMap)
      (by simp)).1 hdw
  -- so the radius is critical too
  have hsq : HasFDerivAt (fun s => (1 - T s / 2) ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) q := by
    have hd : HasFDerivAt T (0 : ℝ × ℝ →L[ℝ] ℝ) q :=
      hcrit ▸ (hT.differentiableAt (by simp)).hasFDerivAt
    simpa [div_eq_mul_inv] using (((hd.mul_const ((2 : ℝ)⁻¹)).const_sub 1).pow 2)
  have hG0 : fderiv ℝ G w₀ = 0 := by
    refine ContinuousLinearMap.ext fun z => ?_
    obtain ⟨v, rfl⟩ := hsurj z
    have h := (hrel.fderiv_eq).trans hsq.fderiv
    rw [fderiv_comp q (hwq ▸ hG.differentiableAt (by simp)) (hw.differentiableAt (by simp)),
      hwq] at h
    exact congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v) h
  obtain ⟨hinjB, u, hu⟩ := hM hG0
  set B := fderiv ℝ (fderiv ℝ G) w₀
  -- its second derivative is a negative multiple of that of the time
  have h2 : ∀ v v', B (fderiv ℝ w q v) (fderiv ℝ w q v') =
      -(1 - T q / 2) * fderiv ℝ (fderiv ℝ T) q v v' := fun v v' => by
    have e := Port.fderiv_fderiv_comp_apply (g := G) (φ := w) (p := q)
      ((hwq ▸ hG : ContDiffAt ℝ ∞ G (w q)).of_le (by norm_cast)) (hw.of_le (by norm_cast))
      (by rw [hwq]; exact hG0) v v'
    rw [hwq] at e
    rw [← e]
    have e1 : fderiv ℝ (G ∘ w) =ᶠ[𝓝 q] fun s => -(1 - T s / 2) • fderiv ℝ T s := by
      filter_upwards [hrel.eventuallyEq_nhds, (hT.of_le (m := 1) (by norm_cast)).eventually
        (by simp)] with s hs hTs
      rw [hs.fderiv_eq]
      have hd := (((hTs.differentiableAt (by simp)).hasFDerivAt.mul_const
        ((2 : ℝ)⁻¹)).const_sub 1).pow 2
      simp only [div_eq_mul_inv]
      rw [hd.fderiv]
      refine ContinuousLinearMap.ext fun z => ?_
      simp
      ring
    rw [e1.fderiv_eq]
    have hd1 : HasFDerivAt (fun s => -(1 - T s / 2)) ((2 : ℝ)⁻¹ • fderiv ℝ T q) q := by
      simpa [div_eq_mul_inv] using
        (((hT.differentiableAt (by simp)).hasFDerivAt.mul_const ((2 : ℝ)⁻¹)).const_sub 1).fun_neg
    have hd2 := ((hT.fderiv_right (m := 1) (by norm_cast)).differentiableAt
      (by simp)).hasFDerivAt
    rw [(hd1.fun_smul hd2).fderiv]
    simp [show fderiv ℝ T q = 0 from hcrit]
  have hpos : 0 < 1 - T q / 2 := by linarith [show T q < 1 from ht.2]
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, ?_⟩
  · refine hdw ((map_zero (fderiv ℝ w q)).symm ▸ hinjB (ContinuousLinearMap.ext fun z => ?_))
    obtain ⟨v', rfl⟩ := hsurj z
    rw [h2, hv, map_zero]
    simp
  · obtain ⟨v, rfl⟩ := hsurj u
    rw [h2] at hu
    exact ⟨v, by nlinarith⟩

end Diagram.IsShellOf

end Lasagna

end
