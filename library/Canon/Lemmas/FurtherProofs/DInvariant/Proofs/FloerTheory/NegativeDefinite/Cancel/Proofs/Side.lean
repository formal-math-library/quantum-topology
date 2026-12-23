import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeCoordinates
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Morse.OrderedValues
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.Proofs.ConnectedHandles.BandCopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Transport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.LevelFamily

/-!
# The band of a bordism with a straight field at an end

An adapted Morse function with a collared height is replaced by one with the same critical points
and indices which is, on a band of the double, the height of a Morse function with a
gradient-like field in general position.  Near the outgoing end the field is minus the
coordinate of the collar, and the orbits through the levels near both ends are products.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_band_function`: the function and the
  band;
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_side`: the field. -/

noncomputable section

open Set Function Filter Canon BordismB FurtherProofs.DInvariant.BordismB

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {D : Type}
  [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D] [IsManifold (𝓡 4) ∞ D]
  {j : W.carrier → D} {g : D → ℝ} {O : Set D}

/-- The critical points of an adapted function are non-degenerate in the sense of the band
machinery: at interior points the two Hessians agree. -/
theorem isNondegenerateCriticalPoint_adapted (F : BordismB.AdaptedMorseFunction W) :
    ∀ x, Canon.IsCriticalPoint (𝓡∂ 4) F.toFun x →
      Canon.IsNondegenerateCriticalPoint (𝓡∂ 4) F.toFun x := fun x hx =>
  ⟨(F.nondegenerate x hx).1, F.contMDiff_toFun.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top),
    hx, fun u hu => by
      by_contra hne
      obtain ⟨v, hv⟩ := (F.nondegenerate x hx).2.2 u hne
      have hr : range (𝓡∂ 4) ∈ 𝓝 (extChartAt (𝓡∂ 4) x x) :=
        mem_interior_iff_mem_nhds.1 (F.nondegenerate x hx).1
      rw [Manifold.chartHessianB, fderivWithin_of_mem_nhds hr,
        Filter.EventuallyEq.fderiv_eq ((eventually_mem_nhds_iff.2 hr).mono
          fun _ h => fderivWithin_of_mem_nhds h)] at hv
      exact hv (hu v)⟩

/-- A collared height with a band gives an adapted function which is the function of the band
between the levels and is the old one near them. -/
theorem exists_band_function (F : BordismB.AdaptedMorseFunction W) {b δ : ℝ}
    (hh : IsCollaredHeight W F.toFun δ) (hb : 0 < b) (hbδ : b < δ)
    (hB : IsBandCopy W F.toFun b j g O) :
    ∃ (F' : BordismB.AdaptedMorseFunction W) (η : ℝ), 0 < η ∧ η < b ∧ b + η < δ ∧
      IsCollaredHeight W F'.toFun (b + η) ∧ IsBandCopy W F'.toFun b j g O ∧
      (∀ w, F'.toFun w ∈ Icc b (1 - b) → g ∘ j =ᶠ[𝓝 w] F'.toFun) ∧
      (∀ w, |F'.toFun w - b| ≤ η ∨ |F'.toFun w - (1 - b)| ≤ η → g ∘ j =ᶠ[𝓝 w] F'.toFun) ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun x ↔
        Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x) ∧
      ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
        Manifold.morseIndexB (𝓡∂ 4) F'.toFun x = Manifold.morseIndexB (𝓡∂ 4) F.toFun x := by
  have hfs := F.contMDiff_toFun
  have hfc := hfs.continuous
  have hδ8 := hh.le_eighth
  -- near the levels the band function is the height
  set U : Set W.carrier := {w | g ∘ j =ᶠ[𝓝 w] F.toFun}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  obtain ⟨e, he, heU⟩ : ∃ e > 0, ∀ w,
      |F.toFun w - b| < e ∨ |F.toFun w - (1 - b)| < e → w ∈ U := by
    have hc : IsClosed (F.toFun '' Uᶜ) := (hU.isClosed_compl.isCompact.image hfc).isClosed
    have hm : ∀ t, t = b ∨ t = 1 - b → (F.toFun '' Uᶜ)ᶜ ∈ 𝓝 t := fun t ht =>
      hc.isOpen_compl.mem_nhds fun ⟨w, hw, e⟩ => hw (hB.eventuallyEq w (e.symm ▸ ht))
    obtain ⟨e₁, he₁, h₁⟩ := Metric.mem_nhds_iff.1 (hm b (.inl rfl))
    obtain ⟨e₂, he₂, h₂⟩ := Metric.mem_nhds_iff.1 (hm (1 - b) (.inr rfl))
    refine ⟨min e₁ e₂, lt_min he₁ he₂, fun w hw => by_contra fun hn => ?_⟩
    rcases hw with h | h
    · exact h₁ (by simpa [Real.dist_eq] using h.trans_le (min_le_left _ _)) ⟨w, hn, rfl⟩
    · exact h₂ (by rw [Metric.mem_ball, Real.dist_eq]; exact h.trans_le (min_le_right _ _))
        ⟨w, hn, rfl⟩
  obtain ⟨δ₁, hbδ₁, hδ₁e, hδ₁δ⟩ : ∃ δ₁, b < δ₁ ∧ δ₁ < b + e ∧ δ₁ < δ := by
    obtain ⟨δ₁, h1, h2⟩ := exists_between (lt_min (lt_add_of_pos_right b he) hbδ)
    exact ⟨δ₁, h1, h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
  -- the new function
  obtain ⟨F', -, hin, hout, hiff, hcr⟩ := hB.exists_adapted hh hfs hb hbδ hB.isMorse hB.isBand
    (fun z _ => EventuallyEq.rfl) (by
      rintro u ⟨hu, huO⟩ v ⟨hv, hvO⟩ e
      obtain ⟨x, hx, rfl⟩ := hB.eq_image.subset huO
      obtain ⟨y, hy, rfl⟩ := hB.eq_image.subset hvO
      have hxc := (hB.isCriticalPoint_iff x hx).1 hu
      have hyc := (hB.isCriticalPoint_iff y hy).1 hv
      rw [hB.apply_eq x hxc, hB.apply_eq y hyc] at e
      rw [F.injOn hxc hyc e])
  have hFg : ∀ w, F.toFun w ∈ Icc b (1 - b) → g ∘ j =ᶠ[𝓝 w] F'.toFun := fun w hw => by
    by_cases hw' : F.toFun w ∈ Ioo b (1 - b)
    · exact (hin w hw').symm
    have hends : F.toFun w = b ∨ F.toFun w = 1 - b := by
      by_contra! h
      exact hw' ⟨hw.1.lt_of_ne h.1.symm, hw.2.lt_of_ne h.2⟩
    filter_upwards [hB.eventuallyEq w hends] with v hv
    by_cases hv' : F.toFun v ∈ Ioo b (1 - b)
    · exact (hin v hv').eq_of_nhds.symm
    · rw [hout v hv']; exact hv
  have hlow : ∀ v, F.toFun v ∉ Icc δ₁ (1 - δ₁) → F'.toFun v = F.toFun v := fun v hv => by
    by_cases hv' : F.toFun v ∈ Ioo b (1 - b)
    · have hvU : v ∈ U := by
        refine heU v ?_
        rcases not_and_or.1 hv with h | h
        · exact .inl (abs_lt.2 ⟨by linarith [hv'.1], by linarith [not_le.1 h]⟩)
        · exact .inr (abs_lt.2 ⟨by linarith [not_le.1 h], by linarith [hv'.2]⟩)
      exact (hin v hv').eq_of_nhds.trans (hvU : g ∘ j =ᶠ[𝓝 v] F.toFun).eq_of_nhds
    · exact hout v hv'
  -- the values between stay away from the levels
  obtain ⟨c, hc, hcK⟩ : ∃ c, b < c ∧ ∀ v ∈ F.toFun ⁻¹' Icc δ₁ (1 - δ₁),
      c ≤ min (F'.toFun v) (1 - F'.toFun v) :=
    (isClosed_Icc.preimage hfc).isCompact.exists_forall_le'
      (F'.contMDiff_toFun.continuous.min
        (continuous_const.sub F'.contMDiff_toFun.continuous)).continuousOn fun v hv => by
      have h := (hiff v).2 ⟨hbδ₁.trans_le hv.1, by linarith [hv.2]⟩
      exact lt_min h.1 (show b < 1 - F'.toFun v by linarith [h.2])
  obtain ⟨η, hη, hηc, hηδ, hηb⟩ : ∃ η > 0, b + η ≤ c ∧ b + η < δ₁ ∧ η < b := by
    obtain ⟨η, h1, h2⟩ := exists_between (lt_min (sub_pos.2 hc) (lt_min (sub_pos.2 hbδ₁) hb))
    simp only [lt_min_iff] at h2
    exact ⟨η, h1, by linarith [h2.1], by linarith [h2.2.1], h2.2.2⟩
  have hmid : ∀ v, F.toFun v ∈ Icc δ₁ (1 - δ₁) → F'.toFun v ∈ Icc (b + η) (1 - (b + η)) :=
    fun v hv => by
      have h := le_min_iff.1 (hcK v hv)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hcol : IsCollaredHeight W F'.toFun (b + η) := by
    refine ⟨by linarith, by linarith, fun p hp => ?_, fun p hp => ?_, fun x hx => ?_⟩
    · have e := hh.inCollar p (by linarith)
      rw [hlow _ fun h => by rw [e] at h; linarith [h.1], e]
    · have e := hh.outCollar p (by linarith)
      rw [hlow _ fun h => by rw [e] at h; linarith [h.2], e]
    · by_cases hv : F.toFun x ∈ Icc δ₁ (1 - δ₁)
      · exact hmid x hv
      rw [hlow x hv]
      rcases not_and_or.1 hv with h | h
      · obtain ⟨p, hp, rfl⟩ := hh.exists_inCollar (x := x) (by linarith [not_le.1 h])
        refine ⟨not_lt.1 fun hlt => hx (Or.inl ⟨p, ?_, rfl⟩), by linarith [not_le.1 h]⟩
        show p.1.1 0 < b + η
        rwa [hp]
      · obtain ⟨p, hp, rfl⟩ := hh.exists_outCollar (x := x) (by linarith [not_le.1 h])
        refine ⟨by linarith [not_le.1 h], not_lt.1 fun hlt => hx (Or.inr ⟨p, ?_, rfl⟩)⟩
        show p.1.1 0 < b + η
        linarith
  have hcr' : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun x ↔
      Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x := fun x => by
    constructor
    · intro h
      obtain ⟨h1, h2, -⟩ := hcr x h
      exact (hB.isCriticalPoint_iff x h1).1 h2
    · intro h
      have hx := hB.mem_Ioo x h
      refine (Manifold.isCriticalPoint_congr_of_eventuallyEq (hin x hx)).2 ?_
      exact (SmallFacts.isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hB.isLocalDiffeomorphAt x
        (hh.isInteriorPoint ⟨hb.trans hx.1, by linarith [hx.2]⟩))
        (hB.isMorse.1.mdifferentiable (by simp) _)).2 ((hB.isCriticalPoint_iff x hx).2 h)
  have hidx : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun x → ∀ i,
      HasMorseIndex 4 g (j x) i → Manifold.morseIndexB (𝓡∂ 4) F'.toFun x = i :=
    fun x hx => (hcr x hx).2.2
  have hset : {w | F'.toFun w ∈ Ioo b (1 - b)} = {w | F.toFun w ∈ Ioo b (1 - b)} :=
    Set.ext hiff
  have hlev : ∀ w, F'.toFun w = b ∨ F'.toFun w = 1 - b → F.toFun w = F'.toFun w := fun w hw =>
    (hout w fun h => by
      rcases hw with e | e <;> linarith [((hiff w).2 h).1, ((hiff w).2 h).2]).symm
  refine ⟨F', η, hη, hηb, by linarith, hcol, ⟨hB.continuous, hB.injective,
    hB.isLocalDiffeomorphAt, hset ▸ hB.eq_image, hB.isBand, hB.isMorse, hB.exists_index,
    fun w hw => ?_, fun w hw => (hiff w).2 (hB.mem_Ioo w ((hcr' w).1 hw)), fun w hw => ?_,
    fun w hw => ?_, fun w i hw hi => hidx w hw i hi⟩, fun w hw => ?_, fun w hw => ?_, hcr',
    fun x hx => ?_⟩
  · refine hFg w ?_
    rw [hlev w hw]
    rcases hw with e | e <;> rw [e] <;> constructor <;> linarith
  · exact (hB.isCriticalPoint_iff w ((hiff w).1 hw)).trans (hcr' w).symm
  · exact (hin w (hB.mem_Ioo w ((hcr' w).1 hw))).eq_of_nhds.symm
  · refine hFg w ?_
    by_cases hw' : F.toFun w ∈ Ioo b (1 - b)
    · exact Ioo_subset_Icc_self hw'
    · rwa [← hout w hw']
  · -- near the levels
    have hcase : F.toFun w ∉ Icc δ₁ (1 - δ₁) ∨
        (F'.toFun w = b + η ∨ F'.toFun w = 1 - (b + η)) := by
      by_contra! h
      obtain ⟨h1, h2⟩ := hmid w h.1
      rcases hw with hw | hw
      · exact h.2.1 (le_antisymm (by linarith [(abs_le.1 hw).2]) h1)
      · exact h.2.2 (le_antisymm h2 (by linarith [(abs_le.1 hw).1]))
    rcases hcase with h | h
    · have e := hlow w h
      have hwU : w ∈ U := heU w <| by
        rw [e] at hw
        exact hw.imp (fun h => h.trans_lt (by linarith)) fun h => h.trans_lt (by linarith)
      have hev : ∀ᶠ v in 𝓝 w, F.toFun v ∉ Icc δ₁ (1 - δ₁) :=
        (isClosed_Icc.preimage hfc).isOpen_compl.mem_nhds h
      filter_upwards [(hwU : g ∘ j =ᶠ[𝓝 w] F.toFun), hev] with v hv hv'
      rw [hlow v hv', hv]
    · refine hFg w (Ioo_subset_Icc_self ((hiff w).1 ?_))
      rcases h with e | e <;> rw [e] <;> constructor <;> linarith
  · obtain ⟨i, hi⟩ := hB.exists_index (j x) ((hB.isCriticalPoint_iff x (hB.mem_Ioo x hx)).2 hx)
    rw [hidx x ((hcr' x).2 hx) i hi, hB.morseIndexB_eq x i hx hi]

variable {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]

/-- A collar coordinate on which the function has slope `σ` is a product with the orbits of a
field crossing its level. -/
theorem isLocalDiffeomorph_levelOrbits {X : D → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → D → D}
    (hX : IsPseudoGradient g X) (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (hφ : IsFlowOf φ X)
    {Ψ : ℝ × L → D} {b a σ : ℝ} (hσ : σ ≠ 0)
    (hΨ : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ Ψ (b, y))
    (hval : ∀ y, g ∘ Ψ =ᶠ[𝓝 (b, y)] fun q => a + σ * q.1) :
    IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (fun q : ℝ × L => φ q.1 (Ψ (b, q.2))) := by
  set E := fun q : ℝ × L => φ q.1 (Ψ (b, q.2))
  have hj : ContMDiff (𝓡 3) (𝓡 4) ∞ fun y => Ψ (b, y) := fun y =>
    (hΨ y).contMDiffAt.comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hE : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ E :=
    hφ.contMDiff.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd))
  rintro ⟨t, y⟩
  have h0 : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ E (0, y) := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem hE.contMDiffOn ?_
    set dg : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := differential (𝓡 4) 𝓘(ℝ, ℝ) g (Ψ (b, y))
    set dΨ : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      differential (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) Ψ (b, y)
    have hdgΨ : ∀ v, dg (dΨ v) = σ * v.1 := fun v => by
      have h1 := mfderiv_comp (b, y) (hg.mdifferentiable (by simp) _)
        ((hΨ y).mdifferentiableAt (by simp))
      have h2 : HasMFDerivAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun q : ℝ × L => a + σ * q.1) (b, y)
          ((σ • ContinuousLinearMap.id ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) :=
        HasMFDerivAt.comp (g := fun s : ℝ => a + σ * s) (b, y)
          (((hasFDerivAt_id (𝕜 := ℝ) b).const_smul σ).const_add a).hasMFDerivAt
          (hasMFDerivAt_fst (b, y))
      rw [(hval y).mfderiv_eq, h2.mfderiv] at h1
      exact (DFunLike.congr_fun h1 v).symm
    have hnc : ¬Canon.IsCriticalPoint (𝓡 4) g (Ψ (b, y)) := fun hc => hσ <| by
      have h := hdgΨ (1, 0)
      rw [show dg = 0 from hc.2] at h
      simpa using h.symm
    have hdι : ∀ w, differential (𝓡 3) (𝓡 4) (fun y => Ψ (b, y)) y w = dΨ (0, w) := fun w => by
      have h := ((hΨ y).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
        ((hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ)) b y).prodMk (hasMFDerivAt_id y))
      exact DFunLike.congr_fun h.mfderiv w
    set dE := differential (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) E (0, y)
    have hdE : ∀ v, dE v = v.1 • X (Ψ (b, y)) + dΨ (0, v.2) := fun v => by
      refine (mfderiv_prod_eq_add_apply (p := ((0 : ℝ), y)) (v := v)
        ((hE _).mdifferentiableAt (by simp))).trans ?_
      have h1 := (hφ.isIntegralCurve (Ψ (b, y)) 0).mfderiv
      simp only [E, h1, hφ.map_zero]
      congr 1
      refine Eq.trans ?_ (hdι v.2)
      exact congrArg (fun k => mfderiv (𝓡 3) (𝓡 4) k y v.2) (funext fun z => hφ.map_zero _)
    have hinj : Injective dE := by
      refine (injective_iff_map_eq_zero dE).2 fun v hv => ?_
      rw [hdE] at hv
      have ha := congrArg dg hv
      rw [map_add, map_smul, hdgΨ, mul_zero, add_zero, map_zero, smul_eq_mul, mul_eq_zero] at ha
      have hv1 : v.1 = 0 := ha.resolve_right (hX.pos _ hnc).ne'
      rw [hv1, zero_smul, zero_add] at hv
      have h2 : ((0, v.2) : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 :=
        ((hΨ y).mfderivToContinuousLinearEquiv (by simp)).injective (hv.trans (map_zero dΨ).symm)
      exact Prod.ext hv1 (congrArg Prod.snd h2 :)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := dE.toLinearMap) (by simp)).1 hinj⟩
  let τ : (ℝ × L) ≃ₘ⟮𝓘(ℝ).prod (𝓡 3), 𝓘(ℝ).prod (𝓡 3)⟯ (ℝ × L) :=
    { toFun := fun z => (z.1 - t, z.2)
      invFun := fun z => (z.1 + t, z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      contMDiff_toFun := (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
      contMDiff_invFun := (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd }
  have h0' : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ E (τ (t, y)) := by
    show IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ E (t - t, y)
    rwa [sub_self]
  refine (((τ.isLocalDiffeomorph (t, y)).comp (K := 𝓡 4) (P := D) h0').comp (K := 𝓡 4) (P := D)
    (hφ.isLocalDiffeomorph_time t _)).congr_of_eventuallyEq (.of_forall fun q => ?_)
  show φ q.1 (Ψ (b, q.2)) = φ t (φ (q.1 - t) (Ψ (b, q.2)))
  rw [← hφ.map_add, add_sub_cancel]

omit [IsManifold (𝓡 4) ∞ D] [IsManifold (𝓡 3) ∞ L] in
/-- A collar followed by the map to the double is, at positive distances, a product chart. -/
theorem isLocalDiffeomorphAt_endMap {c : EuclideanHalfSpace 1 × L → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c) {q : ℝ × L} (hq : 0 < q.1)
    (hj : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ j (c (Manifold.halfLineMk q.1, q.2))) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (fun q : ℝ × L => j (c (Manifold.halfLineMk q.1, q.2))) q := by
  have h := Manifold.isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 3) (N := L)
    Manifold.isRealCoord_halfLine (U := Ioi 0) (V := Ioi 0) isOpen_Ioi isOpen_Ioi (φ := id)
    (ψ := id) contDiffOn_id contDiffOn_id (fun t ht _ => ⟨ht, le_of_lt (mem_Ioi.1 ht)⟩)
    (fun s hs _ => ⟨hs, mem_univ _⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (p := q) hq
  exact ((h.comp (K := 𝓡∂ 4) (P := W.carrier) (hc _)).comp (K := 𝓡 4) (P := D) hj)

omit [IsManifold (𝓡 4) ∞ D] [IsManifold (𝓡 3) ∞ L] in
/-- The time derivative of such a chart is the derivative along the collar. -/
theorem differential_endMap {c : EuclideanHalfSpace 1 × L → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c) {q : ℝ × L} (hq : 0 < q.1)
    (hj : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ j (c (Manifold.halfLineMk q.1, q.2))) :
    differential (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) (fun q : ℝ × L => j (c (Manifold.halfLineMk q.1, q.2)))
        q (1, 0) =
      differential ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) (j ∘ c) (Manifold.halfLineMk q.1, q.2)
        (EuclideanSpace.single 0 1, 0) := by
  have hin : HasMFDerivAt (𝓘(ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3))
      (Prod.map Manifold.halfLineMk id) q _ :=
    (Manifold.hasMFDerivAt_halfLineMk hq).prodMap (hasMFDerivAt_id q.2)
  have h := ((hj.mdifferentiableAt (by simp)).comp (f := c) _
    ((hc _).mdifferentiableAt (by simp))).hasMFDerivAt.comp q hin
  refine (DFunLike.congr_fun h.mfderiv _).trans ?_
  refine congrArg (differential ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) (j ∘ c)
    (Manifold.halfLineMk q.1, q.2)) ?_
  rw [(Manifold.hasMFDerivAt_halfLineMk hq).mfderiv, mfderiv_id]
  exact Prod.ext (Manifold.equivOfUnique_symm_eq_single (1 : ℝ)) rfl

/-- **The side of a bordism.**  The band of the double, with a field in general position which is
straight near the outgoing end. -/
theorem exists_side {M N : BordismB.ClosedOrientedManifold 3} (W : BordismB M N)
    [ConnectedSpace W.carrier] [Nonempty M.carrier] [Nonempty N.carrier]
    (F : BordismB.AdaptedMorseFunction W) {δ : ℝ} (hh : IsCollaredHeight W F.toFun δ) :
    ∃ F' : BordismB.AdaptedMorseFunction W,
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun x ↔
        Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x) ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
        Manifold.morseIndexB (𝓡∂ 4) F'.toFun x = Manifold.morseIndexB (𝓡∂ 4) F.toFun x) ∧
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : T2Space D) (_ : CompactSpace D)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) D) (_ : IsManifold (𝓡 4) ∞ D)
      (j : W.carrier → D) (g : D → ℝ) (O : Set D) (X : D → EuclideanSpace ℝ (Fin 4))
      (φ : ℝ → D → D) (b ε δ' : ℝ),
      0 < ε ∧ ε < b ∧ b < δ' ∧ δ' ≤ δ ∧ IsCollaredHeight W F'.toFun δ' ∧
      IsBandCopy W F'.toFun b j g O ∧
      (∀ w, F'.toFun w ∈ Icc b (1 - b) → g ∘ j =ᶠ[𝓝 w] F'.toFun) ∧
      IsGradientLike g X ∧ IsFlowOf φ X ∧
      (∀ x p q i k, IsLinearZero X p i → IsLinearZero X q k → k ≤ i →
        Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q) ∧
      (∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun w →
        IsLinearZero X (j w) (Manifold.morseIndexB (𝓡∂ 4) F'.toFun w)) ∧
      (∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 ∈ Ioo ε δ' →
        X (j (W.outCollar p)) = -differential ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4)
          (j ∘ W.outCollar) p (EuclideanSpace.single 0 1, 0)) ∧
      Injective (fun y => j (W.outCollar (Manifold.halfLineMk b, y))) ∧
      range (fun y => j (W.outCollar (Manifold.halfLineMk b, y))) =
        {x ∈ closure O | g x = 1 - b} ∧
      IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞
        (fun q : ℝ × N.carrier => φ q.1 (j (W.outCollar (Manifold.halfLineMk b, q.2)))) ∧
      Injective (fun y => j (W.inCollar (Manifold.halfLineMk b, y))) ∧
      range (fun y => j (W.inCollar (Manifold.halfLineMk b, y))) = {x ∈ closure O | g x = b} ∧
      IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞
        (fun q : ℝ × M.carrier => φ q.1 (j (W.inCollar (Manifold.halfLineMk b, q.2)))) := by
  classical
  obtain ⟨D, _, _, _, _, _, j, g, O, hB₀⟩ := hh.exists_isBandCopy F.contMDiff_toFun
    (isNondegenerateCriticalPoint_adapted F) fun x hx =>
      W.not_isCriticalPoint_of_mem_collarNhd (a := 0) (b := 1)
        (fun p hp => by rw [hh.inCollar p hp, zero_add]) hh.outCollar hx
  obtain ⟨b, hbdef⟩ : ∃ b, b = δ / 2 := ⟨_, rfl⟩
  rw [← hbdef] at hB₀
  have hb : 0 < b := hbdef ▸ half_pos hh.pos
  have hbδ : b < δ := hbdef ▸ half_lt_self hh.pos
  have hδ8 := hh.le_eighth
  obtain ⟨F', η, hη, hηb, hηδ, hcol, hB, hband, hstrip, hcrit, hindex⟩ :=
    exists_band_function F hh hb hbδ hB₀
  have hg := hB.isMorse
  -- the two collars in the double
  set ΨN : ℝ × N.carrier → D := fun q => j (W.outCollar (Manifold.halfLineMk q.1, q.2))
  set ΨM : ℝ × M.carrier → D := fun q => j (W.inCollar (Manifold.halfLineMk q.1, q.2))
  have hcoord : ∀ {t : ℝ}, 0 ≤ t → (Manifold.halfLineMk t).1 0 = t := fun ht =>
    Manifold.halfLineCoord_mk_of_nonneg ht
  set S : Set (ℝ × N.carrier) := {q | q.1 ∈ Ioo (b - η) (b + η)}
  have hS : IsOpen S := isOpen_Ioo.preimage continuous_fst
  have hNF : ∀ s ∈ Ioo (0 : ℝ) (b + η), ∀ y,
      F'.toFun (W.outCollar (Manifold.halfLineMk s, y)) = 1 - s := fun s hs y => by
    rw [hcol.outCollar _ (by rw [hcoord hs.1.le]; exact hs.2), hcoord hs.1.le]
  have hMF : ∀ s ∈ Ioo (0 : ℝ) (b + η), ∀ y,
      F'.toFun (W.inCollar (Manifold.halfLineMk s, y)) = s := fun s hs y => by
    rw [hcol.inCollar _ (by rw [hcoord hs.1.le]; exact hs.2), hcoord hs.1.le]
  have hjN : ∀ s ∈ Ioo (0 : ℝ) (b + η), ∀ y, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ j
      (W.outCollar (Manifold.halfLineMk s, y)) := fun s hs y =>
    hB.isLocalDiffeomorphAt _ (hcol.isInteriorPoint (by
      rw [hNF s hs y]; constructor <;> linarith [hs.1, hs.2]))
  have hjM : ∀ s ∈ Ioo (0 : ℝ) (b + η), ∀ y, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ j
      (W.inCollar (Manifold.halfLineMk s, y)) := fun s hs y =>
    hB.isLocalDiffeomorphAt _ (hcol.isInteriorPoint (by
      rw [hMF s hs y]; constructor <;> linarith [hs.1, hs.2]))
  have hI : Ioo (b - η) (b + η) ⊆ Ioo (0 : ℝ) (b + η) := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hbI : b ∈ Ioo (b - η) (b + η) := ⟨by linarith, by linarith⟩
  have hΨN : ∀ q ∈ S, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ ΨN q := fun q hq =>
    isLocalDiffeomorphAt_endMap W.isLocalDiffeomorph_outCollar (hI hq).1 (hjN _ (hI hq) _)
  have hΨM : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ ΨM (b, y) := fun y =>
    isLocalDiffeomorphAt_endMap W.isLocalDiffeomorph_inCollar hb (hjM _ (hI hbI) _)
  have hvalN : ∀ q ∈ S, g (ΨN q) = 1 - q.1 := fun q hq => by
    have e := hNF q.1 (hI hq) q.2
    refine ((hstrip _ (.inr ?_)).eq_of_nhds).trans e
    rw [e, abs_le]
    constructor <;> linarith [hq.1, hq.2]
  have hevN : ∀ q ∈ S, g ∘ ΨN =ᶠ[𝓝 q] fun q => 1 + -1 * q.1 := fun q hq => by
    filter_upwards [hS.mem_nhds hq] with r hr
    rw [comp_apply, hvalN r hr, neg_one_mul, ← sub_eq_add_neg]
  have hevM : ∀ y, g ∘ ΨM =ᶠ[𝓝 (b, y)] fun q => 0 + 1 * q.1 := fun y => by
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
      (show ((b, y) : ℝ × M.carrier).1 ∈ Ioo (b - η) (b + η) from hbI)] with r hr
    have e := hMF r.1 (hI hr) r.2
    refine (((hstrip _ (.inl ?_)).eq_of_nhds).trans e).trans (by ring)
    rw [e, abs_le]
    constructor <;> linarith [hr.1, hr.2]
  have hdN : ∀ q ∈ S, differential (𝓡 4) 𝓘(ℝ, ℝ) g (ΨN q)
      (differential (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ΨN q (1, 0)) = -1 := fun q hq => by
    have h1 := mfderiv_comp q (hg.1.mdifferentiable (by simp) _)
      ((hΨN q hq).mdifferentiableAt (by simp))
    have h2 : HasMFDerivAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun r : ℝ × N.carrier => 1 + -1 * r.1) q
        (((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) :=
      HasMFDerivAt.comp (g := fun s : ℝ => 1 + -1 * s) q
        (((hasFDerivAt_id (𝕜 := ℝ) q.1).const_smul (-1 : ℝ)).const_add 1).hasMFDerivAt
        (hasMFDerivAt_fst q)
    rw [(hevN q hq).mfderiv_eq, h2.mfderiv] at h1
    exact (DFunLike.congr_fun h1 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))).symm.trans
      (mul_one (-1 : ℝ))
  have hncN : ∀ q ∈ S, ¬Canon.IsCriticalPoint (𝓡 4) g (ΨN q) := fun q hq hc => by
    have h := hdN q hq
    rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) g (ΨN q) = 0 from hc.2] at h
    simp at h
  have hinjN : InjOn ΨN S := fun q hq r hr e => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (W.injective_outCollar (hB.injective e))
    refine Prod.ext ?_ h2
    rw [← hcoord (hI hq).1.le, ← hcoord (hI hr).1.le]
    exact congrArg (fun p : EuclideanHalfSpace 1 => p.1 0) h1
  have : Nonempty (ℝ × N.carrier) := inferInstance
  let Φ := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn
    (I := 𝓘(ℝ).prod (𝓡 3)) (J := 𝓡 4) (n := ∞) (f := ΨN) (fun q : S => hΨN q q.2) hinjN hS
  set C : D → EuclideanSpace ℝ (Fin 4) := fun x =>
    (-1 : ℝ) • differential (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ΨN (Φ.symm x) (1, 0)
  have hCs : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, C x⟩ : TangentBundle (𝓡 4) D)) Φ.target :=
    contMDiffOn_const.smul_section
      (contMDiffOn_image_field Φ Manifold.contMDiff_timeField.contMDiffOn)
  have hCq : ∀ q ∈ S, C (ΨN q) = -differential (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ΨN q (1, 0) :=
    fun q hq => by
      show (-1 : ℝ) • differential (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ΨN (Φ.symm (Φ q)) (1, 0) = _
      have e : Φ.symm (Φ q) = q := Φ.toOpenPartialHomeomorph.left_inv (show q ∈ Φ.source from hq)
      rw [e, neg_one_smul]
  have hCpos : ∀ x ∈ Φ.target, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) g x (C x) := by
    rintro x ⟨q, hq, rfl⟩
    rw [hCq q hq, map_neg, hdN q hq]
    norm_num
  -- thinner pieces
  set e := η / 2
  set P : Set D := ΨN '' {q | q.1 ∈ Ioo (b - e) (b + e)}
  set K₁ : Set D := ΨN '' (Icc (b - e) (b + e) ×ˢ univ)
  set K : Set D := ΨN '' (Icc (b - e / 2) (b + e / 2) ×ˢ univ)
  have hee : e < η := by simp only [e]; linarith
  have he : 0 < e := half_pos hη
  have hsub : ∀ {s}, s ∈ Icc (b - e) (b + e) → s ∈ Ioo (b - η) (b + η) := fun hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcl : ∀ {u v : ℝ}, Icc u v ⊆ Icc (b - e) (b + e) →
      IsClosed (ΨN '' (Icc u v ×ˢ univ)) := fun h =>
    (((isCompact_Icc.prod isCompact_univ).image_of_continuousOn fun q hq =>
      (hΨN q (hsub (h hq.1))).contMDiffAt.continuousAt.continuousWithinAt)).isClosed
  have hP : IsOpen P :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (isOpen_Ioo.preimage continuous_fst) fun q hq => hsub (Ioo_subset_Icc_self hq)
  have hPt : P ⊆ Φ.target := image_mono fun q hq => hsub (Ioo_subset_Icc_self hq)
  have hKP : K ⊆ P := image_mono fun q hq => ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have hPK₁ : P ⊆ K₁ := image_mono fun q hq => ⟨Ioo_subset_Icc_self hq, trivial⟩
  have hK₁c : ∀ p, Canon.IsCriticalPoint (𝓡 4) g p → p ∉ K₁ := by
    rintro p hp ⟨q, hq, rfl⟩
    exact hncN q (hsub hq.1) hp
  have hKcl : IsClosed K := hcl (Icc_subset_Icc (by linarith) (by linarith))
  -- the field
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hg fun p hp =>
    let ⟨i, hi⟩ := hB.exists_index p hp; ⟨i, hi.2⟩
  obtain ⟨Y, hY, hYK, hYout⟩ := exists_isPseudoGradient_eventuallyEq
    (HandleCalculus.isPseudoGradient_of_isGradientLike hX₀) hP hKcl hKP (hCs.mono hPt)
    (fun x hx hc => absurd (hPK₁ hx) (hK₁c x hc)) fun x hx _ => hCpos x (hPt hx)
  have hY0 : ∀ p, Canon.IsCriticalPoint (𝓡 4) g p → ∀ᶠ x in 𝓝 p, Y x = X₀ x := fun p hp => by
    filter_upwards [(hcl subset_rfl).isOpen_compl.mem_nhds (hK₁c p hp)] with x hx
    exact hYout x fun h => hx (hPK₁ h)
  have hgrad : ∀ Z : D → EuclideanSpace ℝ (Fin 4), IsPseudoGradient g Z →
      (∀ p, Canon.IsCriticalPoint (𝓡 4) g p → ∀ᶠ x in 𝓝 p, Z x = X₀ x) →
      IsGradientLike g Z := fun Z hZ hnear => by
    refine ⟨hZ.contMDiff_field, hZ.pos, fun p hp => ?_⟩
    obtain ⟨i, χ, hχ, hl⟩ := hX₀.2.2 p hp
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hnear p hp)
    refine ⟨i, χ.restr U, hχ.restr hUo hpU fun _ _ => rfl, fun x hx l => ?_⟩
    rw [χ.restr_source' U hUo] at hx
    rw [hU x hx.2]
    exact hl x hx.1 l
  obtain ⟨X, hX, hXK, hXnear, -, hgen⟩ :=
    HandleCalculus.GeneralPosition.exists_isPseudoGradient_generic_of_isLinearZero hg hY
      (fun p hp => (hgrad Y hY hY0).exists_isLinearZero hp) hKcl
      (fun p hp h => hK₁c p hp (hPK₁ (hKP h)))
  have hgl : IsGradientLike g X := hgrad X hX fun p hp => by
    filter_upwards [hXnear p hp, hY0 p hp] with x h1 h2 using h1.trans h2
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hgl.1
  -- the levels
  have hclO : closure O ⊆ j '' {w | F'.toFun w ∈ Icc b (1 - b)} :=
    closure_minimal (hB.eq_image ▸ image_mono fun w hw => Ioo_subset_Icc_self hw)
      ((isClosed_Icc.preimage F'.contMDiff_toFun.continuous).isCompact.image
        hB.continuous).isClosed
  have hmemcl : ∀ γ : ℝ → W.carrier, Continuous γ →
      (∀ t ∈ Ioo b (b + η), F'.toFun (γ t) ∈ Ioo b (1 - b)) → j (γ b) ∈ closure O :=
    fun γ hγ hin => map_mem_closure (f := fun t => j (γ t)) (hB.continuous.comp hγ)
      (show b ∈ closure (Ioo b (b + η)) by
        rw [closure_Ioo (by linarith)]; exact left_mem_Icc.2 (by linarith))
      fun t ht => hB.eq_image ▸ ⟨γ t, hin t ht, rfl⟩
  refine ⟨F', hcrit, hindex, D, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, j, g, O, X, φ, b, b - e / 2, b + e / 2, by linarith, by linarith, by linarith,
    by linarith, ?_, hB, hband, hgl, hφ, fun x p q i k => hgen φ hφ x p q i k, fun w hw => ?_,
    fun p hp => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by linarith, by linarith, fun p hp => hcol.inCollar p (by linarith),
      fun p hp => hcol.outCollar p (by linarith), fun x hx => ?_⟩
    by_cases hx' : x ∈ W.collarNhd (b + η)
    · rcases hx' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have h : b + e / 2 ≤ p.1.1 0 := not_lt.1 fun h => hx (.inl ⟨p, h, rfl⟩)
        rw [hcol.inCollar p hp]
        exact ⟨h, by linarith [show p.1.1 0 < b + η from hp]⟩
      · have h : b + e / 2 ≤ p.1.1 0 := not_lt.1 fun h => hx (.inr ⟨p, h, rfl⟩)
        rw [hcol.outCollar p hp]
        exact ⟨by linarith [show p.1.1 0 < b + η from hp], by linarith⟩
    · have := hcol.mem_Icc x hx'
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have hwb := hB.mem_Ioo w hw
    have hwc := (hB.isCriticalPoint_iff w hwb).2 hw
    obtain ⟨i, hi⟩ := hB.exists_index (j w) hwc
    rw [hB.morseIndexB_eq w i hw hi]
    exact hgl.isLinearZero_of_hasMorseIndex hwc hi
  · obtain ⟨s, y⟩ := p
    have hs : s.1 0 ∈ Ioo (b - e / 2) (b + e / 2) := hp
    have es : Manifold.halfLineMk (s.1 0) = s := Manifold.halfLineMk_coord _
    have hq : ((s.1 0, y) : ℝ × N.carrier) ∈ S := hsub ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmem : ΨN (s.1 0, y) ∈ K := ⟨(s.1 0, y), ⟨Ioo_subset_Icc_self hs, trivial⟩, rfl⟩
    have e₁ : j (W.outCollar (s, y)) = ΨN (s.1 0, y) := by simp only [ΨN, es]
    rw [e₁, hXK hmem, hYK.self_of_nhdsSet _ hmem, hCq _ hq,
      differential_endMap W.isLocalDiffeomorph_outCollar (hI hq).1 (hjN _ (hI hq) _)]
    simp only [es]
  · exact fun y y' e => congrArg Prod.snd (W.injective_outCollar (hB.injective e))
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨hmemcl (fun t => W.outCollar (Manifold.halfLineMk t, y))
        (W.continuous_outCollar.comp (Manifold.continuous_halfLineMk.prodMk continuous_const))
        fun t ht => ?_, hvalN (b, y) hbI⟩
      rw [hNF t ⟨hb.trans ht.1, ht.2⟩ y]
      constructor <;> linarith [ht.1, ht.2]
    · rintro x ⟨hx, hxb⟩
      obtain ⟨w, hw, rfl⟩ := hclO hx
      have e : F'.toFun w = 1 - b := (hband w hw).eq_of_nhds.symm.trans hxb
      obtain ⟨p, hp, rfl⟩ := hcol.exists_outCollar (x := w) (by linarith)
      refine ⟨p.2, ?_⟩
      show j (W.outCollar (Manifold.halfLineMk b, p.2)) = j (W.outCollar p)
      rw [show b = p.1.1 0 by linarith]
      exact congrArg (fun s => j (W.outCollar (s, p.2))) (Manifold.halfLineMk_coord p.1)
  · exact isLocalDiffeomorph_levelOrbits (Ψ := ΨN) hX hg.1 hφ (σ := -1) (by norm_num)
      (fun y => hΨN (b, y) hbI) fun y => hevN (b, y) hbI
  · exact fun y y' e => congrArg Prod.snd (W.injective_inCollar (hB.injective e))
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨hmemcl (fun t => W.inCollar (Manifold.halfLineMk t, y))
        (W.continuous_inCollar.comp (Manifold.continuous_halfLineMk.prodMk continuous_const))
        fun t ht => ?_, ?_⟩
      · rw [hMF t ⟨hb.trans ht.1, ht.2⟩ y]
        constructor <;> linarith [ht.1, ht.2]
      · exact ((hevM y).eq_of_nhds).trans (by ring)
    · rintro x ⟨hx, hxb⟩
      obtain ⟨w, hw, rfl⟩ := hclO hx
      have e : F'.toFun w = b := (hband w hw).eq_of_nhds.symm.trans hxb
      obtain ⟨p, hp, rfl⟩ := hcol.exists_inCollar (x := w) (by linarith)
      refine ⟨p.2, ?_⟩
      show j (W.inCollar (Manifold.halfLineMk b, p.2)) = j (W.inCollar p)
      rw [show b = p.1.1 0 by linarith]
      exact congrArg (fun s => j (W.inCollar (s, p.2))) (Manifold.halfLineMk_coord p.1)
  · exact isLocalDiffeomorph_levelOrbits (Ψ := ΨM) hX hg.1 hφ (σ := 1) one_ne_zero hΨM hevM

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
