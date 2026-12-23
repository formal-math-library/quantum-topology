/-
Regularity of the equations for degenerate closed orbits.
-/
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Bump
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Kernel
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Slices

/-!
# Degenerate orbits near a given one

The closed orbits near a given simple one meet a surface through a point of it.  A condition on
their linearised return maps with more equations than its unknowns, which the shearing
perturbations move in all directions, holds only for a thin set of functions.

## Main results

* `GaugeAnalysis.ReebGeneric.ContactModel.exists_section_time`.
* `GaugeAnalysis.ReebGeneric.ContactModel.exists_piece`.
-/

open Set Filter Topology Function Module
open scoped ContDiff InnerProductSpace

noncomputable section

namespace GaugeAnalysis.ReebGeneric.ContactModel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : ContactModel E) {z₀ : E} {T₀ : ℝ}

theorem fderiv_sliceFlow_inl {m : ℕ} (H : Fin m → SmoothFun E) (G : SmoothFun E) (z : E)
    (c : Fin m → ℝ) (t : ℝ) :
    (fderiv ℝ (C.sliceFlow H G) (z, c, t)).comp (ContinuousLinearMap.inl ℝ E _) =
      C.flowDeriv (G.slice H c) t z := by
  have h : HasFDerivAt (C.flow (G.slice H c) t)
      ((fderiv ℝ (C.sliceFlow H G) (z, c, t)).comp (ContinuousLinearMap.inl ℝ E _)) z :=
    HasFDerivAt.comp (g := C.sliceFlow H G) (f := fun y => (y, c, t)) z
      ((C.hasJets_sliceFlow H (G := G) 0).2.differentiable (by simp) (z, c, t)).hasFDerivAt
      (hasFDerivAt_prodMk_left z (c, t))
  exact h.unique (C.hasFDerivAt_flow (G.slice H c) t z)

theorem fderiv_returnMap_inl {m : ℕ} (H : Fin m → SmoothFun E) (G : SmoothFun E) {z : E}
    (hz : z ∈ C.carrier) (c : Fin m → ℝ) (t : ℝ) :
    (fderiv ℝ (C.returnMap G H) (z, c, t)).comp (ContinuousLinearMap.inl ℝ E _) =
      (C.flowDeriv (G.slice H c) t z).comp (C.P z) := by
  have h := (C.hasFDerivAt_flow (G.slice H c) t (C.proj z)).comp z (C.hasFDerivAt_proj z)
  rw [C.proj_eq z hz] at h
  exact ((((C.contDiff_returnMap G H).differentiable (by simp) (z, c, t)).hasFDerivAt).comp z
    (hasFDerivAt_prodMk_left z (c, t))).unique h

/-- The flow depends continuously on the function, the point and the time. -/
theorem continuous_flow_all :
    Continuous fun p : SmoothFun E × E × ℝ => C.flow p.1 p.2.2 p.2.1 := by
  set H : Fin 0 → SmoothFun E := Fin.elim0
  have h := (C.hasJets_sliceFlow H (G := ⟨0, contDiff_const⟩) 0).1.continuous.comp
    (f := fun p : SmoothFun E × E × ℝ => (p.1, (p.2.1, (0 : Fin 0 → ℝ), p.2.2)))
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  refine h.congr fun p => ?_
  show C.flow (p.1.slice H 0) p.2.2 p.2.1 = _
  rw [SmoothFun.slice_zero]

theorem continuous_flowDeriv_all :
    Continuous fun p : SmoothFun E × E × ℝ => C.flowDeriv p.1 p.2.2 p.2.1 := by
  set H : Fin 0 → SmoothFun E := Fin.elim0
  have h := (C.hasJets_sliceFlow H (G := ⟨0, contDiff_const⟩) 1).1.fderiv.continuous.comp
    (f := fun p : SmoothFun E × E × ℝ => (p.1, (p.2.1, (0 : Fin 0 → ℝ), p.2.2)))
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  refine (h.clm_comp (continuous_const (y := ContinuousLinearMap.inl ℝ E _))).congr fun p => ?_
  exact (C.fderiv_sliceFlow_inl H p.1 p.2.1 0 p.2.2).trans (by rw [SmoothFun.slice_zero])

theorem form_field (G : E → ℝ) {z : E} (hz : z ∈ C.carrier) :
    C.form z (C.field G z) = Real.exp (-G z) := by
  have h := C.scaled_field G hz
  simp only [scaled, smul_apply, smul_eq_mul] at h
  rw [Real.exp_neg]
  exact eq_inv_of_mul_eq_one_right h

/-- The orbits through the points near `z₀` meet the surface transverse to the flow soon. -/
theorem exists_section_time (G₀ : SmoothFun E) (hz₀ : z₀ ∈ C.carrier) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 (G₀, z₀),
      ∃ s, |s| ≤ δ ∧ C.form z₀ (C.P z₀ (C.flow p.1 s p.2 - z₀)) = 0 := by
  set L := (C.form z₀).comp (C.P z₀)
  set f : SmoothFun E → E → ℝ → ℝ := fun G z s => L (C.flow G s z - z₀)
  have hf : Continuous fun q : (SmoothFun E × E) × ℝ => f q.1.1 q.1.2 q.2 :=
    L.continuous.comp ((C.continuous_flow_all.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).sub continuous_const)
  have hd : HasDerivAt (f G₀ z₀) (Real.exp (-G₀ z₀)) 0 := by
    have h := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((C.hasDerivAt_flow G₀ 0 z₀).sub_const z₀)
    rw [C.flow_zero] at h
    refine h.congr_deriv ?_
    show C.form z₀ (C.P z₀ (C.field G₀ z₀)) = _
    rw [show C.P z₀ (C.field G₀ z₀) = C.field G₀ z₀ from C.tangent_field G₀ hz₀,
      C.form_field G₀ hz₀]
  have h0 : f G₀ z₀ 0 = 0 := by simp [f, C.flow_zero]
  have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope (f G₀ z₀) 0 t :=
    hd.tendsto_slope.eventually_const_lt (Real.exp_pos _)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hslope
  set t := min δ (r / 2)
  have ht : 0 < t := lt_min hδ (half_pos hr)
  have htr : t < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hpos : 0 < f G₀ z₀ t := by
    have h : 0 < slope (f G₀ z₀) 0 t := hball ⟨by simpa [abs_of_pos ht] using htr, ht.ne'⟩
    simpa [slope_def_field, h0, ht] using h
  have hneg : f G₀ z₀ (-t) < 0 := by
    have h : 0 < slope (f G₀ z₀) 0 (-t) :=
      hball ⟨by simpa [abs_of_pos ht] using htr, (neg_neg_of_pos ht).ne⟩
    rw [slope_def_field, h0, sub_zero, sub_zero, div_neg, neg_pos, div_lt_iff₀ ht, zero_mul] at h
    exact h
  have hat : ∀ s, Continuous fun q : SmoothFun E × E => f q.1 q.2 s := fun s =>
    hf.comp (continuous_id.prodMk continuous_const)
  filter_upwards [continuousAt_const.eventually_lt (hat t).continuousAt hpos,
    (hat (-t)).continuousAt.eventually_lt continuousAt_const hneg] with q h1 h2
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (neg_le_self ht.le)
    (hf.comp (continuous_const.prodMk continuous_id) (f := fun s : ℝ => (q, s))).continuousOn
    ⟨h2.le, h1.le⟩
  exact ⟨s, (abs_le.2 hs).trans (min_le_left _ _), hs0⟩

variable {U J₂ : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup J₂] [NormedSpace ℝ J₂] [FiniteDimensional ℝ J₂]

/-- Near a simple closed orbit, the functions with a closed orbit satisfying a condition which
shearing moves in all directions lie in a closed set with empty interior. -/
theorem exists_piece (G₀ : SmoothFun E) (hz₀ : z₀ ∈ C.carrier) (hT : 0 < T₀)
    (hp : C.flow G₀ T₀ z₀ = z₀) (hmin : ∀ s ∈ Ioo 0 T₀, C.flow G₀ s z₀ ≠ z₀)
    (hdim : finrank ℝ U < finrank ℝ J₂) {eq : E × U × (E →L[ℝ] E) → J₂} (heq : ContDiff ℝ ∞ eq)
    (u₀ : U) {D : (E →L[ℝ] E) →L[ℝ] J₂}
    (hD : HasFDerivAt (fun M => eq (z₀, u₀, M)) D ((C.flowDeriv G₀ T₀ z₀).comp (C.P z₀)))
    {e₁ e₂ : E} (he₁ : C.InKernel z₀ e₁) (he₂ : C.InKernel z₀ e₂) (hw : C.curv z₀ e₁ e₂ ≠ 0)
    {n : ℕ} (e : Fin n → E) (he : ∀ i, C.InKernel z₀ (e i))
    (hspan : ∀ δ : Fin n → (E →L[ℝ] E), (∀ i v, C.InKernel z₀ v →
        δ i v = (2 * Real.exp (G₀ z₀) * C.curv z₀ (e i) (C.flowDeriv G₀ T₀ z₀ v)) • e i) →
      ∀ j, ∃ b : Fin n → ℝ, ∑ i, b i • D (δ i) = j) :
    ∃ N : Set (SmoothFun E), IsClosed N ∧ interior N = ∅ ∧
      ∀ᶠ q : SmoothFun E × E × ℝ × U in 𝓝 (G₀, z₀, T₀, u₀),
        q.2.1 ∈ C.carrier → C.form z₀ (C.P z₀ (q.2.1 - z₀)) = 0 →
        C.flow q.1 q.2.2.1 q.2.1 = q.2.1 →
        eq (q.2.1, q.2.2.2, (C.flowDeriv q.1 q.2.2.1 q.2.1).comp (C.P q.2.1)) = 0 → q.1 ∈ N := by
  obtain ⟨p, hp0, hpev, hpinv, hpd⟩ := C.exists_chart hz₀
  set P₀ := C.P z₀
  set A₀ := C.flowDeriv G₀ T₀ z₀
  -- the directions
  have hpre : ∀ {v : E}, C.InKernel z₀ v → C.InKernel z₀ (C.flowDeriv G₀ (-T₀) z₀ v) ∧
      A₀ (C.flowDeriv G₀ (-T₀) z₀ v) = v := by
    intro v hv
    have hp' : C.flow G₀ (-T₀) z₀ = z₀ := (C.periods G₀ z₀).neg_mem hp
    refine ⟨C.inKernel_return G₀ hz₀ hp' hv, ?_⟩
    have h := C.flowDeriv_neg_apply G₀ (-T₀) z₀ v
    rwa [neg_neg, hp'] at h
  have hscaled : ∀ {v : E}, C.InKernel z₀ v →
      C.scaled G₀ z₀ (C.flowDeriv G₀ (-T₀) z₀ v) = 0 :=
    fun hv => (C.scaled_eq_zero_iff G₀ _).2 (hpre hv).1.2
  obtain ⟨K₁, hK₁⟩ := C.exists_shift G₀ hz₀ hT hmin (hpre he₁).1.1 (hscaled he₁)
  obtain ⟨K₂, hK₂⟩ := C.exists_shift G₀ hz₀ hT hmin (hpre he₂).1.1 (hscaled he₂)
  choose K hK0 hKd using fun i => C.exists_shear G₀ hz₀ hT hmin (hpre (he i)).1.1 (hscaled (he i))
  set H : Fin (2 + n) → SmoothFun E := Fin.append ![K₁, K₂] K with hH
  -- the unknowns and the equations
  set σ : (ℝ × ℝ) × ℝ × U → E := fun a => p (a.1.1 • e₁ + a.1.2 • e₂)
  set Le : E →L[ℝ] ℝ × ℝ × ℝ := ((C.form z₀).comp P₀).prod
    ((((C.curv z₀).flip e₁).comp P₀).prod (((C.curv z₀).flip e₂).comp P₀))
  set Fam : SmoothFun E → (ℝ × ℝ) × ℝ × U → (ℝ × ℝ × ℝ) × J₂ := fun G a =>
    (Le (C.flow G a.2.1 (σ a) - σ a),
      eq (σ a, a.2.2, (C.flowDeriv G a.2.1 (σ a)).comp (C.P (σ a))))
  set a₀ : (ℝ × ℝ) × ℝ × U := ((0, 0), T₀, u₀)
  have hσ0 : σ a₀ = z₀ := by simp [σ, a₀, hp0]
  have hlin : Continuous fun a : (ℝ × ℝ) × ℝ × U => a.1.1 • e₁ + a.1.2 • e₂ := by fun_prop
  set S : Set ((ℝ × ℝ) × ℝ × U) := {a | ContDiffAt ℝ ∞ σ a ∧ σ a ∈ C.carrier}
  have hS : S ∈ 𝓝 a₀ := by
    have h : Tendsto (fun a : (ℝ × ℝ) × ℝ × U => a.1.1 • e₁ + a.1.2 • e₂) (𝓝 a₀) (𝓝 0) := by
      simpa [a₀] using hlin.tendsto a₀
    filter_upwards [h.eventually hpev] with a ha
    exact ⟨ha.1.comp a (((contDiffAt_fst.comp a contDiffAt_fst).smul contDiffAt_const).add
      ((contDiffAt_snd.comp a contDiffAt_fst).smul contDiffAt_const)), ha.2.1⟩
  -- the family on slices
  set X := E × (Fin (2 + n) → ℝ) × ℝ
  set f : SmoothFun E → X → E × (X →L[ℝ] E) := fun G x =>
    (C.sliceFlow H G x, fderiv ℝ (C.sliceFlow H G) x)
  have hf : HasJets 1 f :=
    ((C.hasJets_sliceFlow H (G := G₀) 1).1).prodMk (C.hasJets_sliceFlow H (G := G₀) 2).1.fderiv
  set j : ((ℝ × ℝ) × ℝ × U) × (Fin (2 + n) → ℝ) → X := fun q => (σ q.1, q.2, q.1.2.1)
  set g : (((ℝ × ℝ) × ℝ × U) × (Fin (2 + n) → ℝ)) × E × (X →L[ℝ] E) → (ℝ × ℝ × ℝ) × J₂ :=
    fun w => (Le (w.2.1 - σ w.1.1), eq (σ w.1.1, w.1.1.2.2,
      (w.2.2.comp (ContinuousLinearMap.inl ℝ E _)).comp (C.P (σ w.1.1))))
  have hFam : ∀ (G : SmoothFun E) q, Fam (G.slice H q.2) q.1 = g (q, f G (j q)) := by
    intro G q
    simp only [Fam, g, f, j, C.fderiv_sliceFlow_inl]
    rfl
  have hj : ∀ q, q.1 ∈ S → ContDiffAt ℝ ∞ j q := fun q hq =>
    (hq.1.comp q contDiffAt_fst).prodMk
      (contDiffAt_snd.prodMk ((contDiffAt_fst.comp q.1 contDiffAt_snd).comp q contDiffAt_fst))
  have hg : ∀ q, q.1 ∈ S → ∀ w, ContDiffAt ℝ ∞ g (q, w) := by
    intro q hq w
    have hσw : ContDiffAt ℝ ∞ (fun w : (((ℝ × ℝ) × ℝ × U) × (Fin (2 + n) → ℝ)) × E × (X →L[ℝ] E) =>
        σ w.1.1) (q, w) := ContDiffAt.comp (g := σ) (q, w) hq.1 contDiffAt_fst.fst
    refine (Le.contDiff.contDiffAt.comp _ (contDiffAt_snd.fst.sub hσw)).prodMk
      (heq.contDiffAt.comp _ (hσw.prodMk ((contDiffAt_fst.fst.snd.snd).prodMk ?_)))
    exact (contDiffAt_snd.snd.clm_comp contDiffAt_const).clm_comp
      (C.contDiff_P.contDiffAt.comp _ hσw)
  have hjet : ContinuousAt (fun p : SmoothFun E × (((ℝ × ℝ) × ℝ × U) × (Fin (2 + n) → ℝ)) =>
      fderiv ℝ (fun q => Fam (p.1.slice H q.2) q.1) p.2) (G₀, a₀, 0) := by
    simp only [hFam]
    exact continuousAt_fderiv_comp_family hf (hj (a₀, 0) (mem_of_mem_nhds hS))
      (hg (a₀, 0) (mem_of_mem_nhds hS))
  have hsm : ∀ G : SmoothFun E, ∀ q : ((ℝ × ℝ) × ℝ × U) × (Fin (2 + n) → ℝ), q.1 ∈ S →
      ContDiffAt ℝ ∞ (fun q => Fam (G.slice H q.2) q.1) q := by
    intro G q hq
    simp only [hFam]
    refine ContDiffAt.comp (g := g) (f := fun q => (q, f G (j q))) q (hg q hq _)
      (contDiffAt_id.prodMk (ContDiffAt.comp (g := f G) q ?_ (hj q hq)))
    have h := (C.hasJets_sliceFlow H (G := G) 0).2
    exact (h.prodMk (h.fderiv_right (by simp))).contDiffAt
  -- the derivative at the centre
  set L := fderiv ℝ (fun q : ((ℝ × ℝ) × ℝ × U) × (Fin (2 + n) → ℝ) =>
    Fam (G₀.slice H q.2) q.1) (a₀, 0)
  have hL := ((hsm G₀ (a₀, 0) (mem_of_mem_nhds hS)).differentiableAt (by simp)).hasFDerivAt
  set R := C.returnMap G₀ H
  set dd : (Fin (2 + n) → ℝ) → E := fun c =>
    fderiv ℝ (C.sliceFlow H G₀) (z₀, 0, T₀) (0, c, 0)
  set dM : (Fin (2 + n) → ℝ) → E →L[ℝ] E := fun c =>
    (fderiv ℝ (fderiv ℝ R) (z₀, 0, T₀) (0, c, 0)).comp (ContinuousLinearMap.inl ℝ E _)
  have hLc : ∀ c, L (0, c) = (Le (dd c), D (dM c)) := by
    intro c
    have hline := hL.comp (0 : Fin (2 + n) → ℝ) (hasFDerivAt_prodMk_right a₀ 0)
    have hΨ := ((C.hasJets_sliceFlow H (G := G₀) 0).2.differentiable (by simp)
      (z₀, (0 : Fin (2 + n) → ℝ), T₀)).hasFDerivAt
    have hins := hasFDerivAt_insertParam (m := 2 + n) z₀ T₀
    have h1 := Le.hasFDerivAt.comp (0 : Fin (2 + n) → ℝ) ((HasFDerivAt.comp
      (g := C.sliceFlow H G₀) (0 : Fin (2 + n) → ℝ) hΨ hins).sub_const z₀)
    have hR2 := (((C.contDiff_returnMap G₀ H).fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) (z₀, (0 : Fin (2 + n) → ℝ), T₀)).hasFDerivAt
    have hM : HasFDerivAt (fun d => (fderiv ℝ R (z₀, d, T₀)).comp (ContinuousLinearMap.inl ℝ E _))
        _ (0 : Fin (2 + n) → ℝ) :=
      (((ContinuousLinearMap.compL ℝ E X E).flip (ContinuousLinearMap.inl ℝ E _)).hasFDerivAt).comp
        _ (HasFDerivAt.comp (g := fderiv ℝ R) (0 : Fin (2 + n) → ℝ) hR2 hins)
    have hD' : HasFDerivAt (fun M => eq (z₀, u₀, M)) D
        ((fderiv ℝ R (z₀, (0 : Fin (2 + n) → ℝ), T₀)).comp (ContinuousLinearMap.inl ℝ E _)) := by
      rw [C.fderiv_returnMap_inl H G₀ hz₀, SmoothFun.slice_zero]; exact hD
    have h2 := hD'.comp (0 : Fin (2 + n) → ℝ) hM
    have he : (fun d : Fin (2 + n) → ℝ => Fam (G₀.slice H d) a₀) = fun d =>
        (Le (C.sliceFlow H G₀ (z₀, d, T₀) - z₀),
          eq (z₀, u₀, (fderiv ℝ R (z₀, d, T₀)).comp (ContinuousLinearMap.inl ℝ E _))) := by
      funext d
      simp only [R, C.fderiv_returnMap_inl H G₀ hz₀, Fam, hσ0]
      rfl
    have h := hline.unique (he ▸ h1.prodMk h2 : HasFDerivAt
      (fun d : Fin (2 + n) → ℝ => Fam (G₀.slice H d) a₀) _ (0 : Fin (2 + n) → ℝ))
    simpa [dd, dM] using DFunLike.congr_fun h c
  have hdd : ∀ i, dd (Pi.single i 1) = A₀ (C.variation G₀ (C.orbitIntegral G₀ (H i) T₀) z₀) := by
    intro i
    have : combination H (Pi.single i 1) = H i := funext fun y => by
      simp [combination, Pi.single_apply]
    rw [← this]
    exact C.fderiv_sliceFlow_param G₀ H hz₀ T₀ (Pi.single i 1)
  have hLe : ∀ {v : E}, C.InKernel z₀ v → Le v = (0, C.curv z₀ v e₁, C.curv z₀ v e₂) := fun hv => by
    simp [Le, P₀, show C.P z₀ _ = _ from hv.1, hv.2]
  have hs₁ : (L (0, Pi.single (Fin.castAdd n 0) 1)).1 = (0, 0, C.curv z₀ e₁ e₂) := by
    rw [hLc, hdd, hH, Fin.append_left]
    simp [hK₁, (hpre he₁).2, hLe he₁, C.curv_self]
  have hs₂ : (L (0, Pi.single (Fin.castAdd n 1) 1)).1 = (0, -C.curv z₀ e₁ e₂, 0) := by
    rw [hLc, hdd, hH, Fin.append_left]
    simp [hK₂, (hpre he₂).2, hLe he₂, C.curv_self, C.curv_swap z₀ e₂ e₁]
  have hh : ∀ i, L (0, Pi.single (Fin.natAdd 2 i) 1) =
      (0, D (dM (Pi.single (Fin.natAdd 2 i) 1))) := by
    intro i
    rw [hLc, hdd, hH, Fin.append_right, hK0]
    simp
  have hδ : ∀ i v, C.InKernel z₀ v → dM (Pi.single (Fin.natAdd 2 i) 1) v =
      (2 * Real.exp (G₀ z₀) * C.curv z₀ (e i) (A₀ v)) • e i := by
    intro i v hv
    have hc : combination H (Pi.single (Fin.natAdd 2 i) 1) = K i := funext fun y => by
      simp [combination, Pi.single_apply, hH]
    simp only [dM, R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have h := C.fderiv_fderiv_returnMap G₀ H hz₀ T₀ (Pi.single (Fin.natAdd 2 i) 1)
      (by rw [hc]; exact hK0 i) v
    rw [hc, hKd, map_smul, (hpre (he i)).2, show C.P z₀ v = v from hv.1,
      C.formDeriv_scaled_kernel G₀ (hpre (he i)).1.2 hv.2,
      ← C.curv_return G₀ hz₀ hp (hpre (he i)).1 hv, (hpre (he i)).2, ← mul_assoc] at h
    exact h
  have hTd : (L ((((0, 0), 1, 0) : (ℝ × ℝ) × ℝ × U), 0)).1.1 = Real.exp (-G₀ z₀) := by
    have hl : HasDerivAt (fun s : ℝ => (((((0 : ℝ), (0 : ℝ)), s, u₀) : (ℝ × ℝ) × ℝ × U),
        (0 : Fin (2 + n) → ℝ))) ((((0, 0), 1, 0) : (ℝ × ℝ) × ℝ × U), 0) T₀ :=
      ((hasDerivAt_const T₀ ((0 : ℝ), (0 : ℝ))).prodMk
        ((hasDerivAt_id T₀).prodMk (hasDerivAt_const T₀ u₀))).prodMk (hasDerivAt_const T₀ _)
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) J₂)).hasFDerivAt.comp_hasDerivAt T₀
      (hL.comp_hasDerivAt_of_eq T₀ hl rfl)
    have h2 := ((C.form z₀).comp P₀).hasFDerivAt.comp_hasDerivAt T₀
      ((C.hasDerivAt_flow G₀ T₀ z₀).sub_const z₀)
    rw [hp] at h2
    have he' : (fun s : ℝ => C.form z₀ (P₀ (C.flow G₀ s z₀ - z₀))) = fun s =>
        (Fam (G₀.slice H 0) ((((0 : ℝ), (0 : ℝ)), s, u₀) : (ℝ × ℝ) × ℝ × U)).1.1 := by
      funext s
      simp [Fam, Le, σ, hp0, SmoothFun.slice_zero]
    refine h1.unique ?_
    show HasDerivAt (fun s : ℝ =>
      (Fam (G₀.slice H 0) ((((0 : ℝ), (0 : ℝ)), s, u₀) : (ℝ × ℝ) × ℝ × U)).1.1) _ T₀
    rw [← he']
    refine h2.congr_deriv ?_
    show C.form z₀ (C.P z₀ (C.field G₀ z₀)) = _
    rw [show C.P z₀ (C.field G₀ z₀) = C.field G₀ z₀ from C.tangent_field G₀ hz₀,
      C.form_field G₀ hz₀]
  have hsurj : Surjective L := by
    rintro ⟨⟨d₁, d₂, d₃⟩, j₂⟩
    set vT : ((ℝ × ℝ) × ℝ × U) × (Fin (2 + n) → ℝ) := ((((0, 0), 1, 0) : (ℝ × ℝ) × ℝ × U), 0)
    set s₁ : ((ℝ × ℝ) × ℝ × U) × (Fin (2 + n) → ℝ) := (0, Pi.single (Fin.castAdd n 0) 1)
    set s₂ : ((ℝ × ℝ) × ℝ × U) × (Fin (2 + n) → ℝ) := (0, Pi.single (Fin.castAdd n 1) 1)
    set k := Real.exp (-G₀ z₀)
    set w := C.curv z₀ e₁ e₂
    set x := (d₁ / k) • vT + ((d₃ - d₁ / k * (L vT).1.2.2) / w) • s₁ +
      (-((d₂ - d₁ / k * (L vT).1.2.1) / w)) • s₂
    obtain ⟨b, hb⟩ := hspan (fun i => dM (Pi.single (Fin.natAdd 2 i) 1)) hδ (j₂ - (L x).2)
    refine ⟨x + ∑ i, b i • ((0 : (ℝ × ℝ) × ℝ × U), Pi.single (Fin.natAdd 2 i) (1 : ℝ)), ?_⟩
    have e' : ∀ i, L (b i • ((0 : (ℝ × ℝ) × ℝ × U), Pi.single (Fin.natAdd 2 i) (1 : ℝ))) =
        ((0 : ℝ × ℝ × ℝ), b i • D (dM (Pi.single (Fin.natAdd 2 i) 1))) := fun i => by
      rw [L.map_smul, hh, Prod.smul_mk, smul_zero]
    rw [map_add, map_sum, Finset.sum_congr rfl fun i _ => e' i]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]
      simp only [Finset.sum_const_zero, add_zero]
      have hk : k ≠ 0 := Real.exp_ne_zero _
      simp only [x, map_add, map_smul, Prod.fst_add, Prod.smul_fst, hs₁, hs₂, Prod.smul_mk,
        smul_eq_mul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hTd]
        field_simp
        simp
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        ring
    · rw [Prod.snd_add, Prod.snd_sum, hb]
      exact add_sub_cancel _ _
  -- conclusion
  have hfamc : ∀ a ∈ S, ∀ G, ContinuousAt (uncurry Fam) (G, a) := by
    intro a ha G
    have hσ : ContinuousAt (fun p : SmoothFun E × (ℝ × ℝ) × ℝ × U => σ p.2) (G, a) :=
      ha.1.continuousAt.comp_of_eq continuousAt_snd rfl
    have hin : ContinuousAt
        (fun p : SmoothFun E × (ℝ × ℝ) × ℝ × U => (p.1, σ p.2, p.2.2.1)) (G, a) :=
      continuousAt_fst.prodMk (hσ.prodMk continuousAt_snd.snd.fst)
    exact (Le.continuous.continuousAt.comp
      ((C.continuous_flow_all.continuousAt.comp hin).sub hσ)).prodMk
      (heq.continuous.continuousAt.comp (hσ.prodMk (continuousAt_snd.snd.snd.prodMk
        ((C.continuous_flowDeriv_all.continuousAt.comp hin).clm_comp
          (C.contDiff_P.continuous.continuousAt.comp hσ)))))
  have hfin : finrank ℝ ((ℝ × ℝ) × ℝ × U) < finrank ℝ ((ℝ × ℝ × ℝ) × J₂) := by
    simp only [finrank_prod, finrank_self]
    omega
  obtain ⟨N, hN, hNi, hev⟩ := exists_thin_piece hfin Fam H hS hfamc hsm hjet hsurj
  refine ⟨N, hN, hNi, ?_⟩
  set crd : E → ℝ × ℝ := fun z => (C.curv z₀ (P₀ (z - z₀)) e₂ / C.curv z₀ e₁ e₂,
    C.curv z₀ e₁ (P₀ (z - z₀)) / C.curv z₀ e₁ e₂)
  have hcrd : Continuous crd := by fun_prop
  have htend : Tendsto (fun q : SmoothFun E × E × ℝ × U => (q.1, crd q.2.1, q.2.2))
      (𝓝 (G₀, z₀, T₀, u₀)) (𝓝 (G₀, a₀)) := by
    have h : Continuous fun q : SmoothFun E × E × ℝ × U => (q.1, crd q.2.1, q.2.2) :=
      continuous_fst.prodMk ((hcrd.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
    simpa [crd, a₀] using h.tendsto (G₀, z₀, T₀, u₀)
  have hinv : Tendsto (fun q : SmoothFun E × E × ℝ × U => q.2.1) (𝓝 (G₀, z₀, T₀, u₀)) (𝓝 z₀) :=
    (continuous_fst.comp continuous_snd).tendsto _
  filter_upwards [htend.eventually hev, hinv.eventually hpinv] with q hq1 hq2 hqS hq0 hqp hqe
  have hd := C.eq_smul_add_smul hz₀ he₁ he₂ hw (x := P₀ (q.2.1 - z₀))
    ⟨C.tangent_P hz₀ _, hq0⟩
  have hσq : σ (crd q.2.1, q.2.2) = q.2.1 := by
    show p _ = _
    rw [← hd]
    exact hq2 hqS
  refine hq1 ?_
  simp only [Fam, hσq, hqp, sub_self, map_zero, hqe]
  rfl

end GaugeAnalysis.ReebGeneric.ContactModel
