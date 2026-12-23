/-
Capping operators of one chord are joined by a path of capping operators.
-/
import Canon.Lemmas.KnotContact.LagrangianForms
import Canon.Lemmas.KnotContact.SourceCapping.CommonChange
import Canon.Lemmas.KnotContact.SourceCapping.Orientations
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FrameHomotopy

/-!
# Paths of capping operators

Any two capping operators of a chord are joined by capping operators.

## Main definition

* `KnotContact.CappingOperator.IsPath`: paths of capping operators.

## Main results

* `KnotContact.CappingOperator.exists_gauge`: a capping operator in another frame.
* `KnotContact.CappingOperator.exists_path`: the path.
-/

open Filter Set SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}

namespace CappingOperator

/-- **Capping operators in another frame.** -/
theorem exists_gauge (C : CappingOperator J c) {Φ : ℂ → Vec →L[ℂ] Vec}
    (hΦ : ContDiffOn ℝ ∞ Φ upperHalf) (hb : ∀ z ∈ upperHalf, Function.Bijective (Φ z))
    (hfar : IsIdFarOut Φ) {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    (hF : ∀ s : ℝ, F s = ((Φ s).restrictScalars ℝ).comp (C.frame s))
    (hB : ∀ z ∈ upperHalf, B z = gaugePotential (fun z => (Φ z).inverse) C.potential z) :
    ∃ C' : CappingOperator J c, C'.frame = F ∧ C'.potential = B := by
  obtain ⟨Q, hQ⟩ := C.exists_isPositive
  have hreal (s : ℝ) : (s : ℂ) ∈ upperHalf := (Complex.ofReal_im s).ge
  have hi (z : ℂ) (hz : z ∈ upperHalf) := isInvertible_of_bijective (hb z hz)
  let P : EndProblem := (C.framed hQ).toEndOperator.toProblem
  let top : EndOperator := ⟨F, C.potential, 0, Fin.elim0⟩
  have hg : P.IsGauge top fun z => (Φ z).inverse :=
    ⟨contDiffOn_frame_inverse hΦ hb, fun z hz => (hi z hz).inverse.bijective, hfar.inverse,
      fun s v => by
        change C.frame s v = (Φ s).inverse (F s v)
        rw [hF, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          (hi _ (hreal s)).inverse_apply_self]⟩
  obtain ⟨ρ, hρ⟩ := hfar
  have hfr (s : ℝ) (hs : ρ ≤ |s|) : F s = C.frame s := by
    rw [hF, hρ s (hreal s) (by rwa [Complex.norm_real])]
    rfl
  have hP : P.IsOver top := ⟨C.contDiff_frame, C.totallyReal, C.contDiffOn_potential, ρ,
    fun s hs => (hfr s hs).symm, fun _ _ _ => rfl⟩
  obtain ⟨h1, R, hR⟩ := hg.gaugePotential_mem hP
  replace hB : ∀ z ∈ upperHalf, B z = gaugePotential (fun z => (Φ z).inverse) P.potential z := hB
  obtain ⟨R₀, h2, h3, h4⟩ := C.static
  have hFs : ContDiff ℝ ∞ F := by
    have h : ContDiff ℝ ∞ fun s : ℝ => Φ s := hΦ.comp_contDiff Complex.ofRealCLM.contDiff hreal
    rw [funext hF]
    exact ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp h).clm_comp
      C.contDiff_frame
  have hs : IsStatic J c F B := by
    refine ⟨max R₀ (max ρ R), fun s hs => ?_, fun s hs => ?_, fun z hz hzR v => ?_⟩
    · rw [ge_iff_le, max_le_iff, max_le_iff] at hs
      rw [hfr s (hs.2.1.trans (le_abs_self s)), h2 s hs.1]
    · rw [le_neg, max_le_iff, max_le_iff] at hs
      rw [hfr s (hs.2.1.trans (neg_le_abs s)), h3 s (le_neg.1 hs.1)]
    · rw [max_le_iff, max_le_iff] at hzR
      exact (congrArg (· v) ((hB z hz).trans (hR z hz hzR.2.2))).trans (h4 z hz hzR.1 v)
  have hf := EndProblem.IsFramed.gauge (P := P) hQ.isFraming hg
  rw [← dbarOperator_eq_of_forall hB, show (fun j z => (Φ z).inverse.inverse (P.image j z)) =
    (Fin.elim0 : Fin 0 → ℂ → Vec) from funext fun j => j.elim0] at hf
  obtain ⟨C', hC', e⟩ := (FurtherNotions.ConormalCaps.framedCapping F B _ hFs (fun s => by
    rw [hF]
    exact (C.totallyReal s).map' (Φ s).toLinearMap
      (LinearMap.ker_eq_bot.2 (hb s (hreal s)).1)) (h1.congr hB) C.cylindrical hs
        hf).exists_framed_eq
  exact ⟨C', congrArg FramedCapping.frame e, congrArg FramedCapping.potential e⟩

/-- Two capping operators with the same equation and boundary condition differ in their
orientations at most. -/
theorem eq_or_eq_reorient {C C' : CappingOperator J c} (hF : C.frame = C'.frame)
    (hB : C.potential = C'.potential) : C = C' ∨ C = C'.reorient (-1) := by
  obtain ⟨F, B, o, _, _, _, _, _, _, h⟩ := C
  obtain ⟨F', B', o', _, _, _, _, _, _, _⟩ := C'
  obtain rfl : F = F' := hF
  obtain rfl : B = B' := hB
  have := Module.finite_of_finrank_pos (h.trans_gt (Nat.succ_pos _))
  rcases o.eq_or_eq_neg o' ((Fintype.card_fin _).trans h.symm) with rfl | rfl
  · exact .inl rfl
  · exact .inr (if_neg (by decide : (-1 : ℤˣ) ≠ 1)).symm

/-- A path of capping operators: the boundary conditions and the equations depend smoothly on the
time and differ only in a bounded part of the half plane, and near each time the same functionals
carry the orientations. -/
structure IsPath (A : ℝ → CappingOperator J c) : Prop where
  contDiff_frame : ContDiff ℝ ∞ fun x : ℝ × ℝ => (A x.1).frame x.2
  contDiffOn_potential :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => (A x.1).potential x.2) (univ ×ˢ upperHalf)
  exists_eq_far : ∃ ρ : ℝ, ∀ t, (∀ s : ℝ, ρ ≤ |s| → (A t).frame s = (A 0).frame s) ∧
    ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → (A t).potential z = (A 0).potential z
  exists_isPositive : ∀ t, ∃ Q, ∀ᶠ t' in 𝓝 t, (A t').IsPositive Q

/-- **Any two capping operators of a chord are joined by capping operators.**  The path ends in the
second operator or in that with the opposite orientation. -/
theorem exists_path (h : HasMorseChords K) (C C' : CappingOperator J c) :
    ∃ A : ℝ → CappingOperator J c, IsPath A ∧ A 0 = C ∧ (A 1 = C' ∨ A 1 = C'.reorient (-1)) := by
  classical
  obtain ⟨Q, hQ⟩ := C.exists_isPositive
  obtain ⟨Q', hQ'⟩ := C'.exists_isPositive
  obtain ⟨Φ, hΦ, hΦb, hΦfar, hΦF⟩ := (hQ.isComparable h hQ').exists_gauge
  obtain ⟨Θ, ρ₀, hΘ, hΘb, hΘfar, hΘ0, hΘ1⟩ := exists_frame_family hΦ hΦb hΦfar
  have hreal (s : ℝ) : (s : ℂ) ∈ upperHalf := (Complex.ofReal_im s).ge
  have hi (z : ℂ) (hz : z ∈ upperHalf) := isInvertible_of_bijective (hΦb z hz)
  -- the second operator in the frame of the first
  obtain ⟨C₁, hF₁, hB₁⟩ := C'.exists_gauge (contDiffOn_frame_inverse hΦ hΦb)
    (fun z hz => (hi z hz).inverse.bijective) hΦfar.inverse (F := C.frame)
    (B := gaugePotential Φ C'.potential) (fun s => ContinuousLinearMap.ext fun v => by
      change C.frame s v = (Φ s).inverse (C'.frame s v)
      exact ((hi _ (hreal s)).inverse_apply_eq.2 (hΦF s v)).symm)
    fun z hz => gaugePotential_congr _ (fun w hw => (hi w hw).inverse_inverse.symm) hz
  obtain ⟨b, hb, hbc, -, hab⟩ := exists_common_change h C C₁ hF₁
  let θ (k : ℕ) (t : ℝ) : ℝ := Real.smoothTransition (4 * t - k)
  have hθ (k : ℕ) : ContDiff ℝ ∞ (θ k) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hθ0 {k : ℕ} {t : ℝ} (h : 4 * t ≤ k) : θ k t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hθ1 {k : ℕ} {t : ℝ} (h : k + 1 ≤ 4 * t) : θ k t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hθI (k : ℕ) (t : ℝ) : θ k t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hθI' (k : ℕ) (t : ℝ) : 1 - θ k t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (hθI k t).2, sub_le_self _ (hθI k t).1⟩
  let P (t : ℝ) (z : ℂ) : Vec →L[ℝ] Vec :=
    C.potential z + θ 0 t • b z + θ 1 t • (C₁.potential z - C.potential z) - θ 2 t • b z
  have hP (t : ℝ) : ∃ C₂ : CappingOperator J c, C₂.frame = C.frame ∧ C₂.potential = P t := by
    rcases le_total t (1 / 4) with h4 | h4
    · obtain ⟨-, -, C₂, h1, h2⟩ := hab _ (hθI 0 t)
      refine ⟨C₂, h1, h2.trans (funext fun z => ?_)⟩
      simp only [P, hθ0 (k := 1) (t := t) (by push_cast; linarith),
        hθ0 (k := 2) (t := t) (by push_cast; linarith)]
      module
    rcases le_total t (1 / 2) with h2 | h2
    · obtain ⟨⟨C₂, h1, h2⟩, -⟩ := hab _ (hθI' 1 t)
      refine ⟨C₂, h1, h2.trans (funext fun z => ?_)⟩
      simp only [P, hθ1 (k := 0) (t := t) (by push_cast; linarith),
        hθ0 (k := 2) (t := t) (by push_cast; linarith)]
      module
    · obtain ⟨-, ⟨C₂, h1, h2⟩, -⟩ := hab _ (hθI' 2 t)
      refine ⟨C₂, h1, h2.trans (funext fun z => ?_)⟩
      simp only [P, hθ1 (k := 0) (t := t) (by push_cast; linarith),
        hθ1 (k := 1) (t := t) (by push_cast; linarith)]
      module
  let Ψ (t : ℝ) (z : ℂ) : Vec →L[ℂ] Vec := Θ (1 - θ 3 t) z
  let B (t : ℝ) (z : ℂ) : Vec →L[ℝ] Vec :=
    if z ∈ upperHalf then gaugePotential (fun z => (Ψ t z).inverse) (P t) z
    else if t ≤ 0 then C.potential z else C'.potential z
  let F (t s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec := ((Ψ t s).restrictScalars ℝ).comp (C.frame s)
  have hΨb (t : ℝ) (z : ℂ) (hz : z ∈ upperHalf) := isInvertible_of_bijective (hΘb (1 - θ 3 t) z hz)
  have hΨ : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => Ψ x.1 x.2) (univ ×ˢ upperHalf) :=
    hΘ.comp (f := fun x : ℝ × ℂ => (1 - θ 3 x.1, x.2)) ((contDiff_const.sub
      ((hθ 3).comp contDiff_fst)).prodMk contDiff_snd).contDiffOn fun x hx => ⟨mem_univ _, hx.2⟩
  have hFs : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 x.2 := by
    have h : ContDiff ℝ ∞ fun x : ℝ × ℝ => Ψ x.1 x.2 :=
      hΨ.comp_contDiff (contDiff_fst.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_snd))
        fun x => ⟨mem_univ _, hreal x.2⟩
    exact ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp h).clm_comp
      (C.contDiff_frame.comp contDiff_snd)
  have hPs : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => P x.1 x.2) (univ ×ˢ upperHalf) := by
    have h1 (C : CappingOperator J c) : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => C.potential x.2)
        (univ ×ˢ upperHalf) :=
      C.contDiffOn_potential.comp contDiff_snd.contDiffOn fun _ h => h.2
    have h2 (k : ℕ) : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => θ k x.1) (univ ×ˢ upperHalf) :=
      ((hθ k).comp contDiff_fst).contDiffOn
    have h3 : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => b x.2) (univ ×ˢ upperHalf) :=
      (hb.comp contDiff_snd).contDiffOn
    exact (((h1 C).add ((h2 0).smul h3)).add ((h2 1).smul ((h1 C₁).sub (h1 C)))).sub
      ((h2 2).smul h3)
  have hBs : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => B x.1 x.2) (univ ×ˢ upperHalf) :=
    (contDiffOn_gaugePotential (Φ := fun t z => (Ψ t z).inverse) (B := P)
      (contDiffOn_frame_inverse hΨ fun x hx => hΘb _ _ hx.2)
      (fun t z hz => (hΨb t z hz).inverse.bijective) hPs).congr fun x hx => if_pos hx.2
  have hA (t : ℝ) : ∃ A : CappingOperator J c, A.frame = F t ∧ A.potential = B t := by
    obtain ⟨C₂, h1, h2⟩ := hP t
    exact C₂.exists_gauge (Φ := Ψ t)
      (hΨ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz => ⟨mem_univ _, hz⟩)
      (hΘb _) ⟨ρ₀, hΘfar _⟩ (fun s => by rw [h1]) fun z hz => by rw [h2]; exact if_pos hz
  have hΨ0 {t : ℝ} (ht : t ≤ 0) {z : ℂ} (hz : z ∈ upperHalf) : Ψ t z = .id ℂ Vec := by
    simp only [Ψ, hθ0 (k := 3) (t := t) (by push_cast; linarith), sub_zero, hΘ1 z hz]
  have hΨ1 : Ψ 1 = Φ := by
    simp only [Ψ, hθ1 (k := 3) (t := 1) (by norm_num), sub_self, hΘ0]
  -- where the frame is not changed
  have hB {t : ℝ} {z : ℂ} (hz : z ∈ upperHalf) (h : ∀ᶠ w in 𝓝[upperHalf] z, Ψ t w = .id ℂ Vec) :
      B t z = P t z :=
    (if_pos hz).trans (gaugePotential_of_eventuallyEq hz (h.mono fun w hw => by
      rw [hw, ContinuousLinearMap.inverse_id]))
  have hfar : ∃ ρ, ∀ t, (∀ s : ℝ, ρ ≤ |s| → F t s = C.frame s) ∧
      ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → B t z = C.potential z := by
    obtain ⟨ρ₁, h1⟩ := hbc.isCompact.isBounded.exists_norm_le
    obtain ⟨ρ₂, -, -, h2⟩ := C.static
    obtain ⟨ρ₃, -, -, h3⟩ := C₁.static
    refine ⟨max (max (ρ₀ + 1) (ρ₁ + 1)) (max ρ₂ ρ₃), fun t => ⟨fun s hs => ?_, fun z hz hρ => ?_⟩⟩
    · simp only [max_le_iff] at hs
      have h4 : Ψ t s = .id ℂ Vec := hΘfar _ s (hreal s) (by
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith)
      simp only [F, h4]
      rfl
    · simp only [max_le_iff] at hρ
      have h4 : b z = 0 := image_eq_zero_of_notMem_tsupport fun h => by linarith [h1 z h]
      have h5 : C₁.potential z = C.potential z := ContinuousLinearMap.ext fun v =>
        (h3 z hz hρ.2.2 v).trans (h2 z hz hρ.2.1 v).symm
      rw [hB hz]
      · simp only [P, h4, h5]
        module
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (continuous_norm.continuousAt.eventually_const_lt (show ρ₀ < ‖z‖ by linarith))]
          with w hw hw'
        exact hΘfar _ w hw hw'.le
  obtain ⟨ρ, hρ⟩ := hfar
  obtain ⟨A, hA0, hAt, hAQ⟩ := exists_orientations h C hFs hBs hρ hA
    (funext fun s => by
      simp only [F, hΨ0 le_rfl (hreal s)]
      rfl) (funext fun z => by
      by_cases hz : z ∈ upperHalf
      · rw [hB hz (eventually_mem_nhdsWithin.mono fun w hw => hΨ0 le_rfl hw)]
        simp only [P, hθ0 (t := 0) (by simp : 4 * (0 : ℝ) ≤ _)]
        module
      · exact (if_neg hz).trans (if_pos le_rfl))
  refine ⟨A, ⟨?_, ?_, ⟨ρ, fun t => ?_⟩, hAQ⟩, hA0, eq_or_eq_reorient ?_ ?_⟩
  · simpa only [(hAt _).1] using hFs
  · simpa only [(hAt _).2] using hBs
  · rw [hA0, (hAt t).1, (hAt t).2]
    exact hρ t
  · rw [(hAt 1).1]
    refine funext fun s => ContinuousLinearMap.ext fun v => ?_
    simp only [F, hΨ1]
    exact (hΦF s v).symm
  · rw [(hAt 1).2]
    funext z
    by_cases hz : z ∈ upperHalf
    · refine (if_pos hz).trans ?_
      have h1 : P 1 = gaugePotential Φ C'.potential := hB₁ ▸ funext fun z => by
        simp only [P, hθ1 (k := 0) (t := 1) (by norm_num), hθ1 (k := 1) (t := 1) (by norm_num),
          hθ1 (k := 2) (t := 1) (by norm_num)]
        module
      rw [h1, hΨ1, ← gaugePotential_comp _ hΦ (contDiffOn_frame_inverse hΦ hΦb) hz (hΦb z hz)]
      exact gaugePotential_of_eventuallyEq hz (eventually_mem_nhdsWithin.mono fun w hw =>
        (hi w hw).self_comp_inverse)
    · exact (if_neg hz).trans (if_neg one_pos.not_ge)

end CappingOperator

end KnotContact

end
