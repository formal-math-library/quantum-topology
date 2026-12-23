/-
Functions of maps to the cotangent bundle that do not see the scale of the covectors converge at the
ends of the maps.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Asymptotics

/-!
# Invariant functions at the ends

A smooth function off the zero section that is invariant under the scaling of covectors tends, along
a map that is asymptotic to a cylinder, to its values on the cylinder, exponentially with all
derivatives.

## Main results

* `KnotContact.IsAsymptoticToCylinder.exists_near`: such a map is near the cylinder up to scaling.
* `KnotContact.isExpDecaying_comp_fderivWithin`: the limits of invariant functions of the value and
  the derivative.
* `KnotContact.isExpDecaying_comp`: the limits of invariant functions of the value.
-/

open Set
open scoped ContDiff
open KnotContact.Compactness (fibreScaling)

noncomputable section

namespace KnotContact

/-- A pair of maps that decay decays. -/
theorem IsExpDecaying.prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {σ R : ℝ} {f : ℂ → E} {g : ℂ → F}
    (hf : IsExpDecaying σ f) (hg : IsExpDecaying σ g)
    (hf' : ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ σ * w.re})
    (hg' : ContDiffOn ℝ ∞ g {w ∈ endStrip | R ≤ σ * w.re}) :
    IsExpDecaying σ fun w => (f w, g w) := by
  intro n
  obtain ⟨δ, hδ, C, N, hC⟩ := hf n
  obtain ⟨δ', hδ', C', N', hC'⟩ := hg n
  refine ⟨min δ δ', lt_min hδ hδ', max |C| |C'|, max (max N N') (max 0 (R + 1)), fun w hw hR => ?_⟩
  simp only [max_le_iff] at hR
  have h (e c : ℝ) (he : min δ δ' ≤ e) (hc : |c| ≤ max |C| |C'|) :
      c * Real.exp (-e * (σ * w.re)) ≤ max |C| |C'| * Real.exp (-min δ δ' * (σ * w.re)) :=
    mul_le_mul ((le_abs_self _).trans hc) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
      ((abs_nonneg _).trans hc)
  rw [iteratedFDerivWithin_prodMk (n := n)
    ((contDiffWithinAt_of_end hf' hw (by linarith)).of_le (by exact_mod_cast le_top))
    ((contDiffWithinAt_of_end hg' hw (by linarith)).of_le (by exact_mod_cast le_top))
    uniqueDiffOn_endStrip hw le_rfl, ContinuousMultilinearMap.opNorm_prod]
  exact max_le ((hC w hw hR.1.1).trans (h δ C (min_le_left _ _) (le_max_left _ _)))
    ((hC' w hw hR.1.2).trans (h δ' C' (min_le_right _ _) (le_max_right _ _)))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ x σ R : ℝ} {u U : ℂ → Phase}

/-- A map that is asymptotic to a cylinder consists, up to scaling, of points near the cylinder. -/
theorem IsAsymptoticToCylinder.exists_near (h : IsAsymptoticToCylinder u x σ U)
    (hU : IsCylinderMap U κ)
    (hu : ContDiffOn ℝ ∞ (fun w => u (x + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re}) :
    ∃ a > 0, ∃ g : ℂ → Phase, IsExpDecaying σ g ∧
      ContDiffOn ℝ ∞ g {w ∈ endStrip | R ≤ σ * w.re} ∧
      (∀ w, u (x + Complex.exp w) =
        scaleFibre (a * Real.exp (κ * w.re)) (nearPoint U a (w.im, g w))) ∧
      ∃ N, ∀ w ∈ endStrip, N ≤ σ * w.re → (nearPoint U a (w.im, g w)).2 ≠ 0 := by
  obtain ⟨a, ha, hg⟩ := h
  refine ⟨a, ha, _, hg, (hu.fst.sub hU.1.fst.contDiffOn).prodMk ((((hU.1.snd.norm ℝ hU.2.1).inv
    fun w => norm_ne_zero_iff.2 (hU.2.1 w)).contDiffOn).smul
      (hu.snd.sub (hU.1.snd.const_smul a).contDiffOn)), fun w => ?_, ?_⟩
  · have h1 := hU.eq_scaleFibre w
    have h2 : ‖(U w).2‖ = Real.exp (κ * w.re) * ‖(U (w.im * Complex.I)).2‖ := by
      rw [h1, scaleFibre, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    have h3 : ‖(U (w.im * Complex.I)).2‖ ≠ 0 := norm_ne_zero_iff.2 (hU.2.1 _)
    refine Prod.ext ?_ ?_
    · have h4 : (U w).1 = (U (w.im * Complex.I)).1 := by rw [h1, scaleFibre]
      simp [scaleFibre, nearPoint, h4]
    · have h4 : (U w).2 = Real.exp (κ * w.re) • (U (w.im * Complex.I)).2 := by
        conv_lhs => rw [h1, scaleFibre]
      change (u (x + Complex.exp w)).2 = (a * Real.exp (κ * w.re)) • ((U (w.im * Complex.I)).2 +
        (‖(U (w.im * Complex.I)).2‖ / a) • ‖(U w).2‖⁻¹ •
          ((u (x + Complex.exp w)).2 - a • (U w).2))
      rw [h2, h4]
      match_scalars <;> field_simp
      ring
  · obtain ⟨N, hN⟩ := hg.exists_norm_lt ha
    refine ⟨N, fun w hw hR h => ?_⟩
    have hn : 0 < ‖(U (w.im * Complex.I)).2‖ := norm_pos_iff.2 (hU.2.1 _)
    have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h)
    have h3 := (norm_snd_le _).trans_lt (hN w hw hR)
    rw [norm_neg, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg ha.le, div_mul_eq_mul_div,
      eq_div_iff ha.ne'] at h2
    exact h3.ne' (mul_left_cancel₀ hn.ne' h2)

/-- **Invariant functions** of the value and the derivative, and of a parameter that decays, tend to
their values on the cylinder. -/
theorem isExpDecaying_comp_fderivWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Phase × (ℂ →L[ℝ] Phase) × E → F}
    (hG : ContDiffOn ℝ ∞ G {q | q.1.2 ≠ 0})
    (hs : ∀ (c : ℝ) (x : Phase) (A : ℂ →L[ℝ] Phase) (e : E), 0 < c → x.2 ≠ 0 →
      G (scaleFibre c x, (fibreScaling c).comp A, e) = G (x, A, e))
    (hU : IsCylinderMap U κ) (hσ : σ = 1 ∨ σ = -1)
    (hu : ContDiffOn ℝ ∞ (fun w => u (x + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    (h : IsAsymptoticToCylinder u x σ U) {e : ℂ → E} (he : IsExpDecaying σ e)
    (hes : ContDiffOn ℝ ∞ e {w ∈ endStrip | R ≤ σ * w.re}) :
    IsExpDecaying σ fun w =>
      G (u (x + Complex.exp w), fderivWithin ℝ (fun w => u (x + Complex.exp w)) endStrip w, e w) -
        G (U (w.im * Complex.I), fderiv ℝ U (w.im * Complex.I), 0) := by
  obtain ⟨a, ha, g, hg, hgs, hv, N, hN⟩ := h.exists_near hU hu
  have hP := contDiff_nearPoint hU a
  let E' := (Phase × (ℂ →L[ℝ] Phase)) × E
  have hfs : ContDiffOn ℝ ∞ (fun w => (g w, fderivWithin ℝ g endStrip w))
      {w ∈ endStrip | R + 1 ≤ σ * w.re} := fun w hw =>
    (((contDiffWithinAt_of_end hgs hw.1 (by linarith [hw.2])).prodMk
      ((contDiffWithinAt_of_end hgs hw.1 (by linarith [hw.2])).fderivWithin_right
        uniqueDiffOn_endStrip (by simp) hw.1))).mono fun _ h => h.1
  have hes' : ContDiffOn ℝ ∞ e {w ∈ endStrip | R + 1 ≤ σ * w.re} :=
    hes.mono fun w hw => ⟨hw.1, by linarith [hw.2]⟩
  have hf := (hg.prodMk_fderivWithin hgs).prodMk he hfs hes'
  let H : ℝ × E' → F := fun q =>
    G (nearPoint U a (q.1, q.2.1.1), nearDeriv U κ a (q.1, q.2.1), q.2.2)
  have h1 : ContDiff ℝ ∞ fun q : ℝ × E' => nearPoint U a (q.1, q.2.1.1) :=
    hP.comp (contDiff_fst.prodMk contDiff_snd.fst.fst)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × E' => nearDeriv U κ a (q.1, q.2.1) :=
    (contDiff_nearDeriv hU a).comp (contDiff_fst.prodMk contDiff_snd.fst)
  let Ω : Set (ℝ × E') := {q | (nearPoint U a (q.1, q.2.1.1)).2 ≠ 0}
  have hΩ : IsOpen Ω := isOpen_ne_fun h1.continuous.snd continuous_const
  have hH : ContDiffOn ℝ ∞ H Ω :=
    hG.comp (h1.prodMk (h2.prodMk contDiff_snd.snd)).contDiffOn fun _ hq => hq
  refine (hf.comp_sub hσ (hfs.prodMk hes') hΩ hH fun θ _ => ?_).congr (R := max (R + 1) N)
    fun w hw hR => ?_
  · change (nearPoint U a (θ, 0)).2 ≠ 0
    rw [nearPoint_zero]
    exact hU.2.1 _
  · have hd : DifferentiableWithinAt ℝ g endStrip w := (contDiffWithinAt_of_end hgs hw
      (by linarith [(le_max_left _ _).trans_lt hR])).differentiableWithinAt (by simp)
    have hd' := hasFDerivWithinAt_near hU hd.hasFDerivWithinAt a a
    rw [← funext hv] at hd'
    rw [hd'.fderivWithin (uniqueDiffOn_endStrip w hw)]
    change _ = G (nearPoint U a (w.im, g w), nearDeriv U κ a (w.im, g w, _), e w) -
      G (nearPoint U a (w.im, 0), nearDeriv U κ a (w.im, 0, 0), 0)
    rw [nearPoint_zero, nearDeriv_zero hU, hv w, hs _ _ _ _ (mul_pos ha (Real.exp_pos _))
      (hN w hw ((le_max_right _ _).trans hR.le))]

/-- **Invariant functions** tend to their values on the cylinder. -/
theorem isExpDecaying_comp {G : Phase → F} (hG : ContDiffOn ℝ ∞ G {x | x.2 ≠ 0})
    (hs : ∀ (c : ℝ) (x : Phase), 0 < c → x.2 ≠ 0 → G (scaleFibre c x) = G x)
    (hU : IsCylinderMap U κ) (hσ : σ = 1 ∨ σ = -1)
    (hu : ContDiffOn ℝ ∞ (fun w => u (x + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    (h : IsAsymptoticToCylinder u x σ U) :
    IsExpDecaying σ fun w => G (u (x + Complex.exp w)) - G (U (w.im * Complex.I)) := by
  refine isExpDecaying_comp_fderivWithin (E := Unit) (G := fun q => G q.1)
    (hG.comp contDiffOn_fst fun _ hq => hq) (fun c x _ _ hc hx => hs c x hc hx) hU hσ hu h
    (e := fun _ => 0) (fun n => ⟨1, one_pos, 0, 0, fun w _ _ => ?_⟩) contDiffOn_const
  rw [iteratedFDerivWithin_fun_zero]
  simp

end KnotContact

end
