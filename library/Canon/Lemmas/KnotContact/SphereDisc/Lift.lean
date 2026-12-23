/-
The heights over a disc in the cotangent bundle of the sphere.
-/
import Canon.Lemmas.KnotContact.SphereDisc.Disc
import Canon.Lemmas.KnotContact.SphereDisc.Height
import Canon.Lemmas.KnotContact.SphereDisc.Sheet
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LineRate

/-!
# Heights over a disc

The points of the symplectisation over a point of the cotangent bundle of the sphere are given by a
complex number, the height.  For a disc there the points over it are a disc of the symplectisation
if the heights solve an equation, whose boundary values are given by the lift of the boundary.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
open Complex (I)

noncomputable section

namespace KnotContact

open Compactness

private theorem contDiffAt_halfLog {z : ℂ} (hz : 0 ≤ z.im) (h0 : z ≠ 0) :
    ContDiffAt ℝ ∞ halfLog z :=
  (((Complex.contDiffAt_log (mem_slitPlane hz h0)).comp z
    (contDiffAt_const.mul contDiffAt_id)).add contDiffAt_const).restrict_scalars ℝ

private theorem halfLog_im {z : ℂ} (hz : 0 ≤ z.im) (h0 : z ≠ 0) : (halfLog z).im = z.arg := by
  have h1 := halfLog_exp (w := Complex.log z)
    (by rwa [Complex.log_im, Complex.arg_nonneg_iff])
    ((Complex.log_im z).trans_le (Complex.arg_le_pi z))
  rw [Complex.exp_log h0] at h1
  rw [h1, Complex.log_im]

variable {k : ℕ} {x : Fin k → ℝ} {e : Option (Fin k)} {p : ℝ → Prop}

/-- The boundary points on the right of an end. -/
theorem eventually_right (h : ∀ᶠ s in e.elim atTop fun i => 𝓝[>] (x i), p s) :
    ∀ᶠ z in endNhds x e, z.im = 0 → (e.elim 0 x : ℝ) < z.re → p z.re := by
  cases e with
  | none =>
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop N] with z hz h0 hr
    have h1 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)] at hz
    exact hN _ hz
  | some i =>
    have h1 : Tendsto Complex.re (𝓝 (x i : ℂ)) (𝓝 (x i)) := Complex.continuous_re.continuousAt
    exact (h1.eventually (eventually_nhdsWithin_iff.1 h)).mono fun z hz _ hr => hz hr

/-- The boundary points on the left of an end. -/
theorem eventually_left (h : ∀ᶠ s in e.elim atBot fun i => 𝓝[<] (x i), p s) :
    ∀ᶠ z in endNhds x e, z.im = 0 → z.re < (e.elim 0 x : ℝ) → p z.re := by
  cases e with
  | none =>
    obtain ⟨N, hN⟩ := eventually_atBot.1 h
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (-N)] with z hz h0 hr
    have h1 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
    rw [h1, Complex.norm_real, Real.norm_of_nonpos (le_of_lt hr)] at hz
    exact hN _ (neg_le_neg_iff.1 hz)
  | some i =>
    have h1 : Tendsto Complex.re (𝓝 (x i : ℂ)) (𝓝 (x i)) := Complex.continuous_re.continuousAt
    exact (h1.eventually (eventually_nhdsWithin_iff.1 h)).mono fun z hz _ hr => hz hr

namespace IsSphereDisc

variable {Λ : Set Phase} {j : Phase → Phase →L[ℝ] Phase} {u : ℂ → Phase} {lift : ℝ → Phase}
  {b : Option (Fin k) → Phase} {ℓ : Option (Fin k) → ℝ} (D : IsSphereDisc Λ j x u lift b ℓ)
  {B₀ : Phase → (Fin 3 → ℝ) →L[ℝ] Phase} (hΛ : IsConormalFrame B₀ Λ)

include D hΛ

/-- The levels of the boundary values are smooth. -/
theorem contDiffAt_level_lift {s : ℝ} (hs : ∀ i, s ≠ x i) :
    ContDiffAt ℝ ∞ (fun s => level (lift s)) s := by
  obtain ⟨B, hB, hBl⟩ := hΛ.exists_sheetLevel (D.lift_mem s hs)
  have h1 : ∀ᶠ t in 𝓝 s, ∀ i, t ≠ x i := eventually_all.2 fun i =>
    isOpen_ne.mem_nhds (hs i)
  have h2 : Tendsto lift (𝓝 s) (𝓝[Λ] lift s) :=
    tendsto_nhdsWithin_iff.2 ⟨D.continuousAt_lift s hs, h1.mono D.lift_mem⟩
  have h3 : (fun t => level (lift t)) =ᶠ[𝓝 s] fun t : ℝ => B (u t) := by
    filter_upwards [h1, h2.eventually hBl] with t ht ht'
    rw [← D.orientedLine_lift t ht, ht']
  have h4 : ContDiffOn ℝ ∞ (fun t : ℝ => u t) {t | ∀ i, t ≠ x i} :=
    D.contDiffOn.comp Complex.ofRealCLM.contDiff.contDiffOn fun t ht =>
      ⟨by simp, fun i h => ht i (Complex.ofReal_injective h)⟩
  have h5 := hB.self_of_nhds
  rw [D.orientedLine_lift s hs] at h5
  exact (h5.comp s (h4.contDiffAt h1)).congr_of_eventuallyEq h3

/-- **The heights near an end**. -/
theorem exists_germ (e : Option (Fin k)) : ∃ E : ℂ → ℂ,
    (∀ᶠ z in endNhds x e, z ∈ puncturedHalf x →
      ContDiffWithinAt ℝ ∞ E upperHalf z ∧ (z.im = 0 → (E z).im = level (lift z.re))) ∧
    IsExpDecaying (endSign e) fun w => E (endPoint x e w) -
      ((ℓ e / Real.pi : ℝ) * w + level (b e) * I) := by
  have hd := D.decay e
  set c := b e
  set a : ℝ := e.elim 0 x
  have hc : c ∈ Λ := D.start_mem e
  have hc' : reebFlow (ℓ e) c ∈ Λ := D.finish_mem e
  have hn : ‖c.2‖ = 1 := hΛ.norm_snd hc
  have hf : orientedLine (reebFlow (ℓ e) c) = orientedLine c := orientedLine_reebFlow hn _
  obtain ⟨B, hB, hBl⟩ := hΛ.exists_sheetLevel hc
  obtain ⟨B', hB', hBl'⟩ := hΛ.exists_sheetLevel hc'
  have hB₀ := hBl.self_of_nhdsWithin hc
  have hB₀' := hBl'.self_of_nhdsWithin hc'
  rw [hf, level_reebFlow hn] at hB₀'
  rw [hf] at hB'
  obtain ⟨W, hW, hWo, hW0⟩ := eventually_nhds_iff.1 (hB.and hB')
  let G : ℝ × Phase → ℂ := fun q => ((1 - q.1 / Real.pi) * B (orientedLine c + q.2) +
    q.1 / Real.pi * B' (orientedLine c + q.2) : ℝ) * I
  have hG {q : ℝ × Phase} (hq : orientedLine c + q.2 ∈ W) : ContDiffAt ℝ ∞ G q := by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Phase => orientedLine c + q.2) q :=
      (contDiff_const.add contDiff_snd).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × Phase => q.1 / Real.pi) q :=
      (contDiff_fst.div_const _).contDiffAt
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q (((contDiffAt_const.sub h2).mul
      ((hW _ hq).1.comp q h1)).add (h2.mul ((hW _ hq).2.comp q h1)))).mul contDiffAt_const
  refine ⟨fun z => ((ℓ e / Real.pi : ℝ) * (halfLog (z - a)).re : ℝ) +
    G ((halfLog (z - a)).im, u z - orientedLine c), ?_, ?_⟩
  · have hu : ∀ᶠ z in endNhds x e, z ∈ puncturedHalf x → u z ∈ W := by
      obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hWo _ hW0
      obtain ⟨R, hR⟩ := hd.exists_norm_lt hr
      exact eventually_endNhds fun w hw hwR => hrW (mem_ball_iff_norm.2 (hR w hw hwR))
    have ha : ∀ᶠ z in endNhds x e, z ∈ puncturedHalf x → z - a ≠ 0 :=
      eventually_endNhds (R := 0) fun w _ _ => by
        rw [show endPoint x e w - a = _ from add_sub_cancel_left _ _]
        exact Complex.exp_ne_zero w
    filter_upwards [hu, ha,
      eventually_right ((D.lift_right e).eventually (eventually_nhdsWithin_iff.1 hBl)),
      eventually_left ((D.lift_left e).eventually (eventually_nhdsWithin_iff.1 hBl'))]
      with z hzW hz0 hzr hzl hz
    have hz0 := hz0 hz
    have hzi : 0 ≤ (z - a).im := by simpa using hz.1
    refine ⟨?_, fun h0 => ?_⟩
    · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => halfLog (z - a)) z :=
        (contDiffAt_halfLog hzi hz0).comp z (contDiffAt_id.sub contDiffAt_const)
      have h2 := ((D.contDiffOn z hz).mono_of_mem_nhdsWithin
        (puncturedHalf_mem_nhdsWithin hz)).sub (contDiffWithinAt_const (c := orientedLine c))
      have h3 : ContDiffAt ℝ ∞ G ((halfLog (z - a)).im, u z - orientedLine c) :=
        hG (by rw [add_sub_cancel]; exact hzW hz)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.mul
        (Complex.reCLM.contDiff.contDiffAt.comp z h1))).contDiffWithinAt.add
          (ContDiffAt.comp_contDiffWithinAt (g := G) z h3
            ((Complex.imCLM.contDiff.contDiffAt.comp z h1).contDiffWithinAt.prodMk h2))
    · have h1 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
      have h2 (i) : z.re ≠ x i := fun h => hz.2 i (by rw [← h, ← h1])
      have h3 : z - a = (z.re - a : ℝ) := by rw [Complex.ofReal_sub, ← h1]
      have h4 := D.orientedLine_lift _ h2
      rw [← h1] at h4
      have h5 := D.lift_mem _ h2
      rw [Complex.add_im, Complex.ofReal_im, zero_add, halfLog_im hzi hz0, h3]
      simp only [G, Complex.im_ofReal_mul, Complex.I_im, mul_one, add_sub_cancel]
      rcases lt_or_gt_of_ne (show z.re ≠ a from fun h => hz0 (by rw [h3, h]; simp)) with h | h
      · rw [Complex.arg_ofReal_of_neg (sub_neg.2 h), ← hzl h0 h h5, h4,
          div_self Real.pi_ne_zero]
        ring
      · rw [Complex.arg_ofReal_of_nonneg (sub_pos.2 h).le, ← hzr h0 h h5, h4, zero_div]
        ring
  · obtain ⟨R, hR⟩ := exists_contDiffOn_comp_endPoint D.contDiffOn e
    refine (hd.comp_sub (endSign_eq e) (hR.sub contDiffOn_const)
      (hWo.preimage (continuous_const.add continuous_snd)) (fun q hq => (hG hq).contDiffWithinAt)
        fun θ _ => ?_).congr (R := 0) fun w hw _ => ?_
    · show orientedLine c + 0 ∈ W
      rwa [add_zero]
    · have h1 : endPoint x e w - a = Complex.exp w := add_sub_cancel_left _ _
      have h2 : G (w.im, 0) = (level c + ℓ e / Real.pi * w.im : ℝ) * I := by
        simp only [G, add_zero, hB₀, hB₀']
        congr 2
        ring
      beta_reduce
      rw [h1, halfLog_exp hw.1 hw.2, h2]
      push_cast
      linear_combination (ℓ e / Real.pi : ℂ) * Complex.re_add_im w

/-- **The heights** over a disc. -/
theorem exists_height : ∃ H : ℂ → ℂ, ContDiffOn ℝ ∞ H (puncturedHalf x) ∧
    (∀ s : ℝ, (∀ i, s ≠ x i) → (H s).im = level (lift s)) ∧
    (∀ z ∈ puncturedHalf x,
      fderivWithin ℝ H upperHalf z 1 + I * fderivWithin ℝ H upperHalf z I =
        -I * (⟪(u z).2, (fderivWithin ℝ u upperHalf z 1).1⟫ +
          I * ⟪(u z).2, (fderivWithin ℝ u upperHalf z I).1⟫)) ∧
    ∀ e, ∃ ρ : ℝ, IsExpDecaying (endSign e) fun w => H (endPoint x e w) -
      ((ℓ e / Real.pi : ℝ) * w + level (b e) * I + ρ) := by
  choose E hE hEd using D.exists_germ hΛ
  have hu := D.contDiffOn
  have hi (ζ : ℂ) : ContDiffOn ℝ ∞ (fun z =>
      ((⟪(u z).2, (fderivWithin ℝ u upperHalf z ζ).1⟫ : ℝ) : ℂ))
        (puncturedHalf x) := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (hu.snd.inner ℝ ((contDiffOn_fderivWithin hu).clm_apply contDiffOn_const).fst)
  refine KnotContact.exists_height D.strictMono.injective
    (contDiffOn_const.mul ((hi 1).add (contDiffOn_const.mul (hi I)))) (fun e => ?_)
      (fun s hs => D.contDiffAt_level_lift hΛ hs) hE hEd
  obtain ⟨R, hR⟩ := exists_contDiffOn_comp_endPoint hu e
  obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint x e
  have hs := hR.sub (contDiffOn_const (c := orientedLine (b e)))
  let G : ℝ × Phase × (ℂ →L[ℝ] Phase) → ℂ := fun q =>
    -I * (⟪(orientedLine (b e) + q.2.1).2, (q.2.2 1).1⟫ +
      I * ⟪(orientedLine (b e) + q.2.1).2, (q.2.2 I).1⟫)
  have hG : ContDiff ℝ ∞ G := by
    have h1 (ζ : ℂ) : ContDiff ℝ ∞ fun q : ℝ × Phase × (ℂ →L[ℝ] Phase) =>
        ((⟪(orientedLine (b e) + q.2.1).2, (q.2.2 ζ).1⟫ : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.add contDiff_snd.fst).snd.inner ℝ
        (contDiff_snd.snd.clm_apply contDiff_const).fst)
    exact contDiff_const.mul ((h1 1).add (contDiff_const.mul (h1 I)))
  refine (((D.decay e).prodMk_fderivWithin hs).comp_sub (endSign_eq e) (R := R + 1) ?_ isOpen_univ
    hG.contDiffOn fun _ _ => mem_univ _).congr (R := max R R') fun w hw hw' => ?_
  · exact fun w hw => ((contDiffWithinAt_of_end hs hw.1 ((lt_add_one R).trans_le hw.2)).prodMk
      ((contDiffWithinAt_of_end hs hw.1 ((lt_add_one R).trans_le hw.2)).fderivWithin_right
        uniqueDiffOn_endStrip (by simp) hw.1)).mono fun _ h => h.1
  · have h1 := conj_exp_mul_fderivWithin hu (Complex.ofRealCLM.comp ((innerSL ℝ
      (u (endPoint x e w)).2).comp (.fst ℝ Space Space))) hw
        (hR' ⟨hw, (le_max_right _ _).trans_lt hw'⟩)
    have h2 : G (w.im, 0) = 0 := by simp [G]
    have h3 : fderivWithin ℝ (fun w => u (endPoint x e w) -
        orientedLine (b e)) endStrip w =
          fderivWithin ℝ (fun w => u (endPoint x e w)) endStrip w :=
      fderivWithin_sub_const _
    rw [h2, sub_zero, mul_left_comm]
    refine (congrArg (-I * ·) h1).trans ?_
    simp only [G, add_sub_cancel, h3]
    rfl

end IsSphereDisc

end KnotContact

end
