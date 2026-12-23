/-
Isotopies of a linear space by bijective maps.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Small displacements, squeezes and the isotopies they give

A smooth family of bijections with injective derivatives is an isotopy.  A displacement with
derivative at most one half gives bijections, and a small displacement near a compact set is cut
off to a small one.  Squeezing the radius by a factor which is cut off far out gives bijections as
long as the radius grows.

## Main results

* `HandleCalculus.Cerf.exists_isotopy_of_bijective`;
* `HandleCalculus.Cerf.bijective_add_smul`, `HandleCalculus.Cerf.exists_cutoff_small`;
* `HandleCalculus.Cerf.bijective_squeeze`.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology RealInnerProductSpace NNReal

namespace HandleCalculus.Cerf

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth family of bijections with injective derivatives is an isotopy, smooth with its
inverse in time and point together. -/
theorem exists_isotopy_of_bijective {F : ℝ × E → E} (hF : ContDiff ℝ ∞ F)
    (hbij : ∀ s, Bijective fun x => F (s, x))
    (hd : ∀ s x, Injective (fderiv ℝ (fun x => F (s, x)) x)) :
    ∃ Φ : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun q : ℝ × E => Φ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × E => (Φ q.1).symm q.2) ∧ ∀ s x, Φ s x = F (s, x) := by
  have hb : Bijective fun q : ℝ × E => (q.1, F q) := by
    refine ⟨fun p q e => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj e
      exact Prod.ext h1 ((hbij q.1).injective (show F (q.1, p.2) = F (q.1, q.2) by
        rw [← h2, ← h1]))
    · obtain ⟨x, hx⟩ := (hbij q.1).surjective q.2
      exact ⟨(q.1, x), Prod.ext rfl hx⟩
  have hdd : ∀ q, Injective (fderiv ℝ (fun q : ℝ × E => (q.1, F q)) q) := fun q => by
    have h := hasFDerivAt_fst.prodMk (hF.differentiable (by simp) q).hasFDerivAt
    rw [h.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hv
    have hv' : v = (0, v.2) := Prod.ext h1 rfl
    have hs : fderiv ℝ (fun x => F (q.1, x)) q.2 =
        (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      ((hF.differentiable (by simp) q).hasFDerivAt.comp q.2
        (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
    have h3 : v.2 = 0 := hd q.1 q.2 (by
      rw [map_zero, hs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← hv']
      exact h2)
    rw [hv', h3, Prod.mk_zero_zero]
  obtain ⟨Θ, hΘ⟩ := exists_diffeomorph_of_bijective (contDiff_fst.prodMk hF) hb hdd
  have hfst : ∀ q, (Θ.symm q).1 = q.1 := fun q => by
    have h := congrArg Prod.fst (congrFun hΘ (Θ.symm q))
    rw [Θ.apply_symm_apply] at h
    exact h.symm
  have hinv : ∀ s x, F (s, (Θ.symm (s, x)).2) = x := fun s x => by
    have h := congrArg Prod.snd (congrFun hΘ (Θ.symm (s, x)))
    rw [Θ.apply_symm_apply] at h
    have e : Θ.symm (s, x) = (s, (Θ.symm (s, x)).2) := Prod.ext (hfst _) rfl
    rw [← e]
    exact h.symm
  let Φ : ℝ → E ≃ₘ[ℝ] E := fun s =>
    { toFun := fun x => F (s, x)
      invFun := fun x => (Θ.symm (s, x)).2
      left_inv := fun x => (hbij s).injective (hinv s _)
      right_inv := hinv s
      contMDiff_toFun := (hF.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun :=
        (contDiff_snd.comp (Θ.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))).contMDiff }
  exact ⟨Φ, hF, contDiff_snd.comp Θ.symm.contDiff, fun s x => rfl⟩

/-- A displacement with derivative at most one half gives bijections with injective
derivatives. -/
theorem bijective_add_smul {G : E → E} (hG : ContDiff ℝ ∞ G) (hd : ∀ x, ‖fderiv ℝ G x‖ ≤ 1 / 2)
    {s : ℝ} (hs : |s| ≤ 1) :
    Bijective (fun x => x + s • G x) ∧
      ∀ x, Injective (fderiv ℝ (fun x => x + s • G x) x) := by
  have hdiff : Differentiable ℝ G := hG.differentiable (by simp)
  have hlip : ∀ x y, ‖s • G x - s • G y‖ ≤ 1 / 2 * ‖x - y‖ := fun x y => by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans
      (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z) (fun z _ => hd z)
        (mem_univ y) (mem_univ x))
  refine ⟨⟨fun x y e => ?_, fun z => ?_⟩, fun x => ?_⟩
  · have h : x - y = -(s • G x - s • G y) := by
      simp only at e
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, e]
      abel
    have h' := congrArg norm h
    rw [norm_neg] at h'
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [hlip x y, norm_nonneg (x - y)]))
  · have hc : ContractingWith (1 / 2) fun x => z - s • G x := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev x y]
      simpa using hlip y x
    exact ⟨hc.fixedPoint _, (sub_eq_iff_eq_add.1 hc.fixedPoint_isFixedPt).symm⟩
  · have h := (hasFDerivAt_id x).add ((hdiff x).hasFDerivAt.const_smul s)
    rw [show fderiv ℝ (fun x => x + s • G x) x = _ from h.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v = -(s • fderiv ℝ G x v) := eq_neg_of_add_eq_zero_left hv
    have h2 : ‖v‖ ≤ 1 / 2 * ‖v‖ := calc
      ‖v‖ = |s| * ‖fderiv ℝ G x v‖ := by
          conv_lhs => rw [hv', norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ G x v‖ := mul_le_of_le_one_left (norm_nonneg _) hs
      _ ≤ 1 / 2 * ‖v‖ := (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg v))
    exact norm_le_zero_iff.1 (by linarith)

/-- A map small near a compact set with its derivative is cut off to a small one, with a factor
which depends on the sets alone. -/
theorem exists_cutoff_small {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (C : ℝ) (K' : Set E), 0 < C ∧ IsCompact K' ∧ K' ⊆ U ∧ K ⊆ interior K' ∧
      ∀ (G : E → E) (ε : ℝ), (∀ x ∈ K', ContDiffAt ℝ ∞ G x) → (∀ x ∈ K', ‖G x‖ ≤ ε) →
        (∀ x ∈ K', ‖fderiv ℝ G x‖ ≤ ε) → 0 ≤ ε →
        ∃ G', ContDiff ℝ ∞ G' ∧ (∀ x ∉ K', G' x = 0) ∧ (∀ᶠ x in 𝓝ˢ K, G' x = G x) ∧
          (∀ x, ‖G' x‖ ≤ ε) ∧ ∀ x, ‖fderiv ℝ G' x‖ ≤ C * ε := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ, hχI, hχ1, C₀, hC₀, hC₀L, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near hK isOpen_interior hKL
  obtain ⟨B, hB⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((HasCompactSupport.intro hC₀ hχ0).fderiv ℝ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨1 + B, L, by linarith, hL, hLU, hKL, fun G ε hG hG0 hG1 hε => ?_⟩
  have hout : ∀ x ∉ C₀, (fun x => χ x • G x) =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hC₀.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [hχ0 y hy, zero_smul]
  have hsub : C₀ ⊆ L := hC₀L.trans interior_subset
  refine ⟨fun x => χ x • G x, contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_,
    hχ1.mono fun x hx => by simp only [hx, one_smul], fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ C₀
    · exact hχ.contDiffAt.smul (hG x (hsub hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (hout x hx)
  · simp only [hχ0 x fun h => hx (hsub h), zero_smul]
  · show ‖χ x • G x‖ ≤ ε
    by_cases hx : x ∈ C₀
    · rw [norm_smul, Real.norm_of_nonneg (hχI x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχI x).2).trans (hG0 x (hsub hx))
    · rw [hχ0 x hx, zero_smul, norm_zero]
      exact hε
  · by_cases hx : x ∈ C₀
    · have hd := (hG x (hsub hx)).differentiableAt (by simp)
      rw [fderiv_fun_smul (hχ.differentiable (by simp) x) hd]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg (hχI x).1,
        add_mul, one_mul]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hχI x).2).trans (hG1 x (hsub hx)))
        (mul_le_mul (hB x) (hG0 x (hsub hx)) (norm_nonneg _) hB0)
    · rw [(hout x hx).fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
      positivity

end

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Squeezing the radius by a factor cut off far out is bijective with injective derivative, if
the squeezed radius grows. -/
theorem bijective_squeeze {χ f : ℝ → ℝ} {σ : Y → ℝ} (hχ : Differentiable ℝ χ) (hχ' : Antitone χ)
    (hχI : ∀ a, χ a ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ᶠ a in atTop, χ a = 0)
    (hf : ∀ a, 0 ≤ a → DifferentiableAt ℝ f a) (hfI : ∀ a, 0 ≤ a → f a ∈ Ioc (0 : ℝ) 1)
    (hf' : ∀ a, 0 ≤ a → 0 < f a + 2 * a * deriv f a) (hσ : Differentiable ℝ σ)
    (hσI : ∀ y, σ y ∈ Icc (0 : ℝ) 1) :
    Bijective (fun p : V × Y =>
        ((1 + σ p.2 * χ (‖p.1‖ ^ 2) * (f (‖p.1‖ ^ 2) - 1)) • p.1, p.2)) ∧
      ∀ p, Injective (fderiv ℝ (fun p : V × Y =>
        ((1 + σ p.2 * χ (‖p.1‖ ^ 2) * (f (‖p.1‖ ^ 2) - 1)) • p.1, p.2)) p) := by
  set h : ℝ → ℝ → ℝ := fun s a => 1 + s * χ a * (f a - 1)
  set h' : ℝ → ℝ → ℝ := fun s a => s * (deriv χ a * (f a - 1) + χ a * deriv f a)
  -- the factor is positive and the radius grows
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, 0 ≤ a → 0 < h s a ∧ 0 < h s a + 2 * a * h' s a :=
    fun s hs a ha => by
      have hk0 : 0 ≤ s * χ a := mul_nonneg hs.1 (hχI a).1
      have hk1 : s * χ a ≤ 1 := mul_le_one₀ hs.2 (hχI a).1 (hχI a).2
      obtain ⟨hf0, hf1⟩ := hfI a ha
      refine ⟨by simp only [h]; nlinarith, ?_⟩
      have hx : 0 ≤ 2 * a * (s * (deriv χ a * (f a - 1))) :=
        mul_nonneg (by linarith) (mul_nonneg hs.1
          (mul_nonneg_of_nonpos_of_nonpos hχ'.deriv_nonpos (by linarith)))
      have hy : 0 < (1 - s * χ a) + s * χ a * (f a + 2 * a * deriv f a) := by
        rcases hk1.eq_or_lt with he | hlt
        · rw [he, sub_self, zero_add, one_mul]; exact hf' a ha
        · linarith [mul_nonneg hk0 (hf' a ha).le]
      have e : h s a + 2 * a * h' s a = ((1 - s * χ a) + s * χ a * (f a + 2 * a * deriv f a)) +
          2 * a * (s * (deriv χ a * (f a - 1))) := by simp only [h, h']; ring
      rw [e]
      linarith
  have hh : ∀ s a, 0 ≤ a → HasDerivAt (h s) (h' s a) a := fun s a ha => by
    have := (((hχ a).hasDerivAt.const_mul s).mul ((hf a ha).hasDerivAt.sub_const 1)).const_add 1
    exact this.congr_deriv (by simp only [h']; ring)
  have hmono : ∀ s ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun r => r * h s (r ^ 2)) (Ici 0) :=
    fun s hs => by
      have hd : ∀ r : ℝ, HasDerivAt (fun r => r * h s (r ^ 2))
          (h s (r ^ 2) + 2 * r ^ 2 * h' s (r ^ 2)) r := fun r => by
        have h1 : HasDerivAt (fun r => h s (r ^ 2)) (h' s (r ^ 2) * (2 * r)) r := by
          have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
          exact HasDerivAt.comp (h := fun r : ℝ => r ^ 2) r (hh s (r ^ 2) (sq_nonneg r)) hp
        exact ((hasDerivAt_id' r).mul h1).congr_deriv (by ring)
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun r _ => (hd r).continuousAt.continuousWithinAt) fun r _ => ?_
      rw [(hd r).deriv]
      exact (hpos s hs _ (sq_nonneg r)).2
  refine ⟨⟨fun p q e => ?_, fun q => ?_⟩, fun p => ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e2] at e1
    have hp := (hpos _ (hσI q.2) _ (sq_nonneg ‖p.1‖)).1
    have hq := (hpos _ (hσI q.2) _ (sq_nonneg ‖q.1‖)).1
    have hn := congrArg norm e1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] at hn
    have hr := (hmono _ (hσI q.2)).injOn (norm_nonneg p.1) (norm_nonneg q.1)
      (show ‖p.1‖ * h (σ q.2) (‖p.1‖ ^ 2) = ‖q.1‖ * h (σ q.2) (‖q.1‖ ^ 2) by
        rw [mul_comm, hn, mul_comm])
    simp only [show ‖p.1‖ = ‖q.1‖ from hr] at e1
    exact Prod.ext (smul_right_injective V hq.ne' e1) e2
  · rcases eq_or_ne q.1 0 with h0 | h0
    · exact ⟨(0, q.2), Prod.ext (by simp [h0]) rfl⟩
    obtain ⟨R, hR⟩ := eventually_atTop.1 hχ0
    set s := σ q.2
    have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h0
    set B := max ‖q.1‖ (max R 1)
    have hB1 : 1 ≤ B := (le_max_right R 1).trans (le_max_right _ _)
    have hBR : R ≤ B ^ 2 :=
      ((le_max_left R 1).trans (le_max_right _ _)).trans (by nlinarith)
    have hBh : B * h s (B ^ 2) = B := by simp [h, hR _ hBR]
    have hcont : ContinuousOn (fun r => r * h s (r ^ 2)) (Icc 0 B) := fun r _ =>
      (continuousAt_id.mul ((hh s _ (sq_nonneg r)).continuousAt.comp' (f := fun r : ℝ => r ^ 2)
        (continuous_pow 2).continuousAt)).continuousWithinAt
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by linarith) hcont
      (show ‖q.1‖ ∈ Icc ((0 : ℝ) * h s ((0 : ℝ) ^ 2)) (B * h s (B ^ 2)) by
        rw [hBh, zero_mul]; exact ⟨norm_nonneg _, le_max_left _ _⟩)
    simp only at hr
    refine ⟨((r / ‖q.1‖) • q.1, q.2), Prod.ext ?_ rfl⟩
    have hnorm : ‖(r / ‖q.1‖) • q.1‖ ^ 2 = r ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ hn.ne', sq_abs]
    show (h s (‖(r / ‖q.1‖) • q.1‖ ^ 2)) • (r / ‖q.1‖) • q.1 = q.1
    rw [hnorm, smul_smul, mul_div_assoc', mul_comm, hr, div_self hn.ne', one_smul]
  · obtain ⟨x, y⟩ := p
    set s := σ y
    have ha : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    set F : V × Y → V × Y := fun p =>
      ((1 + σ p.2 * χ (‖p.1‖ ^ 2) * (f (‖p.1‖ ^ 2) - 1)) • p.1, p.2)
    have hsq : HasFDerivAt (fun p : V × Y => ‖p.1‖ ^ 2)
        (((2 : ℕ) • innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ V Y)) (x, y) :=
      HasFDerivAt.comp (f := Prod.fst) (x, y) (hasStrictFDerivAt_norm_sq x).hasFDerivAt
        hasFDerivAt_fst
    have hslice : HasFDerivAt (fun v : V => h s (‖v‖ ^ 2) • v)
        (h s (‖x‖ ^ 2) • ContinuousLinearMap.id ℝ V +
          (h' s (‖x‖ ^ 2) • ((2 : ℕ) • innerSL ℝ x)).smulRight x) x :=
      (HasDerivAt.comp_hasFDerivAt (h₂ := h s) (f := fun v : V => ‖v‖ ^ 2) x (hh s _ ha)
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt).smul (hasFDerivAt_id x)
    have hFd : DifferentiableAt ℝ F (x, y) := by
      have h1 : DifferentiableAt ℝ (fun p : V × Y => χ (‖p.1‖ ^ 2)) (x, y) :=
        (hχ _).comp (x, y) hsq.differentiableAt
      have h2 : DifferentiableAt ℝ (fun p : V × Y => f (‖p.1‖ ^ 2)) (x, y) :=
        DifferentiableAt.comp (g := f) (x, y) (hf _ ha) hsq.differentiableAt
      exact (((((hσ y).comp (x, y) differentiableAt_snd).mul h1).mul
        (h2.sub_const 1)).const_add 1 |>.smul differentiableAt_fst).prodMk differentiableAt_snd
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hsnd : v.2 = 0 := by
      have h1 := (hasFDerivAt_snd (𝕜 := ℝ)).comp (x, y) hFd.hasFDerivAt
      have h2 := h1.unique (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := Y) (p := (x, y)))
      simpa [hv] using (DFunLike.congr_fun h2 v).symm
    have h1 : (fderiv ℝ F (x, y)) (v.1, 0) = ((h s (‖x‖ ^ 2) • ContinuousLinearMap.id ℝ V +
        (h' s (‖x‖ ^ 2) • ((2 : ℕ) • innerSL ℝ x)).smulRight x) v.1, 0) :=
      DFunLike.congr_fun ((HasFDerivAt.comp (g := F) (f := fun v : V => (v, y)) x hFd.hasFDerivAt
        (hasFDerivAt_prodMk_left x y)).unique
        (show HasFDerivAt (F ∘ fun v : V => (v, y)) _ x from
          hslice.prodMk (hasFDerivAt_const y x))) v.1
    rw [show ((v.1, 0) : V × Y) = v from Prod.ext rfl hsnd.symm, hv] at h1
    have h2 : h s (‖x‖ ^ 2) • v.1 + (h' s (‖x‖ ^ 2) * (2 * ⟪x, v.1⟫)) • x = 0 := by
      simpa [two_mul] using (Prod.mk.inj h1).1.symm
    obtain ⟨hp1, hp2⟩ := hpos s (hσI y) _ ha
    have hi := congrArg (fun w => ⟪x, w⟫) h2
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at hi
    have h0 : ⟪x, v.1⟫ = 0 :=
      (mul_eq_zero.1 (show (h s (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 * h' s (‖x‖ ^ 2)) * ⟪x, v.1⟫ = 0 by
        linear_combination hi)).resolve_left hp2.ne'
    rw [h0, mul_zero, mul_zero, zero_smul, add_zero, smul_eq_zero, or_iff_right hp1.ne'] at h2
    exact Prod.ext h2 hsnd

end HandleCalculus.Cerf

end
