/-
A family of regular zero sets which cross finitely many levels transversally is carried along by
an isotopy keeping those levels.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.HorizontalIsotopy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Isotopies keeping finitely many levels

The gradient, with its vertical part faded out at the levels, carries the zero sets along. Its
flow takes each level to itself, since the height above a level solves a linear equation.

## Main result

* `HandleCalculus.Gamma4.exists_levels_isotopy`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace HandleCalculus.Gamma4

/-- A solution of a homogeneous linear equation of first order vanishes everywhere or nowhere. -/
theorem eq_zero_iff_of_hasDerivAt_mul {u S : ℝ → ℝ} (hS : Continuous S)
    (hu : ∀ s, HasDerivAt u (S s * u s) s) (r s : ℝ) : u r = 0 ↔ u s = 0 := by
  set I : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, S y
  have hI : ∀ x, HasDerivAt I (S x) x := fun x => hS.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have hd : ∀ x, HasDerivAt (fun x => u x * Real.exp (-I x)) 0 x := fun x =>
    ((hu x).fun_mul (hI x).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hc : u r * Real.exp (-I r) = u s * Real.exp (-I s) :=
    is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) r s
  constructor <;> intro h
  · rw [h, zero_mul] at hc
    exact (mul_eq_zero.1 hc.symm).resolve_right (Real.exp_pos _).ne'
  · rw [h, zero_mul] at hc
    exact (mul_eq_zero.1 hc).resolve_right (Real.exp_pos _).ne'

/-- **Regular families transversal to levels are carried along keeping the levels.** -/
theorem exists_levels_isotopy {Ψ : ℝ × (ℂ × ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (A : Finset ℝ)
    {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hout : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, Ψ (s, p) = 0 → p ∈ K)
    (hlev : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, Ψ (s, p) = 0 → p.2 ∈ A →
      ∃ a : ℂ, fderiv ℝ Ψ (s, p) (0, (a, 0)) ≠ 0)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, Ψ (s, p) = 0 →
      ∃ v : ℂ × ℝ, fderiv ℝ Ψ (s, p) (0, v) ≠ 0) :
    ∃ θ θi : ℝ → ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => θ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => θi q.1 q.2) ∧ (∀ s p, θi s (θ s p) = p) ∧
      (∀ s p, θ s (θi s p) = p) ∧ (∀ p, θ 0 p = p) ∧
      (∀ s p, ∀ a ∈ A, ((θ s p).2 = a ↔ p.2 = a) ∧ ((θ s p).2 < a ↔ p.2 < a)) ∧
      (∃ L, IsCompact L ∧ ∀ s, ∀ p ∉ L, θ s p = p) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ p,
        (Ψ (0, p) = 0 ↔ Ψ (s, θ s p) = 0) ∧ (Ψ (0, p) < 0 ↔ Ψ (s, θ s p) < 0) := by
  set d := fderiv ℝ Ψ
  have hd : ContDiff ℝ ∞ d := hΨ.fderiv_right (by simp)
  have hd1 : ∀ v, ContDiff ℝ ∞ fun q => d q v := fun v => hd.clm_apply contDiff_const
  let μ : ℝ → ℝ := fun z => (∏ a ∈ A, (z - a)) ^ 2
  have hμ : ContDiff ℝ ∞ μ :=
    (contDiff_prod fun a _ => contDiff_id.sub contDiff_const).pow 2
  have hμ0 : ∀ z, μ z = 0 → z ∈ A := fun z hz => by
    obtain ⟨a, ha, hza⟩ := Finset.prod_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 hz)
    rwa [sub_eq_zero.1 hza]
  let P3 : ℝ × (ℂ × ℝ) → ℝ := fun q => d q (0, (0, 1))
  let den : ℝ × (ℂ × ℝ) → ℝ := fun q => horizSq Ψ q + μ q.2.2 * P3 q ^ 2
  have hden : ContDiff ℝ ∞ den := (((hd1 _).pow 2).add ((hd1 _).pow 2)).add
    ((hμ.comp (contDiff_snd.comp contDiff_snd)).mul ((hd1 _).pow 2))
  set W₁ : Set (ℝ × (ℂ × ℝ)) := {q | den q ≠ 0}
  have hW₁ : IsOpen W₁ := isOpen_ne_fun hden.continuous continuous_const
  set Z : Set (ℝ × (ℂ × ℝ)) := (Icc (0 : ℝ) 1 ×ˢ K) ∩ {q | Ψ q = 0}
  have hZ : IsCompact Z := (isCompact_Icc.prod hK).inter_right
    (isClosed_eq hΨ.continuous continuous_const)
  have hZW : Z ⊆ W₁ := by
    rintro ⟨s, p⟩ ⟨⟨hs, -⟩, h0⟩ hd0
    have h1 : horizSq Ψ (s, p) = 0 ∧ μ p.2 * P3 (s, p) ^ 2 = 0 := by
      simp only [den, horizSq] at hd0 ⊢
      have hm : 0 ≤ μ p.2 * P3 (s, p) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      constructor <;> nlinarith [sq_nonneg (horizPartial Ψ (s, p)),
        sq_nonneg (horizPartial' Ψ (s, p))]
    have hh : d (s, p) (0, (1, 0)) = 0 ∧ d (s, p) (0, (Complex.I, 0)) = 0 := by
      have h2 : horizPartial Ψ (s, p) ^ 2 + horizPartial' Ψ (s, p) ^ 2 = 0 := h1.1
      constructor
      · change horizPartial Ψ (s, p) = 0
        nlinarith [sq_nonneg (horizPartial' Ψ (s, p)), sq_nonneg (horizPartial Ψ (s, p))]
      · change horizPartial' Ψ (s, p) = 0
        nlinarith [sq_nonneg (horizPartial' Ψ (s, p)), sq_nonneg (horizPartial Ψ (s, p))]
    have hhor : ∀ a : ℂ, d (s, p) (0, (a, 0)) = 0 := fun a => by
      rw [show ((0 : ℝ), ((a, 0) : ℂ × ℝ)) = a.re • ((0 : ℝ), ((1 : ℂ), (0 : ℝ))) +
        a.im • ((0 : ℝ), (Complex.I, (0 : ℝ))) by simp, map_add, map_smul, map_smul, hh.1, hh.2]
      simp
    rcases mul_eq_zero.1 h1.2 with h | h
    · obtain ⟨a, ha⟩ := hlev s hs p h0 (hμ0 _ h)
      exact ha (hhor a)
    · obtain ⟨v, hv⟩ := hreg s hs p h0
      refine hv ?_
      rw [show ((0 : ℝ), v) = ((0 : ℝ), ((v.1, 0) : ℂ × ℝ)) +
        v.2 • ((0 : ℝ), ((0 : ℂ), (1 : ℝ))) by ext <;> simp, map_add, map_smul, hhor,
        show d (s, p) (0, (0, 1)) = 0 from (pow_eq_zero_iff two_ne_zero).1 h]
      simp
  obtain ⟨η, hη, -, hη1, C, hC, hCW, hη0⟩ := Manifold.exists_contDiff_eq_one_near hZ hW₁ hZW
  let κ : ℝ × (ℂ × ℝ) → ℝ := fun q => -(η q * timePartial Ψ q / den q)
  let w : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun q => κ q • (horizPartial Ψ q • ((1, 0) : ℂ × ℝ) +
    horizPartial' Ψ q • (Complex.I, 0) + (μ q.2.2 * P3 q) • ((0 : ℂ), (1 : ℝ)))
  have hκ : ContDiff ℝ ∞ κ := by
    refine (contDiff_iff_contDiffAt.2 fun q => ?_).neg
    by_cases hq : den q = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hCW h hq] with r hr
      simp [hη0 r hr]
    · exact ((hη.mul (hd1 _)).contDiffAt).div hden.contDiffAt hq
  have hw : ContDiff ℝ ∞ w := hκ.smul ((((hd1 _).smul contDiff_const).add
    ((hd1 _).smul contDiff_const)).add
      (((hμ.comp (contDiff_snd.comp contDiff_snd)).mul (hd1 _)).smul contDiff_const))
  have hwc : HasCompactSupport w := HasCompactSupport.intro hC fun q hq => by
    simp [w, κ, hη0 q hq]
  obtain ⟨θ, θi, hθ, hθi, hl, hr, h0, hvel, -, hfix, hsign⟩ := exists_isotopy_keeping_sign hw hwc
  refine ⟨θ, θi, hθ, hθi, hl, hr, h0, fun s p a ha => ?_, ⟨Prod.snd '' C,
    hC.image continuous_snd, fun s p hp => hfix p (fun u => by
      simp [w, κ, hη0 (u, p) fun h => hp ⟨_, h, rfl⟩]) s⟩, fun s hs p => ?_⟩
  · set R : ℝ × (ℂ × ℝ) → ℝ := fun q =>
      κ q * P3 q * ((q.2.2 - a) * (∏ b ∈ A.erase a, (q.2.2 - b)) ^ 2)
    have hRw : ∀ q, (w q).2 = R q * (q.2.2 - a) := fun q => by
      have e : μ q.2.2 = ((q.2.2 - a) * ∏ b ∈ A.erase a, (q.2.2 - b)) ^ 2 :=
        congrArg (· ^ 2) (Finset.mul_prod_erase A (fun b => q.2.2 - b) ha).symm
      simp only [w, R, e, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      ring
    have hθc : Continuous fun u => (u, θ u p) :=
      continuous_id.prodMk (hθ.continuous.comp (continuous_id.prodMk continuous_const))
    have hz : Continuous fun q : ℝ × (ℂ × ℝ) => q.2.2 := continuous_snd.comp continuous_snd
    have hRc : Continuous fun u => R (u, θ u p) :=
      Continuous.comp (g := R) ((hκ.continuous.mul (hd1 _).continuous).mul
        ((hz.sub continuous_const).mul
          ((continuous_finsetProd _ fun b _ => hz.sub continuous_const).pow 2))) hθc
    have hu : ∀ u, HasDerivAt (fun u => (θ u p).2 - a)
        (R (u, θ u p) * ((θ u p).2 - a)) u := fun u => by
      simpa [comp_def, hRw] using ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt u
        (hvel u p)).sub_const a
    have hiff : ∀ u, (θ u p).2 = a ↔ p.2 = a := fun u => by
      have := eq_zero_iff_of_hasDerivAt_mul hRc hu u 0
      rwa [h0, sub_eq_zero, sub_eq_zero] at this
    refine ⟨hiff s, ?_⟩
    have hcont : Continuous fun u => (θ u p).2 :=
      continuous_snd.comp (continuous_snd.comp hθc)
    by_contra hcon
    have hmem : a ∈ uIcc (θ 0 p).2 (θ s p).2 := by
      rw [h0, mem_uIcc]
      rcases lt_or_ge p.2 a with h | h
      · exact .inl ⟨h.le, not_lt.1 fun h' => hcon ⟨fun _ => h, fun _ => h'⟩⟩
      · exact .inr ⟨(not_le.1 fun h' => hcon ⟨fun h'' => absurd h'' h'.not_gt,
          fun h'' => absurd h'' h.not_gt⟩).le, h⟩
    obtain ⟨u, -, hu'⟩ := intermediate_value_uIcc hcont.continuousOn hmem
    have hp : p.2 = a := (hiff u).1 hu'
    exact hcon (by rw [(hiff s).2 hp, hp])
  · suffices hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, Ψ (s, p) = 0 →
        ∀ᶠ q in 𝓝 (s, p), fderiv ℝ Ψ q (1, w q) = 0 by
      simpa [h0] using hsign Ψ (hΨ.differentiable (by simp)) univ (fun _ _ _ => mem_univ _) 0 1
        (fun s hs p _ => hz s hs p) 0 ⟨le_rfl, zero_le_one⟩ s hs p (mem_univ _)
    clear hs s p
    intro s hs p hz
    have key : ∀ q, fderiv ℝ Ψ q (1, w q) =
        timePartial Ψ q - η q * timePartial Ψ q / den q * den q := fun q => by
      have e : ((1 : ℝ), w q) = (1, 0) + κ q •
          (horizPartial Ψ q • ((0 : ℝ), ((1 : ℂ), (0 : ℝ))) +
            horizPartial' Ψ q • ((0 : ℝ), (Complex.I, (0 : ℝ))) +
            (μ q.2.2 * P3 q) • ((0 : ℝ), ((0 : ℂ), (1 : ℝ)))) := by
        ext <;> simp [w]
      rw [e]
      simp only [map_add, map_smul, smul_eq_mul, timePartial, den, κ, P3, d, horizSq, horizPartial,
        horizPartial']
      ring
    have hq : (s, p) ∈ Z := ⟨⟨hs, hout s hs p hz⟩, hz⟩
    filter_upwards [hη1.filter_mono (nhds_le_nhdsSet hq), hW₁.mem_nhds (hZW hq)] with r h1 h2
    rw [key, h1, one_mul, div_mul_cancel₀ _ h2, sub_self]

end HandleCalculus.Gamma4

end
