/-
The affine curve of the model is a punctured surface of the given genus.
-/
import Canon.Lemmas.Knot.RectSurface.Model.Param
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The type of the affine curve of the model

The closed curve `Y ^ 2 = -∏ (p - b i q)` with `2 g + 2` real roots has genus `g`
(`FloerAnalysis.Diag.Hyperelliptic.isOfType`).  The projective change of variable that sends the
largest root to infinity turns the other roots into the roots `a` of a model `curve g a`, which is
therefore the closed curve without one point: a surface of type `(g, 0, 1)`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Knot.SpineModel

open FloerAnalysis.Diag
open FloerAnalysis.Diag.Hyperelliptic (Curve enc form)

variable {g : ℕ}

/-- The roots of the closed model, in increasing order. -/
theorem exists_sorted_roots (g : ℕ) : ∃ b : Fin (2 * g + 2) → ℝ, StrictMono b ∧
    ∀ p q : ℂ, form g p q = -∏ i, (p - (b i : ℂ) * q) := by
  classical
  let s : Finset ℝ := Finset.univ.image (Hyperelliptic.root g)
  have hcard : s.card = 2 * g + 2 := by
    rw [Finset.card_image_of_injective _ (Hyperelliptic.root_injective g), Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    ring
  refine ⟨s.orderEmbOfFin hcard, (s.orderEmbOfFin hcard).strictMono, fun p q => ?_⟩
  rw [form, ← Finset.prod_image (g := Hyperelliptic.root g)
      (f := fun x : ℝ => p - (x : ℂ) * q) (Hyperelliptic.root_injective g).injOn]
  have h := Finset.prod_image (f := fun x : ℝ => p - (x : ℂ) * q)
    (g := s.orderEmbOfFin hcard) (s := Finset.univ) (s.orderEmbOfFin hcard).injective.injOn
  rw [s.image_orderEmbOfFin_univ hcard] at h
  exact congrArg (-·) h

/-- Some roots make the affine curve the closed curve without a point. -/
theorem exists_isRoots_projective (hg : 0 < g) :
    ∃ a : ℕ → ℝ, IsRoots g a ∧ ∃ r α β κ : ℝ, 0 < α ∧ 0 < κ ∧ form g r 1 = 0 ∧
      ∀ x : ℂ, form g (r * x - 1) x = (κ : ℂ) ^ 2 * poly g a (α * x + β) := by
  obtain ⟨b, hb, hform⟩ := exists_sorted_roots g
  set r := b (Fin.last _) with hrdef
  let c : ℕ → ℝ := fun j => if h : j < 2 * g + 1 then 1 / (r - b ⟨j, by omega⟩) else 0
  have hlt : ∀ j, (h : j < 2 * g + 1) → 0 < r - b ⟨j, by omega⟩ := fun j h =>
    sub_pos.2 (hb (by rw [Fin.lt_def]; simpa using h))
  have hc : ∀ {i j}, i < j → j ≤ 2 * g → c i < c j := by
    intro i j hij hj
    simp only [c, show i < 2 * g + 1 by omega, show j < 2 * g + 1 by omega, dif_pos]
    refine one_div_lt_one_div_of_lt (hlt j (by omega)) (sub_lt_sub_left (hb ?_) _)
    exact hij
  set α := 2 / (c (2 * g) - c 0) with hαdef
  set β := -1 - α * c 0 with hβdef
  have hd : 0 < c (2 * g) - c 0 := sub_pos.2 (hc (by omega) le_rfl)
  have hα : 0 < α := div_pos two_pos hd
  let a : ℕ → ℝ := fun j => α * c j + β
  set P := ∏ j ∈ Finset.range (2 * g + 1), (if h : j < 2 * g + 1 then r - b ⟨j, by omega⟩ else 1)
    with hPdef
  have hP : 0 < P := Finset.prod_pos fun j _ => by
    split_ifs with h
    exacts [hlt j h, one_pos]
  set κ := Real.sqrt (P / α ^ (2 * g + 1)) with hκdef
  refine ⟨a, ⟨hg, fun hij hj => ?_, ?_, ?_⟩, r, α, β, κ, hα,
    Real.sqrt_pos.2 (div_pos hP (pow_pos hα _)), ?_, fun x => ?_⟩
  · have := mul_lt_mul_of_pos_left (hc hij hj) hα
    simp only [a]
    linarith
  · simp only [a, hβdef]
    ring
  · simp only [a, hβdef, hαdef]
    field_simp
    ring
  · rw [hform, neg_eq_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last _)) (by simp [hrdef])
  · have hκ : (κ : ℂ) ^ 2 = (P : ℂ) / (α : ℂ) ^ (2 * g + 1) := by
      rw [← ofReal_pow, hκdef, Real.sq_sqrt (div_pos hP (pow_pos hα _)).le]
      push_cast
      rfl
    rw [hform, Fin.prod_univ_castSucc, hκ, hPdef]
    have hlast : (r : ℂ) * x - 1 - (b (Fin.last (2 * g + 1)) : ℂ) * x = -1 := by
      rw [← hrdef]; ring
    rw [hlast, mul_neg_one, neg_neg, ofReal_prod, poly,
      ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range, ← Fin.prod_const,
      ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h0 := (hlt j j.2).ne'
    have h0' : ((r : ℂ) - (b ⟨j, by omega⟩ : ℂ)) ≠ 0 := by
      rw [← ofReal_sub]; exact ofReal_ne_zero.2 h0
    have hα' : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα.ne'
    simp only [dif_pos j.2, a, c, one_div]
    push_cast
    rw [show (b (Fin.castSucc j) : ℝ) = b ⟨j, by omega⟩ from rfl]
    field_simp
    ring

/-- The affine curve with suitable roots has type `(g, 0, 1)`. -/
theorem exists_isRoots_isOfType (hg : 0 < g) :
    ∃ a : ℕ → ℝ, IsRoots g a ∧ Surface.IsOfType (curve g a) g 0 1 := by
  obtain ⟨a, hr, r, α, β, κ, hα, hκ, hr0, hform⟩ := exists_isRoots_projective hg
  refine ⟨a, hr, ?_⟩
  have hα' : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα.ne'
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  let X : curve g a → ℂ := fun q => (q.1.1 - β) / α
  have hX : Continuous X := by fun_prop
  have hne : ∀ x : ℂ, (r : ℂ) * x - 1 ≠ 0 ∨ x ≠ 0 := fun x => by
    by_contra h
    push Not at h
    simp [h.2] at h
  have heq : ∀ q : curve g a,
      ((κ : ℂ) * q.1.2) ^ 2 = form g ((r : ℂ) * X q - 1) (X q) := fun q => by
    rw [hform, show (α : ℂ) * X q + β = q.1.1 by simp only [X]; field_simp; ring, mul_pow,
      sq q.1.2, mem_curve.1 q.2]
  let ψ : curve g a → Curve g := fun q =>
    ⟨enc g ((r : ℂ) * X q - 1) (X q) (κ * q.1.2), _, _, _, hne _, heq q, rfl⟩
  have hψc : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    have hN : ∀ x : ℂ, Complex.normSq ((r : ℂ) * x - 1) + Complex.normSq x ≠ 0 := fun x =>
      (Hyperelliptic.normSq_add_pos (hne x)).ne'
    unfold enc
    refine Continuous.prodMk (Continuous.div₀ (by fun_prop) (by fun_prop) fun q => ?_)
      (Continuous.prodMk (Continuous.div₀ (by fun_prop) (by fun_prop) fun q => ?_)
        (Continuous.prodMk (Continuous.div₀ (by fun_prop) (by fun_prop) fun q => ?_)
          (Continuous.prodMk (Continuous.div₀ (by fun_prop) (by fun_prop) fun q => ?_)
            (Continuous.div₀ (by fun_prop) (by fun_prop) fun q => ?_)))) <;>
    first
      | exact hN _
      | exact ofReal_ne_zero.2 (hN _)
      | exact pow_ne_zero _ (ofReal_ne_zero.2 (hN _))
  obtain ⟨pt, hptv, hptp, hptc⟩ :=
    Hyperelliptic.exists_point (g := g) (k := false) (c := ((r : ℂ), 0))
      (by simp [Hyperelliptic.poly, hr0])
  have hcoords : ∀ q, (X q = 0 → ψ q ∉ Hyperelliptic.piece false ∧
      ψ q ∈ Hyperelliptic.piece true ∧
      Hyperelliptic.coords true (ψ q) = (0, κ * q.1.2 / (-1) ^ (g + 1))) ∧
      (X q ≠ 0 → ψ q ∈ Hyperelliptic.piece false ∧ Hyperelliptic.coords false (ψ q) =
        ((r : ℂ) - (X q)⁻¹, κ * q.1.2 / X q ^ (g + 1))) := by
    intro q
    obtain ⟨hf, ht, hcf, hct⟩ :=
      Hyperelliptic.coords_of_eq_enc (r := ψ q) (hne (X q)) rfl
    refine ⟨fun h => ⟨fun h' => hf.1 h' h, ht.2 (by simp [h]), ?_⟩, fun h => ⟨hf.2 h, ?_⟩⟩
    · rw [hct (by simp [h]), h, zero_div, mul_zero, zero_sub]
    · rw [hcf h, sub_div, mul_div_assoc, div_self h, mul_one, one_div]
  have hψne : ∀ q, ψ q ≠ pt := by
    intro q h
    by_cases hx : X q = 0
    · exact ((hcoords q).1 hx).1 (h ▸ hptp)
    · have := ((hcoords q).2 hx).2
      rw [h, hptc, Prod.mk.injEq] at this
      exact inv_ne_zero hx (by linear_combination this.1)
  have hψinj : Function.Injective ψ := by
    intro q q' h
    have hXX : X q = X q' ∧ q.1.2 = q'.1.2 := by
      by_cases hx : X q = 0
      · by_cases hx' : X q' = 0
        · refine ⟨hx.trans hx'.symm, ?_⟩
          have h1 := ((hcoords q).1 hx).2.2
          rw [h, ((hcoords q').1 hx').2.2, Prod.mk.injEq] at h1
          exact mul_left_cancel₀ hκ' ((div_left_inj' (pow_ne_zero _ (by norm_num))).1 h1.2.symm)
        · exact absurd (h ▸ ((hcoords q').2 hx').1) ((hcoords q).1 hx).1
      · by_cases hx' : X q' = 0
        · exact absurd (h ▸ ((hcoords q).2 hx).1) ((hcoords q').1 hx').1
        · have h1 := ((hcoords q).2 hx).2
          rw [h, ((hcoords q').2 hx').2, Prod.mk.injEq] at h1
          have hXX : X q = X q' := inv_inj.1 (by linear_combination h1.1)
          refine ⟨hXX, ?_⟩
          have h2 := h1.2
          rw [hXX] at h2
          exact mul_left_cancel₀ hκ' ((div_left_inj' (pow_ne_zero _ hx')).1 h2.symm)
    refine Subtype.ext (Prod.ext ?_ hXX.2)
    have := hXX.1
    simp only [X] at this
    field_simp at this
    linear_combination this
  have hψsurj : ∀ y, y ≠ pt → ∃ q, ψ q = y := by
    intro y hy
    obtain ⟨p, q, Y, hpq, hY, hv⟩ := Hyperelliptic.exists_enc y
    set D := p - (r : ℂ) * q with hDdef
    have hD : D ≠ 0 := by
      intro h
      have hp : p = q * r := by linear_combination h
      have hq : q ≠ 0 := fun h' => by
        rcases hpq with h'' | h''
        exacts [h'' (by rw [hp, h', zero_mul]), h'' h']
      apply hy
      have hY0 : Y = 0 := by
        have h2 := Hyperelliptic.form_mul (g := g) q r 1
        rw [mul_one, hr0, mul_zero, ← hp, ← hY] at h2
        simpa using h2
      refine Hyperelliptic.val_injective ?_
      rw [hv, hptv, hp, hY0]
      simp only [Hyperelliptic.param, cond_false]
      simpa using Hyperelliptic.enc_mul (g := g) hq (r : ℂ) 1 0
    set x := -q / D with hxdef
    have hl : (-1 : ℂ) / D ≠ 0 := div_ne_zero (by norm_num) hD
    have hp' : (r : ℂ) * x - 1 = -1 / D * p := by
      rw [hxdef]; field_simp; linear_combination hDdef
    have hq' : x = -1 / D * q := by rw [hxdef]; ring
    set w := ((-1 : ℂ) / D) ^ (g + 1) * Y / κ with hwdef
    have hmem : ((α : ℂ) * x + β, w) ∈ curve g a := by
      rw [mem_curve]
      refine mul_left_cancel₀ (pow_ne_zero 2 hκ') ?_
      rw [← hform, hp', hq', Hyperelliptic.form_mul, ← hY, hwdef]
      field_simp
      ring
    refine ⟨⟨_, hmem⟩, Hyperelliptic.val_injective ?_⟩
    have hX0 : X ⟨_, hmem⟩ = x := by simp only [X]; field_simp; ring
    show enc g ((r : ℂ) * X ⟨_, hmem⟩ - 1) (X ⟨_, hmem⟩) (κ * w) = _
    rw [hX0, hv, hp', hwdef, mul_div_cancel₀ _ hκ']
    conv_lhs => rw [hq']
    exact Hyperelliptic.enc_mul hl p q Y
  have hXinf : Tendsto (fun q => ‖X q‖) (cocompact (curve g a)) atTop := by
    refine tendsto_atTop.2 fun R => ?_
    have hK : IsCompact ((Subtype.val : curve g a → ℂ × ℂ) ⁻¹'
        {q ∈ curve g a | ‖q.1 - 1‖ + ‖q.1 + 1‖ ≤ 2 * (α * R + |β|) + 2}) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.2 fun q hq => hq.1]
      exact isCompact_curve_inter g a _
    filter_upwards [hK.compl_mem_cocompact] with q hq
    by_contra h
    refine hq ⟨q.2, ?_⟩
    have e : q.1.1 = α * X q + β := by simp only [X]; field_simp; ring
    have h1 : ‖q.1.1‖ ≤ α * R + |β| := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hα]
      linarith [mul_le_mul_of_nonneg_left (not_le.1 h).le hα.le]
    have h2 := norm_sub_le q.1.1 1
    have h3 := norm_add_le q.1.1 1
    rw [norm_one] at h2 h3
    linarith
  have hlim : Tendsto ψ (cocompact (curve g a)) (𝓝 pt) := by
    refine ((Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding (Hyperelliptic.val (g := g))).tendsto_nhds_iff (f := ψ)).2 ?_
    have hne0 : ∀ᶠ q in cocompact (curve g a), X q ≠ 0 := by
      filter_upwards [hXinf.eventually_gt_atTop 0] with q hq
      exact norm_pos_iff.1 hq
    have h1 : Tendsto (fun q => (r : ℂ) - (X q)⁻¹) (cocompact (curve g a)) (𝓝 (r : ℂ)) := by
      have h0 : Tendsto (fun q => (X q)⁻¹) (cocompact (curve g a)) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_inv]
        exact hXinf.inv_tendsto_atTop
      simpa using (tendsto_const_nhds (x := (r : ℂ))).sub h0
    have hY : Tendsto (fun q => κ * q.1.2 / X q ^ (g + 1)) (cocompact (curve g a)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hf : Continuous fun p : ℂ => form g p 1 := by
        unfold form
        fun_prop
      have h2 : Tendsto (fun q => ‖form g ((r : ℂ) - (X q)⁻¹) 1‖) (cocompact (curve g a))
          (𝓝 0) := by
        simpa [hr0] using ((hf.tendsto _).comp h1).norm
      have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
      rw [Real.sqrt_zero] at h3
      refine h3.congr' ?_
      filter_upwards [hne0] with q hq
      obtain ⟨hq1, hq2⟩ := (hcoords q).2 hq
      have hsp := (Hyperelliptic.coords_spec hq1).1
      rw [hq2] at hsp
      show Real.sqrt ‖form g ((r : ℂ) - (X q)⁻¹) 1‖ = _
      rw [show form g ((r : ℂ) - (X q)⁻¹) 1 = (κ * q.1.2 / X q ^ (g + 1)) ^ 2 from hsp.symm,
        norm_pow, Real.sqrt_sq (norm_nonneg _)]
    show Tendsto (Hyperelliptic.val ∘ ψ) _ (𝓝 (Hyperelliptic.val pt))
    rw [hptv]
    refine (((Hyperelliptic.continuous_param g false).tendsto _).comp
      (h1.prodMk_nhds hY)).congr' ?_
    filter_upwards [hne0] with q hq
    obtain ⟨hq1, hq2⟩ := (hcoords q).2 hq
    show Hyperelliptic.param g false ((r : ℂ) - (X q)⁻¹, κ * q.1.2 / X q ^ (g + 1)) = _
    rw [← hq2, (Hyperelliptic.coords_spec hq1).2]
    rfl
  let Ψ : OnePoint (curve g a) → Curve g := fun z => z.elim pt ψ
  have hΨc : Continuous Ψ := by
    refine (OnePoint.continuous_iff Ψ).2 ⟨?_, hψc⟩
    rw [coclosedCompact_eq_cocompact]
    exact hlim
  have hΨb : Function.Bijective Ψ := by
    refine ⟨fun z z' h => ?_, fun y => ?_⟩
    · induction z using OnePoint.rec <;> induction z' using OnePoint.rec
      · rfl
      · exact absurd (Eq.symm h) (hψne _)
      · exact absurd h (hψne _)
      · exact congrArg _ (hψinj h)
    · by_cases hy : y = pt
      · exact ⟨OnePoint.infty, hy.symm⟩
      · obtain ⟨q, hq⟩ := hψsurj y hy
        exact ⟨q, hq⟩
  let H : OnePoint (curve g a) ≃ₜ Curve g :=
    hΨc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ hΨb)
  let E := H.trans (Hyperelliptic.exists_homeomorph_standard g).some.symm
  refine ⟨Fin.elim0, {E OnePoint.infty}, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0,
    Finset.card_singleton _, ⟨?_⟩⟩
  refine (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans
    (E.image (range ((↑) : curve g a → OnePoint (curve g a))))).trans (Homeomorph.setCongr ?_)
  rw [← OnePoint.compl_infty, image_compl_eq E.bijective, image_singleton]
  simp

end Knot.SpineModel

end
