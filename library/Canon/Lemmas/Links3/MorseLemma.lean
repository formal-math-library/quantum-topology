import Canon.Lemmas.Analysis.MorseLemma
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The Morse lemma in any finite dimension

Near a non-degenerate critical point a smooth function on a finite-dimensional space is, in a
suitable smooth chart, its critical value plus half its second differential.  The proof is that of
Palais: by Hadamard's lemma the function is `x ↦ S x x x` for symmetric forms `S x` that depend
smoothly on `x`, and the operator which turns half the second differential into `S x` has a square
root near the identity, symmetric and smooth in `x`.

## Main results

* `exists_chart_zero`: a critical point at the origin with critical value zero.
* `exists_chart`: the general case.
-/

open Filter Set
open scoped Topology ContDiff

namespace Published3.MorseLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth function which vanishes to first order at the origin is given by symmetric bilinear
forms that depend smoothly on the point, the form at the origin being half the second
differential. -/
theorem exists_symmetric_forms {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (h1 : fderiv ℝ f 0 = 0) :
    ∃ S : E → E →L[ℝ] E →L[ℝ] ℝ, ContDiff ℝ ∞ S ∧ (∀ x v w, S x v w = S x w v) ∧
      S 0 = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 ∧ ∀ x, f x = S x x x := by
  have hsymm : IsSymmSndFDerivAt ℝ f 0 := hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)
  have hm := Hadamard.contDiff_meanFDeriv hf
  set B := Hadamard.meanFDeriv (Hadamard.meanFDeriv f) with hB
  have hBs : ContDiff ℝ ∞ B := Hadamard.contDiff_meanFDeriv hm
  have hB0 : B 0 = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 := by
    rw [hB, Hadamard.meanFDeriv_zero, _root_.MorseLemma.fderiv_meanFDeriv_zero hf]
  refine ⟨fun x => (1 / 2 : ℝ) • (B x + (B x).flip), ?_, fun x v w => ?_, ?_, fun x => ?_⟩
  · refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_
    exact contDiff_const.mul (((hBs.clm_apply contDiff_const).clm_apply contDiff_const).add
      ((hBs.clm_apply contDiff_const).clm_apply contDiff_const))
  · simp [add_comm]
  · ext v w
    simp only [hB0, smul_apply, add_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, hsymm.eq w v]
    ring
  · have h2 : B x x = Hadamard.meanFDeriv f x := by
      rw [hB, Hadamard.meanFDeriv_apply hm, Hadamard.meanFDeriv_zero, h1, sub_zero]
    have h3 : B x x x = f x := by
      rw [h2, Hadamard.meanFDeriv_apply hf, h0, sub_zero]
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, h3]
    ring

omit [FiniteDimensional ℝ E] in
/-- Squaring of operators is a local diffeomorphism at the identity. -/
theorem exists_square_chart [CompleteSpace E] :
    ∃ ρ : OpenPartialHomeomorph (E →L[ℝ] E) (E →L[ℝ] E), 1 ∈ ρ.source ∧ (∀ A, ρ A = A * A) ∧
      ContDiffOn ℝ ∞ ρ.symm ρ.target := by
  have hc : ContDiff ℝ ∞ fun A : E →L[ℝ] E => A * A := contDiff_id.mul contDiff_id
  let e : (E →L[ℝ] E) ≃L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have he : HasFDerivAt (fun A : E →L[ℝ] E => A * A) (e : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) 1 := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) (1 : E →L[ℝ] E)).clm_comp
      (hasFDerivAt_id (1 : E →L[ℝ] E))).congr_fderiv (ContinuousLinearMap.ext fun A => ?_)
    rw [ContinuousLinearEquiv.coe_coe, show e A = (2 : ℝ) • A from rfl, two_smul]
    rfl
  obtain ⟨ρ, h1, -, hρ, -, hs⟩ :=
    _root_.MorseLemma.exists_openPartialHomeomorph isOpen_univ (mem_univ _) hc.contDiffOn he
  exact ⟨ρ, h1, hρ, hs⟩

/-- A non-degenerate bilinear form on a finite-dimensional space identifies the space with its
dual. -/
theorem exists_equiv_dual {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : ∀ u, u ≠ 0 → ∃ v, b u v ≠ 0) :
    ∃ β : E ≃L[ℝ] (E →L[ℝ] ℝ), ∀ u, β u = b u := by
  have hinj : Function.Injective b.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    by_contra h0
    obtain ⟨v, hv⟩ := hb u h0
    exact hv (congrArg (fun f : E →L[ℝ] ℝ => f v) hu)
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  exact ⟨(LinearMap.linearEquivOfInjective _ hinj hfin).toContinuousLinearEquiv, fun u => rfl⟩

/-- **The Morse lemma** for a smooth function with a non-degenerate critical point at the origin, of
critical value zero. -/
theorem exists_chart_zero {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) (h1 : fderiv ℝ f 0 = 0)
    (h2 : ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ f) 0 u v ≠ 0) {V : Set E} (hV : IsOpen V)
    (hV0 : (0 : E) ∈ V) :
    ∃ φ : OpenPartialHomeomorph E E, 0 ∈ φ.source ∧ φ.source ⊆ V ∧ φ 0 = 0 ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
        ∀ x ∈ φ.source, f x = 1 / 2 * fderiv ℝ (fderiv ℝ f) 0 (φ x) (φ x) := by
  obtain ⟨S, hS, hsymm, hS0, hfS⟩ := exists_symmetric_forms hf h0 h1
  obtain ⟨β, hβ⟩ := exists_equiv_dual (b := S 0) fun u hu => by
    obtain ⟨v, hv⟩ := h2 u hu
    exact ⟨v, by simpa [hS0] using hv⟩
  obtain ⟨ρ, hρ1, hρ, hρs⟩ := exists_square_chart (E := E)
  -- the operator that turns the form at the origin into the form at `x`
  let C : E → E →L[ℝ] E := fun x => (β.symm : (E →L[ℝ] ℝ) →L[ℝ] E).comp (S x)
  have hC : ContDiff ℝ ∞ C := contDiff_const.clm_comp hS
  have hC0 : C 0 = 1 := ContinuousLinearMap.ext fun v => β.symm_apply_eq.2 (hβ v).symm
  have hCβ : ∀ x v, β (C x v) = S x v := fun x v => β.apply_symm_apply _
  have hρ1' : ρ 1 = 1 := by rw [hρ, one_mul]
  -- the adjoint with respect to the form at the origin
  let adj : (E →L[ℝ] E) → E →L[ℝ] E := fun A =>
    (β.symm : (E →L[ℝ] ℝ) →L[ℝ] E).comp (((ContinuousLinearMap.compL ℝ E E ℝ).flip A).comp
      (β : E →L[ℝ] E →L[ℝ] ℝ))
  have hadj : ∀ A v w, β (adj A v) w = β v (A w) := fun A v w =>
    congrArg (fun f : E →L[ℝ] ℝ => f w) (β.apply_symm_apply _)
  have hadjc : Continuous adj := by fun_prop
  have hadj_ext : ∀ {A B : E →L[ℝ] E}, (∀ v w, β (A v) w = β (B v) w) → A = B := fun h =>
    ContinuousLinearMap.ext fun v => β.injective (ContinuousLinearMap.ext (h v))
  have hadj_mul : ∀ A, adj A * adj A = adj (A * A) := fun A => hadj_ext fun v w => by
    rw [mul_apply_eq_comp, hadj, hadj, hadj, mul_apply_eq_comp]
  have hadj_one : adj 1 = 1 := hadj_ext fun v w => by rw [hadj]; rfl
  have hadj_C : ∀ x, adj (C x) = C x := fun x => hadj_ext fun v w => by
    rw [hadj, hβ, hsymm 0, ← hβ, hCβ, hCβ, hsymm]
  -- its square root
  let R : E → E →L[ℝ] E := fun x => ρ.symm (C x)
  have hU₁ : IsOpen (C ⁻¹' ρ.target) := ρ.open_target.preimage hC.continuous
  have hR : ContDiffOn ℝ ∞ R (C ⁻¹' ρ.target) := hρs.comp hC.contDiffOn fun x hx => hx
  have h0U₁ : (0 : E) ∈ C ⁻¹' ρ.target := by
    rw [mem_preimage, hC0, ← hρ1']
    exact ρ.map_source hρ1
  have hR0 : R 0 = 1 := by
    show ρ.symm (C 0) = 1
    rw [hC0, ← hρ1', ρ.left_inv hρ1, hρ1']
  have hRR : ∀ x ∈ C ⁻¹' ρ.target, R x * R x = C x := fun x hx => by
    rw [← hρ]
    exact ρ.right_inv hx
  set U : Set E := V ∩ (C ⁻¹' ρ.target ∩ (fun x => adj (R x)) ⁻¹' ρ.source) with hU
  have hUo : IsOpen U := hV.inter
    ((hadjc.comp_continuousOn hR.continuousOn).isOpen_inter_preimage hU₁ ρ.open_source)
  have h0U : (0 : E) ∈ U := ⟨hV0, h0U₁, by
    show adj (R 0) ∈ ρ.source
    rwa [hR0, hadj_one]⟩
  have hRadj : ∀ x ∈ U, adj (R x) = R x := fun x hx => by
    have h : ρ (adj (R x)) = C x := by rw [hρ, hadj_mul, hRR x hx.2.1, hadj_C]
    exact (ρ.left_inv hx.2.2).symm.trans (congrArg ρ.symm h)
  have hφ : ContDiffOn ℝ ∞ (fun x => R x x) U :=
    (hR.mono fun x hx => hx.2.1).clm_apply contDiffOn_id
  have hφ' : HasFDerivAt (fun x => R x x) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
    have hd := ((hR.contDiffAt (hU₁.mem_nhds h0U₁)).differentiableAt (by simp)).hasFDerivAt
    refine (hd.clm_apply (hasFDerivAt_id 0)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hR0]
  obtain ⟨φ, h0φ, hφU, hφR, hφs, hφt⟩ :=
    _root_.MorseLemma.exists_openPartialHomeomorph hUo h0U hφ hφ'
  refine ⟨φ, h0φ, fun x hx => (hφU hx).1, by rw [hφR, map_zero], hφs, hφt, fun x hx => ?_⟩
  have hx' := hφU hx
  have h3 : f x = S 0 (φ x) (φ x) := calc
    f x = β (R x (R x x)) x := by rw [hfS, ← hCβ, ← hRR x hx'.2.1, mul_apply_eq_comp]
    _ = β (adj (R x) (R x x)) x := by rw [hRadj x hx']
    _ = S 0 (φ x) (φ x) := by rw [hadj, hφR, hβ]
  rw [h3, hS0]
  rfl

/-- **The Morse lemma.**  Near a non-degenerate critical point `y₀` a function that is smooth near
`y₀` is, in a smooth chart centred at `y₀`, its value there plus half its second differential. -/
theorem exists_chart {g : E → ℝ} {y₀ : E} (hg : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ g y)
    (h1 : fderiv ℝ g y₀ = 0) (h2 : ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ g) y₀ u v ≠ 0) :
    ∃ φ : OpenPartialHomeomorph E E, y₀ ∈ φ.source ∧ φ y₀ = 0 ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.source, g y = g y₀ + 1 / 2 * fderiv ℝ (fderiv ℝ g) y₀ (φ y) (φ y) := by
  obtain ⟨G, hG, hGg⟩ := _root_.MorseLemma.exists_contDiff_eventuallyEq hg
  obtain ⟨t, ht, hto, hy₀t⟩ := eventually_nhds_iff.1 hGg
  let f : E → ℝ := fun x => G (y₀ + x) - g y₀
  have hf : ContDiff ℝ ∞ f := (hG.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have hfd : fderiv ℝ f = fun x => fderiv ℝ G (y₀ + x) := funext fun x => by
    rw [fderiv_sub_const, fderiv_comp_add_left]
  have hfd0 : fderiv ℝ f 0 = 0 := by
    rw [hfd]
    simp [hGg.fderiv_eq, h1]
  have hfdd : fderiv ℝ (fderiv ℝ f) 0 = fderiv ℝ (fderiv ℝ g) y₀ := by
    rw [hfd, fderiv_comp_add_left, add_zero, hGg.fderiv.fderiv_eq]
  obtain ⟨φ, h0φ, hφV, hφ0, hφs, hφt, hφf⟩ := exists_chart_zero hf (by simp [f, hGg.self_of_nhds])
    hfd0 (by rwa [hfdd]) (hto.preimage (f := fun x => y₀ + x) (by fun_prop)) (by simpa using hy₀t)
  refine ⟨(Homeomorph.addLeft (-y₀)).transOpenPartialHomeomorph φ, by simpa using h0φ,
    by simpa using hφ0, ?_, ?_, fun y hy => ?_⟩
  · exact hφs.comp (contDiff_const.add contDiff_id).contDiffOn fun y hy => hy
  · exact (contDiff_const.add contDiff_id).comp_contDiffOn hφt
  · have hy' : -y₀ + y ∈ φ.source := hy
    have h3 := hφf _ hy'
    have h4 : G y = g y := ht y (by simpa using hφV hy')
    rw [hfdd] at h3
    simp only [f, add_neg_cancel_left, h4] at h3
    rw [Homeomorph.transOpenPartialHomeomorph_apply, Function.comp_apply, Homeomorph.coe_addLeft,
      ← h3]
    ring

end Published3.MorseLemma
