/-
The Morse lemma in every dimension.
-/
import Canon.Lemmas.Analysis.MorseLemma
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The Morse lemma

Near a non-degenerate critical point a smooth function is, in a suitable smooth chart, its critical
value plus the quadratic form of half its second differential at the point.  The proof is that of
Palais: by Hadamard's lemma `f x = f 0 + S(x) x x` for a smooth family of symmetric forms `S(x)`,
and for the forms `S` near `Q = S(0)` the equation `P Q⁻¹ P = S` has a unique solution `P` near `Q`,
symmetric and smooth in `S`.  The chart is `x ↦ Q⁻¹ (P(x) x)`.

## Main results

* `MorseLemma.exists_chart_palais`: the lemma for a smooth function on a complete space.
* `MorseLemma.exists_chart_of_injective`: the lemma for a function that is smooth near a point of a
  space of finite dimension.
-/

open scoped Topology ContDiff
open Filter Set

noncomputable section

namespace MorseLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Square

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Half of the product `P Q⁻¹ P` of linear maps. -/
def halfSquare (Q : E ≃L[ℝ] F) (P : E →L[ℝ] F) : E →L[ℝ] F :=
  (1 / 2 : ℝ) • P.comp ((Q.symm : F →L[ℝ] E).comp P)

theorem halfSquare_apply (Q : E ≃L[ℝ] F) (P : E →L[ℝ] F) (u : E) :
    halfSquare Q P u = (1 / 2 : ℝ) • P (Q.symm (P u)) := rfl

theorem contDiff_halfSquare (Q : E ≃L[ℝ] F) : ContDiff ℝ ∞ (halfSquare Q) :=
  (contDiff_id.clm_comp (contDiff_const.clm_comp contDiff_id)).const_smul (1 / 2 : ℝ)

/-- The differential of half of `P Q⁻¹ P` at `P = Q` is the identity. -/
theorem hasFDerivAt_halfSquare (Q : E ≃L[ℝ] F) :
    HasFDerivAt (halfSquare Q)
      (ContinuousLinearEquiv.refl ℝ (E →L[ℝ] F) : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F)
      (Q : E →L[ℝ] F) := by
  have hP := hasFDerivAt_id (𝕜 := ℝ) (Q : E →L[ℝ] F)
  refine ((hP.clm_comp ((hasFDerivAt_const (Q.symm : F →L[ℝ] E) (Q : E →L[ℝ] F)).clm_comp
    hP)).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
  ext P u
  simp
  rw [← two_smul ℝ, smul_smul]
  simp

end Square

/-- Transposition commutes with the product `P Q⁻¹ P` for a symmetric form `Q`. -/
theorem flip_halfSquare {Q : E ≃L[ℝ] (E →L[ℝ] ℝ)} (hQ : ∀ u v, Q u v = Q v u)
    (P : E →L[ℝ] E →L[ℝ] ℝ) : (halfSquare Q P).flip = halfSquare Q P.flip := by
  ext u v
  have h := hQ (Q.symm (P v)) (Q.symm (P.flip u))
  rw [Q.apply_symm_apply, Q.apply_symm_apply] at h
  simpa [halfSquare_apply] using h.symm

/-- Near a symmetric isomorphism `Q` the equation `P Q⁻¹ P = 2 T` has, for a smooth family of
symmetric forms `T` that is half of `Q` at the origin, a smooth symmetric solution. -/
theorem exists_symmetric_root [CompleteSpace E] {Q : E ≃L[ℝ] (E →L[ℝ] ℝ)}
    (hQ : ∀ u v, Q u v = Q v u) {T : E → E →L[ℝ] E →L[ℝ] ℝ} (hT : ContDiff ℝ ∞ T)
    (hTf : ∀ x, (T x).flip = T x) (hT0 : T 0 = (1 / 2 : ℝ) • (Q : E →L[ℝ] E →L[ℝ] ℝ)) :
    ∃ (U : Set E) (P : E → E →L[ℝ] E →L[ℝ] ℝ), IsOpen U ∧ (0 : E) ∈ U ∧ ContDiffOn ℝ ∞ P U ∧
      P 0 = Q ∧ ∀ x ∈ U, (P x).flip = P x ∧ halfSquare Q (P x) = T x := by
  have hQQ : halfSquare Q (Q : E →L[ℝ] E →L[ℝ] ℝ) = T 0 := by
    ext u v
    simp [halfSquare_apply, hT0]
  have hQf : (Q : E →L[ℝ] E →L[ℝ] ℝ).flip = Q := by
    ext u v
    exact hQ v u
  obtain ⟨ψ, hψQ, -, hψ, -, hψs⟩ := exists_openPartialHomeomorph isOpen_univ
    (mem_univ (Q : E →L[ℝ] E →L[ℝ] ℝ)) (contDiff_halfSquare Q).contDiffOn
    (hasFDerivAt_halfSquare Q)
  have h0t : T 0 ∈ ψ.target := by
    rw [← hQQ, ← hψ]
    exact ψ.map_source hψQ
  have hP0 : ψ.symm (T 0) = Q := by rw [← hQQ, ← hψ, ψ.left_inv hψQ]
  have hU₁ : IsOpen (T ⁻¹' ψ.target) := ψ.open_target.preimage hT.continuous
  have hP : ContDiffOn ℝ ∞ (fun x => ψ.symm (T x)) (T ⁻¹' ψ.target) :=
    hψs.comp hT.contDiffOn fun _ hx => hx
  have hflip : Continuous fun R : E →L[ℝ] E →L[ℝ] ℝ => R.flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous
  refine ⟨T ⁻¹' ψ.target ∩ (fun x => ψ.symm (T x)) ⁻¹' ((fun R => R.flip) ⁻¹' ψ.source),
    fun x => ψ.symm (T x),
    hP.continuousOn.isOpen_inter_preimage hU₁ (ψ.open_source.preimage hflip), ⟨h0t, ?_⟩,
    hP.mono inter_subset_left, hP0, fun x hx => ?_⟩
  · show (ψ.symm (T 0)).flip ∈ ψ.source
    rwa [hP0, hQf]
  · have h1 : halfSquare Q (ψ.symm (T x)) = T x := by rw [← hψ, ψ.right_inv hx.1]
    refine ⟨ψ.injOn hx.2 (ψ.map_target hx.1) ?_, h1⟩
    rw [ψ.right_inv hx.1, hψ, ← flip_halfSquare hQ, h1, hTf]

/-- Hadamard's lemma to second order: a smooth function whose differential vanishes at the origin is
its value there plus a smooth family of symmetric forms, whose value at the origin is half of the
second differential. -/
theorem exists_symmetric_family [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h1 : fderiv ℝ f 0 = 0) :
    ∃ S : E → E →L[ℝ] E →L[ℝ] ℝ, ContDiff ℝ ∞ S ∧ (∀ x, (S x).flip = S x) ∧
      S 0 = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 ∧ ∀ x, f x = f 0 + S x x x := by
  have hs := (hf.contDiffAt (x := (0 : E))).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hgs : ContDiff ℝ ∞ (Hadamard.meanFDeriv f) := Hadamard.contDiff_meanFDeriv hf
  obtain ⟨B, hB, hB0, hfB⟩ : ∃ B : E → E →L[ℝ] E →L[ℝ] ℝ, ContDiff ℝ ∞ B ∧
      B 0 = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 ∧ ∀ x, f x = f 0 + B x x x := by
    refine ⟨Hadamard.meanFDeriv (Hadamard.meanFDeriv f), Hadamard.contDiff_meanFDeriv hgs, ?_,
      fun x => ?_⟩
    · rw [Hadamard.meanFDeriv_zero, fderiv_meanFDeriv_zero hf]
    · rw [Hadamard.meanFDeriv_apply hgs, Hadamard.meanFDeriv_zero, h1, sub_zero,
        Hadamard.meanFDeriv_apply hf]
      ring
  refine ⟨fun x => (1 / 2 : ℝ) • (B x + (B x).flip),
    (hB.add ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).contDiff.comp hB)).const_smul (1 / 2 : ℝ),
    fun x => ?_, ?_, fun x => ?_⟩
  · ext u v
    simp [add_comm]
  · ext u v
    simp [hB0, hs.eq v u]
    ring
  · rw [hfB x]
    simp
    ring

/-- **The Morse lemma** at the origin of a complete space: if the differential of the smooth
function `f` vanishes at the origin and half of its second differential there is an isomorphism `Q`
onto the dual space, then inside any neighbourhood of the origin there is a smooth chart with smooth
inverse, tangent to the identity at the origin, in which `f` is `f 0` plus the quadratic form of
`Q`. -/
theorem exists_chart_palais [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h1 : fderiv ℝ f 0 = 0) {Q : E ≃L[ℝ] (E →L[ℝ] ℝ)}
    (hQ : (Q : E →L[ℝ] E →L[ℝ] ℝ) = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0)
    {V : Set E} (hV : IsOpen V) (h0V : (0 : E) ∈ V) :
    ∃ φ : OpenPartialHomeomorph E E, (0 : E) ∈ φ.source ∧ φ.source ⊆ V ∧ φ 0 = 0 ∧
      HasFDerivAt φ (ContinuousLinearMap.id ℝ E) 0 ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧ ∀ x ∈ φ.source, f x = f 0 + Q (φ x) (φ x) := by
  obtain ⟨S, hS, hSf, hS0, hfS⟩ := exists_symmetric_family hf h1
  rw [← hQ] at hS0
  have hQs : ∀ u v, Q u v = Q v u := fun u v => by
    have h := DFunLike.congr_fun (DFunLike.congr_fun (hSf 0) v) u
    rw [hS0] at h
    exact h
  obtain ⟨U, P, hU, h0U, hP, hP0, hPU⟩ := exists_symmetric_root hQs
    (T := fun x => (1 / 2 : ℝ) • S x) (hS.const_smul (1 / 2 : ℝ))
    (fun x => by rw [ContinuousLinearMap.flip_smul, hSf]) (by rw [hS0])
  have hθ : ContDiffOn ℝ ∞ (fun x => Q.symm (P x x)) (U ∩ V) :=
    Q.symm.contDiff.comp_contDiffOn ((hP.mono fun x hx => hx.1).clm_apply contDiffOn_id)
  have hθ' : HasFDerivAt (fun x => Q.symm (P x x))
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
    have h2 := ((hP.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
    refine ((Q.symm : (E →L[ℝ] ℝ) →L[ℝ] E).hasFDerivAt.comp (0 : E)
      (h2.clm_apply (hasFDerivAt_id (0 : E)))).congr_fderiv ?_
    ext u
    simp [hP0]
  obtain ⟨φ, h0φ, hφU, hφ, hφs, hφt⟩ :=
    exists_openPartialHomeomorph (hU.inter hV) ⟨h0U, h0V⟩ hθ hθ'
  refine ⟨φ, h0φ, fun x hx => (hφU hx).2, by simp [hφ],
    hθ'.congr_of_eventuallyEq (Eventually.of_forall hφ), hφs, hφt, fun x hx => ?_⟩
  obtain ⟨h2, h3⟩ := hPU x (hφU hx).1
  have h4 : P x x (φ x) = P x (φ x) x := by
    conv_lhs => rw [← h2]
    rfl
  have h5 := DFunLike.congr_fun (DFunLike.congr_fun h3 x) x
  rw [halfSquare_apply, ← hφ] at h5
  have h6 : Q (φ x) = P x x := by rw [hφ, Q.apply_symm_apply]
  rw [hfS, h6, h4]
  simp only [smul_apply, smul_eq_mul] at h5
  linarith

/-- **The Morse lemma** in a space of finite dimension: if the function `g` is smooth near the
origin, its differential vanishes there and its second differential there is non-degenerate, then
inside any neighbourhood of the origin there is a smooth chart, centred at the origin and with
smooth inverse, in which `g` is `g 0` plus half of the quadratic form of the second differential. -/
theorem exists_chart_of_injective [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ ∞ g y) (h1 : fderiv ℝ g 0 = 0)
    (h2 : Function.Injective (fderiv ℝ (fderiv ℝ g) 0)) {V : Set E} (hV : V ∈ 𝓝 (0 : E)) :
    ∃ φ : OpenPartialHomeomorph E E, (0 : E) ∈ φ.source ∧ φ.source ⊆ V ∧ φ 0 = 0 ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ x ∈ φ.source, g x = g 0 + 1 / 2 * fderiv ℝ (fderiv ℝ g) 0 (φ x) (φ x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨G, hG, hGg⟩ := exists_contDiff_eventuallyEq hg
  obtain ⟨O, hO, hOo, h0O⟩ := _root_.eventually_nhds_iff.1 (hGg.and hV)
  have hinj : Function.Injective
      ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ g) 0 : E →L[ℝ] E →L[ℝ] ℝ).toLinearMap := fun u v h =>
    h2 (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h)
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  obtain ⟨φ, h0φ, hφV, hφ0, -, hφ, hφ', hid⟩ := exists_chart_palais hG (by rw [hGg.fderiv_eq, h1])
    (Q := (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv)
    (by rw [hGg.fderiv.fderiv_eq]; rfl) hOo h0O
  refine ⟨φ, h0φ, fun x hx => (hO x (hφV hx)).2, hφ0, hφ, hφ', fun x hx => ?_⟩
  rw [← (hO x (hφV hx)).1, hid x hx, hGg.self_of_nhds]
  rfl

end MorseLemma
