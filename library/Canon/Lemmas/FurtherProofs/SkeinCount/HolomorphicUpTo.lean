/-
Maps of surfaces with boundary that change the complex structure a little.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicRestrict
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism
import Mathlib.Analysis.Complex.Conformal

/-!
# Maps that change the complex structure a little

## Main results

* `SkeinCount.isHolomorphic_iff_forall`: a map is holomorphic when it changes the complex structure
  by at most `δ` for all positive `δ`.
* `SkeinCount.IsHolomorphicUpTo.comp_diffeomorph`: a holomorphic change of parameter does no harm.
-/

open Set Filter Topology TopologicalSpace
open BorderedRiemannSurface EuclideanHalfSpace
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SkeinCount

/-- The domain of a chart expression, in the open half-plane, is open. -/
theorem isOpen_chartDomain {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {f : S → T}
    (hf : Continuous f) (e : OpenPartialHomeomorph S (EuclideanHalfSpace 2))
    (e' : OpenPartialHomeomorph T (EuclideanHalfSpace 2)) :
    IsOpen {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)} :=
  (isOpen_lt continuous_const Complex.continuous_im).inter <|
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target
      (e'.open_source.preimage hf)).preimage continuous_ofComplex

variable {S T Y : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] {δ : ℝ}

/-- A map that changes the complex structure by at most `δ` changes it by at most `δ' ≥ δ`. -/
theorem IsHolomorphicUpTo.mono {f : S → T} {δ' : ℝ} (h : IsHolomorphicUpTo δ f) (hδ : δ ≤ δ') :
    IsHolomorphicUpTo δ' f :=
  ⟨h.1, fun e he e' he' z hz hz' =>
    ⟨(h.2 e he e' he' z hz hz').1, (h.2 e he e' he' z hz hz').2.trans
      (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))⟩⟩

/-- A holomorphic map does not change the complex structure. -/
theorem isHolomorphicUpTo_of_isHolomorphic {f : S → T} (h : IsHolomorphic f) (hδ : 0 ≤ δ) :
    IsHolomorphicUpTo δ f := by
  refine ⟨h.1, fun e he e' he' z hz hz' => ?_⟩
  have ho := isOpen_chartDomain h.1 e e'
  have hd := h.2 e he e' he'
  have hn := ho.mem_nhds ⟨hz, hz'⟩
  refine ⟨((hd.contDiffOn (n := ∞) ho).contDiffAt hn).restrict_scalars ℝ, ?_⟩
  have h1 := (differentiableAt_complex_iff_differentiableAt_real.1 (hd.differentiableAt hn)).2
  rw [h1, smul_eq_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, norm_zero]
  exact mul_nonneg hδ (norm_nonneg _)

/-- **A map that changes the complex structure by at most `δ` for all positive `δ`** is
holomorphic. -/
theorem isHolomorphic_iff_forall {f : S → T} :
    IsHolomorphic f ↔ ∀ δ > 0, IsHolomorphicUpTo δ f := by
  refine ⟨fun h δ hδ => isHolomorphicUpTo_of_isHolomorphic h hδ.le, fun h =>
    ⟨(h 1 one_pos).1, fun e he e' he' z hz => DifferentiableAt.differentiableWithinAt ?_⟩⟩
  have h1 (δ : ℝ) (hδ : 0 < δ) := (h δ hδ).2 e he e' he' z hz.1 hz.2
  refine differentiableAt_complex_iff_differentiableAt_real.2
    ⟨(h1 1 one_pos).1.differentiableAt (by simp), ?_⟩
  set A := fderiv ℝ (toComplex ∘ (e' ∘ f ∘ e.symm) ∘ ofComplex) z
  have h2 : ‖A 1 + Complex.I * A Complex.I‖ ≤ 0 := by
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
    have h3 : 0 < ‖A 1 - Complex.I * A Complex.I‖ + 1 := by positivity
    refine (h1 (ε / (‖A 1 - Complex.I * A Complex.I‖ + 1)) (by positivity)).2.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ h3]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  have h4 := norm_le_zero_iff.1 h2
  rw [smul_eq_mul]
  linear_combination (-Complex.I) * h4 + A Complex.I * Complex.I_sq

/-- A real linear map of the plane after a complex linear one. -/
theorem apply_add_I_mul (A : ℂ →L[ℝ] ℂ) (c : ℂ) :
    A c + Complex.I * A (c * Complex.I) = conj c * (A 1 + Complex.I * A Complex.I) ∧
      A c - Complex.I * A (c * Complex.I) = c * (A 1 - Complex.I * A Complex.I) := by
  have h (x y : ℝ) : A (x + y * Complex.I) = x * A 1 + y * A Complex.I := by
    have h1 : (x + y * Complex.I : ℂ) = x • (1 : ℂ) + y • Complex.I := by simp
    rw [h1, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have h1 := Complex.re_add_im c
  have h2 := h c.re c.im
  have h3 := h (-c.im) c.re
  have h4 : c * Complex.I = ((-c.im : ℝ) : ℂ) + c.re * Complex.I := by
    apply Complex.ext <;> simp
  have h5 : conj c = c.re - c.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [h1] at h2
  rw [← h4] at h3
  rw [h2, h3, h5]
  push_cast
  constructor
  · linear_combination (c.im * A Complex.I) * Complex.I_sq
  · linear_combination (c.im * A Complex.I) * Complex.I_sq + (A 1 - Complex.I * A Complex.I) * h1

/-- **A holomorphic change of parameter** does not make the change of the complex structure
larger. -/
theorem IsHolomorphicUpTo.comp_diffeomorph [BorderedRiemannSurface S] [BorderedRiemannSurface T]
    {g : T → Y} (hg : IsHolomorphicUpTo δ g) {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T} (he : IsHolomorphic e) :
    IsHolomorphicUpTo δ (g ∘ e) := by
  refine ⟨hg.1.comp he.1, fun c hc c' hc' z hzim hz => ?_⟩
  obtain ⟨hzt, hzg⟩ := hz
  set p := c.symm (ofComplex z) with hp
  set d := chartAt (EuclideanHalfSpace 2) (e p) with hd
  have hd' : d ∈ atlas (EuclideanHalfSpace 2) T := chart_mem_atlas _ _
  have hde : e p ∈ d.source := mem_chart_source _ _
  have hwim : 0 < (toComplex (d (e p))).im :=
    toComplex_chart_im_pos hd' hde
      ((apply_mem_interior_iff e p).2 (symm_ofComplex_mem_interior hc hzim hzt))
  set F : ℂ → ℂ := toComplex ∘ (d ∘ e ∘ c.symm) ∘ ofComplex with hF
  set G : ℂ → ℂ := toComplex ∘ (c' ∘ g ∘ d.symm) ∘ ofComplex with hG
  have hFo := isOpen_chartDomain he.1 c d
  have hFn := hFo.mem_nhds ⟨hzim, hzt, hde⟩
  have hFd := he.2 c hc d hd'
  have hw : ofComplex (F z) = d (e p) := ofComplex_toComplex _
  obtain ⟨hGd, hGδ⟩ := hg.2 d hd' c' hc' (F z) hwim (by
    rw [hw]
    refine ⟨d.map_source hde, ?_⟩
    rw [mem_preimage, mem_preimage, d.left_inv hde]
    exact hzg)
  have hev : toComplex ∘ (c' ∘ (g ∘ e) ∘ c.symm) ∘ ofComplex =ᶠ[𝓝 z] G ∘ F := by
    filter_upwards [hFn] with u hu
    simp only [hF, hG, Function.comp_apply, ofComplex_toComplex]
    rw [d.left_inv hu.2.2]
  have hFc := ((hFd.contDiffOn (n := ∞) hFo).contDiffAt hFn).restrict_scalars ℝ
  refine ⟨(hGd.comp z hFc).congr_of_eventuallyEq hev, ?_⟩
  have h1 : fderiv ℝ F z Complex.I = fderiv ℝ F z 1 * Complex.I :=
    (differentiableAt_complex_iff_differentiableAt_real.1 (hFd.differentiableAt hFn)).2.trans
      (mul_comm _ _)
  rw [hev.fderiv_eq, fderiv_comp z (hGd.differentiableAt (by simp))
    (hFc.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h1, (apply_add_I_mul _ _).1, (apply_add_I_mul _ _).2, norm_mul,
    norm_mul, Complex.norm_conj, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hGδ (norm_nonneg _)

/-! ### Open sets -/

/-- A map into an open set is holomorphic when it is holomorphic as a map into the surface. -/
theorem isHolomorphic_of_coe {O : Opens T} {f : S → O} (hf : IsHolomorphic fun p => (f p : T)) :
    IsHolomorphic f := by
  refine ⟨continuous_induced_rng.2 hf.1, fun c hc c' hc' => ?_⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 hc'
  obtain rfl := mem_singleton_iff.1 hx
  have h := hf.2 c hc _ (chart_mem_atlas _ (x : T))
  rwa [OpenPartialHomeomorph.subtypeRestr_source]

/-- The restriction of a diffeomorphism to an open set. -/
def restrictOpens (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (O : Opens T) :
    O.comap ⟨e, e.continuous⟩ ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ O where
  toFun p := ⟨e p, p.2⟩
  invFun q := ⟨e.symm q, by
    show e (e.symm q) ∈ O
    rw [e.apply_symm_apply]
    exact q.2⟩
  left_inv p := Subtype.ext (e.symm_apply_apply _)
  right_inv q := Subtype.ext (e.apply_symm_apply _)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff O _).1 (e.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    (e.symm.contMDiff.comp contMDiff_subtype_val)

/-- An open subset of a Riemann surface with boundary is one. -/
theorem borderedRiemannSurface_opens [BorderedRiemannSurface S] (O : Opens S) :
    BorderedRiemannSurface O where
  isHolomorphicInside := fun c hc c' hc' => by
    have h : IsHolomorphic (id : O → O) := isHolomorphic_of_coe
      (isHolomorphic_comp_coe BorderedRiemannSurface.isBiholomorphism_refl.1 O)
    exact h.2 c hc c' hc'

/-- A surface is diffeomorphic to the whole surface as an open set. -/
def topDiffeo (S : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] :
    S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (⊤ : Opens S) where
  toFun p := ⟨p, trivial⟩
  invFun p := p
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff ⊤ _).1 contMDiff_id
  contMDiff_invFun := contMDiff_subtype_val

/-- On the whole surface, as an open set, a map changes the complex structure as on the surface. -/
theorem isHolomorphicUpTo_top_iff [BorderedRiemannSurface S] {f : S → Y} :
    IsHolomorphicUpTo δ (fun p : (⊤ : Opens S) => f p) ↔ IsHolomorphicUpTo δ f := by
  have := borderedRiemannSurface_opens (⊤ : Opens S)
  exact ⟨fun h => h.comp_diffeomorph (e := topDiffeo S) (isHolomorphic_of_coe
    isBiholomorphism_refl.1), fun h => h.comp_diffeomorph (e := (topDiffeo S).symm)
      (isHolomorphic_comp_coe isBiholomorphism_refl.1 ⊤)⟩

end SkeinCount
