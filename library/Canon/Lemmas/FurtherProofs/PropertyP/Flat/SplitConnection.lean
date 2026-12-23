/-
The derivative along a parallel field is bounded by the deformation operator of a connection without
curvature along the field.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.OddTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Conjugation
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndCoercive
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Hessian

/-!
# Covariant derivatives along a parallel field

Let the field `e p` of a frame in dimension four be parallel, and let the curvature of a connection
vanish on `e p` and every other field.  The covariant derivative of a form along `e p` is then
orthogonal in `L²` to the rest of the deformation operator, up to the symbol of the field.  So it is
bounded by the operator.

## Main definition

* `FurtherProofs.PropertyP.formCovDeriv e A w k`: the covariant derivative of a form.

## Main result

* `FurtherProofs.PropertyP.IsParallelField.integral_covDeriv_sq_le`: the estimate.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {A : Fin 4 → M → ℍ[ℝ]} {u v w : M → FormSpace}
  {p : Fin 4} {x : M}

/-- The covariant derivative of the form `w` along the field `k`, which acts on its coefficients. -/
def formCovDeriv (e : Fin 4 → (x : M) → TangentSpace I x) (A : Fin 4 → M → ℍ[ℝ])
    (w : M → FormSpace) (k : Fin 4) (x : M) : FormSpace :=
  frameDeriv e k w x + mapForm (bracketWith (A k x)) (w x)

theorem formCovDeriv_apply (hw : MDifferentiableAt I 𝓘(ℝ, FormSpace) w x) (k i : Fin 4) :
    formCovDeriv e A w k x i = covDeriv e A (fun y => w y i) k x := by
  have h := frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i) hw
  exact congrArg (· + ⁅A k x, w x i⁆) h.symm

/-- The bracket with an imaginary quaternion is skew on forms. -/
theorem inner_mapForm_bracketWith {b : ℍ[ℝ]} (hb : b.re = 0) (a c : FormSpace) :
    ⟪mapForm (bracketWith b) a, c⟫ = -⟪a, mapForm (bracketWith b) c⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => inner_lie_left hb _ _

/-- The derivative of an inner product of forms. -/
private theorem frameDeriv_inner (hA0 : (A p x).re = 0)
    (hu : MDifferentiableAt I 𝓘(ℝ, FormSpace) u x) (hv : MDifferentiableAt I 𝓘(ℝ, FormSpace) v x) :
    frameDeriv e p (fun y => ⟪u y, v y⟫) x =
      ⟪formCovDeriv e A u p x, v x⟫ + ⟪u x, formCovDeriv e A v p x⟫ := by
  refine (frameDeriv_fun_bilin e p (innerSL ℝ : FormSpace →L[ℝ] FormSpace →L[ℝ] ℝ) hu hv).trans ?_
  rw [formCovDeriv, formCovDeriv, inner_add_left, inner_add_right, inner_mapForm_bracketWith hA0,
    innerSL_apply_apply ℝ, innerSL_apply_apply ℝ]
  ring

/-- The covariant derivative commutes with operators on forms which are constant along the field and
commute with linear maps of the coefficients. -/
private theorem formCovDeriv_clm {L : M → FormSpace →L[ℝ] FormSpace}
    (hL : MDifferentiableAt I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) L x) (h0 : frameDeriv e p L x = 0)
    (hc : ∀ T a, L x (mapForm T a) = mapForm T (L x a))
    (hv : MDifferentiableAt I 𝓘(ℝ, FormSpace) v x) :
    formCovDeriv e A (fun y => L y (v y)) p x = L x (formCovDeriv e A v p x) := by
  have h := frameDeriv_fun_bilin e p (.id ℝ (FormSpace →L[ℝ] FormSpace)) hL hv
  rw [h0] at h
  rw [formCovDeriv, formCovDeriv, map_add, hc]
  refine congrArg (· + _) (h.trans ?_)
  simp

/-- The covariant derivative of a form vanishes off its support. -/
theorem formCovDeriv_eq_zero (k : Fin 4) (hx : x ∉ tsupport w) :
    formCovDeriv e A w k x = 0 := by
  rw [formCovDeriv, frameDeriv_eq_zero_of_notMem_tsupport e k hx,
    image_eq_zero_of_notMem_tsupport hx, map_zero, add_zero]

variable [IsManifold I ∞ M] {he : IsLocalFrameOn I E ∞ e univ}

/-- The covariant derivative of a smooth form is smooth. -/
theorem contMDiff_formCovDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (k : Fin 4) :
    ContMDiff I 𝓘(ℝ, FormSpace) ∞ (formCovDeriv e A w k) := by
  have h1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun x => bracketWith (A k x) :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip).contDiff.comp_contMDiff
      (hA k)
  have h2 : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ fun x => mapForm (bracketWith (A k x)) :=
    ContDiff.comp_contMDiff (g := mapForm) isBoundedLinearMap_mapForm.contDiff h1
  exact (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hw).add
    (contMDiff_bilin (.id ℝ (FormSpace →L[ℝ] FormSpace)) h2 hw)

/-- The rest of the deformation operator, without the covariant derivative along the field `p`. -/
private def covRest (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ]) (p : Fin 4)
    (w : M → FormSpace) (x : M) : FormSpace :=
  ∑ k ∈ Finset.univ.erase p, deformationSymbol k (formCovDeriv e A w k x) +
    deformationPotential he 0 x (w x)

private theorem deformationAt_eq (p : Fin 4) (w : M → FormSpace) (x : M) :
    deformationAt he A w x =
      deformationSymbol p (formCovDeriv e A w p x) + covRest he A p w x := by
  rw [covRest, ← add_assoc, Finset.add_sum_erase _ (fun k => deformationSymbol k
    (formCovDeriv e A w k x)) (Finset.mem_univ p), deformationAt, deformationPotential_eq,
    _root_.add_apply, formBracket_eq_sum]
  simp only [formCovDeriv, map_add, Finset.sum_add_distrib]
  abel

private theorem covRest_eq_zero (hx : x ∉ tsupport w) : covRest he A p w x = 0 := by
  rw [covRest, image_eq_zero_of_notMem_tsupport hx, map_zero, add_zero]
  exact Finset.sum_eq_zero fun k _ => by rw [formCovDeriv_eq_zero k hx, map_zero]

/-- The brackets with the connection are symmetric against the symbol of the field. -/
private theorem inner_covRest_sub (hA0 : ∀ i x, (A i x).re = 0) (u v : M → FormSpace) (x : M) :
    ⟪deformationSymbol p (u x), covRest he A p v x⟫ -
      ⟪deformationSymbol p (v x), covRest he A p u x⟫ =
    ⟪deformationSymbol p (u x),
        restOperator e deformationSymbol (deformationPotential he 0) p v x⟫ -
      ⟪deformationSymbol p (v x),
        restOperator e deformationSymbol (deformationPotential he 0) p u x⟫ := by
  have h1 : ∀ k ∈ Finset.univ.erase p, ⟪deformationSymbol p (u x),
      deformationSymbol k (mapForm (bracketWith (A k x)) (v x))⟫ =
      ⟪deformationSymbol p (v x), deformationSymbol k (mapForm (bracketWith (A k x)) (u x))⟫ :=
    fun k hk => by
      have h2 := isDiracSymbol_deformationSymbol.inner_add_inner p k (v x)
        (mapForm (bracketWith (A k x)) (u x))
      have h3 : ∀ a b : FormSpace, ⟪a, mapForm (bracketWith (A k x)) b⟫ =
          -⟪mapForm (bracketWith (A k x)) a, b⟫ := fun a b =>
        (neg_eq_iff_eq_neg.2 (inner_mapForm_bracketWith (hA0 k x) a b)).symm
      rw [if_neg (Finset.ne_of_mem_erase hk).symm] at h2
      rw [eq_neg_of_add_eq_zero_left h2, deformationSymbol_mapForm, deformationSymbol_mapForm,
        h3 (deformationSymbol k (v x)), neg_neg, real_inner_comm]
  simp only [covRest, restOperator, formCovDeriv, map_add, Finset.sum_add_distrib, inner_add_right,
    inner_sum, Finset.sum_congr rfl h1]
  ring

variable [FiniteDimensional ℝ E]

/-- The covariant derivatives commute where the curvature vanishes. -/
private theorem formCovDeriv_comm [BoundarylessManifold I M] (h : IsParallelField he p)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) {k : Fin 4}
    (hF : curvature he A p k x = 0) :
    formCovDeriv e A (formCovDeriv e A w k) p x = formCovDeriv e A (formCovDeriv e A w p) k x := by
  have hd : ∀ l y, MDifferentiableAt I 𝓘(ℝ, FormSpace) (formCovDeriv e A w l) y := fun l y =>
    (contMDiff_formCovDeriv he hA hw l y).mdifferentiableAt (by simp)
  have hi : ∀ l i, (fun y => formCovDeriv e A w l y i) = covDeriv e A (fun y => w y i) l :=
    fun l i => funext fun y => formCovDeriv_apply ((hw y).mdifferentiableAt (by simp)) l i
  ext i : 1
  have hc := homDeriv_comm he hA hA ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contMDiff.comp
    hw) p k x
  simp only [h.left_eq_zero, zero_smul, Finset.sum_const_zero, sub_zero, hF, zero_mul, mul_zero,
    ← covDeriv_eq_homDeriv] at hc
  rw [formCovDeriv_apply (hd k x), formCovDeriv_apply (hd p x), hi, hi]
  exact sub_eq_zero.1 hc

namespace IsParallelField

variable (h : IsParallelField he p)

include h

private theorem contMDiff_covRest (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) :
    ContMDiff I 𝓘(ℝ, FormSpace) ∞ (covRest he A p w) :=
  (ContMDiff.sum fun k _ => (deformationSymbol k).contMDiff.comp
    (contMDiff_formCovDeriv he hA hw k)).add
      (contMDiff_bilin (.id ℝ (FormSpace →L[ℝ] FormSpace)) h.isSplitField.contMDiff hw)

variable [BoundarylessManifold I M]

/-- The covariant derivative along the field commutes with the rest of the operator. -/
private theorem formCovDeriv_covRest (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hF : ∀ i, curvature he A p i x = 0) :
    formCovDeriv e A (covRest he A p w) p x = covRest he A p (formCovDeriv e A w p) x := by
  have hs := h.isSplitField
  have hd : ∀ k, MDifferentiableAt I 𝓘(ℝ, FormSpace) (formCovDeriv e A w k) x := fun k =>
    (contMDiff_formCovDeriv he hA hw k x).mdifferentiableAt (by simp)
  have h1 : ∀ k, formCovDeriv e A (fun y => deformationSymbol k (formCovDeriv e A w k y)) p x =
      deformationSymbol k (formCovDeriv e A (formCovDeriv e A w p) k x) := fun k => by
    rw [← formCovDeriv_comm h hA hw (hF k)]
    exact formCovDeriv_clm mdifferentiableAt_const (frameDeriv_fun_const ..)
      (fun T a => deformationSymbol_mapForm T k a) (hd k)
  have h2 : formCovDeriv e A (fun y => deformationPotential he 0 y (w y)) p x =
      deformationPotential he 0 x (formCovDeriv e A w p x) :=
    formCovDeriv_clm ((hs.contMDiff x).mdifferentiableAt (by simp)) (hs.frameDeriv_eq_zero x)
      (deformationPotential_zero_mapForm he x) ((hw x).mdifferentiableAt (by simp))
  have h3 : ∀ k, MDifferentiableAt I 𝓘(ℝ, FormSpace)
      (fun y => deformationSymbol k (formCovDeriv e A w k y)) x := fun k =>
    (((deformationSymbol k).contMDiff.comp (contMDiff_formCovDeriv he hA hw k)) x).mdifferentiableAt
      (by simp)
  have h4 : frameDeriv e p (covRest he A p w) x = ∑ k ∈ Finset.univ.erase p,
      frameDeriv e p (fun y => deformationSymbol k (formCovDeriv e A w k y)) x +
        frameDeriv e p (fun y => deformationPotential he 0 y (w y)) x := by
    rw [← frameDeriv_finsetSum e p _ fun k _ => h3 k]
    exact frameDeriv_fun_add e p ((ContMDiff.sum fun k _ => (deformationSymbol k).contMDiff.comp
      (contMDiff_formCovDeriv he hA hw k)) x |>.mdifferentiableAt (by simp))
        ((contMDiff_bilin (.id ℝ (FormSpace →L[ℝ] FormSpace)) hs.contMDiff hw x).mdifferentiableAt
          (by simp))
  have h5 : ∀ v, formCovDeriv e A v p x =
      frameDeriv e p v x + mapForm (bracketWith (A p x)) (v x) := fun _ => rfl
  rw [h5, h4, covRest, covRest, ← h2, ← Finset.sum_congr rfl fun k _ => h1 k, map_add, map_sum]
  simp only [h5, Finset.sum_add_distrib]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem integrable_inner_covRest (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hu : ContMDiff I 𝓘(ℝ, FormSpace) ∞ u) (huc : HasCompactSupport u)
    (hv : ContMDiff I 𝓘(ℝ, FormSpace) ∞ v) :
    Integrable (fun x => ⟪deformationSymbol p (u x), covRest he A p v x⟫) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact (((deformationSymbol p).continuous.comp hu.continuous).inner
    (h.contMDiff_covRest hA hv).continuous).integrable_of_hasCompactSupport
      (huc.mono fun x hx h0 => hx (by simp [h0]))

/-- The rest of the operator is symmetric. -/
private theorem integral_inner_covRest (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) (hu : ContMDiff I 𝓘(ℝ, FormSpace) ∞ u)
    (huc : HasCompactSupport u) (hv : ContMDiff I 𝓘(ℝ, FormSpace) ∞ v)
    (hvc : HasCompactSupport v) :
    ∫ x, ⟪deformationSymbol p (u x), covRest he A p v x⟫ ∂frameVolume e =
      ∫ x, ⟪deformationSymbol p (v x), covRest he A p u x⟫ ∂frameVolume e := by
  have hs := h.isSplitField
  rw [← sub_eq_zero, ← integral_sub (h.integrable_inner_covRest hA hu huc hv)
    (h.integrable_inner_covRest hA hv hvc hu)]
  simp only [inner_covRest_sub hA0]
  rw [integral_sub (hs.integrable_inner_restOperator hu huc hv)
    (hs.integrable_inner_restOperator hv hvc hu),
    hs.integral_inner_restOperator isDiracSymbol_deformationSymbol hu huc hv hvc, sub_self]

/-- The covariant derivative along the field and the rest of the operator are orthogonal. -/
private theorem integral_inner_eq_zero (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwc : HasCompactSupport w) (hF : ∀ i, ∀ x ∈ tsupport w, curvature he A p i x = 0) :
    ∫ x, ⟪deformationSymbol p (formCovDeriv e A w p x), covRest he A p w x⟫ ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hp := contMDiff_formCovDeriv he hA hw p
  have hpc : HasCompactSupport (formCovDeriv e A w p) :=
    hwc.mono' fun x hx => by_contra fun hxn => hx (formCovDeriv_eq_zero p hxn)
  have hr := h.contMDiff_covRest hA hw
  have hγ : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun x => deformationSymbol p (w x) :=
    (deformationSymbol p).contMDiff.comp hw
  have h1 := integral_frameDeriv_add_frameDivergence_smul he p
    (h := fun x => ⟪deformationSymbol p (w x), covRest he A p w x⟫)
    ((contMDiff_bilin ((innerSL ℝ : FormSpace →L[ℝ] FormSpace →L[ℝ] ℝ)) hγ hr).of_le (by simp))
    (hwc.mono fun x hx h0 => hx (by simp [h0]))
  have h2 : ∀ x, frameDeriv e p (fun x => ⟪deformationSymbol p (w x), covRest he A p w x⟫) x =
      ⟪deformationSymbol p (formCovDeriv e A w p x), covRest he A p w x⟫ +
        ⟪deformationSymbol p (w x), covRest he A p (formCovDeriv e A w p) x⟫ := fun x => by
    rw [frameDeriv_inner (hA0 p x) ((hγ x).mdifferentiableAt (by simp))
      ((hr x).mdifferentiableAt (by simp)), formCovDeriv_clm mdifferentiableAt_const
        (frameDeriv_fun_const ..) (fun T a => deformationSymbol_mapForm T p a)
        ((hw x).mdifferentiableAt (by simp))]
    by_cases hx : x ∈ tsupport w
    · rw [h.formCovDeriv_covRest hA hw fun i => hF i x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp only [h.isSplitField.frameDivergence_eq_zero, zero_smul, add_zero, h2] at h1
  rw [integral_add (h.integrable_inner_covRest hA hp hpc hw)
    (h.integrable_inner_covRest hA hw hwc hp),
    h.integral_inner_covRest hA hA0 hw hwc hp hpc] at h1
  linarith

/-- **The covariant derivative along the field is bounded by the deformation operator**, if the
curvature vanishes on the field and every other one. -/
theorem integral_covDeriv_sq_le (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwc : HasCompactSupport w) (hF : ∀ i, ∀ x ∈ tsupport w, curvature he A p i x = 0) :
    ∫ x, ∑ k, ‖covDeriv e A (fun y => w y k) p x‖ ^ 2 ∂frameVolume e ≤
      ∫ x, ‖deformationAt he A w x‖ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hp := contMDiff_formCovDeriv he hA hw p
  have hpc : HasCompactSupport (formCovDeriv e A w p) :=
    hwc.mono' fun x hx => by_contra fun hxn => hx (formCovDeriv_eq_zero p hxn)
  have hr := (h.contMDiff_covRest hA hw).continuous
  have hrc : HasCompactSupport (covRest he A p w) :=
    hwc.mono' fun x hx => by_contra fun hxn => hx (covRest_eq_zero hxn)
  have h0 : ∀ x, ∑ k, ‖covDeriv e A (fun y => w y k) p x‖ ^ 2 = ‖formCovDeriv e A w p x‖ ^ 2 :=
    fun x => by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun k _ => by
        rw [formCovDeriv_apply ((hw x).mdifferentiableAt (by simp))]
  have hs : ∀ x, ‖deformationAt he A w x‖ ^ 2 = ‖formCovDeriv e A w p x‖ ^ 2 +
      (2 * ⟪deformationSymbol p (formCovDeriv e A w p x), covRest he A p w x⟫ +
        ‖covRest he A p w x‖ ^ 2) := fun x => by
    rw [deformationAt_eq p, ← add_assoc,
      ← isDiracSymbol_deformationSymbol.norm_map p (formCovDeriv e A w p x)]
    exact norm_add_sq_real _ _
  have i1 : Integrable (fun x => ‖formCovDeriv e A w p x‖ ^ 2) (frameVolume e) :=
    (hp.continuous.memLp_of_hasCompactSupport hpc).norm.integrable_sq
  have i2 : Integrable (fun x => ‖covRest he A p w x‖ ^ 2) (frameVolume e) :=
    (hr.memLp_of_hasCompactSupport hrc).norm.integrable_sq
  have i3 := (h.integrable_inner_covRest hA hp hpc hw).const_mul 2
  have i4 : Integrable (fun x =>
      2 * ⟪deformationSymbol p (formCovDeriv e A w p x), covRest he A p w x⟫ +
        ‖covRest he A p w x‖ ^ 2) (frameVolume e) := i3.add i2
  simp only [h0, hs]
  rw [integral_add i1 i4, integral_add i3 i2, integral_const_mul,
    h.integral_inner_eq_zero hA hA0 hw hwc hF, mul_zero, zero_add]
  exact le_add_of_nonneg_right (integral_nonneg fun x => sq_nonneg _)

end IsParallelField

end FurtherProofs.PropertyP
