/-
Gårding's inequality for the deformation operators of all connections, with one constant.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.SplitConnection
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Kato

/-!
# Gårding's inequality for all connections

The covariant derivatives of a form with compact support are bounded in `L²` by the deformation
operator of the connection, the form, and the curvature on its support.  The constant depends only
on the structure functions of the frame, since the connection enters the formula of Weitzenböck
through its curvature.  So, by the inequalities of Sobolev and Kato, one constant also serves for
the norm in `L⁴`, if the curvature is small on the support.

## Main results

* `FurtherProofs.PropertyP.formCovDeriv_formCovDeriv_sub`: the commutator of the covariant
  derivatives.
* `FurtherProofs.PropertyP.exists_integral_formCovDeriv_sq_le`: Gårding's inequality.
* `FurtherProofs.PropertyP.exists_eLpNorm_four_le`: the estimate in `L⁴`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The formula of Weitzenböck for the values at a point. -/
private theorem sum_inner_symbol {ι V W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {γ : ι → V →L[ℝ] W}
    (hγ : IsDiracSymbol γ) (a : V) (b : ι → ι → V) :
    ∑ i, ⟪γ i a, ∑ j, γ j (b i j)⟫ =
      ∑ i, ⟪a, b i i⟫ + 2⁻¹ * ∑ i, ∑ j, ⟪γ i a, γ j (b i j - b j i)⟫ := by
  have h1 : ∑ i, ∑ j, ⟪γ i a, γ j (b j i)⟫ = ∑ i, ∑ j, ⟪γ j a, γ i (b i j)⟫ := Finset.sum_comm
  have h2 : ∑ i, ∑ j, ⟪γ i a, γ j (b i j)⟫ + ∑ i, ∑ j, ⟪γ j a, γ i (b i j)⟫ =
      2 * ∑ i, ⟪a, b i i⟫ := by
    simp only [← Finset.sum_add_distrib, hγ.inner_add_inner, Finset.mul_sum]
    simp
  simp only [inner_sum, map_sub, inner_sub_right, Finset.sum_sub_distrib, h1]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {A : Fin 4 → M → ℍ[ℝ]} {u v w : M → FormSpace} {x : M}

private theorem formCovDeriv_symbol (hv : ContMDiff I 𝓘(ℝ, FormSpace) ∞ v) (i j : Fin 4) (x : M) :
    formCovDeriv e A (fun y => deformationSymbol j (v y)) i x =
      deformationSymbol j (formCovDeriv e A v i x) := by
  rw [formCovDeriv, formCovDeriv, map_add, deformationSymbol_mapForm,
    frameDeriv_clm_apply e i (deformationSymbol j) (hv.mdifferentiableAt (by simp))]

private theorem formCovDeriv_sum_symbol {f : Fin 4 → M → FormSpace}
    (hf : ∀ j, ContMDiff I 𝓘(ℝ, FormSpace) ∞ (f j)) (i : Fin 4) (x : M) :
    formCovDeriv e A (fun y => ∑ j, deformationSymbol j (f j y)) i x =
      ∑ j, deformationSymbol j (formCovDeriv e A (f j) i x) := by
  have h := frameDeriv_finsetSum e i Finset.univ (f := fun j y => deformationSymbol j (f j y))
    fun j _ => ((deformationSymbol j).contMDiff.comp (hf j) x).mdifferentiableAt (by simp)
  simp only [← formCovDeriv_symbol (hf _)]
  simp only [formCovDeriv, map_sum, Finset.sum_add_distrib, h]

variable [IsManifold I ∞ M] {he : IsLocalFrameOn I E ∞ e univ} {N : ℝ}

private theorem deformationAt_eq_zero (hx : x ∉ tsupport w) : deformationAt he A w x = 0 := by
  simp [deformationAt, image_eq_zero_of_notMem_tsupport hx,
    frameDeriv_eq_zero_of_notMem_tsupport e _ hx]

/-- The principal part of the deformation operator, up to a term of order zero. -/
private theorem norm_sum_formCovDeriv_sq_le (hN : ∀ i j k, |structureFunction he i j k x| ≤ N) :
    ‖∑ i, deformationSymbol i (formCovDeriv e A w i x)‖ ^ 2 ≤
      2 * ‖deformationAt he A w x‖ ^ 2 + 8192 * N ^ 2 * ‖w x‖ ^ 2 := by
  have h1 : ∑ i, deformationSymbol i (formCovDeriv e A w i x) =
      deformationAt he A w x - deformationPotential he 0 x (w x) := by
    rw [deformationAt, deformationPotential_eq, _root_.add_apply, formBracket_eq_sum]
    simp only [formCovDeriv, map_add, Finset.sum_add_distrib]
    abel
  have h2 : ‖deformationPotential he 0 x (w x)‖ ≤ 64 * N * ‖w x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_deformationPotential_le hN fun i => (norm_zero (E := ℍ[ℝ])).le).trans_eq
        (by rw [add_zero])) (norm_nonneg _))
  have h3 := norm_sub_le (deformationAt he A w x) (deformationPotential he 0 x (w x))
  rw [h1]
  nlinarith [norm_nonneg (deformationAt he A w x - deformationPotential he 0 x (w x)),
    sq_nonneg (‖deformationAt he A w x‖ - 64 * N * ‖w x‖),
    norm_nonneg (deformationPotential he 0 x (w x)), norm_nonneg (deformationAt he A w x)]

/-- The terms with at most one derivative in the formula of Weitzenböck. -/
private def lowerTerms (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ])
    (w : M → FormSpace) (x : M) : ℝ :=
  2⁻¹ * ∑ i, ∑ j, ⟪deformationSymbol i (w x), deformationSymbol j
      (∑ k, structureFunction he i j k x • formCovDeriv e A w k x +
        mapForm (bracketWith (curvature he A i j x)) (w x))⟫ +
    ∑ i, frameDivergence he i x * (⟪deformationSymbol i (w x),
      ∑ j, deformationSymbol j (formCovDeriv e A w j x)⟫ - ⟪w x, formCovDeriv e A w i x⟫)

private theorem lowerTerms_le (hN : ∀ i j k, |structureFunction he i j k x| ≤ N) :
    lowerTerms he A w x ≤ 2⁻¹ * ∑ k, ‖formCovDeriv e A w k x‖ ^ 2 + 3200 * N ^ 2 * ‖w x‖ ^ 2 +
      (∑ i, ∑ j, ‖curvature he A i j x‖) * ‖w x‖ ^ 2 := by
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 0 0)
  have hσ := isDiracSymbol_deformationSymbol.norm_map
  set p := fun k => formCovDeriv e A w k x
  set P := ∑ k, ‖p k‖ with hP
  have hp (k) : ‖p k‖ ≤ P :=
    Finset.single_le_sum (f := fun k => ‖p k‖) (fun k _ => norm_nonneg _) (Finset.mem_univ k)
  have hP2 : P ^ 2 ≤ 4 * ∑ k, ‖p k‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ‖p k‖)
  have h1 (i j) : ⟪deformationSymbol i (w x), deformationSymbol j
      (∑ k, structureFunction he i j k x • p k +
        mapForm (bracketWith (curvature he A i j x)) (w x))⟫ ≤
      ‖w x‖ * (N * P + 2 * ‖curvature he A i j x‖ * ‖w x‖) := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [hσ, hσ]
    refine mul_le_mul_of_nonneg_left (norm_add_le_of_le ?_ ?_) (norm_nonneg _)
    · rw [hP, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hN i j k) (norm_nonneg _)
    · refine (norm_mapForm_apply_le _ _).trans (mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) (norm_nonneg _))
      rw [mul_assoc]
      exact norm_commutator_le _ v
  have h2 (i) : frameDivergence he i x * (⟪deformationSymbol i (w x),
      ∑ j, deformationSymbol j (p j)⟫ - ⟪w x, p i⟫) ≤ 4 * N * (‖w x‖ * P + ‖w x‖ * P) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
      hN j i j).trans_eq (by simp))) ((abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _
        _).trans ?_) ((abs_real_inner_le_norm _ _).trans ?_))) (abs_nonneg _) (by positivity)
    · rw [hσ]
      exact mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun j _ => (hσ j _).le) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_left (hp i) (norm_nonneg _)
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 i j
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  have h5 : ∑ i, ∑ j, ‖w x‖ * (N * P + 2 * ‖curvature he A i j x‖ * ‖w x‖) =
      16 * (N * ‖w x‖ * P) + 2 * ((∑ i, ∑ j, ‖curvature he A i j x‖) * ‖w x‖ ^ 2) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    push_cast
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h5] at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  push_cast at h4
  have h6 := sq_nonneg (P - 160 * (N * ‖w x‖))
  simp only [lowerTerms]
  nlinarith

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- **The commutator of the covariant derivatives** of a form. -/
theorem formCovDeriv_formCovDeriv_sub (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (i j : Fin 4)
    (x : M) :
    formCovDeriv e A (formCovDeriv e A w j) i x - formCovDeriv e A (formCovDeriv e A w i) j x =
      ∑ k, structureFunction he i j k x • formCovDeriv e A w k x +
        mapForm (bracketWith (curvature he A i j x)) (w x) := by
  have hd (l) : MDifferentiableAt I 𝓘(ℝ, FormSpace) (formCovDeriv e A w l) x :=
    (contMDiff_formCovDeriv he hA hw l x).mdifferentiableAt (by simp)
  have hi (l m) : (fun y => formCovDeriv e A w l y m) = covDeriv e A (fun y => w y m) l :=
    funext fun y => formCovDeriv_apply ((hw y).mdifferentiableAt (by simp)) l m
  ext m : 1
  have hc := homDeriv_comm he hA hA ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) m).contMDiff.comp
    hw) i j x
  simp only [← covDeriv_eq_homDeriv] at hc
  rw [PiLp.sub_apply, formCovDeriv_apply (hd j), formCovDeriv_apply (hd i), hi, hi, PiLp.add_apply,
    mapForm_apply, bracketWith_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, formCovDeriv_apply ((hw x).mdifferentiableAt (by simp))]
  exact sub_eq_iff_eq_add'.1 hc

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Continuous functions which vanish off the support of a form are integrable. -/
private theorem integrable_of_tsupport (he : IsLocalFrameOn I E ∞ e univ) (hw : HasCompactSupport w)
    {f : M → ℝ} (hf : Continuous f) (h : ∀ x ∉ tsupport w, f x = 0) :
    Integrable f (frameVolume e) :=
  have := isLocallyFiniteMeasure_frameVolume he
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hw h)

/-- The covariant derivative by parts. -/
private theorem integral_inner_formCovDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0) (i : Fin 4)
    (hu : ContMDiff I 𝓘(ℝ, FormSpace) ∞ u) (hv : ContMDiff I 𝓘(ℝ, FormSpace) ∞ v)
    (huc : HasCompactSupport u) :
    ∫ x, ⟪formCovDeriv e A u i x, v x⟫ ∂frameVolume e =
      -∫ x, ⟪u x, formCovDeriv e A v i x + frameDivergence he i x • v x⟫ ∂frameVolume e := by
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he i
  have hint {z : M → FormSpace} (hz : Continuous z) :
      Integrable (fun x => ⟪u x, z x + frameDivergence he i x • v x⟫) (frameVolume e) :=
    integrable_of_tsupport he huc (hu.continuous.inner
      (hz.fun_add ((continuous_frameDivergence he i).fun_smul hv.continuous))) fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx]
  have h1 := FrameDiracType.integral_inner_frameDeriv he i hu hv huc
  rw [eq_neg_iff_add_eq_zero, ← integral_add (integrable_of_tsupport he huc
    ((contMDiff_frameDeriv hei hu).continuous.inner hv.continuous) fun x hx => by
      simp [frameDeriv_eq_zero_of_notMem_tsupport e i hx])
    (hint (contMDiff_frameDeriv hei hv).continuous)] at h1
  rw [eq_neg_iff_add_eq_zero, ← integral_add (integrable_of_tsupport he huc
    ((contMDiff_formCovDeriv he hA hu i).continuous.inner hv.continuous) fun x hx => by
      simp [formCovDeriv_eq_zero i hx]) (hint (contMDiff_formCovDeriv he hA hv i).continuous), ← h1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [formCovDeriv, inner_add_left, inner_add_right, inner_mapForm_bracketWith (hA0 i x)]
  ring

/-- **The formula of Weitzenböck** for the principal part of the deformation operator. -/
private theorem integral_sum_sq_formCovDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hwc : HasCompactSupport w) :
    Integrable (lowerTerms he A w) (frameVolume e) ∧
      ∫ x, ∑ i, ‖formCovDeriv e A w i x‖ ^ 2 ∂frameVolume e =
        ∫ x, ‖∑ i, deformationSymbol i (formCovDeriv e A w i x)‖ ^ 2 ∂frameVolume e +
          ∫ x, lowerTerms he A w x ∂frameVolume e := by
  set p := formCovDeriv e A w with hp
  set D : M → FormSpace := fun x => ∑ i, deformationSymbol i (p i x) with hD
  have hps : ∀ i, ContMDiff I 𝓘(ℝ, FormSpace) ∞ (p i) := contMDiff_formCovDeriv he hA hw
  have hDs : ContMDiff I 𝓘(ℝ, FormSpace) ∞ D :=
    .sum fun i _ => (deformationSymbol i).contMDiff.comp (hps i)
  have hp0 (i) : ∀ x ∉ tsupport w, p i x = 0 := fun x hx => formCovDeriv_eq_zero i hx
  have hc {z : M → FormSpace} (hz : ContMDiff I 𝓘(ℝ, FormSpace) ∞ z) (i) :
      Continuous fun x => formCovDeriv e A z i x + frameDivergence he i x • z x :=
    (contMDiff_formCovDeriv he hA hz i).continuous.add
      ((continuous_frameDivergence he i).fun_smul hz.continuous)
  have i1 (i) : Integrable (fun x => ⟪deformationSymbol i (w x),
      formCovDeriv e A D i x + frameDivergence he i x • D x⟫) (frameVolume e) :=
    integrable_of_tsupport he hwc (((deformationSymbol i).continuous.comp hw.continuous).inner
      (hc hDs i)) fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have i2 (i) : Integrable (fun x => ⟪w x,
      formCovDeriv e A (p i) i x + frameDivergence he i x • p i x⟫) (frameVolume e) :=
    integrable_of_tsupport he hwc (hw.continuous.inner (hc (hps i) i)) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have i3 (i) : Integrable (fun x => ⟪deformationSymbol i (p i x), D x⟫) (frameVolume e) :=
    integrable_of_tsupport he hwc (((deformationSymbol i).continuous.comp (hps i).continuous).inner
      hDs.continuous) fun x hx => by simp [hp0 i x hx]
  have i4 (i) : Integrable (fun x => ‖p i x‖ ^ 2) (frameVolume e) :=
    integrable_of_tsupport he hwc ((hps i).continuous.norm.pow 2) fun x hx => by simp [hp0 i x hx]
  have h1 (i) : ∫ x, ⟪deformationSymbol i (p i x), D x⟫ ∂frameVolume e =
      -∫ x, ⟪deformationSymbol i (w x), formCovDeriv e A D i x + frameDivergence he i x • D x⟫
        ∂frameVolume e := by
    refine .trans (integral_congr_ae (.of_forall fun x => ?_)) (integral_inner_formCovDeriv he hA
      hA0 i (u := fun y => deformationSymbol i (w y)) ((deformationSymbol i).contMDiff.comp hw) hDs
      (hwc.mono fun x hx h0 => hx (by simp [h0])))
    simp only [formCovDeriv_symbol hw, hp]
  have h2 (i) : ∫ x, ‖p i x‖ ^ 2 ∂frameVolume e =
      -∫ x, ⟪w x, formCovDeriv e A (p i) i x + frameDivergence he i x • p i x⟫ ∂frameVolume e := by
    rw [← integral_inner_formCovDeriv he hA hA0 i hw (hps i) hwc]
    exact integral_congr_ae (.of_forall fun x => (real_inner_self_eq_norm_sq _).symm)
  have h3 : ∫ x, ‖D x‖ ^ 2 ∂frameVolume e = -∫ x, ∑ i, ⟪deformationSymbol i (w x),
      formCovDeriv e A D i x + frameDivergence he i x • D x⟫ ∂frameVolume e := by
    rw [integral_finsetSum _ fun i _ => i1 i, ← Finset.sum_neg_distrib,
      ← Finset.sum_congr rfl fun i _ => h1 i, ← integral_finsetSum _ fun i _ => i3 i]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [← sum_inner, ← real_inner_self_eq_norm_sq, hD])
  have h4 : lowerTerms he A w = fun x => ∑ i, ⟪deformationSymbol i (w x),
      formCovDeriv e A D i x + frameDivergence he i x • D x⟫ - ∑ i, ⟪w x,
        formCovDeriv e A (p i) i x + frameDivergence he i x • p i x⟫ := funext fun x => by
    have h5 := sum_inner_symbol isDiracSymbol_deformationSymbol (w x)
      fun i j => formCovDeriv e A (p j) i x
    simp only [← formCovDeriv_sum_symbol hps] at h5
    simp only [hp, formCovDeriv_formCovDeriv_sub he hA hw] at h5
    simp only [inner_add_right, inner_smul_right, Finset.sum_add_distrib, hD, hp, h5, mul_sub,
      Finset.sum_sub_distrib, lowerTerms]
    ring
  have i5 := integrable_finsetSum Finset.univ fun i _ => i1 i
  have i6 := integrable_finsetSum Finset.univ fun i _ => i2 i
  refine ⟨h4 ▸ i5.sub i6, ?_⟩
  rw [h3, integral_finsetSum _ fun i _ => i4 i, Finset.sum_congr rfl fun i _ => h2 i,
    Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => i2 i, eq_neg_add_iff_add_eq,
    ← sub_eq_add_neg, ← integral_sub i5 i6, h4]

/-- **Gårding's inequality** for all connections: the covariant derivatives of a form are bounded by
the deformation operator, the form and the curvature on its support. -/
theorem exists_integral_formCovDeriv_sq_le (he : IsLocalFrameOn I E ∞ e univ) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace),
      (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) → (∀ i x, (A i x).re = 0) →
      ContMDiff I 𝓘(ℝ, FormSpace) ∞ w → HasCompactSupport w →
      ∫ x, ∑ k, ‖formCovDeriv e A w k x‖ ^ 2 ∂frameVolume e ≤
        C * ∫ x, (‖deformationAt he A w x‖ ^ 2 + ‖w x‖ ^ 2 +
          (∑ i, ∑ j, ‖curvature he A i j x‖) * ‖w x‖ ^ 2) ∂frameVolume e := by
  refine ⟨4 + 22784 * N₀ ^ 2, by positivity, fun A w hA hA0 hw hwc => ?_⟩
  obtain ⟨h1, h2⟩ := integral_sum_sq_formCovDeriv he hA hA0 hw hwc
  have hp (i) := (contMDiff_formCovDeriv he hA hw i).continuous
  have i1 : Integrable (fun x => ∑ i, ‖formCovDeriv e A w i x‖ ^ 2) (frameVolume e) :=
    integrable_of_tsupport he hwc (continuous_finsetSum _ fun i _ => (hp i).norm.pow 2)
      fun x hx => by simp [formCovDeriv_eq_zero _ hx]
  have i2 : Integrable (fun x => ‖∑ i, deformationSymbol i (formCovDeriv e A w i x)‖ ^ 2)
      (frameVolume e) :=
    integrable_of_tsupport he hwc ((continuous_finsetSum _ fun i _ =>
      (deformationSymbol i).continuous.comp (hp i)).norm.pow 2) fun x hx => by
        simp [formCovDeriv_eq_zero _ hx]
  have i3 : Integrable (fun x => ‖deformationAt he A w x‖ ^ 2 + ‖w x‖ ^ 2 +
      (∑ i, ∑ j, ‖curvature he A i j x‖) * ‖w x‖ ^ 2) (frameVolume e) :=
    integrable_of_tsupport he hwc
      ((((continuous_deformationAt (fun i => (hA i).continuous) hw).1.norm.pow 2).add
      (hw.continuous.norm.pow 2)).add ((continuous_finsetSum _ fun i _ => continuous_finsetSum _
        fun j _ => (contMDiff_curvature he hA i j).continuous.norm).mul (hw.continuous.norm.pow 2)))
      fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx, deformationAt_eq_zero hx]
  have h3 := integral_mono (i2.add h1) ((i1.const_mul 2⁻¹).add
    (i3.const_mul (2⁻¹ * (4 + 22784 * N₀ ^ 2)))) fun x => by
      have h4 := norm_sum_formCovDeriv_sq_le (A := A) (w := w) (hN₀ x)
      have h5 := lowerTerms_le (A := A) (w := w) (hN₀ x)
      have h6 : 0 ≤ ∑ i, ∑ j, ‖curvature he A i j x‖ := by positivity
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (N₀ * ‖deformationAt he A w x‖), sq_nonneg ‖w x‖,
        mul_nonneg h6 (sq_nonneg ‖w x‖),
        mul_nonneg (sq_nonneg N₀) (mul_nonneg h6 (sq_nonneg ‖w x‖))]
  simp only [Pi.add_apply] at h3
  rw [integral_add i2 h1, ← h2, integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul,
    integral_const_mul] at h3
  linarith

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The term with the curvature in Gårding's inequality. -/
private theorem integral_curvature_mul_le (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwc : HasCompactSupport w) {δ : ℝ≥0}
    (hδ : ∫⁻ x in tsupport w, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ δ) :
    ∫ x, (∑ i, ∑ j, ‖curvature he A i j x‖) * ‖w x‖ ^ 2 ∂frameVolume e ≤
      √(32 * δ) * √(∫ x, ‖w x‖ ^ 4 ∂frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hF : Continuous fun x => ∑ i, ∑ j, ‖curvature he A i j x‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (contMDiff_curvature he hA i j).continuous.norm
  have hE := continuous_energyDensity he hA
  have hK {f : M → ℝ} (hf : Continuous f) : IntegrableOn f (tsupport w) (frameVolume e) :=
    hf.continuousOn.integrableOn_compact hwc
  have hw0 : ∀ x ∉ tsupport w, w x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have h1 : ∫ x in tsupport w, energyDensity he A x ∂frameVolume e ≤ δ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (energyDensity_nonneg he A))
      hE.aestronglyMeasurable]
    exact ENNReal.toReal_le_coe_of_le_coe hδ
  have h2 : ∫ x in tsupport w, (∑ i, ∑ j, ‖curvature he A i j x‖) ^ 2 ∂frameVolume e ≤ 32 * δ := by
    refine (setIntegral_mono (hK (hF.pow 2)) ((hK hE).const_mul 32) fun x => ?_).trans
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left h1 (by norm_num)))
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖curvature he A i j x‖)
    have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i => ∑ j, ‖curvature he A i j x‖)
    rw [← Finset.mul_sum, ← two_mul_energyDensity] at h3
    simp only [Finset.card_univ, Fintype.card_fin] at h3 h4
    push_cast at h3 h4
    simp only [Pi.pow_apply]
    linarith
  have h3 := integral_mul_le_sqrt_mul_sqrt (ν := (frameVolume e).restrict (tsupport w))
    (f := fun x => ∑ i, ∑ j, ‖curvature he A i j x‖) (g := fun x => ‖w x‖ ^ 2)
    (fun x => by positivity) (fun x => by positivity)
    ((memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 (hK (hF.pow 2)))
    ((memLp_two_iff_integrable_sq (hw.continuous.norm.pow 2).aestronglyMeasurable).2
      (hK ((hw.continuous.norm.pow 2).pow 2)))
  simp only [← pow_mul] at h3
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hw0 x hx],
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => ‖w x‖ ^ (2 * 2))
      fun x hx => by simp [hw0 x hx]] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _))

/-- The inequalities of Sobolev and Gårding together, if the curvature is small. -/
private theorem sqrt_le_of_le {W n d G Q : ℝ} {S C δ : ℝ≥0} (hn : 0 ≤ n) (hd : 0 ≤ d) (hG : 0 ≤ G)
    (h1 : W ≤ S * (n + G) ^ 2) (h2 : G ≤ C * (d + n + Q)) (h3 : Q ≤ √(32 * δ) * √W)
    (hδ : 128 * (S + 1) * C ^ 2 * δ ≤ 1) : √W ≤ 2 * (S + 1) * (C + 1) * (d + n) := by
  have h4 : √W ≤ √S * (n + G) := by
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul S.coe_nonneg, Real.sqrt_sq (by positivity)]
  have h5 : √S * C * √(32 * δ) ≤ 2⁻¹ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt S.coe_nonneg, Real.sq_sqrt (by positivity)]
    have h6 : 128 * ((S : ℝ) + 1) * C ^ 2 * δ ≤ 1 := by exact_mod_cast hδ
    have h7 : 0 ≤ (C : ℝ) ^ 2 * δ := by positivity
    linarith
  have h6 : √S ≤ S + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [S.coe_nonneg]⟩
  have h7 : √S * (n + G) ≤ √S * (C + 1) * (d + n) + √S * C * √(32 * δ) * √W := by
    have h8 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right h3 (d + n)) C.coe_nonneg)) (Real.sqrt_nonneg S)
    nlinarith [mul_nonneg (Real.sqrt_nonneg S) hd]
  have h8 := mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg W)
  have h9 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ (C + 1) * (d + n))
  nlinarith

/-- **The deformation operator bounds forms in `L⁴`**, with one constant for all connections with
small curvature on the support of the form. -/
theorem exists_eLpNorm_four_le (he : IsLocalFrameOn I E ∞ e univ) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) :
    ∃ K δ : ℝ≥0, 0 < δ ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace),
      (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) → (∀ i x, (A i x).re = 0) →
      ContMDiff I 𝓘(ℝ, FormSpace) ∞ w → HasCompactSupport w →
      ∫⁻ x in tsupport w, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ δ →
      eLpNorm w 4 (frameVolume e) ≤
        K * (eLpNorm (deformationAt he A w) 2 (frameVolume e) + eLpNorm w 2 (frameVolume e)) := by
  obtain ⟨C, hC, h⟩ := exists_integral_formCovDeriv_sq_le he hN₀
  lift C to ℝ≥0 using hC.le
  have hC : 0 < C := by exact_mod_cast hC
  refine ⟨2 * (S + 1) * (C + 1), (128 * (S + 1) * C ^ 2)⁻¹, by positivity,
    fun A w hA hA0 hw hwc hδ => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := frameVolume e
  have hD := (continuous_deformationAt (he := he) (fun i => (hA i).continuous) hw).1
  have hw0 : ∀ x ∉ tsupport w, w x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  set n := ∫ x, ‖w x‖ ^ 2 ∂μ
  set d := ∫ x, ‖deformationAt he A w x‖ ^ 2 ∂μ
  set G := ∫ x, ∑ k, ‖formCovDeriv e A w k x‖ ^ 2 ∂μ
  set W := ∫ x, ‖w x‖ ^ 4 ∂μ
  have i1 : Integrable (fun x => ‖w x‖ ^ 2) μ := integrable_of_tsupport he hwc
    (hw.continuous.norm.pow 2) fun x hx => by simp [hw0 x hx]
  have i2 : Integrable (fun x => ‖deformationAt he A w x‖ ^ 2) μ := integrable_of_tsupport he hwc
    (hD.norm.pow 2) fun x hx => by simp [deformationAt_eq_zero hx]
  have i3 : Integrable (fun x => ∑ k, ‖formCovDeriv e A w k x‖ ^ 2) μ :=
    integrable_of_tsupport he hwc (continuous_finsetSum _ fun i _ =>
      (contMDiff_formCovDeriv he hA hw i).continuous.norm.pow 2) fun x hx => by
        simp [formCovDeriv_eq_zero _ hx]
  have i4 : Integrable (fun x => ‖w x‖ ^ 4) μ := integrable_of_tsupport he hwc
    (hw.continuous.norm.pow 4) fun x hx => by simp [hw0 x hx]
  have i5 : Integrable (fun x => (∑ i, ∑ j, ‖curvature he A i j x‖) * ‖w x‖ ^ 2) μ :=
    integrable_of_tsupport he hwc ((continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun j _ => (contMDiff_curvature he hA i j).continuous.norm).mul (hw.continuous.norm.pow 2))
        fun x hx => by simp [hw0 x hx]
  have hW : ∫⁻ x, ‖w x‖ₑ ^ 4 ∂μ = ENNReal.ofReal W := by
    rw [ofReal_integral_eq_lintegral_ofReal i4 (ae_of_all _ fun x => by positivity)]
    exact lintegral_congr fun x => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have h1 : W ≤ S * (n + G) ^ 2 := by
    have h2 := hS.lintegral_pow_four_le hw hwc (subset_univ _)
      (g := fun i x => ‖formCovDeriv e A w i x‖) fun i x => by
        have h3 := inner_mapForm_bracketWith (hA0 i x) (w x) (w x)
        rw [real_inner_comm, eq_neg_iff_add_eq_zero, ← two_mul,
          mul_eq_zero_iff_left two_ne_zero] at h3
        have h4 : ⟪w x, frameDeriv e i w x⟫ = ⟪w x, formCovDeriv e A w i x⟫ := by
          rw [formCovDeriv, inner_add_right, h3, add_zero]
        rw [h4, abs_norm]
        exact abs_real_inner_le_norm _ _
    have h3 : ∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖‖formCovDeriv e A w i x‖‖ₑ ^ 2) ∂μ =
        ENNReal.ofReal (n + G) := by
      rw [← integral_add i1 i3, ofReal_integral_eq_lintegral_ofReal (i1.fun_add i3)
        (ae_of_all _ fun x => by positivity)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_sum_of_nonneg
        fun i _ => by positivity]
      simp only [← ofReal_norm, norm_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hW, h3, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul S.coe_nonneg] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have h2 := h A w hA hA0 hw hwc
  rw [integral_add (i2.fun_add i1) i5, integral_add i2 i1] at h2
  have h3 := sqrt_le_of_le (by positivity) (by positivity) (by positivity) h1 h2
    (integral_curvature_mul_le he hA hw hwc hδ) (mul_inv_cancel₀ (by positivity)).le
  rw [eLpNorm_two_eq_ofReal_sqrt (hD.memLp_of_hasCompactSupport
      (HasCompactSupport.intro hwc fun x hx => deformationAt_eq_zero hx)),
    eLpNorm_two_eq_ofReal_sqrt (hw.continuous.memLp_of_hasCompactSupport hwc),
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine (ENNReal.pow_le_pow_left_iff four_ne_zero).1
    (((eLpNorm_pow_eq_lintegral w μ 4).trans hW).trans_le ?_)
  rw [← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have h4 : d + n ≤ (√d + √n) ^ 2 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ d), Real.sq_sqrt (by positivity : 0 ≤ n),
      mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg n)]
  have h5 : (1 : ℝ) ≤ 2 * (S + 1) * (C + 1) := by
    nlinarith [S.coe_nonneg, C.coe_nonneg, mul_nonneg S.coe_nonneg C.coe_nonneg]
  rw [← Real.sq_sqrt (by positivity : 0 ≤ W)]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h3.trans ?_) 2).trans_eq (pow_mul _ 2 2).symm
  rw [mul_pow]
  exact mul_le_mul (le_self_pow₀ h5 two_ne_zero) h4 (by positivity) (by positivity)

end FurtherProofs.PropertyP
