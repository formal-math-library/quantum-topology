/-
Conjugation by a section with zeros, cut off near the zeros.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Defect
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FormAction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Homotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.Model

/-!
# Conjugation by a section with zeros

Let `w` be a section of a bundle of quaternions over a four-manifold which has norm one and bounded
derivative off a compact set.  Conjugation by `w`, cut off near the zeros, is a field of linear maps
on one-forms with imaginary values.  It preserves weakly differentiable forms, and its commutator
with the principal part of the deformation operator has order zero.  Hence it carries operators with
this principal part to each other up to a compact operator, if conjugation by `w` does so off a
compact set.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConjugateFar`: conjugation by a section carries
  one operator to another one off a compact set.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_carries_cutConjugate`: then conjugation,
  cut off near the zeros, carries one operator to the other one up to a compact operator.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace coeFn_lpSmul lpSmul twistForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The map `a ↦ p a q` of one-forms. -/
private def sandwich (p q : ℍ[ℝ]) : FormSpace →L[ℝ] FormSpace :=
  PropertyP.mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] p q)

private theorem norm_sandwich_le (p q : ℍ[ℝ]) : ‖sandwich p q‖ ≤ ‖p‖ * ‖q‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a =>
    (PropertyP.norm_mapForm_apply_le _ a).trans (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ ℍ[ℝ] p q) (norm_nonneg a))

private theorem norm_sandwich_apply_le {p q : ℍ[ℝ]} {c : ℝ≥0} (hp : ‖p‖ ≤ c) (hq : ‖q‖ ≤ c)
    (a : FormSpace) : ‖sandwich p q a‖ ≤ c ^ 2 * ‖a‖ :=
  (sandwich p q).le_of_opNorm_le ((norm_sandwich_le p q).trans (by
    rw [sq]; exact mul_le_mul hp hq (norm_nonneg _) c.coe_nonneg)) a

private theorem toForm_cutConjugate {M : Type*} {ψ : M → ℝ} {w : M → ℍ[ℝ]} (x : M)
    (a : ImaginaryForm 4) :
    toForm (cutConjugate ψ w x a) = sandwich (w x) (ψ x • (w x)⁻¹) (toForm a) := by
  refine (map_smul toForm (ψ x) (conjugate w x a)).trans ?_
  rw [toForm_conjugate]
  ext i : 1
  show ψ x • (w x * toForm a i * (w x)⁻¹) = w x * toForm a i * (ψ x • (w x)⁻¹)
  rw [mul_smul_comm]

private theorem toForm_cutConjugate_inv {M : Type*} {ψ : M → ℝ} {w : M → ℍ[ℝ]} (x : M)
    (a : ImaginaryForm 4) :
    toForm (cutConjugate ψ (fun x => (w x)⁻¹) x a) =
      sandwich (ψ x • (w x)⁻¹) (w x) (toForm a) := by
  refine (map_smul toForm (ψ x) (conjugate (fun x => (w x)⁻¹) x a)).trans ?_
  rw [toForm_conjugate]
  ext i : 1
  show ψ x • ((w x)⁻¹ * toForm a i * (w x)⁻¹⁻¹) = ψ x • (w x)⁻¹ * toForm a i * w x
  rw [inv_inv, smul_mul_assoc, smul_mul_assoc]

/-- A commutator which lives over a compact set is compact if it is so over compact sets. -/
private theorem isCompactOperator_of_cut {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {l m : Z →L[ℝ] Z} {Φ : X →L[ℝ] X} {A B D : X →L[ℝ] Z}
    (hlm : ∀ z, l (m z) = m (l z)) (h : ∀ x, l (A (Φ x) - m (B x)) = A (Φ x) - m (B x))
    (h1 : IsCompactOperator (l ∘L (D ∘L Φ - m ∘L D))) (h2 : IsCompactOperator (l ∘L (A - D)))
    (h3 : IsCompactOperator (l ∘L (B - D))) : IsCompactOperator (A ∘L Φ - m ∘L B) := by
  refine (congrArg IsCompactOperator (funext fun x => ?_)).mp
    ((h1.add (h2.comp_clm Φ)).sub (h3.clm_comp m))
  refine Eq.trans ?_ (h x)
  show l (D (Φ x) - m (D x)) + l (A (Φ x) - D (Φ x)) - m (l (B x - D x)) = _
  rw [← hlm, ← map_add, ← map_sub, map_sub m]
  exact congrArg l (by abel)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {p q w : M → ℍ[ℝ]} {a : M → FormSpace} {ψ : M → ℝ} {x : M}

namespace QuaternionBundle

/-- The Leibniz rule. -/
private theorem forms_deriv_sandwich (hp : F.IsDiffAt p x) (hq : F.IsDiffAt q x)
    (ha : F.forms.IsDiffAt a x) (k : Fin 4) :
    F.forms.deriv k (fun y => sandwich (p y) (q y) (a y)) x =
      sandwich (F.deriv k p x) (q x) (a x) + sandwich (p x) (q x) (F.forms.deriv k a x) +
        sandwich (p x) (F.deriv k q x) (a x) := by
  have h1 := F.isParallelPairing_mul.flip.forms.isDiffAt hq ha
  have h2 := F.isParallelPairing_mul.forms.deriv hp h1 k
  rw [F.isParallelPairing_mul.flip.forms.deriv hq ha] at h2
  have h3 : (fun y => sandwich (p y) (q y) (a y)) = fun y => (mapForm 4 ∘ₗ LinearMap.mul ℝ ℍ[ℝ])
      (p y) ((mapForm 4 ∘ₗ (LinearMap.mul ℝ ℍ[ℝ]).flip) (q y) (a y)) := by
    funext y
    ext i : 1
    exact mul_assoc _ _ _
  rw [h3, h2]
  ext i : 1
  simp [sandwich, mul_assoc]
  abel

private theorem isSmooth_sandwich (hp : F.IsSmooth p) (hq : F.IsSmooth q)
    (ha : F.forms.IsSmooth a) : F.forms.IsSmooth fun x => sandwich (p x) (q x) (a x) := by
  refine (congrArg F.forms.IsSmooth (funext fun x => ?_)).mp
    (F.isParallelPairing_mul.forms.isSmooth hp (F.isParallelPairing_mul.flip.forms.isSmooth hq ha))
  ext i : 1
  exact (mul_assoc _ _ _).symm

/-- Bounds for two sections and their derivatives. -/
private def IsBoundedPair (F : QuaternionBundle T) (p q : M → ℍ[ℝ]) (c : ℝ≥0) : Prop :=
  ∀ x, (‖p x‖ ≤ c ∧ ∀ k, ‖F.deriv k p x‖ ≤ c) ∧ ‖q x‖ ≤ c ∧ ∀ k, ‖F.deriv k q x‖ ≤ c

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {Y : M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4} {c : ℝ≥0}

private theorem isJetField_of_sandwich (hp : F.IsSmooth p) (hq : F.IsSmooth q)
    (hc : IsBoundedPair F p q c) (hY : ∀ x a, toForm (Y x a) = sandwich (p x) (q x) (toForm a)) :
    MetricBundle.IsJetField F.imaginaryForms F.imaginaryForms Y (1 + 4 * c ^ 2) := by
  have hn (u : M → ImaginaryForm 4) (x : M) : ‖F.imaginaryForms.gradient u x‖ =
      ‖F.forms.gradient (fun y => toForm (u y)) x‖ :=
    MetricBundle.norm_gradient_restrict F.isInvariant_imaginary.forms u x
  have h1 : (1 : ℝ≥0) ≤ 1 + 4 * c ^ 2 := le_add_of_nonneg_right zero_le
  refine ⟨?_, h1, fun {u} hu => ?_, fun x => ?_, fun {u} x hu => ?_⟩
  · refine Measure.le_iff'.2 fun s => ?_
    rw [Measure.smul_apply]
    exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 h1)
  · have h2 := isParallel_imaginaryPart.isSmooth
      (isSmooth_sandwich hp hq (isParallel_toForm.isSmooth hu))
    refine (congrArg F.imaginaryForms.IsSmooth (funext fun x => ?_)).mp h2
    exact (congrArg _ (hY x (u x)).symm).trans (imaginaryPart_toForm _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (1 + 4 * c ^ 2 : ℝ≥0).coe_nonneg fun a => ?_
    rw [← toForm.norm_map, hY, ← toForm.norm_map a]
    refine (norm_sandwich_apply_le (hc x).1.1 (hc x).2.1 _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    push_cast
    nlinarith [sq_nonneg (c : ℝ)]
  · have h2 := isParallel_toForm.isSmooth hu
    have h3 (k : Fin 4) : ‖F.forms.gradient (fun y => toForm (Y y (u y))) x k‖ ≤
        c ^ 2 * (2 * ‖u x‖ + ‖F.forms.gradient (fun y => toForm (u y)) x‖) := by
      simp only [hY]
      refine (congrArg norm (forms_deriv_sandwich (hp.isDiffAt x) (hq.isDiffAt x) (h2.isDiffAt x)
        k)).trans_le ?_
      have h4 := norm_sandwich_apply_le ((hc x).1.2 k) (hc x).2.1 (toForm (u x))
      have h5 := norm_sandwich_apply_le (hc x).1.1 (hc x).2.1
        (F.forms.deriv k (fun y => toForm (u y)) x)
      have h6 := norm_sandwich_apply_le (hc x).1.1 ((hc x).2.2 k) (toForm (u x))
      have h7 := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (F.forms.gradient
        (fun y => toForm (u y)) x) k) (sq_nonneg (c : ℝ))
      rw [toForm.norm_map] at h4 h6
      refine (norm_add₃_le).trans ((add_le_add (add_le_add h4 (h5.trans h7)) h6).trans_eq (by ring))
    rw [hn, hn]
    refine (MetricBundle.norm_le_of_forall (by positivity) h3).trans ?_
    have h4 : √((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h4]
    push_cast
    nlinarith [norm_nonneg (u x), norm_nonneg (F.forms.gradient (fun y => toForm (u y)) x),
      mul_nonneg (sq_nonneg (c : ℝ)) (norm_nonneg (F.forms.gradient (fun y => toForm (u y)) x))]

private theorem memLp_of_sandwich (hp : F.IsSmooth p) (hq : F.IsSmooth q)
    (hc : IsBoundedPair F p q c) (hY : ∀ x a, toForm (Y x a) = sandwich (p x) (q x) (toForm a)) :
    MemLp Y ∞ T.volume := by
  have h1 : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => imaginaryPart (n := 4) ∘L sandwich p.1 p.2 ∘L
      toForm.toContinuousLinearMap :=
    continuous_const.clm_comp ((PropertyP.isBoundedLinearMap_mapForm.continuous.comp
      (((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).continuous.comp continuous_fst).clm_apply
        continuous_snd)).clm_comp continuous_const)
  have h2 := h1.comp_stronglyMeasurable (hp.stronglyMeasurable.prodMk hq.stronglyMeasurable)
  refine memLp_top_of_bound (C := (1 + 4 * c ^ 2 : ℝ≥0)) (h2.aestronglyMeasurable.congr
    (ae_of_all _ fun x => ?_)) (ae_of_all _ (isJetField_of_sandwich hp hq hc hY).norm_le)
  refine ContinuousLinearMap.ext fun a => ?_
  exact (congrArg imaginaryPart (hY x a).symm).trans (imaginaryPart_toForm _)

/-- The commutator with the principal part of the deformation operator has order zero. -/
private theorem norm_sum_sub_le (hp : F.IsSmooth p) (hq : F.IsSmooth q)
    (hc : IsBoundedPair F p q c) (hY : ∀ x a, toForm (Y x a) = sandwich (p x) (q x) (toForm a))
    {u : M → ImaginaryForm 4} (hu : F.imaginaryForms.IsSmooth u) (x : M) :
    ‖∑ k, imaginarySymbol k (F.imaginaryForms.deriv k (fun y => Y y (u y)) x) -
      Y x (∑ k, imaginarySymbol k (F.imaginaryForms.deriv k u x))‖ ≤
        (∑ k, ‖imaginarySymbol k‖) * (2 * c ^ 2 * ‖u x‖) := by
  have hσ (k : Fin 4) (a : ImaginaryForm 4) :
      Y x (imaginarySymbol k a) = imaginarySymbol k (Y x a) := toForm.injective <| by
    rw [hY, toForm_imaginarySymbol, toForm_imaginarySymbol, hY, valueSymbol_quaternion]
    exact (PropertyP.deformationSymbol_mapForm _ _ _).symm
  have hu' := isParallel_toForm.isSmooth hu
  have hYu := (isJetField_of_sandwich hp hq hc hY).isSmooth hu
  have hd (k : Fin 4) : ‖F.imaginaryForms.deriv k (fun y => Y y (u y)) x -
      Y x (F.imaginaryForms.deriv k u x)‖ ≤ 2 * c ^ 2 * ‖u x‖ := by
    have h1 := isParallel_toForm.deriv (hYu.isDiffAt x) k
    have h2 := isParallel_toForm.deriv (hu.isDiffAt x) k
    have h3 := forms_deriv_sandwich (hp.isDiffAt x) (hq.isDiffAt x) (hu'.isDiffAt x) k
    simp only [LinearIsometry.coe_toLinearMap, hY] at h1 h2 h3
    rw [← toForm.norm_map, map_sub, hY, ← h1, ← h2, h3, ← toForm.norm_map (u x)]
    refine (congrArg norm (show _ = sandwich (F.deriv k p x) (q x) (toForm (u x)) +
      sandwich (p x) (F.deriv k q x) (toForm (u x)) by abel)).trans_le ?_
    refine (norm_add_le _ _).trans ((add_le_add
      (norm_sandwich_apply_le ((hc x).1.2 k) (hc x).2.1 _)
      (norm_sandwich_apply_le (hc x).1.1 ((hc x).2.2 k) _)).trans_eq (by ring))
  rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [hσ, ← map_sub]
  exact (imaginarySymbol k).le_opNorm_of_le (hd k)

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {A B : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}

/-- The commutator with the principal part of the deformation operator is compact over compact
sets. -/
private theorem isCompactOperator_commutator (hp : F.IsSmooth p) (hq : F.IsSmooth q)
    (hc : IsBoundedPair F p q c) (hY : ∀ x a, toForm (Y x a) = sandwich (p x) (q x) (toForm a))
    (hm : MemLp Y ∞ T.volume) {θ : M → ℝ} (hθ : IsBoundedCutoff T.frame θ)
    (hθc : HasCompactSupport θ)
    {Φ : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets} (hΦ : ∀ (J : F.imaginaryForms.jets) u,
      F.imaginaryForms.IsJet J.1 u → F.imaginaryForms.IsJet (Φ J).1 fun x => Y x (u x)) :
    IsCompactOperator (lpSmul (ImaginaryForm 4) hθ ∘L
      (F.imaginaryForms.diracOperator imaginarySymbol 0 ∘L Φ -
        fieldMulL T.volume Y hm ∘L F.imaginaryForms.diracOperator imaginarySymbol 0)) := by
  refine PropertyP.isCompactOperator_of_norm_le
    (F.imaginaryForms.isCompactOperator_jetValue_jetSmul hθ hθc)
    (C := (∑ k, ‖imaginarySymbol k‖) * (2 * c ^ 2)) fun J => ?_
  refine MetricBundle.jets_induction (P := fun J => ‖(lpSmul (ImaginaryForm 4) hθ ∘L
    (F.imaginaryForms.diracOperator imaginarySymbol 0 ∘L Φ -
      fieldMulL T.volume Y hm ∘L F.imaginaryForms.diracOperator imaginarySymbol 0)) J‖ ≤
        (∑ k, ‖imaginarySymbol k‖) * (2 * c ^ 2) * ‖(F.imaginaryForms.jetValue ∘L
          F.imaginaryForms.jetSmul hθ) J‖)
    (isClosed_le (ContinuousLinearMap.continuous _).norm
      (continuous_const.mul (ContinuousLinearMap.continuous _).norm))
    (fun J u hu hJ => Lp.norm_le_mul_norm_of_ae_le_mul ?_) J
  filter_upwards [coeFn_lpSmul hθ (F.imaginaryForms.diracOperator imaginarySymbol 0 (Φ J) -
      fieldMulL T.volume Y hm (F.imaginaryForms.diracOperator imaginarySymbol 0 J)),
    Lp.coeFn_sub (F.imaginaryForms.diracOperator imaginarySymbol 0 (Φ J))
      (fieldMulL T.volume Y hm (F.imaginaryForms.diracOperator imaginarySymbol 0 J)),
    coeFn_fieldMulL hm (F.imaginaryForms.diracOperator imaginarySymbol 0 J),
    hJ.coeFn_diracOperator imaginarySymbol, (hΦ J u hJ).coeFn_diracOperator imaginarySymbol,
    MetricBundle.coeFn_jetValue_jetSmul hθ J, hJ.fst_ae_eq] with x h1 h2 h3 h4 h5 h6 h7
  have h7' : F.imaginaryForms.jetValue J x = u x := h7
  refine (congrArg norm h1).trans_le (le_of_le_of_eq ?_ (congrArg (_ * ‖·‖) h6).symm)
  rw [h2, Pi.sub_apply, h3, h4, h5, h7', norm_smul, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_sub_le hp hq hc hY hJ.isSmooth x)
    (norm_nonneg (θ x))).trans_eq (by ring)

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem lpSmul_fieldMulL (hm : MemLp Y ∞ T.volume) {θ : M → ℝ}
    (hθ : IsBoundedCutoff T.frame θ) (f : Lp (ImaginaryForm 4) 2 T.volume) :
    lpSmul _ hθ (fieldMulL T.volume Y hm f) = fieldMulL T.volume Y hm (lpSmul _ hθ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpSmul hθ (fieldMulL T.volume Y hm f), coeFn_fieldMulL hm f,
    coeFn_fieldMulL hm (lpSmul _ hθ f), coeFn_lpSmul hθ f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- Operators which correspond to each other off a compact set. -/
private theorem carries_of_sandwich (hp : F.IsSmooth p) (hq : F.IsSmooth q)
    (hc : IsBoundedPair F p q c) (hY : ∀ x a, toForm (Y x a) = sandwich (p x) (q x) (toForm a))
    (hm : MemLp Y ∞ T.volume)
    (hA : F.imaginaryForms.IsLowerTerm (A - F.imaginaryForms.diracOperator imaginarySymbol 0))
    (hB : F.imaginaryForms.IsLowerTerm (B - F.imaginaryForms.diracOperator imaginarySymbol 0))
    {S : Set M} (hS : IsCompact S) (h : ∀ u (J J' : F.imaginaryForms.jets), HasCompactSupport u →
      F.imaginaryForms.IsJet J.1 u → F.imaginaryForms.IsJet J'.1 (fun x => Y x (u x)) →
        ∀ᵐ x ∂T.volume, x ∉ S → A J' x = Y x (B J x)) :
    Carries F.imaginaryForms.jetValue F.imaginaryForms.jetValue (fieldMulL T.volume Y hm) B A
      (fieldMulL T.volume Y hm) := by
  obtain ⟨Φ, -, hΦ, hΦ'⟩ := (isJetField_of_sandwich hp hq hc hY).exists_jetMap
  refine ⟨Φ, fun J => Lp.ext ((hΦ' J).trans (coeFn_fieldMulL hm _).symm), ?_⟩
  obtain ⟨θ, hθ, hθc, hθ1⟩ := T.exists_isBoundedCutoff hS
  refine isCompactOperator_of_cut (lpSmul_fieldMulL hm hθ) (fun J => ?_)
    (isCompactOperator_commutator hp hq hc hY hm hθ hθc hΦ)
    (hA.isCompactOperator_lpSmul_comp hθ hθc) (hB.isCompactOperator_lpSmul_comp hθ hθc)
  refine MetricBundle.jets_induction (P := fun J => lpSmul _ hθ (A (Φ J) -
    fieldMulL T.volume Y hm (B J)) = A (Φ J) - fieldMulL T.volume Y hm (B J))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun J u hu hJ => Lp.ext ?_) J
  filter_upwards [coeFn_lpSmul hθ (A (Φ J) - fieldMulL T.volume Y hm (B J)),
    h u J (Φ J) hu hJ (hΦ J u hJ), Lp.coeFn_sub (A (Φ J)) (fieldMulL T.volume Y hm (B J)),
    coeFn_fieldMulL hm (B J)] with x h1 h2 h3 h4
  rw [h1]
  by_cases hx : x ∈ S
  · rw [(hθ1 x hx).self_of_nhds, one_smul]
  · rw [h3, Pi.sub_apply, h2 hx, h4, sub_self, smul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem isSmooth_smul_inv (hw : F.IsSmooth w) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (h0 : ∀ x, w x = 0 → ∀ᶠ y in 𝓝 x, ψ y = 0) : F.IsSmooth fun x => ψ x • (w x)⁻¹ :=
  MetricBundle.isSmooth_iff.2 fun x => by
    by_cases h : w x = 0
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [h0 x h] with y hy
      rw [hy, zero_smul]
      rfl
    · exact (isSmoothAt_inv (hw.isSmoothAt x) h).smul (hψ x)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem exists_isBoundedPair (hw : F.IsSmooth w) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (h0 : ∀ x, w x = 0 → ∀ᶠ y in 𝓝 x, ψ y = 0) (hc : HasCompactSupport fun x => 1 - ψ x)
    {L : Set M} (hL : IsCompact L) (hwL : ∀ x ∉ L, ‖w x‖ = 1) {C : ℝ}
    (hC : ∀ x ∉ L, ∀ i, ‖F.deriv i w x‖ ≤ C) :
    ∃ c, IsBoundedPair F w (fun x => ψ x • (w x)⁻¹) c := by
  have hq := isSmooth_smul_inv hw hψ h0
  have hK := hL.union hc
  obtain ⟨C₁, h1⟩ := hK.exists_bound_of_continuousOn hw.continuous_norm.continuousOn
  obtain ⟨C₂, h2⟩ := hw.exists_norm_deriv_le hK
  obtain ⟨C₃, h3⟩ := hK.exists_bound_of_continuousOn hq.continuous_norm.continuousOn
  obtain ⟨C₄, h4⟩ := hq.exists_norm_deriv_le hK
  refine ⟨(1 + (|C| + (|C₁| + (|C₂| + (|C₃| + |C₄|))))).toNNReal, fun x => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have hb {r : ℝ} (h : r ≤ 1 ∨ r ≤ C ∨ r ≤ C₁ ∨ r ≤ C₂ ∨ r ≤ C₃ ∨ r ≤ C₄) :
      r ≤ 1 + (|C| + (|C₁| + (|C₂| + (|C₃| + |C₄|)))) := by
    have e1 := le_abs_self C
    have e2 := le_abs_self C₁
    have e3 := le_abs_self C₂
    have e4 := le_abs_self C₃
    have e5 := le_abs_self C₄
    have f1 := abs_nonneg C
    have f2 := abs_nonneg C₁
    have f3 := abs_nonneg C₂
    have f4 := abs_nonneg C₃
    have f5 := abs_nonneg C₄
    rcases h with h | h | h | h | h | h <;> linarith
  by_cases hx : x ∈ L ∪ tsupport fun x => 1 - ψ x
  · have h1' := h1 x hx
    have h3' := h3 x hx
    rw [norm_norm] at h1' h3'
    exact ⟨⟨hb (by simp [h1']), fun k => hb (by simp [h2 x hx k])⟩, hb (by simp [h3']),
      fun k => hb (by simp [h4 x hx k])⟩
  · obtain ⟨hxL, hxψ⟩ := not_or.1 hx
    have hw1 := hwL x hxL
    have hψ1 : (fun y => ψ y • (w y)⁻¹) =ᶠ[𝓝 x] fun y => (w y)⁻¹ := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxψ] with y hy
      rw [← sub_eq_zero.1 hy, one_smul]
    refine ⟨⟨hb (.inl hw1.le), fun k => hb (.inr (.inl (hC x hxL k)))⟩, hb (.inl ?_), fun k =>
      hb (.inr (.inl ?_))⟩
    · rw [hψ1.self_of_nhds, norm_inv, hw1, inv_one]
    · rw [MetricBundle.deriv_congr_of_eventuallyEq hψ1,
        deriv_inv (hw.isSmoothAt x) (norm_ne_zero_iff.1 (by rw [hw1]; exact one_ne_zero))]
      simpa [hw1] using hC x hxL k

variable (F) in
/-- Conjugation by the section `w` carries the operator `B` to the operator `A`, off a compact set
which depends on the set where two forms need not be conjugate. -/
def IsConjugateFar (w : M → ℍ[ℝ])
    (B A : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) : Prop :=
  ∀ S : Set M, IsCompact S → ∃ S' : Set M, IsCompact S' ∧
    ∀ (u u' : M → ImaginaryForm 4) (J J' : F.imaginaryForms.jets), HasCompactSupport u →
      F.imaginaryForms.IsJet J.1 u → F.imaginaryForms.IsJet J'.1 u' →
        (∀ x ∉ S, u' x = conjugate w x (u x)) →
          ∀ᵐ x ∂T.volume, x ∉ S' → A J' x = conjugate w x (B J x)

/-- **Conjugation by a section with zeros**, cut off near the zeros, carries operators to each other
up to a compact operator if it does so far out. -/
theorem exists_carries_cutConjugate (hw : F.IsSmooth w) {L : Set M} (hL : IsCompact L)
    (hwL : ∀ x ∉ L, ‖w x‖ = 1) {C : ℝ} (hC : ∀ x ∉ L, ∀ i, ‖F.deriv i w x‖ ≤ C)
    (hA : F.imaginaryForms.IsLowerTerm (A - F.imaginaryForms.diracOperator imaginarySymbol 0))
    (hB : F.imaginaryForms.IsLowerTerm (B - F.imaginaryForms.diracOperator imaginarySymbol 0))
    (h : F.IsConjugateFar w B A) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (h0 : ∀ x, w x = 0 → ∀ᶠ y in 𝓝 x, ψ y = 0) (hc : HasCompactSupport fun x => 1 - ψ x) :
    ∃ (hY : MemLp (cutConjugate ψ w) ∞ T.volume)
      (hY' : MemLp (cutConjugate ψ fun x => (w x)⁻¹) ∞ T.volume),
      Carries F.imaginaryForms.jetValue F.imaginaryForms.jetValue (fieldMulL T.volume _ hY) B A
        (fieldMulL T.volume _ hY) ∧
      ∃ Φ : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets, ∀ J,
        F.imaginaryForms.jetValue (Φ J) =
          fieldMulL T.volume _ hY' (F.imaginaryForms.jetValue J) := by
  have hq := isSmooth_smul_inv hw hψ h0
  obtain ⟨c, hb⟩ := exists_isBoundedPair hw hψ h0 hc hL hwL hC
  have hb' : IsBoundedPair F (fun x => ψ x • (w x)⁻¹) w c := fun x => (hb x).symm
  have hY := memLp_of_sandwich hw hq hb toForm_cutConjugate
  have hY' := memLp_of_sandwich hq hw hb' toForm_cutConjugate_inv
  obtain ⟨Φ, -, -, hΦ⟩ := (isJetField_of_sandwich hq hw hb' toForm_cutConjugate_inv).exists_jetMap
  obtain ⟨S, hS, hS'⟩ := h _ hc
  refine ⟨hY, hY', carries_of_sandwich hw hq hb toForm_cutConjugate hY hA hB (hS.union hc)
    fun u J J' hu hJ hJ' => ?_, Φ, fun J => Lp.ext ((hΦ J).trans (coeFn_fieldMulL hY' _).symm)⟩
  have hψ1 {x : M} (hx : x ∉ tsupport fun x => 1 - ψ x) : cutConjugate ψ w x = conjugate w x := by
    have h1 := image_eq_zero_of_notMem_tsupport (f := fun x => 1 - ψ x) hx
    rw [cutConjugate, ← sub_eq_zero.1 h1, one_smul]
  filter_upwards [hS' u _ J J' hu hJ hJ' fun x hx => by rw [hψ1 hx]] with x hx hxS
  rw [hψ1 fun h => hxS (.inr h)]
  exact hx fun h => hxS (.inl h)

end QuaternionBundle

end FurtherProofs.InstantonKnot
