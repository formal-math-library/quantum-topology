/-
Lower bounds for operators of Dirac type on a flat cylinder over a torus with a twisted connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.SliceEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FlatDirac
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Lower bounds on twisted cylinders

A connection on a flat cylinder over a three-torus which is twisted by anticommuting quaternions
has no parallel sections nearby if its curvature is small.  So an operator of Dirac type with
coefficients in the bundle is bounded below on forms with compact support.

## Main definitions

* `FurtherProofs.PropertyP.coefficientBracket`: the bracket on the coefficients of a form.
* `FurtherProofs.PropertyP.IsAlmostFlat ℓ s q J m a`: twisted connections with small curvature.

## Main results

* `FurtherProofs.PropertyP.IsAlmostFlat.integral_sliceMean_le`: the lower bound.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

/-- The bracket of quaternions on each coefficient of a form. -/
def coefficientBracket : InvariantBracket FormSpace where
  toCLM := IsBilinearMap.toContinuousBilinearMap (𝕜 := ℝ)
    (f := fun p v : FormSpace => WithLp.toLp 2 fun i => quaternionBracket.toCLM (p i) (v i))
    { add_left := fun p p' v => by ext i : 1; simp
      smul_left := fun c p v => by ext i : 1; simp
      add_right := fun p v v' => by ext i : 1; simp
      smul_right := fun c p v => by ext i : 1; simp }
  skew p v := by
    ext i : 1
    exact quaternionBracket.skew (p i) (v i)
  invariant p v w := by
    simp only [IsBilinearMap.toContinuousBilinearMap_apply, PiLp.inner_apply,
      quaternionBracket.invariant, Finset.sum_neg_distrib]
  leibniz p v w := by
    ext i : 1
    exact quaternionBracket.leibniz (p i) (v i) (w i)

/-- The connection form which acts on each coefficient by the form `a`. -/
def formConnection (a : Fin 4 → Space 4 → ℍ[ℝ]) (j : Fin 4) (x : Space 4) : FormSpace :=
  WithLp.toLp 2 fun _ => a j x

variable {a : Fin 4 → Space 4 → ℍ[ℝ]} {v : Space 4 → FormSpace} {x : Space 4} {U : Set (Space 4)}

/-- Constant coefficients act by a linear map of the coefficients. -/
theorem coefficientBracket_toLp (p : ℍ[ℝ]) (w : FormSpace) :
    coefficientBracket.toCLM (WithLp.toLp 2 fun _ => p) w =
      mapForm (quaternionBracket.toCLM p) w := rfl

/-- The connection form is smooth. -/
theorem contDiffOn_formConnection (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (j : Fin 4) :
    ContDiffOn ℝ ∞ (formConnection a j) U :=
  (contDiffOn_piLp 2).2 fun _ => ha j

/-- The derivatives of the coefficients. -/
theorem pd_apply (hv : DifferentiableAt ℝ v x) (j i : Fin 4) :
    pd j v x i = pd j (fun y => v y i) x := by
  have h : HasFDerivAt (fun y => v y i) ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i) ∘L fderiv ℝ v x)
      x := (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i : FormSpace →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp x
        hv.hasFDerivAt
  rw [pd, pd, h.fderiv]
  rfl

/-- The covariant derivatives of the coefficients. -/
theorem covD_apply (hv : DifferentiableAt ℝ v x) (j i : Fin 4) :
    covD coefficientBracket (formConnection a) j v x i =
      covD quaternionBracket a j (fun y => v y i) x :=
  congrArg (· + quaternionBracket.toCLM (a j x) (v x i)) (pd_apply hv j i)

/-- The curvature acts on each coefficient. -/
theorem curv_formConnection (ha : ∀ j, DifferentiableAt ℝ (a j) x) (j k : Fin 4) :
    curv coefficientBracket (formConnection a) j k x =
      WithLp.toLp 2 fun _ => curv quaternionBracket a j k x := by
  have h (j : Fin 4) : DifferentiableAt ℝ (formConnection a j) x :=
    (differentiableAt_piLp 2).2 fun _ => ha j
  ext i : 1
  exact congrArg₂ (fun p q => p - q + quaternionBracket.toCLM (a j x) (a k x)) (pd_apply (h k) j i)
    (pd_apply (h j) k i)

variable {ℓ : Fin 3 → ℝ} {s : Fin 2 → Space 4} {q : Fin 2 → ℍ[ℝ]} {J : Set ℝ} {L m t : ℝ}

/-- The covariant derivatives of periodic functions are periodic. -/
theorem IsSlicePeriodic.covD {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {β : InvariantBracket V} {a : Fin 4 → Space 4 → V} {v : Space 4 → V} (hJ : IsOpen J)
    (ha : ∀ i, IsSlicePeriodic ℓ J (a i)) (hv : ContDiffOn ℝ ∞ v (slab J))
    (hp : IsSlicePeriodic ℓ J v) (j : Fin 4) :
    IsSlicePeriodic ℓ J (Gauge.CurvatureEstimates.covD β a j v) := fun x hx n => by
  have hS := isOpen_slab hJ
  have hmem : x + torusPoint ℓ (0, fun i => (n i : ℝ)) ∈ slab J := by
    simpa using add_smul_mem_slab (torusPoint_apply_zero _) hx 1
  have h1 : HasFDerivAt (fun y => v (y + torusPoint ℓ (0, fun i => (n i : ℝ)))) _ x :=
    (hasFDerivAt_comp_add_right _).2 (differentiableAt_of_contDiffOn hS hv hmem).hasFDerivAt
  have h2 := h1.unique ((differentiableAt_of_contDiffOn hS hv hx).hasFDerivAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hS.mem_nhds hx) fun y hy => hp y hy n))
  simp only [Gauge.CurvatureEstimates.covD, Gauge.CurvatureEstimates.pd, h2, ha j x hx n,
    hp x hx n]

/-- The connection form on forms is periodic. -/
theorem isSlicePeriodic_formConnection (ha : ∀ i, IsSlicePeriodic ℓ J (a i)) (i : Fin 4) :
    IsSlicePeriodic ℓ J (formConnection a i) := fun x hx n =>
  congrArg (fun p => WithLp.toLp 2 fun _ => p) (ha i x hx n)

/-- A connection form on the flat cylinder, with times in `J`, over the three-torus with sides `ℓ`,
which is twisted by anticommuting quaternions under two translations and whose curvature is at most
`m`. -/
structure IsAlmostFlat (ℓ : Fin 3 → ℝ) (s : Fin 2 → Space 4) (q : Fin 2 → ℍ[ℝ]) (J : Set ℝ) (m : ℝ)
    (a : Fin 4 → Space 4 → ℍ[ℝ]) : Prop where
  isOpen : IsOpen J
  length_pos (i : Fin 3) : 0 < ℓ i
  ne_zero (k : Fin 2) : s k ≠ 0
  contDiffOn (i : Fin 4) : ContDiffOn ℝ ∞ (a i) (slab J)
  re_eq_zero (i : Fin 4) : ∀ x ∈ slab J, (a i x).re = 0
  isTwistedPair : IsTwistedPair J a s q
  isSlicePeriodic (i : Fin 4) : IsSlicePeriodic ℓ J (a i)
  norm_curv_le (i j : Fin 4) : ∀ x ∈ slab J, ‖curv quaternionBracket a i j x‖ ≤ m

/-- A form with imaginary coefficients on the cylinder which is twisted under the translations. -/
structure IsTwistedSection (ℓ : Fin 3 → ℝ) (s : Fin 2 → Space 4) (q : Fin 2 → ℍ[ℝ]) (J : Set ℝ)
    (v : Space 4 → FormSpace) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ v (slab J)
  mem : ∀ x ∈ slab J, v x ∈ imaginaryForms
  apply_add (k : Fin 2) (i : Fin 4) : ∀ x ∈ slab J, v (x + s k) i = q k * v x i * (q k)⁻¹
  isSlicePeriodic : IsSlicePeriodic ℓ J v

namespace IsAlmostFlat

variable (h : IsAlmostFlat ℓ s q J m a) (hv : IsTwistedSection ℓ s q J v)
include h hv

/-- The square of the norm of the covariant derivative. -/
theorem continuousOn_sum_covD : ContinuousOn (fun x =>
    ∑ j, ‖covD coefficientBracket (formConnection a) j v x‖ ^ 2) (slab J) :=
  continuousOn_finsetSum _ fun j _ => (contDiffOn_covD (isOpen_slab h.isOpen)
    (contDiffOn_formConnection h.contDiffOn) hv.contDiffOn j).continuousOn.norm.pow 2

/-- **The Poincaré inequality** on the slices. -/
theorem sliceMean_norm_sq_le (hL : ∀ k, ∑ j, |s k j| ≤ L) (hm : L * (L * m) ≤ 1) (ht : t ∈ J) :
    sliceMean ℓ (fun x => ‖v x‖ ^ 2) t ≤ 4 * L ^ 2 * sliceMean ℓ (fun x =>
      ∑ j, ‖covD coefficientBracket (formConnection a) j v x‖ ^ 2) t := by
  have hT := h.isTwistedPair
  have hS := isOpen_slab h.isOpen
  choose c hc using fun k => (hT.isTwistedTranslation k).exists_isHolonomy h.isOpen h.contDiffOn
    h.re_eq_zero (h.ne_zero k)
  set N := fun x => ∑ j, ‖covD coefficientBracket (formConnection a) j v x‖ ^ 2 with hN
  have hNc : ContinuousOn N (slab J) := h.continuousOn_sum_covD hv
  have hmem (k : Fin 2) {x : Space 4} (hx : x ∈ slab J) (τ : ℝ) : x + τ • s k ∈ slab J :=
    add_smul_mem_slab (hT.isTwistedTranslation k).apply_zero hx τ
  have hI (k : Fin 2) : Continuous fun y => ∫ τ in (0 : ℝ)..1,
      N (torusPoint ℓ (t, y) + τ • s k) := by
    have h1 : Continuous fun p : (Fin 3 → ℝ) × ℝ => N (torusPoint ℓ (t, p.1) + p.2 • s k) :=
      hNc.comp_continuous (by fun_prop) fun p => hmem k (torusPoint_mem_slab.2 ht) _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 1
  have hle (x : Space 4) (hx : x ∈ slab J) :
      ‖v x‖ ^ 2 ≤ 2 * L ^ 2 * ∑ k, ∫ τ in (0 : ℝ)..1, N (x + τ • s k) := by
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (h.norm_curv_le 0 0 x hx)
    have h1 := (hT.norm_anticommutator_le hc hL hm0 hx fun y hy i j =>
      h.norm_curv_le i j y (show y 0 ∈ J from hy ▸ hx)).trans hm
    have hvi (i : Fin 4) : ContDiffOn ℝ ∞ (fun y => v y i) (slab J) :=
      (contDiffOn_piLp 2).1 hv.contDiffOn i
    have hD (i j : Fin 4) (k : Fin 2) :
        Continuous fun τ : ℝ => covD quaternionBracket a j (fun y => v y i) (x + τ • s k) :=
      (contDiffOn_covD hS h.contDiffOn (hvi i) j).continuousOn.comp_continuous (by fun_prop)
        (hmem k hx)
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum fun i _ => hT.norm_sq_le h.isOpen h.contDiffOn hc hL hx h1 (hvi i)
      (hv.mem x hx i) fun k => hv.apply_add k i x hx).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (intervalIntegral.integral_finsetSum fun i _ => Continuous.intervalIntegrable
      (continuous_finsetSum _ fun j _ => (hD i j k).norm.pow 2) _ _).symm.trans
      (intervalIntegral.integral_congr fun τ _ => ?_)
    simp only [hN, PiLp.norm_sq_eq_of_L2,
      covD_apply (differentiableAt_of_contDiffOn hS hv.contDiffOn (hmem k hx τ))]
    exact Finset.sum_comm
  have hp : IsSlicePeriodic ℓ J N := fun x hx n => Finset.sum_congr rfl fun j _ => by
    rw [IsSlicePeriodic.covD h.isOpen (isSlicePeriodic_formConnection h.isSlicePeriodic)
      hv.contDiffOn hv.isSlicePeriodic j x hx n]
  refine (sliceMean_mono (g := fun x => 2 * L ^ 2 * ∑ k, ∫ τ in (0 : ℝ)..1, N (x + τ • s k))
    (continuous_slice (hv.contDiffOn.continuousOn.norm.pow 2) ht)
    ((continuous_finsetSum _ fun k _ => hI k).const_mul (2 * L ^ 2)) fun x hx =>
      hle x (show x 0 ∈ J from hx ▸ ht)).trans_eq ?_
  rw [sliceMean_const_mul, sliceMean_sum _ fun k _ => hI k]
  simp only [sliceMean_integral_translate h.length_pos hNc hp ht
    (hT.isTwistedTranslation _).apply_zero]
  simp
  ring

omit hv in
/-- The curvature acts on forms by maps of norm at most `2 m`. -/
theorem norm_curv_apply_le (hx : x ∈ slab J) (j k : Fin 4) (p : FormSpace) :
    ‖coefficientBracket.toCLM (curv coefficientBracket (formConnection a) j k x) p‖ ≤
      2 * m * ‖p‖ := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (h.norm_curv_le 0 0 x hx)
  rw [curv_formConnection fun j => differentiableAt_of_contDiffOn (isOpen_slab h.isOpen)
    (h.contDiffOn j) hx]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h1 := norm_sub_le (curv quaternionBracket a j k x * p i)
    (p i * curv quaternionBracket a j k x)
  rw [norm_mul, norm_mul] at h1
  exact h1.trans (by nlinarith [h.norm_curv_le j k x hx, norm_nonneg (p i)])

/-- **The lower bound on a slice**, up to the derivative of a mean. -/
theorem sliceMean_norm_sq_add_le {γ : Fin 4 → FormSpace →L[ℝ] FormSpace} (hγ : IsDiracSymbol γ)
    (hc : ∀ (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) k p, γ k (mapForm T p) = mapForm T (γ k p))
    (hL : ∀ k, ∑ j, |s k j| ≤ L) (hm : 128 * (L * (L * m)) ≤ 1) (ht : t ∈ J) :
    sliceMean ℓ (fun x => ‖v x‖ ^ 2) t + 8 * L ^ 2 *
      sliceMean ℓ (pd 0 (diracFlux coefficientBracket (formConnection a) γ v 0)) t ≤
      8 * L ^ 2 * sliceMean ℓ
        (fun x => ‖covDirac coefficientBracket (formConnection a) γ v x‖ ^ 2) t := by
  have hS := isOpen_slab h.isOpen
  have ha := contDiffOn_formConnection h.contDiffOn
  set X := diracFlux coefficientBracket (formConnection a) γ v with hX
  set N := fun x => ∑ j, ‖covD coefficientBracket (formConnection a) j v x‖ ^ 2 with hN
  have hXs (j : Fin 4) : ContDiffOn ℝ ∞ (X j) (slab J) := contDiffOn_diracFlux hS ha hv.contDiffOn j
  have hXp (j : Fin 4) : IsSlicePeriodic ℓ J (X j) := fun x hx n => by
    have h1 (j : Fin 4) := IsSlicePeriodic.covD (β := coefficientBracket) h.isOpen
      (isSlicePeriodic_formConnection h.isSlicePeriodic) hv.contDiffOn hv.isSlicePeriodic j x hx n
    simp only [hX, diracFlux, covDirac, h1, hv.isSlicePeriodic x hx n]
  have hd {f : Space 4 → ℝ} (hf : ContDiffOn ℝ ∞ f (slab J)) (j : Fin 4) :
      Continuous fun y => pd j f (torusPoint ℓ (t, y)) :=
    continuous_slice (contDiffOn_pd hS hf j).continuousOn ht
  have hv2 : Continuous fun y => ‖v (torusPoint ℓ (t, y))‖ ^ 2 :=
    continuous_slice (hv.contDiffOn.continuousOn.norm.pow 2) ht
  have hD2 : Continuous fun y =>
      ‖covDirac coefficientBracket (formConnection a) γ v (torusPoint ℓ (t, y))‖ ^ 2 :=
    continuous_slice ((contDiffOn_covDirac hS ha hv.contDiffOn).continuousOn.norm.pow 2) ht
  have hN2 : Continuous fun y => N (torusPoint ℓ (t, y)) :=
    continuous_slice (h.continuousOn_sum_covD hv) ht
  have h1 : sliceMean ℓ (fun x => N x + ∑ j, pd j (X j) x) t ≤ sliceMean ℓ (fun x =>
      ‖covDirac coefficientBracket (formConnection a) γ v x‖ ^ 2 + 16 * m * ‖v x‖ ^ 2) t := by
    refine sliceMean_mono (hN2.add (continuous_finsetSum _ fun j _ => hd (hXs j) j))
      (hD2.add (hv2.const_mul _)) fun x hx => ?_
    have hx' : x ∈ slab J := show x 0 ∈ J from hx ▸ ht
    rw [sum_pd_diracFlux hγ hS (fun y _ j k p =>
      hc (quaternionBracket.toCLM (a j y)) k p) ha hv.contDiffOn hx']
    have h2 (j k : Fin 4) : ⟪γ j (v x), γ k (coefficientBracket.toCLM
        (curv coefficientBracket (formConnection a) j k x) (v x))⟫ ≤ 2 * m * ‖v x‖ ^ 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [hγ.norm_map, hγ.norm_map, pow_two, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h.norm_curv_apply_le hx' j k _) (norm_nonneg _)
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 j k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  rw [sliceMean_add hN2 (continuous_finsetSum _ fun j _ => hd (hXs j) j),
    sliceMean_add hD2 (hv2.const_mul _), sliceMean_const_mul,
    sliceMean_sum _ fun j _ => hd (hXs j) j, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ =>
      sliceMean_pd_succ h.isOpen h.length_pos (hXs _) (hXp _) ht j, add_zero] at h1
  have h2 := h.sliceMean_norm_sq_le hv hL (by linarith) ht
  have h3 : 0 ≤ sliceMean ℓ (fun x => ‖v x‖ ^ 2) t := sliceMean_nonneg fun x => by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * L ^ 2)
  have h5 := mul_le_mul_of_nonneg_right hm h3
  linarith

/-- **The lower bound** for forms with support in a compact set of times. -/
theorem integral_sliceMean_le {γ : Fin 4 → FormSpace →L[ℝ] FormSpace} (hγ : IsDiracSymbol γ)
    (hc : ∀ (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) k p, γ k (mapForm T p) = mapForm T (γ k p))
    (hL : ∀ k, ∑ j, |s k j| ≤ L) (hm : 128 * (L * (L * m)) ≤ 1) {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁)
    (hJ : Icc t₀ t₁ ⊆ J) (h0 : ∀ x, x 0 = t₀ ∨ x 0 = t₁ → v x = 0) :
    ∫ t in t₀..t₁, sliceMean ℓ (fun x => ‖v x‖ ^ 2) t ≤ 8 * L ^ 2 * ∫ t in t₀..t₁, sliceMean ℓ
      (fun x => ‖covDirac coefficientBracket (formConnection a) γ v x‖ ^ 2) t := by
  have hS := isOpen_slab h.isOpen
  have ha := contDiffOn_formConnection h.contDiffOn
  have hi {f : Space 4 → ℝ} (hf : ContDiffOn ℝ ∞ f (slab J)) :
      IntervalIntegrable (sliceMean ℓ f) volume t₀ t₁ :=
    ContinuousOn.intervalIntegrable_of_Icc h01 fun t ht =>
      (hasDerivAt_sliceMean h.isOpen hf (hJ ht)).continuousAt.continuousWithinAt
  set X := diracFlux coefficientBracket (formConnection a) γ v 0 with hX
  have hXs : ContDiffOn ℝ ∞ X (slab J) := contDiffOn_diracFlux hS ha hv.contDiffOn 0
  have h1 : ∫ t in t₀..t₁, sliceMean ℓ (pd 0 X) t = 0 := by
    have h2 {t : ℝ} (ht : t = t₀ ∨ t = t₁) : sliceMean ℓ X t = 0 := by
      have h3 (y : Fin 3 → ℝ) : X (torusPoint ℓ (t, y)) = 0 := by
        simp [hX, diracFlux, h0 (torusPoint ℓ (t, y)) (by rwa [torusPoint_apply_zero])]
      simp [sliceMean, h3]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
      hasDerivAt_sliceMean h.isOpen hXs (hJ (by rwa [uIcc_of_le h01] at ht)))
      (hi (contDiffOn_pd hS hXs 0)), h2 (Or.inr rfl), h2 (Or.inl rfl), sub_zero]
  have hv2 := hi (hv.contDiffOn.norm_sq ℝ)
  have hX2 := hi (contDiffOn_pd hS hXs 0)
  have hD2 := hi ((contDiffOn_covDirac (β := coefficientBracket) (γ := γ) hS ha
    hv.contDiffOn).norm_sq ℝ)
  have h2 := intervalIntegral.integral_mono_on h01 (hv2.add (hX2.const_mul (8 * L ^ 2)))
    (hD2.const_mul (8 * L ^ 2)) fun t ht => h.sliceMean_norm_sq_add_le hv hγ hc hL hm (hJ ht)
  rwa [intervalIntegral.integral_add hv2 (hX2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h1, mul_zero, add_zero] at h2

end IsAlmostFlat

end FurtherProofs.PropertyP
