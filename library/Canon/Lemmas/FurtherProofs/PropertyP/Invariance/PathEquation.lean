/-
The equation with time near a solution of a path of equations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SliceMap

/-!
# Paths of perturbations

A path of perturbations is the sum of a fixed one and of a combination of finitely many others with
differentiable coefficients; the times lie in a normed space, so there may be several parameters.
Near a connection `A` which solves the equation at the time `t`, the equations with gauge fixing for
all times form one map on pairs of a time and a twisted form of class `L²_1`.

## Main definitions

* `FurtherProofs.PropertyP.IsPerturbationPath P Q c`: the perturbation `P t` is the sum of a fixed
  one and of the multiples `c m t` of the perturbations `Q m`.
* `FurtherProofs.PropertyP.perturbationForm`: the value of a perturbation as a form of class `L²`.
* `FurtherProofs.PropertyP.pathMap`: the equation with time.
* `FurtherProofs.PropertyP.pathDeriv`: its derivative at the origin.

## Main results

* `FurtherProofs.PropertyP.coeFn_pathMap`: the values at smooth forms.
* `FurtherProofs.PropertyP.contDiff_pathMap`, `FurtherProofs.PropertyP.hasFDerivAt_pathMap`: it
  is continuously differentiable.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The values of a combination of twisted functions. -/
theorem coeFn_sum_smul {M G κ W : Type*} [Group G] [MulAction G M] [MeasurableSpace M]
    {μ : Measure M} [Fintype κ] [NormedAddCommGroup W] [NormedSpace ℝ W] {r : G → W →L[ℝ] W}
    {W₀ : Submodule ℝ W} (c : κ → ℝ) (F : κ → TwistedLp r W₀ 2 μ) :
    (∑ m, c m • F m).1 =ᵐ[μ] fun x => ∑ m, c m • (F m).1 x := by
  have h1 : (∑ m, c m • F m).1 = ∑ m, c m • (F m).1 :=
    map_sum (twistedLp r W₀ 2 μ).subtype (fun m => c m • F m) Finset.univ
  rw [h1]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun m => c m • (F m).1,
    ae_all_iff.2 fun m => Lp.coeFn_smul (c m) (F m).1] with x h2 h3
  rw [h2, Finset.sum_apply]
  exact Finset.sum_congr rfl fun m _ => h3 m

theorem selfDualForm_sum_smul {M κ : Type*} [Fintype κ] (c : κ → ℝ) (f : κ → Fin 3 → M → ℍ[ℝ])
    (x : M) : selfDualForm (∑ m, c m • f m) x = ∑ m, c m • selfDualForm (f m) x := by
  ext i : 1
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [selfDualForm]
  · simp [selfDualForm, Finset.sum_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

section Value

variable {Q : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
  (hQ : frameVolume e Q.support ≠ ⊤)

include hA hQ

/-- The value of a perturbation on a set of finite volume is square integrable. -/
theorem memLp_perturbation : MemLp (selfDualForm (Q.toFun A)) 2 (frameVolume e) := by
  set S := toMeasurable (frameVolume e) Q.support
  have h1 : MemLp (S.indicator fun _ => (Q.bound : ℝ)) 2 (frameVolume e) :=
    memLp_indicator_const 2 (measurableSet_toMeasurable _ _) _
      (Or.inr (by rwa [measure_toMeasurable]))
  have hc := continuous_selfDualForm fun i => (Q.contMDiff i hA).continuous
  refine h1.of_le hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, Real.norm_of_nonneg Q.bound.coe_nonneg]
    have h2 := (enorm_selfDualForm_le (Q.toFun A) x).trans (Q.formSize_le x hA)
    exact_mod_cast h2
  · have h2 : selfDualForm (Q.toFun A) x = 0 := by
      ext i : 1
      refine Fin.cases rfl (fun i => ?_) i
      exact Q.eq_zero i fun h => hx (subset_toMeasurable _ _ h)
    rw [h2, norm_zero]
    exact norm_nonneg _

/-- The value of a perturbation as a twisted form of class `L²`. -/
def perturbationForm : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  ⟨(memLp_perturbation hA hQ).toLp, _, MemLp.coeFn_toLp _, fun x i =>
    Fin.cases rfl (fun i => Q.re_eq_zero i x hA) i, fun g x => by
      ext i : 1
      refine Fin.cases (by simp [selfDualForm]) (fun i => ?_) i
      exact Q.isTwisted i hA g x⟩

end Value

/-- **A path of perturbations**: `P t` is the sum of a fixed perturbation and of the multiples
`c m t` of finitely many perturbations `Q m` on sets of finite volume. -/
structure IsPerturbationPath {κ Λ : Type*} [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (P : Λ → Perturbation (I := I) e q) (Q : κ → Perturbation (I := I) e q) (c : κ → Λ → ℝ) :
    Prop where
  toFun_eq (t t' : Λ) {A : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A →
    (P t').toFun A = (P t).toFun A + ∑ m, (c m t' - c m t) • (Q m).toFun A
  contDiff (m : κ) : ContDiff ℝ 1 (c m)
  support_ne_top (m : κ) : frameVolume e (Q m).support ≠ ⊤

section Map

variable [BoundarylessManifold I M] {he : IsLocalFrameOn I E ∞ e univ} {κ Λ : Type*} [Fintype κ]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  (hP : IsPerturbationPath P Q c) {A : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0} (ht : IsTwist e q)
  (hA : IsConnection I q A) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

theorem continuous_perturbationDeriv (P : Perturbation (I := I) e q) :
    Continuous (perturbationDeriv P hA hC ht hd) :=
  (LipschitzWith.of_dist_le_mul (K := perturbationBound P C) fun J J' => by
    simpa only [dist_eq_norm] using norm_perturbationDeriv_sub_le hA hC ht hd J J').continuous

/-- Perturbations are continuously differentiable on forms of class `L²_1`. -/
theorem contDiff_perturbationMap (P : Perturbation (I := I) e q) :
    ContDiff ℝ 1 (perturbationMap P hA hC ht hd) :=
  contDiff_one_iff_hasFDerivAt.2 ⟨perturbationDeriv P hA hC ht hd,
    continuous_perturbationDeriv ht hA hC hd P, hasFDerivAt_perturbationMap hA hC ht hd⟩

theorem perturbationMap_zero (P : Perturbation (I := I) e q) :
    perturbationMap P hA hC ht hd 0 = 0 := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_perturbationMap (P := P) hA hC ht hd (.zero _ _ he),
    Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  have h3 : A + components (0 : M → FormSpace) = A := add_zero A
  rw [variation, h3, sub_self, selfDualForm_zero, Pi.zero_apply]

/-- Sums of perturbations on forms of class `L²_1`. -/
theorem perturbationMap_eq_add {P P' : Perturbation (I := I) e q} {b : κ → ℝ}
    (h : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A →
      P'.toFun A = P.toFun A + ∑ m, b m • (Q m).toFun A)
    (J : TwistedJets (twistForm q) imaginaryForms he) : perturbationMap P' hA hC ht hd J =
      perturbationMap P hA hC ht hd J + ∑ m, b m • perturbationMap (Q m) hA hC ht hd J := by
  have hc := fun P => (contDiff_perturbationMap ht hA hC hd P).continuous
  refine congrFun (hd.equalizer (hc P') ((hc P).add
    (continuous_finsetSum _ fun m _ => (hc (Q m)).const_smul (b m))) (funext fun w => ?_)) J
  have hw := isSmoothJet_smoothJet w
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_perturbationMap (P := P') hA hC ht hd hw,
    coeFn_perturbationMap (P := P) hA hC ht hd hw,
    ae_all_iff.2 fun m => coeFn_perturbationMap (P := Q m) hA hC ht hd hw,
    coeFn_sum_smul b fun m => perturbationMap (Q m) hA hC ht hd (smoothJet _ _ he w),
    Lp.coeFn_add (perturbationMap P hA hC ht hd (smoothJet _ _ he w)).1
      (∑ m, b m • perturbationMap (Q m) hA hC ht hd (smoothJet _ _ he w)).1] with x h1 h2 h3 h4 h5
  refine h1.trans (Eq.trans ?_ h5.symm)
  rw [Pi.add_apply, h2, h4]
  simp only [h3, variation, selfDualForm_sub, h hA, selfDualForm_add, h (hA.add hw.isConnection),
    selfDualForm_sum_smul, smul_sub, Finset.sum_sub_distrib]
  abel

variable [SigmaCompactSpace M] [T2Space M] [Fintype G]
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))

/-- **The equation with time** near the connection `A`, which solves it at the time `t`. -/
def pathMap (t : Λ) (x : Λ × TwistedJets (twistForm q) imaginaryForms he) :
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  sliceMap (P t) ht hA hm hC hd x.2 + ∑ m, (c m (t + x.1) - c m t) •
    (perturbationMap (Q m) hA hC ht hd x.2 + perturbationForm hA (hP.support_ne_top m))

/-- The derivative of the equation with time at the origin. -/
def pathDeriv (t : Λ) : Λ × TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  sliceDeriv (P t) ht hA hm hC hd 0 ∘L .snd ℝ Λ _ +
    (∑ m, (fderiv ℝ (c m) t).smulRight (perturbationForm hA (hP.support_ne_top m))) ∘L .fst ℝ Λ _

/-- The values of the derivative. -/
theorem pathDeriv_apply (t : Λ) (x : Λ × TwistedJets (twistForm q) imaginaryForms he) :
    pathDeriv hP ht hA hC hd hm t x = deformationOperator ht hA hm x.2 +
      perturbationDeriv (P t) hA hC ht hd 0 x.2 +
        ∑ m, fderiv ℝ (c m) t x.1 • perturbationForm hA (hP.support_ne_top m) := by
  have h0 : (bracketMap hC ht : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] _).flip 0 = 0 :=
    map_zero _
  rw [pathDeriv, sliceDeriv, map_zero, h0, add_zero, smul_zero, add_zero]
  refine congrArg (deformationOperator ht hA hm x.2 + perturbationDeriv (P t) hA hC ht hd 0 x.2 + ·)
    ?_
  show (∑ m, (fderiv ℝ (c m) t).smulRight (perturbationForm hA (hP.support_ne_top m))) x.1 = _
  rw [FunLike.coe_sum, Finset.sum_apply]
  rfl

theorem pathMap_eq (t : Λ) (x : Λ × TwistedJets (twistForm q) imaginaryForms he) :
    pathMap hP ht hA hC hd hm t x = sliceMap (P (t + x.1)) ht hA hm hC hd x.2 +
      ∑ m, (c m (t + x.1) - c m t) • perturbationForm hA (hP.support_ne_top m) := by
  simp only [pathMap, sliceMap, perturbationMap_eq_add ht hA hC hd (hP.toFun_eq t (t + x.1)),
    smul_add, Finset.sum_add_distrib]
  abel

/-- **The equation with time is continuously differentiable.** -/
theorem contDiff_pathMap (t : Λ) : ContDiff ℝ 1 (pathMap hP ht hA hC hd hm t) := by
  set X := TwistedJets (twistForm q) imaginaryForms he
  have h1 : ∀ m, ContDiff ℝ 1 fun x : Λ × X => c m (t + x.1) := fun m =>
    (hP.contDiff m).comp (contDiff_const.add contDiff_fst)
  have h2 : ContDiff ℝ 1 fun x : Λ × X => deformationOperator ht hA hm x.2 :=
    (deformationOperator ht hA hm).contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ 1 fun x : Λ × X => bracketMap hC ht x.2 x.2 :=
    ((bracketMap hC ht).contDiff.comp contDiff_snd).clm_apply contDiff_snd
  have h4 : ∀ P, ContDiff ℝ 1 fun x : Λ × X => perturbationMap P hA hC ht hd x.2 := fun P =>
    (contDiff_perturbationMap ht hA hC hd P).comp contDiff_snd
  exact ((h2.add (h3.const_smul (1 / 2 : ℝ))).add (h4 (P t))).add (ContDiff.sum fun m _ =>
    ((h1 m).sub contDiff_const).smul ((h4 (Q m)).add contDiff_const))

theorem pathMap_inl (t s : Λ) : pathMap hP ht hA hC hd hm t (s, 0) =
    ∑ m, (c m (t + s) - c m t) • perturbationForm hA (hP.support_ne_top m) := by
  simp [pathMap, sliceMap, perturbationMap_zero]

theorem pathMap_inr (t : Λ) (J : TwistedJets (twistForm q) imaginaryForms he) :
    pathMap hP ht hA hC hd hm t (0, J) = sliceMap (P t) ht hA hm hC hd J := by
  simp [pathMap_eq]

/-- **The derivative of the equation with time at the origin.** -/
theorem hasFDerivAt_pathMap (t : Λ) :
    HasFDerivAt (pathMap hP ht hA hC hd hm t) (pathDeriv hP ht hA hC hd hm t) 0 := by
  set X := TwistedJets (twistForm q) imaginaryForms he
  set f := pathMap hP ht hA hC hd hm t
  have h := ((contDiff_pathMap hP ht hA hC hd hm t).differentiable one_ne_zero 0).hasFDerivAt
  have h1 : HasFDerivAt (f ∘ ContinuousLinearMap.inr ℝ Λ X) (fderiv ℝ f 0 ∘L .inr ℝ Λ X) 0 :=
    HasFDerivAt.comp 0 (by rwa [map_zero]) (ContinuousLinearMap.inr ℝ Λ X).hasFDerivAt
  have h2 : HasFDerivAt (f ∘ ContinuousLinearMap.inl ℝ Λ X) (fderiv ℝ f 0 ∘L .inl ℝ Λ X) 0 :=
    HasFDerivAt.comp 0 (by rwa [map_zero]) (ContinuousLinearMap.inl ℝ Λ X).hasFDerivAt
  have h3 : f ∘ ContinuousLinearMap.inr ℝ Λ X = sliceMap (P t) ht hA hm hC hd :=
    funext (pathMap_inr hP ht hA hC hd hm t)
  have h4 : f ∘ ContinuousLinearMap.inl ℝ Λ X = fun s =>
      ∑ m, (c m (t + s) - c m t) • perturbationForm hA (hP.support_ne_top m) :=
    funext (pathMap_inl hP ht hA hC hd hm t)
  have h5 : HasFDerivAt (f ∘ ContinuousLinearMap.inl ℝ Λ X)
      (∑ m, (fderiv ℝ (c m) t).smulRight (perturbationForm hA (hP.support_ne_top m))) 0 := by
    rw [h4]
    refine HasFDerivAt.fun_sum fun m _ => ?_
    have h6 : HasFDerivAt (c m) (fderiv ℝ (c m) t) (t + 0) := by
      rw [add_zero]
      exact ((hP.contDiff m).differentiable one_ne_zero t).hasFDerivAt
    exact (((hasFDerivAt_comp_add_left t).2 h6).sub_const (c m t)).smul_const _
  rw [h3] at h1
  refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  have h7 := DFunLike.congr_fun (h1.unique (hasFDerivAt_sliceMap ht hA hm hC hd 0)) x.2
  have h8 := DFunLike.congr_fun (h2.unique h5) x.1
  have h9 : fderiv ℝ f 0 x = fderiv ℝ f 0 (ContinuousLinearMap.inl ℝ Λ X x.1) +
      fderiv ℝ f 0 (ContinuousLinearMap.inr ℝ Λ X x.2) := by
    rw [← map_add]
    simp
  rw [h9, add_comm]
  exact congrArg₂ (· + ·) h7 h8

/-- **The values at smooth forms**: the equation for the time `t + s`. -/
theorem coeFn_pathMap {t : Λ}
    (hsol : ∀ i x, selfDualCurvature he A i x + (P t).toFun A i x = 0) (s : Λ)
    {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace} (h : IsSmoothJet J w) :
    (pathMap hP ht hA hC hd hm t (s, J)).1 =ᵐ[frameVolume e]
      sliceEquation he (P (t + s)) A w := by
  have h0 : ∀ x, sliceEquation he (P (t + s)) A 0 x =
      ∑ m, (c m (t + s) - c m t) • selfDualForm ((Q m).toFun A) x := fun x => by
    have h1 : A + components (0 : M → FormSpace) = A := add_zero A
    have h2 : ∀ i, components (0 : M → FormSpace) i = fun _ => 0 := fun i => rfl
    rw [← selfDualForm_sum_smul]
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [sliceEquation, selfDualForm, covDivergence, h2, frameDeriv_fun_const, Ring.lie_def]
    · simp only [sliceEquation, selfDualForm, Fin.cons_succ, h1,
        eq_neg_of_add_eq_zero_left (hsol i x), hP.toFun_eq t (t + s) hA]
      rw [Pi.add_apply, Pi.add_apply, neg_add_cancel_left]
  rw [pathMap_eq]
  filter_upwards [Lp.coeFn_add (sliceMap (P (t + s)) ht hA hm hC hd J).1
      (∑ m, (c m (t + s) - c m t) • perturbationForm hA (hP.support_ne_top m)).1,
    coeFn_sliceMap (P := P (t + s)) ht hA hm hC hd h,
    coeFn_sum_smul (fun m => c m (t + s) - c m t) fun m =>
      perturbationForm hA (hP.support_ne_top m),
    ae_all_iff.2 fun m => (memLp_perturbation hA (hP.support_ne_top m)).coeFn_toLp]
    with x h1 h2 h3 h4
  refine h1.trans ?_
  rw [Pi.add_apply, h2, h3, h0]
  have h5 : ∀ m, (perturbationForm hA (hP.support_ne_top m)).1 x =
      selfDualForm ((Q m).toFun A) x := h4
  simp only [h5, sub_add_cancel]

end Map

end FurtherProofs.PropertyP
