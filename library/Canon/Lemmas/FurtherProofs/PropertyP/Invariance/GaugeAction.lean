/-
Gauge transformations and the linearised equation with time.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.ZeroChart

/-!
# The linearised equation along orbits

A gauge transformation carries the linearised equation at a solution to that at the transformed
solution.  On forms it acts by isomorphisms of complex spaces and by isometries of `L²`.

## Main definition

* `FurtherProofs.PropertyP.conjugateForms hu hb`: conjugation on square integrable forms.

## Main results

* `FurtherProofs.PropertyP.pathDeriv_conjugateJets`: the equation with time.
* `FurtherProofs.PropertyP.SolutionSpace.exists_isComplexIso`: the linearised equation.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) (hb : ∃ C, ∀ i x, ‖frameDeriv e i u x‖ ≤ C)

/-- Conjugation by a gauge transformation on square integrable forms. -/
def conjugateForms : Lp FormSpace 2 (frameVolume e) →ₗᵢ[ℝ] Lp FormSpace 2 (frameVolume e) where
  toLinearMap :=
    (fieldMulL (frameVolume e) _ (isBoundedField_twistForm hu hb).memLp_top).toLinearMap
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg _ (eLpNorm_congr_norm_ae ?_)
    filter_upwards [coeFn_fieldMulL (isBoundedField_twistForm hu hb).memLp_top f] with x hx
    exact (congrArg norm hx).trans (norm_twistForm_apply (hu.2.1 x) (f x))

theorem coeFn_conjugateForms (f : Lp FormSpace 2 (frameVolume e)) :
    conjugateForms hu hb f =ᵐ[frameVolume e] fun x => twistForm u x (f x) :=
  coeFn_fieldMulL (isBoundedField_twistForm hu hb).memLp_top f

variable {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
  (hA' : IsConnection I q (gaugeTransform e (fun y => (u y)⁻¹) A))

/-- Conjugation carries the value of a perturbation along. -/
theorem perturbationForm_gaugeTransform {Q : Perturbation (I := I) e q}
    (hQ : frameVolume e Q.support ≠ ⊤) :
    perturbationForm hA' hQ = conjugateLp hu hb (perturbationForm hA hQ) := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [(memLp_perturbation hA' hQ).coeFn_toLp, (memLp_perturbation hA hQ).coeFn_toLp,
    coeFn_conjugateLp hu hb (perturbationForm hA hQ)] with x h1 h2 h3
  refine h1.trans (Eq.trans ?_ (h3.trans (congrArg _ h2)).symm)
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [selfDualForm]
  · simp only [selfDualForm, Fin.cons_succ, twistForm_apply,
      Q.gaugeTransform i x hA (inv_mem_gaugeGroup hu), inv_inv]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {κ Λ : Type*}
  [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Λ → Perturbation (I := I) e q}
  {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ} (hP : IsPerturbationPath P Q c) {C : ℝ≥0}
  (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **Conjugation carries the linearised equation with time along.** -/
theorem pathDeriv_conjugateJets (ht : IsTwist e q)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hm' : MemLp (deformationPotential he (gaugeTransform e (fun y => (u y)⁻¹) A)) ∞
      (frameVolume e)) (t : Λ) (x : Λ × TwistedJets (twistForm q) imaginaryForms he) :
    pathDeriv hP ht hA' hC hd hm' t (x.1, conjugateJets he hu hb ht x.2) =
      conjugateLp hu hb (pathDeriv hP ht hA hC hd hm t x) := by
  rw [pathDeriv_apply, pathDeriv_apply]
  simp only [map_add, map_smul, map_sum, deformationOperator_conjugateJets hu hb ht hA hA' hm hm',
    perturbationDeriv_conjugateJets hu hb ht hA hA' hC hd,
    perturbationForm_gaugeTransform hu hb hA hA']

namespace SolutionSpace

variable {A₀ : Fin 4 → M → ℍ[ℝ]} (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N)
  (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) [ht : Fact (IsTwist e q)]

/-- **Gauge transformations carry the linearised equation along.** -/
theorem exists_isComplexIso {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (g : nearGauge e q A₀)
    (y : SolutionSpace he P A₀) :
    ∃ (A : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] _)
      (B : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ] _)
      (R : Lp FormSpace 2 (frameVolume e) →ₗᵢ[ℝ] Lp FormSpace 2 (frameVolume e)),
      IsComplexIso (leftJets ht.out hs) (leftJets ht.out hs) A ∧
      IsComplexIso (leftLp q hs) (leftLp q hs) B ∧
      (∀ x, (g • y).linearisation hP hN hA₀ ht.out hC hd (x.1, A x.2) =
        B (y.linearisation hP hN hA₀ ht.out hC hd x)) ∧
      (∀ J, formValue q he (A J) = R (formValue q he J)) ∧
      (∀ y', (g • y).difference (g • y') = ((y.difference y').1, R (y.difference y').2)) ∧
      ∀ f, R f =ᵐ[frameVolume e] fun x => twistForm g.1 x (f x) := by
  have hu := g.2.1
  have hb := exists_norm_frameDeriv_le hu hA₀ g.2.2
  have hform : ∀ y : SolutionSpace he P A₀,
      (g • y).form = gaugeTransform e (fun x => ((g.1 : M → ℍ[ℝ]) x)⁻¹) y.form := fun y => by
    rw [form_smul, ← funext (coe_inv_apply g.1)]
    rfl
  refine ⟨conjugateJets he hu hb ht.out, conjugateLp hu hb, conjugateForms hu hb,
    isComplexIso_conjugateJets hu hb ht.out hs, isComplexIso_conjugateLp hu hb hs, fun x => ?_,
    fun J => Lp.ext ?_, fun y' => Prod.ext rfl (Lp.ext ?_), coeFn_conjugateForms hu hb⟩
  · have key : ∀ {A'} (hA' : IsConnection I q A')
        (hm' : MemLp (deformationPotential he A') ∞ (frameVolume e)),
        A' = gaugeTransform e (fun x => ((g.1 : M → ℍ[ℝ]) x)⁻¹) y.form →
        pathDeriv hP ht.out hA' hC hd hm' y.time (x.1, conjugateJets he hu hb ht.out x.2) =
          conjugateLp hu hb (y.linearisation hP hN hA₀ ht.out hC hd x) := by
      rintro _ hA' hm' rfl
      exact pathDeriv_conjugateJets hu hb _ hA' hP hC hd ht.out _ hm' _ x
    exact key _ _ (hform y)
  · filter_upwards [coeFn_formValue (conjugateJets he hu hb ht.out J),
      coeFn_conjugateJets hu hb ht.out J, coeFn_conjugateForms hu hb (formValue q he J),
      coeFn_formValue J] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  · filter_upwards [((g • y).isNear_form (g • y')).memLp_two.coeFn_toLp,
      coeFn_conjugateForms hu hb (y.difference y').2, (y.isNear_form y').memLp_two.coeFn_toLp]
      with x h1 h2 h3
    refine h1.trans (Eq.trans ?_ (h2.trans (congrArg _ h3)).symm)
    ext i : 1
    simp only [toForm_apply, Pi.sub_apply, hform, gaugeTransform, twistForm_apply, inv_inv, mul_sub,
      sub_mul, add_sub_add_right_eq_sub]

end SolutionSpace

end FurtherProofs.PropertyP
