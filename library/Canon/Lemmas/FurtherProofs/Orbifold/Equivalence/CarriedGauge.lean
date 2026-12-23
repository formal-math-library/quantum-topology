/-
Gauge transformations under equivalences of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CarriedGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Transfer
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FormAction

/-!
# Gauge transformations under equivalences over orbifolds

The gauge transformations of equivalent bundles correspond to each other.  So do their actions on
connections, on one-forms and on the values of the equation.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_boundedGaugeGroup`: the gauge
  transformations correspond.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.conjugateJets_jets`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.conjugateLp_values`: the actions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm formMap formMap_twistForm toForm toForm_conjugate)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N] [I'.Boundaryless] [T2Space N]
  {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'}

section Transfer

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] {Λ Φ : Type*} [NormedAddCommGroup Λ]
  {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ} (S : P.Transfer P')
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {V : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (hV : ∀ x p q, V x (p * q) = V x p * V x q) {g : F.boundedGaugeGroup} {g' : F'.boundedGaugeGroup}
  (hg : ∀ x, g'.1.1 x = V x (g.1.1 (S.map x)))
include hV hg

omit [T2Space N] in
/-- The actions of gauge transformations on the square integrable values correspond. -/
theorem Problem.Transfer.conjugateLp_values {l : Λ} (hS : ∀ x (a : FormSpace),
      S.value l x a = formMap (R x) (V x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a)
    (f : Lp (ImaginaryForm 4) 2 T.volume) : QuaternionBundle.conjugateLp g'.1 (S.values l f) =
      S.values l (QuaternionBundle.conjugateLp g.1 f) := by
  refine Lp.ext ?_
  filter_upwards [QuaternionBundle.coeFn_conjugateLp g'.1 (S.values l f), S.coeFn_values l f,
    S.coeFn_values l (QuaternionBundle.conjugateLp g.1 f),
    (S.ae_iff _).2 (QuaternionBundle.coeFn_conjugateLp g.1 f)] with x h1 h2 h3 h4
  rw [h1]
  refine toForm.injective ((toForm_conjugate _ x _).trans (Eq.trans ?_ h3.symm))
  rw [h4, hS]
  exact (congrArg _ (h2.trans (hS x _))).trans ((formMap_twistForm _ (hV x) (hg x) _).symm.trans
    (congrArg _ (toForm_conjugate _ _ _).symm))

variable [T2Space M]

/-- The actions of gauge transformations on one-forms of class `L²_1` correspond. -/
theorem Problem.Transfer.conjugateJets_jets (hS : ∀ x a, toForm (S.variation x a) =
      formMap (R x) (V x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a)) (J : F.imaginaryForms.jets) :
    QuaternionBundle.conjugateJets g' (S.jets J) = S.jets (QuaternionBundle.conjugateJets g J) := by
  refine MetricBundle.jets_induction (P := fun J => QuaternionBundle.conjugateJets g' (S.jets J) =
    S.jets (QuaternionBundle.conjugateJets g J)) (isClosed_eq
      ((QuaternionBundle.conjugateJets g').continuous.comp S.jets.continuous)
        (S.jets.continuous.comp (QuaternionBundle.conjugateJets g).continuous))
          (fun J w _ hJ => ?_) J
  have h1 := QuaternionBundle.isJet_conjugateJets g' ((S.isJet_iff J w).2 hJ)
  have h2 := (S.isJet_iff _ _).2 (QuaternionBundle.isJet_conjugateJets g hJ)
  refine Subtype.ext (h1.eq ((congrArg (F'.imaginaryForms.IsJet _) (funext fun x => ?_)).mp h2))
  refine toForm.injective ((hS x _).trans (Eq.trans ?_ (toForm_conjugate _ x _).symm))
  rw [toForm_conjugate]
  exact (formMap_twistForm _ (hV x) (hg x) _).trans (congrArg _ (hS x _).symm)

end Transfer

namespace QuaternionBundle.IsEquivalence

variable {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  (h : F'.IsEquivalence F j U K)
include h

/-- Gauge transforms correspond. -/
theorem carry_gaugeTransform {u : M → ℍ[ℝ]} {v : N → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup)
    (huv : ∀ x, v x = (U x).symm (u (j x))) (A : M → FormSpace) :
    h.carry (F.gaugeTransform u A) = F'.gaugeTransform v (h.carry A) := by
  have h1 : v = fun x => (U x).symm (u (j x)) := funext huv
  subst h1
  exact funext fun x => (h.isBundleMap.gaugeTransform_eq (h.mem_source x) (hu.1.isDiffAt _)
    (ne_zero_of_mem_gaugeGroup hu _)).symm

/-- **The bounded gauge transformations correspond.** -/
theorem exists_boundedGaugeGroup (g : F'.boundedGaugeGroup) :
    ∃ g' : F.boundedGaugeGroup, ∀ x, g.1.1 x = (U x).symm (g'.1.1 (j x)) := by
  let u (y : M) : ℍ[ℝ] := U (j.symm y) (g.1.1 (j.symm y))
  have h1 (x : N) : g.1.1 x = (U x).symm (u (j x)) := by simp [u, h.symm_apply_apply]
  have hu : u ∈ F.gaugeGroup := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y => by simp [u, g.1.2.2]⟩
    exact (h.isBundleMap.symm h.isPositive).isSmoothAt_comp (h.mem_target y) (g.1.2.1.isSmoothAt _)
  have h2 : F.theory.IsField (0 : M → FormSpace) := ⟨isConnection_zero, 0, fun _ => norm_zero.le⟩
  obtain ⟨C, hC⟩ := (h.isField_carry.1 ((h.carry_gaugeTransform hu h1 0).symm ▸
    isField_gaugeTransform g (h.isField_carry.2 h2))).2
  refine ⟨⟨⟨u, hu⟩, C.toNNReal, fun y i => ?_⟩, h1⟩
  have h3 := (PiLp.norm_apply_le _ i).trans (hC y)
  rw [gaugeTransform_apply] at h3
  simpa [hu.2] using h3.trans (Real.le_coe_toNNReal C)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] {Λ Φ : Type*}
  [NormedAddCommGroup Λ] {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ} {h}
  (hP : h.IsImage P P') (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
  (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x) {g : F.boundedGaugeGroup}
  {g' : F'.boundedGaugeGroup} (hg : ∀ x, g'.1.1 x = (U x).symm (g.1.1 (j x)))
include hg

/-- The actions on one-forms of class `L²_1` correspond. -/
theorem IsImage.conjugateJets_jets (J : F.imaginaryForms.jets) :
    conjugateJets g' ((hP.transfer hc hc').jets J) =
      (hP.transfer hc hc').jets (conjugateJets g J) :=
  (hP.transfer hc hc').conjugateJets_jets h.symm_mul hg h.toForm_variation J

/-- The actions on the square integrable values correspond. -/
theorem IsImage.conjugateLp_values (l : Λ) (f : Lp (ImaginaryForm 4) 2 T.volume) :
    conjugateLp g'.1 ((hP.transfer hc hc').values l f) =
      (hP.transfer hc hc').values l (conjugateLp g.1 f) :=
  (hP.transfer hc hc').conjugateLp_values h.symm_mul hg (fun _ _ => rfl) f

end QuaternionBundle.IsEquivalence

end FurtherProofs.Orbifold
