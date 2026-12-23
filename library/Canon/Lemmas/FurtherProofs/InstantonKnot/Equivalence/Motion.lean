/-
Equivalences of bundles move the jets of one-forms and the values of the equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.LpRelation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Transfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Rellich
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CommonPart

/-!
# Equivalences as motions of jets and values

Let an equivalence carry a problem to its image.  Then it moves the one-forms of class `L²_1` and
the square integrable values along the diffeomorphism.  The values which correspond to a given one
depend continuously on the parameter.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.value`: the values at a
  point which correspond.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.continuous_values`: the
  dependence on the parameter.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.isMotion`: the motion.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace QuaternionBundle.IsEquivalence.IsImage

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {h : F'.IsEquivalence F j U K} {Λ Φ : Type*} {P : Problem F.theory Λ Φ}
  {P' : Problem F'.theory Λ Φ} (hP : h.IsImage P P') (l : Λ) (x : N)

/-- The values at a point which correspond. -/
def value : ImaginaryForm 4 ≃L[ℝ] ImaginaryForm 4 :=
  imaginaryEquiv ((Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _
    (valueTurn_mul_transpose (hP.turnAlong_mem l x)))) (h.symm_mul x)

theorem toForm_value (a : ImaginaryForm 4) : toForm (hP.value l x a) =
    formMap (valueTurn ((P'.metric l).turnAlong (P.metric l) j x)) (U x).symm (toForm a) :=
  toForm_imaginaryEquiv _ _ a

private theorem norm_value (a : ImaginaryForm 4) : ‖hP.value l x a‖ = ‖a‖ := by
  rw [← toForm.norm_map, toForm_value, ← toForm.norm_map a,
    ← PropertyP.norm_formTurn_valueTurn (hP.turnAlong_mem l x) (toForm a)]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [formMap_apply_eq, LinearIsometryEquiv.norm_map]
  rfl

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  {P : Problem F.theory Λ Φ}

section Values

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless]
  [SigmaCompactSpace N] [T2Space N] {T' : MetricFrame I' N 4}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {h : F'.IsEquivalence F j U K} {P' : Problem F'.theory Λ Φ}
  (hP : h.IsImage P P') (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
  (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x)

theorem coeFn_values (l : Λ) (f : Lp (ImaginaryForm 4) 2 T.volume) :
    (hP.transfer hc hc').values l f =ᵐ[T'.volume] fun x => hP.value l x (f (j x)) := by
  filter_upwards [(hP.transfer hc hc').coeFn_values l f] with x hx
  exact toForm.injective (hx.trans (hP.toForm_value l x _).symm)

/-- The values of the one-forms of class `L²_1` which correspond. -/
theorem jetValue_jets (J : F.imaginaryForms.jets) :
    F'.imaginaryForms.jetValue ((hP.transfer hc hc').jets J) =ᵐ[T'.volume]
      fun x => h.variation x (F.imaginaryForms.jetValue J (j x)) := by
  set S := hP.transfer hc hc'
  refine MetricBundle.jets_induction (P := fun J => F'.imaginaryForms.jetValue (S.jets J)
    =ᵐ[T'.volume] fun x => h.variation x (F.imaginaryForms.jetValue J (j x)))
    (isClosed_setOf_ae_eq F.imaginaryForms.jetValue (F'.imaginaryForms.jetValue ∘L
      S.jets.toContinuousLinearMap) (fun s => (h.ae_iff (· ∈ s)).2)
        fun x => (h.variation x).toContinuousLinearMap) (fun J w _ hJ => ?_) J
  filter_upwards [((S.isJet_iff J w).2 hJ).fst_ae_eq, (h.ae_iff _).2 hJ.fst_ae_eq] with x h1 h2
  exact h1.trans (congrArg _ h2.symm)

/-- **The values which correspond to a given one** depend continuously on the parameter. -/
theorem continuous_values (f : Lp (ImaginaryForm 4) 2 T.volume) :
    Continuous fun l => (hP.transfer hc hc').values l f := by
  set S := hP.transfer hc hc'
  have h1 (l : Λ) : S.values l f =ᵐ[T'.volume] fun x => hP.value l x (f (j x)) :=
    hP.coeFn_values hc hc' l f
  have h2 (x : N) (a : ImaginaryForm 4) : Continuous fun l => hP.value l x a :=
    toForm.isometry.comp_continuous_iff.1 (((S.continuous_value x).clm_apply
      continuous_const).congr fun l => (hP.toForm_value l x a).symm)
  refine continuous_iff_continuousAt.2 fun l₀ => (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
  have h3 (l : Λ) : (fun x => hP.value l x (f (j x)) - hP.value l₀ x (f (j x))) =ᵐ[T'.volume]
      S.values l f - S.values l₀ f := (h1 l).symm.sub (h1 l₀).symm
  refine (FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero ENNReal.ofNat_ne_top
    ((Lp.memLp (S.values l₀ f)).norm.const_mul 2) (.of_forall fun l =>
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).congr (h3 l).symm)
        (.of_forall fun l => ?_) (ae_of_all _ fun x => ?_)).congr fun l => eLpNorm_congr_ae (h3 l)
  · filter_upwards [h1 l₀] with x hx
    refine (norm_sub_le _ _).trans_eq ?_
    rw [hx, norm_value, norm_value, two_mul]
  · simpa using ((h2 x (f (j x))).tendsto l₀).sub_const (hP.value l₀ x (f (j x)))

end Values

/-- **The motion of jets and values** under a symmetry which carries a problem to its image. -/
theorem isMotion {j : OpenPartialHomeomorph M M} {K : Set M} {h : F.IsEquivalence F j U K}
    {P' : Problem F.theory Λ Φ} (hP : h.IsImage P P')
    (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
    (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x) (l : Λ) :
    F.imaginaryForms.IsMotion (hP.transfer hc hc').jets ((hP.transfer hc hc').values l) j
      (fun x => h.variation x) fun x => hP.value l x where
  jetValue_eq := hP.jetValue_jets hc hc'
  apply_eq := hP.coeFn_values hc hc' l
  ae_comp := (h.ae_iff _).2

end QuaternionBundle.IsEquivalence.IsImage

end FurtherProofs.InstantonKnot
