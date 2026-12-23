/-
The linearised equation of anti-self-duality under equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Transfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Rellich

/-!
# The linearised equation under equivalences

Let two four-manifolds with bundles of quaternion algebras be equivalent, and let the equivalence be
an isometry.  Then the linearised equations of anti-self-duality with gauge fixing correspond at all
connections, not only at solutions.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsDeformation F G A D`: the operator `D` is the
  linearised equation for the metric `G` at the connection `A`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.deformation_carry`: the values at
  smooth one-forms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.deformation_jets`: the
  operators on one-forms of class `L²_1`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {G : T.Stretch} {A a : M → FormSpace}

/-- The linearised equation is the derivative of the equation and the term which fixes the gauge. -/
private theorem deformation_eq_fixing_add (hA : F.forms.IsSmooth A) (ha : F.forms.IsSmooth a)
    (x : M) : (F.stretch G).deformation (G.components A) (G.components a) x =
      F.theory.fixing G A a x +
        (1 / 2 : ℝ) • (F.theory.equation G (A + a) x - F.theory.equation G (A + (-1 : ℝ) • a) x) := by
  have hA' : (F.stretch G).forms.IsSmooth (G.components A) := (F.isSmooth_components G).2 hA
  have ha' : (F.stretch G).forms.IsSmooth (G.components a) := (F.isSmooth_components G).2 ha
  have h1 := selfDualCurvature_add (F := F.stretch G) (hA'.isDiffAt x) (ha'.isDiffAt x)
  have h2 := selfDualCurvature_add (F := F.stretch G) (hA'.isDiffAt x)
    ((ha'.const_smul (-1)).isDiffAt x)
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · simp [deformation_apply_zero]
  · have h3 : (F.theory.equation G (A + a) x - F.theory.equation G (A + (-1 : ℝ) • a) x) i.succ =
        (F.stretch G).selfDualCurvature (G.components A + G.components a) i x -
          (F.stretch G).selfDualCurvature (G.components A + (-1 : ℝ) • G.components a) i x := by
      rw [← G.components_smul, ← G.components_add, ← G.components_add]
      rfl
    have h4 : (F.stretch G).deformation (G.components A) (fun y => (-1 : ℝ) • G.components a y) x =
        (-1 : ℝ) • (F.stretch G).deformation (G.components A) (G.components a) x :=
      deformation_const_smul (G.components A) (-1) (ha'.isDiffAt x)
    refine Eq.trans ?_ (zero_add _).symm
    refine Eq.trans ?_ (congrArg ((1 / 2 : ℝ) • ·)
      (h3.trans (congrArg₂ (· - ·) (h1 i) (h2 i)))).symm
    rw [h4]
    simp only [map_smul, smul_apply, PiLp.smul_apply]
    module

omit [I.Boundaryless]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The operator `D` is the linearised equation for the metric `G` at the connection `A`. -/
def IsDeformation (F : QuaternionBundle T) (G : T.Stretch) (A : M → FormSpace)
    (D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) : Prop :=
  ∀ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
    ∀ᵐ x ∂T.volume, toForm (D J x) =
      (F.stretch G).deformation (G.components A) (G.components fun y => toForm (w y)) x

/-- The linearised equation is determined. -/
theorem IsDeformation.eq {D D' : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (h : F.IsDeformation G A D) (h' : F.IsDeformation G A D') : D = D' := by
  refine ContinuousLinearMap.ext fun J => ?_
  refine MetricBundle.jets_induction (P := fun J => D J = D' J)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
  filter_upwards [h J w hJ, h' J w hJ] with x h1 h2
  exact toForm.injective (h1.trans h2.symm)

end

namespace IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  (h : F'.IsEquivalence F j U K) {G' : T'.Stretch} {G : T.Stretch}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
  (hG : ∀ x, G'.toFun x * T'.derivMatrix T j x = R x * G.toFun (j x)) {A a : M → FormSpace}
include hR hG

/-- **The linearised equations correspond.** -/
theorem deformation_carry (hA : F.IsConnection A) (ha : F.IsConnection a) (x : N) :
    (F'.stretch G').deformation (G'.components (h.carry A))
      (G'.components fun x => formMap (T'.derivMatrix T j x) (U x).symm (a (j x))) x =
        formMap (valueTurn (R x)) (U x).symm
          ((F.stretch G).deformation (G.components A) (G.components a) (j x)) := by
  set a' : N → FormSpace := fun x => formMap (T'.derivMatrix T j x) (U x).symm (a (j x))
  have h1 (c : ℝ) : h.carry A + c • a' = h.carry (A + c • a) := by
    funext x
    simp only [a', h.carry_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    abel
  have h2 : F'.forms.IsSmooth a' := MetricBundle.isSmooth_iff.2 fun x =>
    h.isBundleMap.isSmoothAt_form (h.mem_source x) (ha.1.isSmoothAt _)
  have h3 := h1 1
  rw [one_smul, one_smul] at h3
  rw [deformation_eq_fixing_add (h.isConnection_carry.2 hA).1 h2,
    deformation_eq_fixing_add hA.1 ha.1, h.fixing_carry hR hG ha.1, map_add, map_smul, map_sub, h1,
    h3]
  exact congrArg (_ + (1 / 2 : ℝ) • ·) (congrArg₂ (· - ·) (h.equation_carry hR hG (hA.1.add ha.1) x)
    (h.equation_carry hR hG (hA.1.add (ha.1.const_smul (-1))) x))

end IsEquivalence

namespace IsEquivalence.IsImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless]
  [SigmaCompactSpace N] [T2Space N] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {h : F'.IsEquivalence F j U K}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ}
  (hP : h.IsImage P P') (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
  (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x) {l : Λ} {A : M → FormSpace}
  {D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  {D' : F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume}

/-- **The linearised equations of a problem and of its image** correspond at all connections. -/
theorem deformation_jets (hA : F.IsConnection A) (hD : F.IsDeformation (P.metric l) A D)
    (hD' : F'.IsDeformation (P'.metric l) (h.carry A) D') (J : F.imaginaryForms.jets) :
    D' ((hP.transfer hc hc').jets J) = (hP.transfer hc hc').values l (D J) := by
  set S := hP.transfer hc hc' with hS
  refine MetricBundle.jets_induction (P := fun J => D' (S.jets J) = S.values l (D J))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
  have h1 := hD' (S.jets J) _ ((S.isJet_iff J w).2 hJ)
  have h2 := (S.ae_iff _).2 (hD J w hJ)
  filter_upwards [h1, h2, S.coeFn_values l (D J)] with x h1 h2 h3
  have h4 := h.deformation_carry (hP.turnAlong_mem l)
    (fun x => ((P'.metric l).turnAlong_mul (P.metric l) j x).symm) hA
    (isConnection_toForm hJ.isSmooth) x
  have h5 : (fun x => toForm (S.variation x (w (S.map x)))) = fun x =>
      (formMap (T'.derivMatrix T j x) (U x).symm (toForm (w (j x))) : FormSpace) :=
    funext fun x => h.toForm_variation x _
  refine toForm.injective (h1.trans (Eq.trans ?_ h3.symm))
  rw [h5, h4]
  exact congrArg (S.value l x) h2.symm

end IsEquivalence.IsImage

end FurtherProofs.InstantonKnot.QuaternionBundle
