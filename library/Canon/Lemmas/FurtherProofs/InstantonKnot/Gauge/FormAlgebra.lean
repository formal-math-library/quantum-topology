/-
Bundles of quaternion algebras which are made of functions and forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedLeft

/-!
# Quaternions made of functions and forms

On an oriented Riemannian manifold of dimension three a function and a one-form are the real part
and the imaginary part of a section of a bundle of quaternion algebras.  In dimension four this
holds for a function and a self-dual two-form.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.mapFibre`: a bundle with another space of values.
* `FurtherProofs.InstantonKnot.MetricFrame.formAlgebra`: functions and one-forms.
* `FurtherProofs.InstantonKnot.MetricFrame.selfDualAlgebra`: functions and self-dual two-forms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

namespace MetricBundle

variable {T : MetricFrame I M n}

/-- The same bundle with another space of values. -/
def mapFibre (F : MetricBundle T V) (L : V ≃ₗᵢ[ℝ] V') : MetricBundle T V' where
  turn k x := L.symm.trans ((F.turn k x).trans L)
  measurable_turn k p := by
    borelize M V V'
    exact L.continuous.measurable.comp (F.measurable_turn k (L.symm p))
  contMDiffOn_turn k l p :=
    (L.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
      (F.contMDiffOn_turn k l (L.symm p))).congr fun x _ =>
        congrArg (fun v => L (F.turn k x v)) (L.symm_apply_apply _)
  form k i x := L.toLinearEquiv.conj (F.form k i x)
  contMDiffOn_form k i p :=
    (L.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
      (F.contMDiffOn_form k i (L.symm p))).congr fun x _ => by
        refine Eq.trans ?_ (map_sum L _ _).symm
        exact Finset.sum_congr rfl fun j _ => (map_smul L _ _).symm
  inner_form k i x p q := by
    have h := F.inner_form k i x (L.symm p) (L.symm q)
    rw [← L.inner_map_map, ← L.inner_map_map (L.symm p), L.apply_symm_apply,
      L.apply_symm_apply] at h
    exact h
  turn_form k l i x p hk hl := by
    have h : MDifferentiableAt I 𝓘(ℝ, V) (fun y => F.turn k y ((F.turn l y).symm (L.symm p))) x :=
      ((F.contMDiffOn_turn k l (L.symm p)).contMDiffAt (((T.isOpen_source k).inter
        (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩)).mdifferentiableAt (by simp)
    have h1 (y : M) (q : V') : L (F.turn k y (L.symm (L ((F.turn l y).symm (L.symm q))))) =
        L (F.turn k y ((F.turn l y).symm (L.symm q))) := by rw [L.symm_apply_apply]
    have h2 := frameDeriv_clm_apply T.frame i (L.toContinuousLinearEquiv : V →L[ℝ] V') h
    refine (h1 x _).trans (((congrArg (fun v => L (F.turn k x ((F.turn l x).symm v)))
      (L.symm_apply_apply _)).trans (congrArg L (F.turn_form k l i x (L.symm p) hk hl))).trans ?_)
    refine (map_add L _ _).trans (congrArg₂ (· + ·) (h2.symm.trans (congrArg
      (fun f => frameDeriv T.frame i f x) (funext fun y => (h1 y p).symm))) ?_)
    refine congrArg (fun v => L (F.form k i x v)) ?_
    rw [← L.symm_apply_apply (F.turn k x _)]
    exact congrArg L.symm (h1 x p).symm

end MetricBundle

open PropertyP (valueTurn quaternionTurn selfDualTurn)
open Quaternion (linearIsometryEquivTuple)

/-- A matrix acts on the coordinates of quaternions. -/
private def matrixMap (A : Matrix (Fin 4) (Fin 4) ℝ) (p : ℍ[ℝ]) : ℍ[ℝ] :=
  linearIsometryEquivTuple.symm (WithLp.toLp 2 fun i => ∑ j, A i j • linearIsometryEquivTuple p j)

private theorem matrixMap_valueTurn (R : Matrix (Fin 4) (Fin 4) ℝ) (p : ℍ[ℝ]) :
    matrixMap (valueTurn R) p = quaternionTurn R p := by
  have h (i : Fin 3) : ∑ j, valueTurn R i.succ j • linearIsometryEquivTuple p j =
      (selfDualTurn R).mulVec ![p.imI, p.imJ, p.imK] i := by
    rw [Fin.sum_univ_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    exact (congrArg (· + _) (zero_mul p.re)).trans (zero_add _)
  refine Quaternion.ext _ _ ?_ (h 0) (h 1) (h 2)
  show ∑ j, valueTurn R 0 j • linearIsometryEquivTuple p j = p.re
  simp [valueTurn, Pi.single_apply]

/-- A rotation of the frame acts on the quaternions. -/
def quaternionRotation (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  linearIsometryEquivTuple.trans ((rotateForm (valueTurn R)
    (valueTurn_mul_transpose R.2)).trans linearIsometryEquivTuple.symm)

theorem quaternionRotation_apply (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (p : ℍ[ℝ]) :
    quaternionRotation R p = quaternionTurn R p :=
  matrixMap_valueTurn R p

/-- Antisymmetric matrices which kill the real part act by derivations. -/
private theorem matrixMap_mul {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ i j, A i j = -A j i)
    (h0 : ∀ j, A 0 j = 0) (p q : ℍ[ℝ]) :
    matrixMap A (p * q) = matrixMap A p * q + p * matrixMap A q := by
  have h (i) : A i i = 0 := by linarith [hA i i]
  have h' (i) : A i 0 = 0 := by rw [hA, h0, neg_zero]
  have h1 (p : ℍ[ℝ]) : (matrixMap A p).re = 0 := by simp [matrixMap, h0]
  have h2 (p : ℍ[ℝ]) : (matrixMap A p).imI = A 1 2 * p.imJ + A 1 3 * p.imK := by
    simp [matrixMap, Fin.sum_univ_four, h, h']
  have h3 (p : ℍ[ℝ]) : (matrixMap A p).imJ = -A 1 2 * p.imI + A 2 3 * p.imK := by
    simp [matrixMap, Fin.sum_univ_four, h, h', hA 2 1]
  have h4 (p : ℍ[ℝ]) : (matrixMap A p).imK = -A 1 3 * p.imI + -A 2 3 * p.imJ := by
    simp [matrixMap, Fin.sum_univ_four, h, h', hA 3 1, hA 3 2]
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [h1, h2, h3, h4] <;> ring

variable [CompleteSpace E]

/-- In a gauge a function and a self-dual two-form are turned by the frame. -/
private theorem values_turn (T : MetricFrame I M 4) (k : T.Index) (x : M) (p : ℍ[ℝ]) :
    ((MetricBundle.trivial T ℝ).values.mapFibre linearIsometryEquivTuple.symm).turn k x p =
      quaternionTurn (T.turn k x) p :=
  matrixMap_valueTurn (T.turn k x) p

private theorem valueTurn_cylinderTurn {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    valueTurn (cylinderTurn R) = cylinderTurn R := by
  refine (valueTurn_eq_sum (cylinderTurn_mem hR)).trans ?_
  simp [Fin.sum_univ_succ, symbolMatrix]

/-- Rotations of the frame of a slice act on the imaginary part. -/
theorem quaternionTurn_cylinderTurn {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : ℍ[ℝ]) :
    quaternionTurn (cylinderTurn R) p = ⟨p.re, R 0 0 * p.imI + R 0 1 * p.imJ + R 0 2 * p.imK,
      R 1 0 * p.imI + R 1 1 * p.imJ + R 1 2 * p.imK,
      R 2 0 * p.imI + R 2 1 * p.imJ + R 2 2 * p.imK⟩ := by
  have h (i j : Fin 3) : selfDualTurn (cylinderTurn R) i j = R i j :=
    congrFun (congrFun (valueTurn_cylinderTurn hR) i.succ) j.succ
  refine Quaternion.ext _ _ rfl ?_ ?_ ?_ <;>
    simp [quaternionTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h]

/-- In a gauge a function and a one-form are turned by the frame. -/
private theorem forms_turn (T : MetricFrame I M 3) (k : T.Index) (x : M) (p : ℍ[ℝ]) :
    (((MetricBundle.trivial T ℝ).prod (MetricBundle.trivial T ℝ).forms).mapFibre
      ((consForm 3 ℝ).trans linearIsometryEquivTuple.symm)).turn k x p =
        quaternionTurn (cylinderTurn (T.turn k x)) p := by
  rw [← matrixMap_valueTurn, valueTurn_cylinderTurn (T.turn_mem k x)]
  refine congrArg linearIsometryEquivTuple.symm (PiLp.ext fun j => ?_)
  refine Fin.cases ?_ (fun j => ?_) j
  · refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    show p.re = (1 : ℝ) • p.re + ∑ i : Fin 3, (0 : ℝ) • linearIsometryEquivTuple p i.succ
    simp
  · refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    show ∑ i : Fin 3, T.turn k x j i • linearIsometryEquivTuple p i.succ =
      (0 : ℝ) • p.re + ∑ i : Fin 3, T.turn k x j i • linearIsometryEquivTuple p i.succ
    simp

namespace MetricFrame

/-- **Functions and self-dual two-forms as quaternions.** -/
def selfDualAlgebra (T : MetricFrame I M 4) : QuaternionBundle T where
  toMetricBundle := (MetricBundle.trivial T ℝ).values.mapFibre linearIsometryEquivTuple.symm
  turn_mul k x p q := by
    rw [values_turn, values_turn, values_turn, PropertyP.quaternionTurn_mul (T.turn_mem k x)]
  form_mul k i x p q := by
    have h0 (m : Fin 4) : valueForm (T.connection k i x) 0 m = 0 := by
      simp only [valueForm, Matrix.sub_apply, Fin.sum_univ_four, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      fin_cases m <;> simp [symbolMatrix]
    have h (p : ℍ[ℝ]) : ((MetricBundle.trivial T ℝ).values.mapFibre
        linearIsometryEquivTuple.symm).form k i x p =
          matrixMap (-valueForm (T.connection k i x)) p := by
      refine congrArg linearIsometryEquivTuple.symm (PiLp.ext fun j => ?_)
      refine (MetricBundle.values_form_apply _ k i x _ j).trans ?_
      simp
    rw [h, h, h]
    refine matrixMap_mul (fun a b => ?_) (fun b => ?_) p q
    · exact congrArg Neg.neg (valueForm_swap (fun i' j => T.connection_swap k i i' j x) a b)
    · exact (congrArg Neg.neg (h0 b)).trans neg_zero

/-- **Functions and one-forms as quaternions.** -/
def formAlgebra (T : MetricFrame I M 3) : QuaternionBundle T where
  toMetricBundle := ((MetricBundle.trivial T ℝ).prod (MetricBundle.trivial T ℝ).forms).mapFibre
    ((consForm 3 ℝ).trans linearIsometryEquivTuple.symm)
  turn_mul k x p q := by
    rw [forms_turn, forms_turn, forms_turn,
      PropertyP.quaternionTurn_mul (cylinderTurn_mem (T.turn_mem k x))]
  form_mul k i x p q := by
    let c : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of (Fin.cons 0 fun a => Fin.cons 0 (-T.connection k i x a))
    have hc (a b) : c a b = -c b a := by
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · exact neg_zero.symm
      · exact neg_zero.symm
      · exact neg_zero.symm
      · exact congrArg Neg.neg (T.connection_swap k i a b x)
    have h (p : ℍ[ℝ]) : (((MetricBundle.trivial T ℝ).prod (MetricBundle.trivial T ℝ).forms).mapFibre
          ((consForm 3 ℝ).trans linearIsometryEquivTuple.symm)).form k i x p = matrixMap c p := by
      refine congrArg linearIsometryEquivTuple.symm (PiLp.ext fun j => ?_)
      refine Fin.cases ?_ (fun j => ?_) j
      · refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
        show (0 : ℝ) = (0 : ℝ) • p.re + ∑ a : Fin 3, (0 : ℝ) • linearIsometryEquivTuple p a.succ
        simp
      · refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
        show (0 : ℝ) - ∑ a, T.connection k i x j a • linearIsometryEquivTuple p a.succ =
          (0 : ℝ) • p.re +
            ∑ a : Fin 3, (-T.connection k i x j a) • linearIsometryEquivTuple p a.succ
        simp
    rw [h, h, h]
    exact matrixMap_mul hc (fun _ => rfl) p q

theorem selfDualAlgebra_turn (T : MetricFrame I M 4) (k : T.Index) (x : M) (p : ℍ[ℝ]) :
    T.selfDualAlgebra.turn k x p = quaternionTurn (T.turn k x) p :=
  values_turn T k x p

theorem formAlgebra_turn (T : MetricFrame I M 3) (k : T.Index) (x : M) (p : ℍ[ℝ]) :
    T.formAlgebra.turn k x p = quaternionTurn (cylinderTurn (T.turn k x)) p :=
  forms_turn T k x p

end MetricFrame

end FurtherProofs.InstantonKnot
