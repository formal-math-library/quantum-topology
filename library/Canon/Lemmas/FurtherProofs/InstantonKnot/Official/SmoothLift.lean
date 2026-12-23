/-
Smooth quaternions over rotations that vary smoothly on a manifold.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel
import Canon.Lemmas.GaugeAnalysis.Marking.Sections
import Canon.Lemmas.GaugeAnalysis.WebLiftCalculus

/-!
# Quaternions over smooth families of rotations

Conjugation by a unit quaternion is a rotation and depends smoothly on the quaternion.  Conversely
a continuous family of quaternions over rotations that vary smoothly on a manifold is smooth, and
two such families differ by a continuous sign.

## Main results

* `FurtherProofs.InstantonKnot.Official.isRotation_of_lifts`: conjugations are rotations.
* `FurtherProofs.InstantonKnot.Official.contMDiffAt_of_liftsRotation`: smoothness.
* `FurtherProofs.InstantonKnot.Official.exists_sign_of_lifts`: the sign.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- A map of vectors with a unit quaternion over it is a rotation. -/
theorem isRotation_of_lifts {q : ℍ[ℝ]} {T : End3} (h : LiftsRotation q T) : IsRotation T := by
  refine ⟨star_mul_self_of_lifts h, ?_⟩
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, h.1, one_mul]
  have e := fun l : Fin 3 => h.2 (EuclideanSpace.single l (1 : ℝ))
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp [Quaternion.ext_iff, im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] at e0 e1 e2
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]
  rw [e0.2.1, e0.2.2.1, e0.2.2.2, e1.2.1, e1.2.2.1, e1.2.2.2, e2.2.1, e2.2.2.1, e2.2.2.2]
  set N := q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 with hN
  linear_combination (N ^ 2 + N + 1) * hn

attribute [local instance] starModule_quaternion_real in
/-- Conjugation depends smoothly on the quaternion. -/
theorem contDiff_conjTurn : ContDiff ℝ ∞ conjTurn := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  simp only [conjTurn_apply]
  have h : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q * imQuaternion v * star q :=
    (contDiff_id.mul contDiff_const).mul (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff
  have hk := contDiff_euclidean.1 (Quaternion.linearIsometryEquivTuple.contDiff (𝕜 := ℝ) (n := ∞))
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  exacts [(hk 1).comp h, (hk 2).comp h, (hk 3).comp h]

section Sign

variable {X : Type*} [TopologicalSpace X] {S : Set X} {f g : X → ℍ[ℝ]} {h : X → End3}

/-- Two continuous families of quaternions over one family of rotations differ by a continuous
sign. -/
theorem exists_sign_of_lifts (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfh : ∀ x ∈ S, LiftsRotation (f x) (h x)) (hgh : ∀ x ∈ S, LiftsRotation (g x) (h x)) :
    ∃ ε : X → ℝ, ContinuousOn ε S ∧ (∀ x ∈ S, ε x = 1 ∨ ε x = -1) ∧
      ∀ x ∈ S, g x = ε x • f x := by
  have key : ∀ x ∈ S, (star (f x) * g x).re = 1 ∧ g x = f x ∨
      (star (f x) * g x).re = -1 ∧ g x = -f x := fun x hx => by
    have h1 := (unit_mul_star (hfh x hx).1).2
    rcases FarTopology.Excision.CircleModel.eq_or_neg_of_lifts (hgh x hx) (hfh x hx) with e | e
    · exact Or.inl ⟨(congrArg QuaternionAlgebra.re ((congrArg (star (f x) * ·) e).trans h1)).trans
        (by simp), e⟩
    · exact Or.inr ⟨(congrArg QuaternionAlgebra.re (((congrArg (star (f x) * ·) e).trans
        (mul_neg _ _)).trans (congrArg Neg.neg h1))).trans (by simp), e⟩
  refine ⟨fun x => (star (f x) * g x).re, Quaternion.continuous_re.comp_continuousOn
    (hf.star.mul hg), fun x hx => (key x hx).imp And.left And.left, fun x hx => ?_⟩
  rcases key x hx with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact e'.trans ((one_smul ℝ (f x)).symm.trans (congrArg (· • f x) e.symm))
  · exact e'.trans ((neg_one_smul ℝ (f x)).symm.trans (congrArg (· • f x) e.symm))

end Sign

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A continuous family of quaternions over smooth rotations is smooth**, on a manifold with an
atlas without singular points. -/
theorem contMDiffAt_of_liftsRotation (A : BifoldAtlas n I M (∅ : Set M)) {g : M → ℍ[ℝ]}
    {h : M → End3} {m : M} (hg : ContinuousAt g m) (hh : ContMDiffAt I 𝓘(ℝ, End3) ∞ h m)
    (hl : ∀ᶠ z in 𝓝 m, LiftsRotation (g z) (h z)) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ g m := by
  obtain ⟨σ, hσ⟩ := exists_chartSection_mem A m
  have e := σ.chart_toFun m hσ
  have hc := A.contMDiffAt_chart σ.index _ (σ.mapsTo hσ) (isFree_of_mem_domain (σ.mapsTo hσ))
  have h1 : ContDiffAt ℝ ∞ (fun r => g (A.chart σ.index r)) (σ.toFun m) :=
    contDiffAt_of_liftsRotation (R := fun r => h (A.chart σ.index r))
      (ContinuousAt.comp (g := g) (e.symm ▸ hg) hc.continuousAt)
      (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := h) _ (e.symm ▸ hh) hc))
      (hc.continuousAt.eventually (e.symm ▸ hl))
  refine (h1.contMDiffAt.comp m (σ.contMDiffOn_toFun.contMDiffAt
    (σ.isOpen_baseSet.mem_nhds hσ))).congr_of_eventuallyEq ?_
  filter_upwards [σ.isOpen_baseSet.mem_nhds hσ] with z hz
  exact congrArg g (σ.chart_toFun z hz).symm

end FurtherProofs.InstantonKnot.Official
