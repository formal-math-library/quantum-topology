/-
The critical points of a generic tilt of the height on an immersed piece of surface.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.LinearCombination

/-!
# Critical points of a tilted height

Let `(x, t)` be the coordinates of an immersion of an open set of the plane in `ℝ³ × ℝ`.  For
almost every vector `v` of `ℝ³` the function `t + ⟪v, x⟫` has only countably many critical
points.  Indeed at a critical point the derivative of `x` is injective, so `v` is determined by
the point and its coordinate along the normal of the image, through a map of `ℝ³` to itself, and
over a regular value of that map the critical points are isolated.

* `Lasagna.Pole.tiltHeight φ v`: the tilted height of a parametrised piece.
* `Lasagna.Pole.null_setOf_uncountable_critical`: almost every tilt has countably many critical
  points.
-/

open scoped ContDiff InnerProductSpace Topology
open MeasureTheory Set

noncomputable section

namespace Lasagna.Pole

/-- The height of a parametrised piece of surface tilted by the vector `v`. -/
def tiltHeight (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (q : ℝ × ℝ) : ℝ :=
  (φ q).2 + ⟪v, (φ q).1⟫_ℝ

/-- The cross product of two vectors of space. -/
def cross (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The cross product is smooth in its two factors. -/
theorem contDiff_cross :
    ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      cross q.1 q.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [cross] <;> fun_prop

/-- The inner product of space in coordinates. -/
theorem inner_eq_three (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- The coordinates of the cross product. -/
theorem cross_apply (a b : EuclideanSpace ℝ (Fin 3)) :
    cross a b 0 = a 1 * b 2 - a 2 * b 1 ∧ cross a b 1 = a 2 * b 0 - a 0 * b 2 ∧
      cross a b 2 = a 0 * b 1 - a 1 * b 0 := ⟨rfl, rfl, rfl⟩

/-- Lagrange's identity for the cross product. -/
theorem inner_cross_self (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross a b, cross a b⟫_ℝ = ⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ - ⟪a, b⟫_ℝ * ⟪a, b⟫_ℝ := by
  obtain ⟨h0, h1, h2⟩ := cross_apply a b
  simp only [inner_eq_three, h0, h1, h2]
  ring

/-- A vector orthogonal to two independent vectors is a multiple of their cross product. -/
theorem smul_eq_smul_cross {a b w : EuclideanSpace ℝ (Fin 3)} (ha : ⟪w, a⟫_ℝ = 0)
    (hb : ⟪w, b⟫_ℝ = 0) : ⟪cross a b, cross a b⟫_ℝ • w = ⟪w, cross a b⟫_ℝ • cross a b := by
  obtain ⟨h0, h1, h2⟩ := cross_apply a b
  rw [inner_eq_three] at ha hb
  ext i
  fin_cases i <;>
    simp only [inner_eq_three, PiLp.smul_apply, smul_eq_mul, h0, h1, h2, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
  · linear_combination
      ((a 2 * b 0 - a 0 * b 2) * a 2 - (a 0 * b 1 - a 1 * b 0) * a 1) * hb -
        ((a 2 * b 0 - a 0 * b 2) * b 2 - (a 0 * b 1 - a 1 * b 0) * b 1) * ha
  · linear_combination
      ((a 0 * b 1 - a 1 * b 0) * a 0 - (a 1 * b 2 - a 2 * b 1) * a 2) * hb -
        ((a 0 * b 1 - a 1 * b 0) * b 0 - (a 1 * b 2 - a 2 * b 1) * b 2) * ha
  · linear_combination
      ((a 1 * b 2 - a 2 * b 1) * a 1 - (a 2 * b 0 - a 0 * b 2) * a 0) * hb -
        ((a 1 * b 2 - a 2 * b 1) * b 1 - (a 2 * b 0 - a 0 * b 2) * b 0) * ha

variable {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {V : Set (ℝ × ℝ)}

/-- The plane coordinates of a point of space. -/
def planePart : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))

/-- The vector whose tilt is critical at the point of the plane given by the first two coordinates
and whose coordinate along the normal there is given by the third one. -/
def criticalTilt (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let A := fderiv ℝ φ (planePart z) (1, 0)
  let B := fderiv ℝ φ (planePart z) (0, 1)
  (⟪cross A.1 B.1, cross A.1 B.1⟫_ℝ)⁻¹ •
    ((B.2 * ⟪A.1, B.1⟫_ℝ - A.2 * ⟪B.1, B.1⟫_ℝ) • A.1 +
      (A.2 * ⟪A.1, B.1⟫_ℝ - B.2 * ⟪A.1, A.1⟫_ℝ) • B.1 + z 2 • cross A.1 B.1)

/-- The points of space over the plane points of `V` where the projection of the piece to space is
immersive. -/
def goodSet (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (V : Set (ℝ × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {z | planePart z ∈ V ∧ ⟪cross (fderiv ℝ φ (planePart z) (1, 0)).1
    (fderiv ℝ φ (planePart z) (0, 1)).1, cross (fderiv ℝ φ (planePart z) (1, 0)).1
    (fderiv ℝ φ (planePart z) (0, 1)).1⟫_ℝ ≠ 0}

/-- The cross product of the partial derivatives of the projection to space is smooth. -/
theorem contDiffOn_cross_partials (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V) :
    ContDiffOn ℝ ∞ (fun z => cross (fderiv ℝ φ (planePart z) (1, 0)).1
      (fderiv ℝ φ (planePart z) (0, 1)).1) (planePart ⁻¹' V) := by
  have hd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ φ (planePart z)) (planePart ⁻¹' V) :=
    (hφ.fderiv_of_isOpen hV le_rfl).comp planePart.contDiff.contDiffOn fun _ h => h
  exact contDiff_cross.comp_contDiffOn
    ((hd.clm_apply contDiffOn_const).fst.prodMk (hd.clm_apply contDiffOn_const).fst)

/-- The points over which the projection is immersive form an open set. -/
theorem isOpen_goodSet (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V) : IsOpen (goodSet φ V) := by
  have hc := (contDiffOn_cross_partials hV hφ).continuousOn
  exact (hc.inner hc).isOpen_inter_preimage (hV.preimage planePart.continuous) isOpen_compl_singleton

/-- The critical tilt is smooth where the projection is immersive. -/
theorem contDiffOn_criticalTilt (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V) :
    ContDiffOn ℝ ∞ (criticalTilt φ) (goodSet φ V) := by
  have hd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ φ (planePart z)) (goodSet φ V) :=
    (hφ.fderiv_of_isOpen hV le_rfl).comp planePart.contDiff.contDiffOn fun _ h => h.1
  have hA : ContDiffOn ℝ ∞ (fun z => fderiv ℝ φ (planePart z) (1, 0)) (goodSet φ V) :=
    hd.clm_apply contDiffOn_const
  have hB : ContDiffOn ℝ ∞ (fun z => fderiv ℝ φ (planePart z) (0, 1)) (goodSet φ V) :=
    hd.clm_apply contDiffOn_const
  have hC := (contDiffOn_cross_partials hV hφ).mono fun z (h : z ∈ goodSet φ V) => h.1
  have hab := hA.fst.inner ℝ hB.fst
  have haa := hA.fst.inner ℝ hA.fst
  have hbb := hB.fst.inner ℝ hB.fst
  have hz : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => z 2) (goodSet φ V) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn
  exact ((hC.inner ℝ hC).inv fun z h => h.2).smul
    (((((hB.snd.mul hab).sub (hA.snd.mul hbb)).smul hA.fst).add
      (((hA.snd.mul hab).sub (hB.snd.mul haa)).smul hB.fst)).add (hz.smul hC))

/-- The derivative of a tilted height. -/
theorem fderiv_tiltHeight (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V)
    (v : EuclideanSpace ℝ (Fin 3)) {q : ℝ × ℝ} (hq : q ∈ V) (e : ℝ × ℝ) :
    fderiv ℝ (tiltHeight φ v) q e = (fderiv ℝ φ q e).2 + ⟪v, (fderiv ℝ φ q e).1⟫_ℝ := by
  have hd : HasFDerivAt φ (fderiv ℝ φ q) q :=
    ((hφ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hq)).hasFDerivAt
  have h : HasFDerivAt (tiltHeight φ v)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ φ q) +
        ((innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).comp
          (fderiv ℝ φ q)) q :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp q hd).add
      (((innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt.comp
        q hd)
  rw [h.fderiv]
  rfl

/-- At a critical point of a tilted height the tilt is a value of the critical tilt. -/
theorem exists_criticalTilt_eq (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V)
    (him : ∀ q ∈ V, Function.Injective (fderiv ℝ φ q)) {v : EuclideanSpace ℝ (Fin 3)} {q : ℝ × ℝ}
    (hq : q ∈ V) (hc : fderiv ℝ (tiltHeight φ v) q = 0) :
    ∃ z ∈ goodSet φ V, planePart z = q ∧ criticalTilt φ z = v := by
  set A := fderiv ℝ φ q (1, 0) with hAd
  set B := fderiv ℝ φ q (0, 1) with hBd
  set C := cross A.1 B.1 with hCd
  have hA : A.2 + ⟪v, A.1⟫_ℝ = 0 := by rw [← fderiv_tiltHeight hV hφ v hq, hc]; rfl
  have hB : B.2 + ⟪v, B.1⟫_ℝ = 0 := by rw [← fderiv_tiltHeight hV hφ v hq, hc]; rfl
  have hD : ⟪C, C⟫_ℝ ≠ 0 := by
    intro h0
    rw [hCd, inner_cross_self] at h0
    obtain ⟨e, he, he0⟩ : ∃ e : ℝ × ℝ, e ≠ 0 ∧ e.1 • A.1 + e.2 • B.1 = 0 := by
      by_cases hb : B.1 = 0
      · exact ⟨(0, 1), by simp, by simp [hb]⟩
      · refine ⟨(⟪B.1, B.1⟫_ℝ, -⟪A.1, B.1⟫_ℝ), by simp [hb], ?_⟩
        refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_comm A.1 B.1]
        linear_combination ⟪B.1, B.1⟫_ℝ * h0
    have hlin : fderiv ℝ φ q e = e.1 • A + e.2 • B := by
      rw [hAd, hBd, ← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    have h1 : (fderiv ℝ φ q e).1 = 0 := by rw [hlin]; simpa using he0
    have h2 : (fderiv ℝ φ q e).2 = 0 := by
      have h := congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l e) hc
      simp only [fderiv_tiltHeight hV hφ v hq, h1, inner_zero_right, add_zero] at h
      simpa using h
    exact he ((him q hq) ((Prod.ext h1 h2).trans (map_zero _).symm))
  refine ⟨!₂[q.1, q.2, ⟪v, C⟫_ℝ], ?_⟩
  have hz : planePart !₂[q.1, q.2, ⟪v, C⟫_ℝ] = q := by ext <;> simp [planePart]
  refine ⟨⟨by rw [hz]; exact hq, by rw [hz]; exact hD⟩, hz, ?_⟩
  simp only [criticalTilt, hz, ← hAd, ← hBd, ← hCd]
  set D := ⟪C, C⟫_ℝ with hDd
  set α := B.2 * ⟪A.1, B.1⟫_ℝ - A.2 * ⟪B.1, B.1⟫_ℝ
  set β := A.2 * ⟪A.1, B.1⟫_ℝ - B.2 * ⟪A.1, A.1⟫_ℝ
  have hDe : D = ⟪A.1, A.1⟫_ℝ * ⟪B.1, B.1⟫_ℝ - ⟪A.1, B.1⟫_ℝ * ⟪A.1, B.1⟫_ℝ := by
    rw [hDd, hCd, inner_cross_self]
  set w := v - D⁻¹ • (α • A.1 + β • B.1) with hw
  have hCA : ⟪A.1, C⟫_ℝ = 0 := by
    obtain ⟨h0, h1, h2⟩ := cross_apply A.1 B.1
    simp only [hCd, inner_eq_three, h0, h1, h2]; ring
  have hCB : ⟪B.1, C⟫_ℝ = 0 := by
    obtain ⟨h0, h1, h2⟩ := cross_apply A.1 B.1
    simp only [hCd, inner_eq_three, h0, h1, h2]; ring
  have hwa : ⟪w, A.1⟫_ℝ = 0 := by
    simp only [hw, inner_sub_left, inner_add_left, real_inner_smul_left]
    rw [real_inner_comm A.1 B.1]
    field_simp
    linear_combination ⟪v, A.1⟫_ℝ * hDe + (⟪A.1, A.1⟫_ℝ * ⟪B.1, B.1⟫_ℝ -
      ⟪A.1, B.1⟫_ℝ * ⟪A.1, B.1⟫_ℝ) * hA
  have hwb : ⟪w, B.1⟫_ℝ = 0 := by
    simp only [hw, inner_sub_left, inner_add_left, real_inner_smul_left]
    field_simp
    linear_combination ⟪v, B.1⟫_ℝ * hDe + (⟪A.1, A.1⟫_ℝ * ⟪B.1, B.1⟫_ℝ -
      ⟪A.1, B.1⟫_ℝ * ⟪A.1, B.1⟫_ℝ) * hB
  have hwC : ⟪w, C⟫_ℝ = ⟪v, C⟫_ℝ := by
    simp [hw, inner_sub_left, inner_add_left, real_inner_smul_left, hCA, hCB]
  have hkey := smul_eq_smul_cross hwa hwb
  rw [← hCd, ← hDd, hwC] at hkey
  show D⁻¹ • (α • A.1 + β • B.1 + ⟪v, C⟫_ℝ • C) = v
  rw [← hkey, smul_add, inv_smul_smul₀ hD, hw]
  abel

/-- **Almost every tilt has countably many critical points.** -/
theorem null_setOf_uncountable_critical (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V)
    (him : ∀ q ∈ V, Function.Injective (fderiv ℝ φ q)) :
    volume {v : EuclideanSpace ℝ (Fin 3) |
      ¬ {q | q ∈ V ∧ fderiv ℝ (tiltHeight φ v) q = 0}.Countable} = 0 := by
  have ho := isOpen_goodSet hV hφ
  have hG := contDiffOn_criticalTilt hV hφ
  set S := {z ∈ goodSet φ V | (fderiv ℝ (criticalTilt φ) z).det = 0}
  have hnull : volume (criticalTilt φ '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z hz => ((hG.differentiableOn (by simp)).differentiableAt
        (ho.mem_nhds hz.1)).hasFDerivAt.hasFDerivWithinAt) fun z hz => hz.2
  refine measure_mono_null ?_ hnull
  intro v hv
  by_contra hvS
  set F := {z ∈ goodSet φ V | criticalTilt φ z = v}
  have hdisc : DiscreteTopology F := by
    rw [discreteTopology_subtype_iff']
    intro z hz
    have hdet : (fderiv ℝ (criticalTilt φ) z).det ≠ 0 := fun h => hvS ⟨z, ⟨hz.1, h⟩, hz.2⟩
    let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (fderiv ℝ (criticalTilt φ) z).toContinuousLinearEquivOfDetNeZero hdet
    have hs : HasStrictFDerivAt (criticalTilt φ)
        (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) z := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hG.contDiffAt (ho.mem_nhds hz.1)).hasStrictFDerivAt (by simp)
    set P := hs.toOpenPartialHomeomorph (criticalTilt φ)
    refine ⟨P.source, P.open_source, ?_⟩
    ext y
    constructor
    · intro hy
      exact P.injOn hy.1 hs.mem_toOpenPartialHomeomorph_source (hy.2.2.trans hz.2.symm)
    · rintro rfl
      exact ⟨hs.mem_toOpenPartialHomeomorph_source, hz⟩
  have hF : F.Countable := countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  refine hv ((hF.image planePart).mono fun q hq => ?_)
  obtain ⟨z, hz, hzq, hzv⟩ := exists_criticalTilt_eq hV hφ him hq.1 hq.2
  exact ⟨z, ⟨hz, hzv⟩, hzq⟩

end Lasagna.Pole
