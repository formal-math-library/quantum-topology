/-
The weighted Sobolev spaces on which the elliptic operators over a cobordism act.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Elliptic
import Canon.Lemmas.FurtherProofs.SingularCobordism.GradientNorm

/-!
# Elliptic operators over a cobordism act on the weighted Sobolev space

The spaces of sections over a cobordism are those of a Riemannian metric on the complement of the
surface and the sheet.  An elliptic operator over the orbifold of the cobordism satisfies the
elliptic estimates there.  So its domain is the space `exp(-ε t) L²₁` of the metric and the model
connection.

## Main results

* `SingularInstanton.SobolevData.isRiemannian_cobordismSpaces`,
  `FurtherProofs.Orbifold.IsCobordism.isRiemannian`: the spaces over a cobordism.
* `FurtherProofs.Orbifold.IsCobordism.isElliptic`: operators over the orbifold are elliptic.
* `FurtherProofs.Orbifold.IsCobordism.domain_eq_sobolevSpace`: **the domain** of such an operator.
-/

open scoped Quaternion ContDiff
open SingularInstanton MeasureTheory
open SingularInstanton.SobolevData (IsClosure)
open FurtherProofs.InstantonKnot (ImaginaryForm readPath)

noncomputable section

namespace SingularInstanton.SobolevData

/-- The spaces of sections over a cobordism are those of the metric. -/
theorem isRiemannian_cobordismSpaces {W : ℝ → Set ℍ[ℝ]} {G : Gram4}
    (hW : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ W q.1})
    (hG : ∀ t, ∀ x ∈ W t, ‖x‖ = 1 ∧ (G t x).PosDef)
    (hs : ∀ μ ν, ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => G q.1 (‖q.2‖⁻¹ • q.2) μ ν)
      {q | ‖q.2‖⁻¹ • q.2 ∈ W q.1}) : (cobordismSpaces W G).IsRiemannian G := by
  refine ⟨hW, hG, hs, fun _ _ => rfl, fun u p hp => congrArg Real.sqrt ?_,
    fun u p _ => congrArg Real.sqrt ?_⟩
  · have h (k : Fin 3) : (G p.1 (toQuaternion p.2))⁻¹ k.succ 0 =
        (G p.1 (toQuaternion p.2))⁻¹ 0 k.succ := by
      simpa using ((hG _ _ hp).2.inv.isHermitian.apply 0 k.succ)
    simp only [matrixForm, valueComponent, valueAt, Fin.sum_univ_succ (n := 3), Fin.cons_zero,
      Fin.cons_succ, h, Finset.sum_add_distrib, real_inner_self_eq_norm_sq, Finset.mul_sum]
    simp only [real_inner_comm ((u p.1).1 (toQuaternion p.2)), two_mul, Finset.sum_add_distrib]
    ring
  · rw [matrixForm_productGram]
    simp only [valueAt, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- An operator with an extension to Banach spaces is additive on smooth sections with compact
support. -/
theorem IsClosure.toClass_sub {S : SobolevData} {ε : ℝ} {E Y Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {A : S.SquareSpace S.norm ε Y} {B : S.SquareSpace S.valueNorm ε Z}
    {i : E →L[ℝ] Y} {D : PairPath → PairPath} {L : E →L[ℝ] Z} (h : IsClosure A B i D L)
    {φ ψ : PairPath} (hφ : φ ∈ S.testSections) (hψ : ψ ∈ S.testSections) :
    toClass (D (φ - ψ)) = toClass (D φ) - toClass (D ψ) := by
  obtain ⟨x, hx, hx'⟩ := h.exists_test hφ
  obtain ⟨y, hy, hy'⟩ := h.exists_test hψ
  obtain ⟨z, hz, hz'⟩ := h.exists_test (sub_mem_testSections hφ hψ)
  have e : z = x - y := h.injective (hz.eq (by
    show (A.equiv.symm (i (x - y)) : SectionClass) = _
    rw [map_sub, map_sub, Submodule.coe_sub, hx, hy, SingularInstanton.toClass_sub
      (aestronglyMeasurable_of_test hφ) (aestronglyMeasurable_of_test hψ)]))
  rw [← hz', ← hx', ← hy', e, map_sub, map_sub, Submodule.coe_sub]

end SingularInstanton.SobolevData

namespace FurtherProofs.Orbifold.IsCobordism

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath}
  {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]} (h : IsCobordism V G A₀ R F r)
include h

omit [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] in
/-- The spaces of sections over a cobordism are those of the metric of the orbifold. -/
theorem isRiemannian : (cobordismSpaces V G).IsRiemannian G := by
  refine SobolevData.isRiemannian_cobordismSpaces h.isReading.isOpen (fun t x hx => ⟨?_, ?_⟩)
    h.isReading.isSmoothOver_gram
  · obtain ⟨y, hy⟩ := h.mem_range hx
    exact (congrArg (‖·.2‖) hy).symm.trans (h.norm_eq_one y)
  · rw [← Matrix.IsUnit.posDef_star_right_conjugate_iff ((Matrix.isUnit_iff_isUnit_det _).2
      (h.isReading.det_pos hx).ne'.isUnit), Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, h.isReading.mul_mul_transpose hx]
    exact .one

variable (hr : T.IsExponent fun x => (r x).1) {ε : ℝ}
  {A : (cobordismSpaces V G).SquareSpace (formNorm G) ε (Lp (ImaginaryForm 4) 2 T.volume)}
  (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ x ∂T.volume,
    InstantonKnot.toForm (y x) = Real.exp (ε * (r x).1) • readPath R r (ofClass u) x)
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {B : (cobordismSpaces V G).SquareSpace (selfDualNorm G) ε Z} {D : PairPath → PairPath}
  {L : F.imaginaryForms.jets →L[ℝ] Z} (hD : IsClosure A B F.imaginaryForms.jetValue D L)
include hr hA hD

/-- Operators over the orbifold of a cobordism are elliptic. -/
theorem isElliptic : (cobordismSpaces V G).IsElliptic G A₀ ε D where
  toClass_sub := hD.toClass_sub
  toClass_mem hφ := by
    obtain ⟨_, -, hx⟩ := hD.exists_test hφ
    exact B.mem_space_iff.1 hx.mem
  exists_le := h.exists_le_of_isClosure hr hA hD

/-- **The domain of an elliptic operator over a cobordism** is the weighted Sobolev space of the
metric and the model connection. -/
theorem domain_eq_sobolevSpace :
    (cobordismSpaces V G).domain D ε = (cobordismSpaces V G).sobolevSpace G A₀ ε :=
  (h.isElliptic hr hA hD).domain_eq h.isRiemannian.isQuadratic_norm
    h.isRiemannian.isQuadratic_valueNorm h.isRiemannian.isOpenPart

end FurtherProofs.Orbifold.IsCobordism
