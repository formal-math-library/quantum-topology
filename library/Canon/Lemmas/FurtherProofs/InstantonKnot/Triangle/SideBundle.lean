/-
The bundle of a surgery triangle over the projective plane and over the levels.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Bundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Monomial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Tautological

/-!
# The bundle of a surgery triangle on its two sides

The closed four-manifold of a surgery triangle consists of a part of the projective plane and of
levels.  Over the plane its bundle is that of the tautological line.  Over the levels it is the
product of the line and the bundle of the three-manifold, and the isomorphism is the identity along
the neck.

## Main results

* `FurtherProofs.InstantonKnot.IsTriangle.IsBundle.exists_isCovered_plane`: the plane.
* `FurtherProofs.InstantonKnot.IsTriangle.IsBundle.exists_isCovered_levels`: the levels.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold
open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

/-- The line on the part of the plane is the tautological one, if the coordinates are exchanged and
multiplied by positive numbers. -/
theorem Circuit.tautological_mul_planeLine_ne_zero (e : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (p : ProjectivePlane) : tautological p *
      (1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix id (fun a => e (1 - a)) *
        planeLine (monomial e s p) ≠ 0 := by
  obtain ⟨x, hx, rfl, h1⟩ := exists_unit p
  obtain ⟨y, hy, hq, h2⟩ := exists_unit (monomial e s (mk ⟨x, hx⟩))
  obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 hq
  obtain ⟨r, hr, h3⟩ := exists_projectsOnto_planeLine hy h2
  have h4 : ProjectsOnto (tautological (mk ⟨x, hx⟩)) x := ⟨by
    simp only [Complex.mul_conj']
    exact_mod_cast h1, fun i j => pairing_mk hx h1 i j⟩
  rw [← hq]
  refine h3.mul_mul_ne_zero h4 ?_
  have hy' (j : Fin 3) : y j = c * (Real.exp (s j) * x (e j)) := (congrFun hc j).symm
  have hc0 : c ≠ 0 := fun h => hy (funext fun j => by rw [hy', h, zero_mul]; rfl)
  set f := fade (mk ⟨y, hy⟩) with hf
  have h5 : 0 < Real.exp (s 1) * ‖x (e 1)‖ ^ 2 + f * Real.exp (s 0) * ‖x (e 0)‖ ^ 2 +
      f * Real.exp (s 2) * ‖x (e 2)‖ ^ 2 := by
    have h6 : 0 ≤ f := Real.smoothTransition.nonneg _
    by_cases h7 : x (e 1) = 0
    · have h8 : f = 1 := fade_eq_one (k := 1) (by rw [share_mk hy h2, hy', h7]; simp)
      have h9 : x (e 0) ≠ 0 ∨ x (e 2) ≠ 0 := by
        by_contra! h9
        refine hx (funext fun j => ?_)
        obtain ⟨j, rfl⟩ := e.surjective j
        fin_cases j
        exacts [h9.1, h7, h9.2]
      rw [h8, h7]
      rcases h9 with h9 | h9
      · have := norm_pos_iff.2 h9
        positivity
      · have := norm_pos_iff.2 h9
        positivity
    · have := norm_pos_iff.2 h7
      positivity
  refine Eq.trans_ne ?_ (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hc0)
    (Complex.ofReal_ne_zero.2 h5.ne'))
  rw [Finset.sum_comm]
  have h6 (b : Fin 3) : ∑ a, conj (x a) * (1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix id
      (fun a => e (1 - a)) a b * (r * (factor (mk ⟨y, hy⟩) b * y (1 - b))) =
        r * c * (factor (mk ⟨y, hy⟩) b * Real.exp (s (1 - b)) * ‖x (e (1 - b))‖ ^ 2 : ℝ) := by
    rw [Finset.sum_eq_single (e (1 - b)) (fun a _ ha => by
      rw [Matrix.submatrix_apply, id, Matrix.one_apply_ne ha, mul_zero, zero_mul]) (by simp), hy']
    push_cast
    rw [← Complex.conj_mul', Matrix.submatrix_apply, id, Matrix.one_apply_eq]
    ring
  simp only [h6, Fin.sum_univ_three]
  rw [← mul_add, ← mul_add, ← Complex.ofReal_add, ← Complex.ofReal_add]
  simp [factor, hf]

namespace IsTriangle.IsBundle

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'}
  {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T} (hF : h.IsBundle F)
include hF

/-- **Over the projective plane** the bundle is that of the tautological line. -/
theorem exists_isCovered_plane {T' : MetricFrame (𝓡 4) ProjectivePlane 4}
    {F' : QuaternionBundle T'} (hF' : F'.IsOfLine tautological)
    {J : OpenPartialHomeomorph ProjectivePlane (Circuit hτ)}
    (hJ : ContMDiffOn (𝓡 4) (𝓡 4) ∞ J J.source) {e : Equiv.Perm (Fin 3)}
    (hJe : ∀ p ∈ J.source, ∃ (s : Fin 3 → ℝ) (q : planePart),
      J p = plane hτ q ∧ q = monomial e s p) :
    ∃ W : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, W x (p * q) = W x p * W x q) ∧
      F'.IsCovered F.toMetricBundle J W := by
  obtain ⟨Q, -, -, hQ⟩ := hF.exists_isOfLine
  refine hF'.exists_isCovered_of_mul_mul_ne_zero hQ hJ
    (A := (1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix id fun a => e (1 - a)) fun p hp => ?_
  obtain ⟨s, q, h1, h2⟩ := hJe p hp
  rw [h1, line_plane, h2]
  exact tautological_mul_planeLine_ne_zero e s p

/-- **Over the levels** the bundle is the product of the line and that of the three-manifold.  The
isomorphism is the identity along the neck. -/
theorem exists_isCovered_levels (k : Fin 3)
    {Φ : OpenPartialHomeomorph (ℝ × (N k).Space) (Circuit hτ)}
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ Φ Φ.source)
    (hΦk : ∀ q ∈ Φ.source, Φ q ∈ range (outer hτ) ∪ height hτ ⁻¹' arc k)
    (hΦτ : ∀ q ∈ Φ.source, (levelMap hτ (ψ k) (τ' k) k (Φ q)).2 = q.2 ∨
      ∃ (a : Circle) (w : ℂ), ∃ l > (0 : ℝ), τ' k (a, w) = q.2 ∧
        (levelMap hτ (ψ k) (τ' k) k (Φ q)).2 = τ' k (a, l * w)) :
    ∃ W : ℝ × (N k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, W x (p * q) = W x p * W x q) ∧
      (N k).bundle.cylinder.IsCovered F.toMetricBundle Φ W ∧
        ∀ q ∈ Φ.source, ∀ p ∈ (neck hτ (h.isFilling k)).source,
          Φ q = neck hτ (h.isFilling k) p → q.2 = p.2 → W q = .refl ℝ ℍ[ℝ] := by
  obtain ⟨Q, U, h1, h2, h3, h4⟩ := hF.exists_isLineBy
  obtain ⟨V, h5, h6⟩ := h4 k
  refine ⟨_, h5.cylinder.lineMap_trans_mul h3, h5.cylinder.isCovered_lineMap h3 hΦ fun q hq =>
    mul_mul_line_ne_zero h1.toIsLineField hτ (h.isFilling k) h2 (hΦk q hq) (hΦτ q hq),
    fun q hq p hp hqp hqp' => ?_⟩
  rw [hqp, hqp', h6 p hp, LinearIsometryEquiv.symm_trans_self]

end IsTriangle.IsBundle

end FurtherProofs.InstantonKnot
