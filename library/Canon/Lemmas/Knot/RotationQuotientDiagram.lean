/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.RotationParity
import Canon.Lemmas.Knot.RotationIsotopy
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.PeriodicCongruence
import Canon.Knot.JonesPolynomial

/-!
# The diagram of a rotation invariant link and of its quotient

A regular projection of a rotation invariant link is a periodic diagram, the quotient link has a
regular projection too, and the code of the first covers the code of the second with circle counts
congruent modulo `p - 1`, modulo `2 (p - 1)` if the linking number with the axis is odd.  The Jones
polynomials satisfy the congruence that follows, also when the projection is not regular.

## Main results

* `Diagram.PlaneDiagram.IsProjectionOf.isRotationInvariant`: the periodic diagram.
* `Knot.Link.IsRotationQuotient.exists_diagram_cover`: the two diagrams and the covering.
* `Knot.Link.IsRotationQuotient.jonesPolynomial_sub_pow_mem`: the congruence.
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial

namespace Diagram

/-- The rotation of order `p` of the plane is the projection of the rotation of space. -/
theorem planeTurnBy_vertProj (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    planeTurnBy p (vertProj x) = vertProj (Knot.axisTurnBy p x) := by
  ext i
  fin_cases i <;> simp [planeTurnBy, vertProj, Knot.axisTurnBy]

/-- The regular projection of a rotation invariant link is a periodic diagram. -/
theorem PlaneDiagram.IsProjectionOf.isRotationInvariant {n p : ℕ} {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L)
    (hL : L.IsRotationInvariant p) : D.IsRotationInvariant p := by
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hL.exists_symmetry
  have hturn : ∀ i t, planeTurnBy p (D i t) = D (π i) (φ i t) := fun i t => by
    rw [hD.1, hD.1, planeTurnBy_vertProj, Knot.axisTurnBy_eq_rotZ, hsym]
  refine ⟨Nat.zero_lt_of_lt hL.1, fun i t e => hL.2.1 i t ?_, fun i t => ⟨π i, φ i t, hturn i t,
    hD.isOver_planeRotation hsym (fun i => (hφ i).differentiable (by simp)) hpos hper i t,
    deriv (φ i) t, hpos i t, ?_⟩⟩
  · rw [hD.1] at e
    exact ⟨by simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e,
      by simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e⟩
  · rw [show (fun u => planeTurnBy p (D i u)) = fun u => D (π i) (φ i u) from funext (hturn i)]
    exact ((((D.contDiff (π i)).differentiable (by simp)) _).hasDerivAt.scomp t
      ((hφ i).differentiable (by simp) t).hasDerivAt).deriv

/-- The code of a diagram without components has no circles. -/
theorem PD.Presents.numCircles_eq_zero {P : PD} {o : P.Orientation} {D : PlaneDiagram 0}
    (h : P.Presents o D) (s : P.State) : P.numCircles s = 0 := by
  obtain ⟨h0, hl⟩ := P.numComponents_eq_zero_iff.1 h.numComponents_eq
  have : IsEmpty P.Crossing := by
    unfold PD.Crossing
    rw [h0]
    infer_instance
  have : IsEmpty (Quotient (StateCircles.circleSetoid P.edge (P.smooth s))) :=
    ⟨fun q => Quotient.inductionOn q fun d => isEmptyElim d.1⟩
  rw [PD.numCircles_eq, StateCircles.numCircles, Nat.card_of_isEmpty, hl]

end Diagram

namespace Knot.Link

open Diagram

variable {n m p : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- **The covering of diagrams.**  The quotient of a rotation invariant link with regular
projection has a regular projection, and a code of the first diagram covers a code of the second,
keeping directions, with the circle counts less one congruent modulo `p - 1`, and modulo
`2 (p - 1)` if the linking number with the axis is odd. -/
theorem IsRotationQuotient.exists_diagram_cover (hp : p.Prime) (hL : L.IsRotationQuotient p L')
    {D : PlaneDiagram n} (hD : D.IsProjectionOf L) :
    ∃ D' : PlaneDiagram m, D'.IsProjectionOf L' ∧
      ∀ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
        P.Presents o D → P'.Presents o' D' →
          ∃ C : PD.CyclicCover P P' p, (∀ d, o'.out (C.proj d) = o.out d) ∧
            ∀ k : ℕ, (k = p - 1 ∨ (Odd L.axisLinkingNumber ∧ k = 2 * (p - 1))) →
              ∀ s, P.numCircles (s ∘ C.crossing) - 1 ≡ p * (P'.numCircles s - 1) [MOD k] := by
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hL.1.exists_symmetry
  obtain ⟨κ, ψ, hκ, hκπ, hκfib, hq, hψ⟩ := hL.exists_projection hp hsym hφ hpos hper
  have hoff : ∀ i t, horiz (L i t) ≠ 0 := fun i t => (horiz_ne_zero_iff _).2 (hL.1.2.1 i t)
  have hθ := exp_two_pi_div_pow hp.ne_zero
  have hθ1 := exp_two_pi_div_ne_one hp.one_lt
  obtain ⟨D', hD'⟩ := exists_isProjectionOf_quotient hp hθ hθ1 hoff hD hsym hκ hq
    (fun i => (hψ i).1.differentiable (by simp)) fun i => (hψ i).2.2.1
  refine ⟨D', hD', fun P o P' o' hP hP' => ?_⟩
  obtain ⟨comp, par, hmark⟩ := id hP
  obtain ⟨comp', par', hmark'⟩ := id hP'
  obtain ⟨C, ho, hodd⟩ := hmark.exists_cyclicCover_odd_fixedCircles hp rfl hθ hθ1 hoff hD hD'
    hsym hφ hpos hper hκ hκπ hκfib hq (fun i => (hψ i).1) (fun i => (hψ i).2.1)
    (fun i => (hψ i).2.2.1) (fun i => (hψ i).2.2.2) hmark'
  refine ⟨C, ho, fun k hk s => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : m = 0 := by
      by_contra hm
      exact (hκ ⟨0, Nat.pos_of_ne_zero hm⟩).choose.elim0
    rw [hP.numCircles_eq_zero, hP'.numCircles_eq_zero, Nat.zero_sub, mul_zero]
  · have h1 := P.one_le_numCircles (hn.trans_eq hP.numComponents_eq.symm) (s ∘ C.crossing)
    rcases hk with rfl | ⟨hlk, rfl⟩
    · exact C.numCircles_sub_one_modEq' hp s h1
    · exact C.numCircles_sub_one_modEq hp s (hodd hlk s) h1

/-- **Murasugi's congruence for the Jones polynomial**, in the variable `t ^ (1 / 4)`. -/
theorem IsRotationQuotient.jonesPolynomial_sub_pow_mem (hp : p.Prime)
    (hL : L.IsRotationQuotient p L') {k : ℕ}
    (hk : k = p - 1 ∨ (Odd L.axisLinkingNumber ∧ k = 2 * (p - 1))) :
    eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit
        (L.jonesPolynomial - L'.jonesPolynomial ^ p) ∈
      Ideal.span {(p : ℤ[T;T⁻¹]), (-T 2 - T (-2)) ^ k - 1} := by
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hL.1.exists_symmetry
  obtain ⟨κ, ψ, hκ, -, -, hq, hψ⟩ := hL.exists_projection hp hsym hφ hpos hper
  obtain ⟨w, L₁, D, hiso, hD, hlk, hw⟩ := hL.1.exists_regular
  obtain ⟨L₁', hiso', hw'⟩ := L'.exists_isotopic_shear (w := ofHoriz (w, 0)) (by simp)
  obtain ⟨F, hF, hF0, hF1, hFinv⟩ := hiso
  have hq₁ : L₁.IsRotationQuotient p L₁' :=
    isRotationQuotient_of_projection (hF1 ▸ hFinv 1) hκ (fun i t => by rw [hw, hq, hw'])
      (fun i => (hψ i).1.differentiable (by simp)) (fun i => (hψ i).2.1) fun i => (hψ i).2.2.1
  obtain ⟨D', hD', hcov⟩ := hq₁.exists_diagram_cover hp hD
  obtain ⟨P, o, hP⟩ := PD.exists_presents D
  obtain ⟨P', o', hP'⟩ := PD.exists_presents D'
  obtain ⟨K, ho, hm⟩ := hcov P o P' o' hP hP'
  have hV : ∀ {l : ℕ} (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) {E : PlaneDiagram l}
      {Q : PD} {q : Q.Orientation}, Q.Presents q E → E.IsDiagramOf M →
        M.jonesPolynomial = LinkPoly.jones Q q := fun M E _ _ hQ hE =>
    LinkPoly.jones_eq_of_isDiagramOf (PD.exists_isDiagramOf_link M).choose_spec.choose_spec
      ⟨E, hQ, hE⟩
  rw [hV L hP ⟨L₁, ⟨F, hF, hF0, hF1⟩, hD⟩, hV L' hP' ⟨L₁', hiso', hD'⟩]
  have h := K.jones_sub_pow_mem hp o o' ho (hm k (hlk.symm ▸ hk))
  have h2 := Ideal.mem_map_of_mem (eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit) h
  rw [Ideal.map_span, Set.image_pair] at h2
  have hT : ∀ e : ℤ, eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit (T e) = T (2 * e) := by
    intro e
    rw [eval₂_T]
    induction e using Int.induction_on with
    | zero => simp
    | succ e ih =>
      rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add, mul_add, mul_one]
    | pred e ih =>
      rw [zpow_sub_one, Units.val_mul, ih,
        show (2 : ℤ) * (-(e : ℤ) - 1) = 2 * -(e : ℤ) + -2 by ring, T_add]
      congr 1
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [IsUnit.unit_spec, ← T_add]
      exact T_zero
  simpa [hT] using h2

end Knot.Link
