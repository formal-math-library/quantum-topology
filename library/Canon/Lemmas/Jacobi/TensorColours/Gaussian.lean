/-
The weight system of a structure tensor on formal Gaussian integrals, degree by degree.
-/
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.TensorColours.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The parts of a formal Gaussian integral under the weight system of a structure tensor

The polynomial of a diagram is homogeneous of the number of its legs.  A diagram without strut
components has at most three legs for every vertex, so in degree `d` at most `3 d / 2` legs, and
the part with `2 n` vertices of its gluing through struts reads the part of degree `2 d - 2 n` of
its polynomial.

## Main results

* `Jacobi.totalDegree_tensorPolynomial_le`
* `Jacobi.weight_component_gaussianIntegral`
-/

noncomputable section

namespace Jacobi

open Finset MvPolynomial TangleDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {p : ℕ}
  {f : ι → ι → ι → K} (hf : IsStructureTensor f)

/-- The polynomial of a diagram is homogeneous of the number of its legs. -/
theorem isHomogeneous_tensorPolynomial_of (D : TangleDiagram (Colour p)) :
    (tensorPolynomial K p hf (TangleSpace.of K (colourKinds p) D)).IsHomogeneous
      (Fintype.card D.L) := by
  rw [tensorPolynomial_of]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ => ?_
  refine (MvPolynomial.homogeneousSubmodule _ _ _).smul_mem _ ?_
  simpa using MvPolynomial.IsHomogeneous.prod univ (fun l => MvPolynomial.X (D.site l, c l))
    (fun _ => 1) fun l _ => MvPolynomial.isHomogeneous_X K _

/-- A graph with all legs on vertices has at most three legs for every vertex. -/
theorem card_legs_le_of_legsOnVertices {V L : Type} [Fintype V] [Fintype L] {D : Diagram V L}
    (hD : D.LegsOnVertices) : Fintype.card L ≤ 3 * Fintype.card V := by
  choose q hq using hD
  refine (Fintype.card_le_of_injective q fun a b h => ?_).trans_eq
    (by rw [Fintype.card_prod, Fintype.card_fin, mul_comm])
  exact Sum.inr_injective (D.pair.injective (by rw [hq, hq, h]))

/-- The vertices and the legs of a graph are together even in number. -/
theorem even_card_vertices_add_legs {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] (D : Diagram V L) : Even (Fintype.card V + Fintype.card L) := by
  have h2 : D.pair ^ 2 = 1 := Equiv.ext fun x => by
    rw [pow_two, Equiv.Perm.mul_apply, D.pair_pair, Equiv.Perm.one_apply]
  have hs : D.pair.support = univ :=
    eq_univ_iff_forall.mpr fun x => Equiv.Perm.mem_support.mpr (D.pair_ne x)
  have h := Equiv.Perm.two_dvd_card_support h2
  rw [hs, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  obtain ⟨r, hr⟩ := h
  exact ⟨r - Fintype.card V, by omega⟩

/-- The polynomial of a combination of diagrams of degree `d` without strut components has degree
at most `3 d / 2`. -/
theorem totalDegree_tensorPolynomial_le {d : ℕ} {z : TangleSpace K (colourKinds p)}
    (hz : z ∈ strutFreePart K p) (hd : z ∈ TangleSpace.degreePart K (colourKinds p) d) :
    (tensorPolynomial K p hf z).totalDegree ≤ 3 * d / 2 := by
  rw [← TangleSpace.degreeComponent_of_mem K (colourKinds p) hd]
  clear hd
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact (totalDegree_add _ _).trans (max_le hx hy)
  | smul r x _ hx =>
    rw [map_smul, map_smul]
    exact (totalDegree_smul_le _ _).trans hx
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    rw [TangleSpace.degreeComponent_of]
    split_ifs with h
    · refine (isHomogeneous_tensorPolynomial_of hf D).totalDegree_le.trans ?_
      have hle := card_legs_le_of_legsOnVertices hD
      obtain ⟨r, hr⟩ := even_card_vertices_add_legs D.graph
      rw [TangleDiagram.degree] at h
      omega
    · simp

variable [CharZero K]

/-- The part with `2 n` vertices of a gluing through struts of a combination of diagrams of
degree `d` without strut components reads the part of degree `2 d - 2 n` of its polynomial. -/
theorem weight_vertexProj_strutPairing {n d : ℕ} (A : Matrix (Colour p) (Colour p) K)
    {z : TangleSpace K (colourKinds p)} (hz : z ∈ strutFreePart K p)
    (hd : z ∈ TangleSpace.degreePart K (colourKinds p) d) :
    Space.weight f hf.swap12 hf.swap23 hf.jacobi Empty.elim
        (Space.vertexProj K Empty (2 * n) (strutPairing A z)) =
      if n ≤ d then MvPolynomial.wickPairing (formExtension K p A)
        (MvPolynomial.homogeneousComponent (2 * d - 2 * n) (tensorPolynomial K p hf z)) else 0 := by
  classical
  rw [← TangleSpace.degreeComponent_of_mem K (colourKinds p) hd]
  clear hd
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, hx, hy]
    split_ifs <;> simp
  | smul r x _ hx =>
    simp only [map_smul, hx]
    split_ifs <;> simp
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    rw [TangleSpace.degreeComponent_of]
    by_cases h : D.degree = d
    swap
    · rw [if_neg h]
      simp only [map_zero]
      split_ifs <;> rfl
    rw [if_pos h]
    have hmem : TangleSpace.of K (colourKinds p) D ∈ strutFreePart K p :=
      Submodule.subset_span ⟨D, hD, rfl⟩
    have hproj : Space.vertexProj K Empty (2 * n) (strutPairing A
        (TangleSpace.of K (colourKinds p) D)) =
        if Fintype.card D.V = 2 * n then strutPairing A (TangleSpace.of K (colourKinds p) D)
        else 0 := by
      rw [strutPairing, TangleSpace.lift_of, glueThroughStruts]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
        map_sum, joinEnds, Space.relabelLegs_cls, Space.contract_cls]
      simp only [Diagram.cls, Space.vertexProj_of]
      split_ifs <;> simp
    have heven := even_card_vertices_add_legs D.graph
    have hhom := isHomogeneous_tensorPolynomial_of hf D
    rw [hproj, MvPolynomial.homogeneousComponent_of_mem hhom]
    rw [TangleDiagram.degree] at h
    obtain ⟨r, hr⟩ := heven
    by_cases hV : Fintype.card D.V = 2 * n
    · rw [if_pos hV, if_pos (by omega), if_pos (by omega)]
      exact weight_strutPairing hf A hmem
    · rw [if_neg hV]
      split_ifs with hnd hm
      · omega
      all_goals simp

/-- **The weight system of a structure tensor on a formal Gaussian integral** is, in every
degree, a sum of Wick pairings of the parts of the polynomials of the perturbation. -/
theorem weight_component_gaussianIntegral (Λ : Matrix (Colour p) (Colour p) K)
    (G : GradedCompletion (TangleSpace.degreePart K (colourKinds p))) (hG : IsGaussian Λ G)
    (n : ℕ) :
    Space.weight f hf.swap12 hf.swap23 hf.jacobi Empty.elim
        (GradedCompletion.component (Space.degreePart K) n (gaussianIntegral Λ G)) =
      ∑ d ∈ Icc n (4 * n), MvPolynomial.wickPairing (formExtension K p Λ⁻¹)
        (MvPolynomial.homogeneousComponent (2 * d - 2 * n) (tensorPolynomial K p hf
          (GradedCompletion.component _ d (gaussianPerturbation Λ G)))) := by
  change Space.weight f hf.swap12 hf.swap23 hf.jacobi Empty.elim
    (PowerSeries.coeff n (gaussianIntegral Λ G : PowerSeries (Space K Empty))) = _
  rw [gaussianIntegral, PowerSeries.coeff_mk]
  simp only [map_sum]
  rw [Finset.sum_congr rfl fun d _ => weight_vertexProj_strutPairing hf Λ⁻¹ (hG.2 d)
    (GradedCompletion.component_mem _ _), ← sum_filter]
  refine sum_congr (Finset.ext fun d => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_range, mem_Icc]
  omega

end Jacobi

end
