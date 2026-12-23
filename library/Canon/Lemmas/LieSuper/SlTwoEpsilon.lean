/-
The weight system of `sl_2` and the cross product.
-/
import Canon.Lemmas.LieSuper.DiagramTensor
import Canon.LieSuper.SlWeightSeries
import Canon.Lemmas.Jacobi.SO3Gaussian
import Canon.Lemmas.LieSuper.BasisChange
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The weight system of `sl_2` is that of the cross product

In an orthonormal basis of `sl_2` for the trace form the structure constants are a square root of
`-2` times the alternating tensor. So the weight system of `sl_2` on the part of degree `d` of a
series of trivalent graphs is `(-2) ^ d` times the weight system of the cross product, and on a
formal Gaussian integral it is a sum of Wick pairings of polynomials in vectors of three
coordinates.

## Main results

* `Jacobi.coeff_slWeightSeries_two`
* `Jacobi.coeff_slWeightSeries_two_gaussianIntegral`
-/

noncomputable section

namespace Jacobi

open LieSuperalgebraB LieAlgebra.SpecialLinear Finset

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The trace form metrizes `sl_2` over the complex numbers. -/
theorem isMetrized_slTwo :
    (slWeightSeries.algebra ℂ 2).IsMetrized (slWeightSeries.form ℂ 2) := by
  have happly : ∀ x y : sl (Fin 2) ℂ,
      slWeightSeries.form ℂ 2 x y = Matrix.trace (x.1 * y.1) := fun _ _ => rfl
  have hsymm : ∀ x y : sl (Fin 2) ℂ,
      slWeightSeries.form ℂ 2 x y = slWeightSeries.form ℂ 2 y x := fun x y => by
    rw [happly, happly, Matrix.trace_mul_comm]
  have hodd : ∀ y ∈ (slWeightSeries.algebra ℂ 2).part 1, y = 0 := fun y hy => by
    simpa [slWeightSeries.algebra] using hy
  have hleft : ∀ x : sl (Fin 2) ℂ, (∀ y, slWeightSeries.form ℂ 2 x y = 0) → x = 0 := by
    intro x hx
    have h01 := hx (single 0 1 (by decide) 1)
    have h10 := hx (single 1 0 (by decide) 1)
    have hd := hx (singleSubSingle 0 1 1)
    simp [happly, Matrix.trace_mul_single, Matrix.mul_sub] at h01 h10 hd
    have htr : x.1 0 0 + x.1 1 1 = 0 := by
      have h : Matrix.trace x.1 = 0 := x.2
      simpa [Matrix.trace_fin_two] using h
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j
    · exact (by linear_combination (htr + hd) / 2 : x.1 0 0 = 0)
    · simpa using h10
    · simpa using h01
    · exact (by linear_combination (htr - hd) / 2 : x.1 1 1 = 0)
  refine ⟨⟨hleft, fun y hy => hleft y fun x => (hsymm y x).trans (hy x)⟩, ?_, ?_, ?_⟩
  · intro x _ y hy
    rw [hodd y hy]
    simp
  · intro i j x y hx hy
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
    · simpa using hsymm x y
    · rw [hodd x hx]
      simp
  · intro x y z
    change Matrix.trace ((x.1 * y.1 - y.1 * x.1) * z.1) =
      Matrix.trace (x.1 * (y.1 * z.1 - z.1 * y.1))
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
      ← Matrix.mul_assoc x.1 z.1 y.1, Matrix.trace_mul_cycle x.1 z.1 y.1]

/-- The Pauli matrices times `t`. -/
def pauliMatrix (t : ℂ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, t; t, 0], !![0, -(t * Complex.I); t * Complex.I, 0], !![t, 0; 0, -t]]

/-- The Pauli matrices are orthonormal when `t * t = 1 / 2`. -/
theorem trace_pauliMatrix_mul {t : ℂ} (ht : t * t = 1 / 2) (i j : Fin 3) :
    Matrix.trace (pauliMatrix t i * pauliMatrix t j) = if i = j then 1 else 0 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix, Matrix.trace_fin_two] <;> grind

/-- The commutators of the Pauli matrices. -/
theorem pauliMatrix_commutator (t : ℂ) (i j : Fin 3) :
    pauliMatrix t i * pauliMatrix t j - pauliMatrix t j * pauliMatrix t i =
      (2 * t * Complex.I) • ∑ l, (epsilonInt i j l : ℂ) • pauliMatrix t l := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hε : epsilonInt = fun a b c => (![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
      ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] a b c : ℤ) :=
    by decide
  rw [Fin.sum_univ_three]
  ext a b
  fin_cases i <;> fin_cases j <;> simp [hε] <;> fin_cases a <;> fin_cases b <;>
    simp [pauliMatrix] <;> grind

/-- An orthonormal basis of `sl_2` in which the structure constants are a square root of `-2`
times the alternating tensor. -/
theorem exists_slTwo_basis :
    ∃ (b : (slWeightSeries.algebra ℂ 2).HomogeneousBasis (Fin 3)) (c : ℂ), c ^ 2 = -2 ∧
      (∀ i, b.degree i = 0) ∧
      (∀ i j, slWeightSeries.form ℂ 2 (b.basis i) (b.basis j) = if i = j then 1 else 0) ∧
      ∀ i j k, -slWeightSeries.form ℂ 2
        ((slWeightSeries.algebra ℂ 2).bracket (b.basis i) (b.basis j)) (b.basis k) =
          c * epsilon ℂ i j k := by
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t * t = 1 / 2 := ⟨((Real.sqrt 2)⁻¹ : ℝ), by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num⟩
  let m : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := pauliMatrix t
  have hm : ∀ i, Matrix.trace (m i) = 0 := fun i => by
    fin_cases i <;> simp [m, pauliMatrix, Matrix.trace_fin_two]
  let w : Fin 3 → sl (Fin 2) ℂ := fun i => ⟨m i, hm i⟩
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have htab : ∀ i j, Matrix.trace (m i * m j) = if i = j then 1 else 0 :=
    trace_pauliMatrix_mul ht
  have hsum : ∀ a : Fin 3 → ℂ, (∑ j, a j • w j : sl (Fin 2) ℂ).1 = ∑ j, a j • m j := fun a => by
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  let e : sl (Fin 2) ℂ ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun x i => slWeightSeries.form ℂ 2 x (w i)
      invFun := fun a => ∑ i, a i • w i
      map_add' := fun x y => by funext i; simp
      map_smul' := fun a x => by funext i; simp
      left_inv := fun x => by
        have htr : x.1 1 1 = -x.1 0 0 := by
          have h : Matrix.trace x.1 = 0 := x.2
          rw [Matrix.trace_fin_two] at h
          linear_combination h
        refine Subtype.ext ?_
        rw [hsum]
        change ∑ j, Matrix.trace (x.1 * m j) • m j = x.1
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [m, pauliMatrix, Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, htr] <;>
          grind
      right_inv := fun a => by
        funext i
        change Matrix.trace ((∑ j, a j • w j : sl (Fin 2) ℂ).1 * m i) = _
        simp [hsum, Finset.sum_mul, Matrix.trace_sum, htab] }
  refine ⟨⟨Module.Basis.ofEquivFun e, fun _ => 0, fun i => by simp [slWeightSeries.algebra]⟩,
    -(2 * t * Complex.I), by linear_combination (-4) * ht + (4 * t * t) * hI,
    fun _ => rfl, fun i j => ?_, fun i j k => ?_⟩
  all_goals
    have hb : ∀ i, Module.Basis.ofEquivFun e i = w i := fun i => by
      rw [Module.Basis.coe_ofEquivFun]
      change ∑ j, Function.update (0 : Fin 3 → ℂ) i 1 j • w j = w i
      simp [Function.update_apply]
  · simp only [hb]
    exact htab i j
  · simp only [hb]
    change -Matrix.trace ((m i * m j - m j * m i) * m k) = _
    rw [pauliMatrix_commutator]
    simp [m, Finset.sum_mul, Matrix.trace_sum, htab, epsilon]

/-- The weight system on trivalent graphs is computed in any homogeneous basis. -/
theorem graphWeightSystem_eq_tensorCoeff {K : Type*} [Field K] {L : Type*} [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (k : Type*) [CommRing k]
    [Algebra k K] (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) {n : ℕ}
    (D : Diagram (Fin n) (Fin 0)) (a : Fin 0 → ι) :
    g.graphWeightSystem k B (Space.of k n D) = g.tensorCoeff B b D a := by
  unfold graphWeightSystem
  rw [LinearMap.comp_apply, LinearMap.proj_apply, diagramTensor_of_isMetrized k h,
    ← sum_tensorCoeff_mul_prod_repr b g.finiteHomogeneousBasis D a, Fintype.sum_unique,
    univ_eq_empty, prod_empty, mul_one]
  exact congrArg _ (Subsingleton.elim _ _)

/-- On graphs of `2 d` vertices the weight system of `sl_2` is `(-2) ^ d` times that of the cross
product. -/
theorem graphWeightSystem_slTwo {d : ℕ} {z : Space ℂ Empty}
    (hz : z ∈ Space.trivalentPart ℂ Empty (2 * d)) :
    (slWeightSeries.algebra ℂ 2).graphWeightSystem ℂ (slWeightSeries.form ℂ 2)
        (Space.relabelLegs ℂ (Equiv.equivOfIsEmpty Empty (Fin 0)) z) =
      (-2) ^ d * Space.epsilonWeight ℂ Empty.elim z := by
  obtain ⟨b, c, hc, hp, hB, hf⟩ := exists_slTwo_basis
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy, mul_add]
  | smul r x _ hx => simp [hx, mul_left_comm]
  | mem z hz =>
    obtain ⟨D, rfl⟩ := hz
    rw [Space.relabelLegs_of, graphWeightSystem_eq_tensorCoeff ℂ isMetrized_slTwo b _ Fin.elim0,
      tensorCoeff_eq_stateSum _ _ _ hp hB, Diagram.stateSum_relabelLegs, ← Diagram.cls_fin,
      Space.epsilonWeight, Space.weight_cls, Diagram.stateSum, Diagram.stateSum, mul_sum]
    refine sum_congr rfl fun col _ => ?_
    rw [mul_ite, mul_zero]
    refine if_congr (and_congr Iff.rfl ⟨fun _ l => l.elim, fun _ l => l.elim⟩) ?_ rfl
    simp only [Diagram.vertexProd, hf, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [pow_mul, hc]

/-- The coefficient of degree `d` of the weight system of `sl_2` on a series. -/
theorem coeff_slWeightSeries_two (x : Space.Completed ℂ) (d : ℕ) :
    PowerSeries.coeff d (slWeightSeries ℂ 2 x) =
      (-2) ^ d * Space.epsilonWeight ℂ Empty.elim
        (GradedCompletion.component (Space.degreePart ℂ) d x) := by
  refine (PowerSeries.coeff_mk d fun e =>
    (slWeightSeries.algebra ℂ 2).graphWeightSystem ℂ (slWeightSeries.form ℂ 2)
      (Space.relabelLegs ℂ (Equiv.equivOfIsEmpty Empty (Fin 0))
        (GradedCompletion.component (Space.degreePart ℂ) e x))).trans ?_
  have hmem : GradedCompletion.component (Space.degreePart ℂ) d x ∈
      Space.trivalentPart ℂ Empty (2 * d) :=
    GradedCompletion.component_mem (𝒜 := Space.degreePart ℂ) d x
  exact graphWeightSystem_slTwo (d := d) hmem

/-- The part with `2 n` vertices of a gluing through struts of a combination of diagrams of
degree `d` without strut components reads the part of degree `2 d - 2 n` of its polynomial. -/
theorem epsilonWeight_vertexProj_strutPairing {p n d : ℕ} (A : Matrix (Colour p) (Colour p) ℂ)
    {z : TangleSpace ℂ (colourKinds p)} (hz : z ∈ strutFreePart ℂ p)
    (hd : z ∈ TangleSpace.degreePart ℂ (colourKinds p) d) :
    Space.epsilonWeight ℂ Empty.elim (Space.vertexProj ℂ Empty (2 * n) (strutPairing A z)) =
      if n ≤ d then MvPolynomial.wickPairing (scalarExtension ℂ p A)
        (MvPolynomial.homogeneousComponent (2 * d - 2 * n) (so3Polynomial ℂ p z)) else 0 := by
  classical
  rw [← TangleSpace.degreeComponent_of_mem ℂ (colourKinds p) hd]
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
    have hmem : TangleSpace.of ℂ (colourKinds p) D ∈ strutFreePart ℂ p :=
      Submodule.subset_span ⟨D, hD, rfl⟩
    have hproj : Space.vertexProj ℂ Empty (2 * n) (strutPairing A
        (TangleSpace.of ℂ (colourKinds p) D)) =
        if Fintype.card D.V = 2 * n then strutPairing A (TangleSpace.of ℂ (colourKinds p) D)
        else 0 := by
      rw [strutPairing, TangleSpace.lift_of, glueThroughStruts]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
        map_sum, joinEnds, Space.relabelLegs_cls, Space.contract_cls]
      simp only [Diagram.cls, Space.vertexProj_of]
      split_ifs <;> simp
    have heven : Even (Fintype.card D.V + Fintype.card D.L) := by
      have h2 : D.graph.pair ^ 2 = 1 := Equiv.ext fun x => by
        rw [pow_two, Equiv.Perm.mul_apply, D.graph.pair_pair, Equiv.Perm.one_apply]
      have hs : D.graph.pair.support = univ :=
        eq_univ_iff_forall.mpr fun x => Equiv.Perm.mem_support.mpr (D.graph.pair_ne x)
      have h := Equiv.Perm.two_dvd_card_support h2
      rw [hs, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
      obtain ⟨r, hr⟩ := h
      exact ⟨r - Fintype.card D.V, by omega⟩
    have hhom : (so3Polynomial ℂ p (TangleSpace.of ℂ (colourKinds p) D)).IsHomogeneous
        (Fintype.card D.L) := by
      rw [so3Polynomial_of]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ => ?_
      refine (MvPolynomial.homogeneousSubmodule _ _ _).smul_mem _ ?_
      simpa using MvPolynomial.IsHomogeneous.prod univ (fun l => MvPolynomial.X (D.site l, c l))
        (fun _ => 1) fun l _ => MvPolynomial.isHomogeneous_X ℂ _
    rw [hproj, MvPolynomial.homogeneousComponent_of_mem hhom]
    rw [TangleDiagram.degree] at h
    obtain ⟨r, hr⟩ := heven
    by_cases hV : Fintype.card D.V = 2 * n
    · rw [if_pos hV, if_pos (by omega), if_pos (by omega)]
      exact epsilonWeight_strutPairing A hmem
    · rw [if_neg hV]
      split_ifs with hnd hm
      · omega
      all_goals simp

/-- The weight system of `sl_2` on a formal Gaussian integral is a sum of Wick pairings. -/
theorem coeff_slWeightSeries_two_gaussianIntegral {p : ℕ} (Λ : Matrix (Colour p) (Colour p) ℂ)
    (G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p))) (hG : IsGaussian Λ G)
    (n : ℕ) :
    PowerSeries.coeff n (slWeightSeries ℂ 2 (gaussianIntegral Λ G)) =
      (-2) ^ n * ∑ d ∈ Icc n (4 * n), MvPolynomial.wickPairing (scalarExtension ℂ p Λ⁻¹)
        (MvPolynomial.homogeneousComponent (2 * d - 2 * n) (so3Polynomial ℂ p
          (GradedCompletion.component _ d (gaussianPerturbation Λ G)))) := by
  rw [coeff_slWeightSeries_two]
  congr 1
  change Space.epsilonWeight ℂ Empty.elim
    (PowerSeries.coeff n (gaussianIntegral Λ G : PowerSeries (Space ℂ Empty))) = _
  rw [gaussianIntegral, PowerSeries.coeff_mk]
  simp only [map_sum]
  rw [Finset.sum_congr rfl fun d _ => epsilonWeight_vertexProj_strutPairing Λ⁻¹ (hG.2 d)
    (GradedCompletion.component_mem _ _), ← sum_filter]
  refine sum_congr (Finset.ext fun d => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_range, mem_Icc]
  omega

end Jacobi

end
