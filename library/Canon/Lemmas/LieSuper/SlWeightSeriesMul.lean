/-
The weight systems of `sl_n` carry disjoint unions of graphs to products of series.
-/
import Canon.Lemmas.Jacobi.StateSumValues
import Canon.Lemmas.LieSuper.SlTwoEpsilon
import Canon.Lemmas.LinearAlgebra.OrthonormalBasisForm
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The weight system of `sl_n` is multiplicative

In an orthonormal basis of `sl_n` for the trace form the weight of a graph is a state sum, and
the state sum of a disjoint union is the product of the state sums. So the weight system of
`sl_n` on series of trivalent graphs is a homomorphism of rings.

## Main results

* `Jacobi.isMetrized_slTrace`
* `Jacobi.slWeightSeries_mul`
* `Jacobi.slWeightSeries_prod`
-/

noncomputable section

namespace Jacobi

open Finset LieSuperalgebraB LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The trace form metrizes `sl_n` over the complex numbers. -/
theorem isMetrized_slTrace (hn : n ≠ 0) :
    (slWeightSeries.algebra ℂ n).IsMetrized (slWeightSeries.form ℂ n) := by
  have happly : ∀ x y : sl (Fin n) ℂ,
      slWeightSeries.form ℂ n x y = Matrix.trace (x.1 * y.1) := fun _ _ => rfl
  have hsymm : ∀ x y, slWeightSeries.form ℂ n x y = slWeightSeries.form ℂ n y x := fun x y => by
    rw [happly, happly, Matrix.trace_mul_comm]
  have hodd : ∀ y ∈ (slWeightSeries.algebra ℂ n).part 1, y = 0 := fun y hy => by
    simpa [slWeightSeries.algebra] using hy
  have hleft : ∀ x : sl (Fin n) ℂ, (∀ y, slWeightSeries.form ℂ n x y = 0) → x = 0 := by
    intro x hx
    -- the trace-free part of the transpose of `x` pairs with `x` to the sum of the squares
    have key : ∀ a : Matrix (Fin n) (Fin n) ℂ, Matrix.trace (x.1 * a) = 0 := fun a => by
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
      have hmem : a - ((n : ℂ)⁻¹ * Matrix.trace a) • (1 : Matrix (Fin n) (Fin n) ℂ) ∈
          sl (Fin n) ℂ := by
        change Matrix.trace (a - ((n : ℂ)⁻¹ * Matrix.trace a) • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0
        rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
        field_simp
        ring
      have hx0 : Matrix.trace x.1 = 0 := x.2
      simpa [happly, Matrix.mul_sub, Matrix.trace_smul, hx0] using hx ⟨_, hmem⟩
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    simpa [Matrix.trace_mul_single] using key (Matrix.single j i 1)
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

/-- The weight of a trivalent graph is the state sum of the structure constants in one orthonormal
basis. -/
theorem exists_graphWeightSystem_cls_eq_stateSum (hn : n ≠ 0) :
    ∃ (d : ℕ) (f : Fin d → Fin d → Fin d → ℂ), ∀ (V : Type) [Fintype V] [DecidableEq V]
      (D : Diagram V Empty),
      (slWeightSeries.algebra ℂ n).graphWeightSystem ℂ (slWeightSeries.form ℂ n)
          (Space.relabelLegs ℂ (Equiv.equivOfIsEmpty Empty (Fin 0)) (D.cls ℂ)) =
        D.stateSum f Empty.elim := by
  have h := isMetrized_slTrace hn
  have hsymm : LinearMap.IsSymm (slWeightSeries.form ℂ n) :=
    ⟨fun x y => by
      change Matrix.trace (x.1 * y.1) = Matrix.trace (y.1 * x.1)
      exact Matrix.trace_mul_comm _ _⟩
  obtain ⟨o, ho⟩ := LinearMap.BilinForm.exists_orthonormal_basis h.nondegenerate hsymm
  let b : (slWeightSeries.algebra ℂ n).HomogeneousBasis _ :=
    ⟨o, fun _ => 0, fun i => by simp [slWeightSeries.algebra]⟩
  refine ⟨_, fun i j k => -slWeightSeries.form ℂ n
    ((slWeightSeries.algebra ℂ n).bracket (o i) (o j)) (o k), fun V _ _ D => ?_⟩
  rw [Diagram.cls, Space.relabelLegs_of, graphWeightSystem_eq_tensorCoeff ℂ h b _ Fin.elim0,
    tensorCoeff_eq_stateSum _ _ _ (fun _ => rfl) ho, Diagram.stateSum_relabelLegs,
    Diagram.stateSum_relabel]
  exact congrArg _ (funext fun l => isEmptyElim l)

/-- The weight of a product of graphs is the product of the weights. -/
theorem graphWeightSystem_slTrace_mul (hn : n ≠ 0) (x y : Space ℂ Empty) :
    (slWeightSeries.algebra ℂ n).graphWeightSystem ℂ (slWeightSeries.form ℂ n)
        (Space.relabelLegs ℂ (Equiv.equivOfIsEmpty Empty (Fin 0)) (x * y)) =
      (slWeightSeries.algebra ℂ n).graphWeightSystem ℂ (slWeightSeries.form ℂ n)
          (Space.relabelLegs ℂ (Equiv.equivOfIsEmpty Empty (Fin 0)) x) *
        (slWeightSeries.algebra ℂ n).graphWeightSystem ℂ (slWeightSeries.form ℂ n)
          (Space.relabelLegs ℂ (Equiv.equivOfIsEmpty Empty (Fin 0)) y) := by
  obtain ⟨d, f, hf⟩ := exists_graphWeightSystem_cls_eq_stateSum hn
  induction x using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [add_mul, ha, hb]
  | hsmul r a ha => simp [ha, mul_assoc]
  | hof p D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp [mul_add, ha, hb]
    | hsmul r a ha => simp [ha, mul_left_comm]
    | hof q E =>
      rw [← Diagram.cls_fin, ← Diagram.cls_fin, Space.cls_mul_cls, hf, hf, hf, Diagram.closedSum,
        Diagram.stateSum_relabelLegs, ← Diagram.stateSum_sum]
      exact congrArg _ (funext fun l => isEmptyElim l)

/-- The weight of the empty graph is `1`. -/
theorem graphWeightSystem_slTrace_one (hn : n ≠ 0) :
    (slWeightSeries.algebra ℂ n).graphWeightSystem ℂ (slWeightSeries.form ℂ n)
        (Space.relabelLegs ℂ (Equiv.equivOfIsEmpty Empty (Fin 0)) (1 : Space ℂ Empty)) = 1 := by
  obtain ⟨d, f, hf⟩ := exists_graphWeightSystem_cls_eq_stateSum hn
  rw [Space.one_def, hf, Diagram.stateSum, Fintype.sum_unique]
  simp [Diagram.IsColoring, Diagram.vertexProd]

/-- The weight system of `sl_n` sends a product of series to the product of their images. -/
theorem slWeightSeries_mul (hn : n ≠ 0) (x y : Space.Completed ℂ) :
    slWeightSeries ℂ n (x * y) = slWeightSeries ℂ n x * slWeightSeries ℂ n y := by
  ext d
  simp [slWeightSeries, PowerSeries.coeff_mul, map_sum, graphWeightSystem_slTrace_mul hn]

/-- The weight system of `sl_n` sends `1` to `1`. -/
theorem slWeightSeries_map_one (hn : n ≠ 0) : slWeightSeries ℂ n (1 : Space.Completed ℂ) = 1 := by
  ext d
  simp only [slWeightSeries, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
    GradedCompletion.component_one, PowerSeries.coeff_one]
  split_ifs with h
  · exact graphWeightSystem_slTrace_one hn
  · simp

/-- The weight system of `sl_n` sends a finite product to the product of the images. -/
theorem slWeightSeries_prod (hn : n ≠ 0) {α : Type*} (s : Finset α)
    (f : α → Space.Completed ℂ) :
    slWeightSeries ℂ n (∏ i ∈ s, f i) = ∏ i ∈ s, slWeightSeries ℂ n (f i) :=
  map_prod (⟨⟨slWeightSeries ℂ n, slWeightSeries_map_one hn⟩, slWeightSeries_mul hn⟩ :
    Space.Completed ℂ →* PowerSeries ℂ) f s

end Jacobi

end
