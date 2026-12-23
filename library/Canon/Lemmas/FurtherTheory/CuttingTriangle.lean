/-
Algebra maps with Lê's values on the corner arcs of a triangle, for both orders of stacking.
-/
import Canon.Lemmas.QuantumTrace.CuttingTriangle
import Canon.QuantumTrace.ReducedTrace

/-!
# The order of stacking in Lê's homomorphism of the triangle

Lê's values on the corner arcs of an ideal triangle, in the quantum torus with the relations
`y_a y_b = q y_b y_a` for sides `a`, `b` that follow each other counterclockwise, define an algebra
map on the stated skein algebra in which the first factor of a product lies below.  When the first
factor lies above, they define one only if `q = 1`.

## Main results

* `FurtherTheory.chekhovFock_mul_comm`: the Chekhov–Fock algebra at `w` is commutative if `w² = 1`.
* `FurtherTheory.cornerValue_mul_cornerValue`: the product of the values of two corner arcs.
* `FurtherTheory.sq_eq_one_of_algHom_cornerValue`: the case of the first factor above.
* `FurtherTheory.triangleValues_choose`: both cases together.
-/

open MulOpposite Skein Surface
open scoped Manifold ContDiff

namespace FurtherTheory

/-- The Chekhov–Fock algebra at the parameter `w` is commutative if `w² = 1`. -/
theorem chekhovFock_mul_comm {F E : Type*} [Fintype F] {R : Type*} [CommRing R] {w : Rˣ}
    (hw : w ^ 2 = 1) (side : F → Fin 3 → E) (x y : ChekhovFock R w side) : x * y = y * x := by
  have hx : x ∈ Submodule.span R (Set.range (ChekhovFock.monomial (R := R) w side)) := by
    rw [ChekhovFock.span_monomial]; trivial
  have hy : y ∈ Submodule.span R (Set.range (ChekhovFock.monomial (R := R) w side)) := by
    rw [ChekhovFock.span_monomial]; trivial
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := hy
    rw [ChekhovFock.monomial_mul_comm, zpow_mul, zpow_ofNat, hw, one_zpow, Units.val_one, one_smul]
  | zero_left y _ => rw [zero_mul, mul_zero]
  | zero_right x _ => rw [zero_mul, mul_zero]
  | add_left x y z _ _ _ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
  | add_right x y z _ _ _ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
  | smul_left r x y _ _ h => rw [smul_mul_assoc, mul_smul_comm, h]
  | smul_right r x y _ _ h => rw [smul_mul_assoc, mul_smul_comm, h]

variable {R : Type*} [CommRing R] {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- The product of the values of two corner arcs of a triangle, with the states `(+, +)` and
`(+, -)`, is `w` times the value of the arc with the states `(+, +)` around the third corner. -/
theorem cornerValue_mul_cornerValue {R : Type*} [CommRing R] {E : Type*} (w : Rˣ)
    (side : Unit → Fin 3 → E) (hs : Function.Injective (side ())) :
    IsQuantumTrace.cornerValue (R := R) w side () 0 1 1 *
        IsQuantumTrace.cornerValue w side () 1 1 (-1) =
      (w : R) • IsQuantumTrace.cornerValue w side () 2 1 1 := by
  classical
  rw [IsQuantumTrace.cornerValue, if_neg (by decide), IsQuantumTrace.cornerValue,
    if_neg (by decide), IsQuantumTrace.cornerValue, if_neg (by decide),
    ChekhovFock.monomial_mul_monomial]
  have hf : Surface.edgeForm side
      (Pi.single (side () (0 + 1)) ((1 : ℤˣ) : ℤ) + Pi.single (side () 0) ((1 : ℤˣ) : ℤ))
      (Pi.single (side () (1 + 1)) ((1 : ℤˣ) : ℤ) +
        Pi.single (side () 1) ((-1 : ℤˣ) : ℤ)) = 1 := by
    rw [Surface.edgeForm_apply, Fintype.sum_subsingleton _ (), Fin.sum_univ_three]
    simp [hs.eq_iff]
  have hn : (Pi.single (side () 1) ((-1 : ℤˣ) : ℤ) : E → ℤ) =
      -Pi.single (side () (0 + 1)) ((1 : ℤˣ) : ℤ) := by
    rw [← Pi.single_neg, Units.val_neg]
    rfl
  rw [hf, zpow_one, hn]
  congr 2
  change _ = (Pi.single (side () 0) ((1 : ℤˣ) : ℤ) +
    Pi.single (side () (1 + 1)) ((1 : ℤˣ) : ℤ) : E → ℤ)
  abel

/-- **The first factor above.**  An algebra map on the stated skein algebra of a triangle itself
takes the values of the homomorphism of the triangle on the corner arcs only if `w² = 1`: by
relation (44) the arc with the states `(+, +)` around one corner is, up to a power of `w`, the
product of two arcs around the others. -/
theorem sq_eq_one_of_algHom_cornerValue (w : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (ψ : StatedSkein o R w⁻¹ →ₐ[R] ChekhovFock R w τ.side)
    (hψ : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      ψ (StatedSkein.mk o R w⁻¹ K) = IsQuantumTrace.cornerValue w τ.side () k ε ε') :
    w ^ 2 = 1 := by
  obtain ⟨φ, hφ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o τ hτ ()
    (IdealTriangulation.side_unit_injective τ) R w⁻¹
  have hv : ∀ (k : Fin 3) (ε ε' : ℤˣ), ψ (φ (TriangleAlgebra.gen R w⁻¹ (k, ε, ε'))) =
      IsQuantumTrace.cornerValue w τ.side () k ε ε' := by
    intro k ε ε'
    obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ k ε ε'
    rw [hφ k ε ε' K p₁ p₂ hK h₁ h₂, hψ k ε ε' K p₁ p₂ hK h₁ h₂]
  have h := congrArg (fun z => ψ (φ z)) (TriangleAlgebra.gen_mul_gen_third R w⁻¹ 0 1 1)
  simp only [map_mul, map_sub, map_smul, hv] at h
  have h0 : IsQuantumTrace.cornerValue (R := R) w τ.side () 0 (-1) 1 = 0 := if_pos ⟨rfl, rfl⟩
  have h1 := cornerValue_mul_cornerValue (R := R) w τ.side (IdealTriangulation.side_unit_injective τ)
  rw [h0, zero_mul, eq_comm, sub_eq_zero] at h
  change _ • (_ * IsQuantumTrace.cornerValue w τ.side () 1 1 (-1)) =
    _ • IsQuantumTrace.cornerValue w τ.side () 2 1 1 at h
  rw [h1, smul_smul, ← Units.val_mul, IsQuantumTrace.cornerValue, if_neg (by decide),
    ChekhovFock.monomial_eq_e] at h
  have hu := Units.ext (QuantumTorus.smul_e_injective _ h)
  calc w ^ 2 = w ^ 5 * (w⁻¹ ^ 4 * w) := by group
    _ = 1 := by rw [hu]; group

/-- **Lê's homomorphism of the triangle, for both orders of stacking.**  Let `φ` be the algebra map
with the values of the trace of the triangle on the corner arcs, from the opposite of the stated
skein algebra of a smooth ideal triangle: the first factor of a product lies below.  Then `φ` is
the only algebra map on the opposite algebra with these values, and an algebra map on the stated
skein algebra itself, where the first factor lies above, has them only if `w² = 1`, and is then
the same map. -/
theorem triangleValues_choose (w : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o) :
    (∀ ψ : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock R w τ.side,
      IsStatedQuantumTrace.TriangleValues w τ (fun K => ψ (op (StatedSkein.mk o R w⁻¹ K))) ↔
        ψ = Classical.choose (existsUnique_algHom_op_cornerValue w hτ)) ∧
    ∀ ψ : StatedSkein o R w⁻¹ →ₐ[R] ChekhovFock R w τ.side,
      IsStatedQuantumTrace.TriangleValues w τ (fun K => ψ (StatedSkein.mk o R w⁻¹ K)) →
        w ^ 2 = 1 ∧
          ∀ x, ψ x = Classical.choose (existsUnique_algHom_op_cornerValue w hτ) (op x) := by
  have hc := Classical.choose_spec (existsUnique_algHom_op_cornerValue (R := R) w hτ)
  refine ⟨fun ψ => ⟨fun h => hc.2 ψ fun k ε ε' K p₁ p₂ hK h₁ h₂ => h K p₁ p₂ ε ε' k hK h₁ h₂, ?_⟩,
    fun ψ h => ?_⟩
  · rintro rfl K p₁ p₂ ε ε' k hK h₁ h₂
    exact hc.1 k ε ε' K p₁ p₂ hK h₁ h₂
  · have hw := sq_eq_one_of_algHom_cornerValue w hτ ψ
      fun k ε ε' K p₁ p₂ hK h₁ h₂ => h K p₁ p₂ ε ε' k hK h₁ h₂
    exact ⟨hw, fun x => DFunLike.congr_fun
      (hc.2 (ψ.fromOpposite fun x y => chekhovFock_mul_comm hw τ.side _ _)
        fun k ε ε' K p₁ p₂ hK h₁ h₂ => h K p₁ p₂ ε ε' k hK h₁ h₂) (op x)⟩

end FurtherTheory
