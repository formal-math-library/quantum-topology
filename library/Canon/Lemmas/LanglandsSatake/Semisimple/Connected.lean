/-
A group in which a torus detects the trivial simple representation is connected.
-/
import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.SatakeCategory.Connected
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Connectedness from a torus without tensor powers

Let `H` be the coordinate algebra of an affine group scheme over an algebraically closed field of
characteristic zero and `φ` its restriction to a torus. A finite-dimensional subalgebra of `H`
restricts to the constants on the torus, so a comodule with coefficients in one has weight `0`
only. If a simple comodule of weight `0` only is trivial, `H` has therefore no idempotents but
`0` and `1`: this replaces the tensor powers in Zhu's Lemma 5.3.1.

## Main results

* `LanglandsSatake.map_eq_counit_of_finite`: finite subalgebras are constant on a torus.
* `LanglandsSatake.eq_zero_or_one_of_torus`: connectedness.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra CategoryTheory

universe u v w

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [AddCommGroup X] [IsDomain (AddMonoidAlgebra k X)]
  (φ : H →ₐc[k] AddMonoidAlgebra k X)

/-- A finite-dimensional subalgebra of the functions on a group restricts to constants on a
torus. -/
theorem map_eq_counit_of_finite (B : Subalgebra k H) [Module.Finite k B] {b : H} (hb : b ∈ B) :
    φ b = algebraMap k (AddMonoidAlgebra k X) (counit (R := k) b) := by
  let C : Subalgebra k (AddMonoidAlgebra k X) := B.map (φ : H →ₐ[k] AddMonoidAlgebra k X)
  let g : B →ₐ[k] C := ((φ : H →ₐ[k] AddMonoidAlgebra k X).comp B.val).codRestrict C
    fun x => ⟨x, x.2, rfl⟩
  have : Module.Finite k C := Module.Finite.of_surjective g.toLinearMap fun y => by
    obtain ⟨x, hx, hxy⟩ := y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := C).2 ⟨φ b, b, hb, rfl⟩
  have h : algebraMap k (AddMonoidAlgebra k X) c = φ b := congrArg Subtype.val hc
  have hε : counit (R := k) (algebraMap k (AddMonoidAlgebra k X) c) = counit (R := k) b := by
    rw [h]
    exact CoalgHomClass.counit_comp_apply φ b
  rw [Bialgebra.counit_algebraMap] at hε
  rw [← h, hε]

variable [CharZero k]

/-- **Connectedness.** An affine group scheme with a torus such that the simple representations
trivial on the torus are trivial has no idempotent functions but `0` and `1`. -/
theorem eq_zero_or_one_of_torus
    (htriv : ∀ Z : FDComod k H, Simple Z → FDComod.weightSpace φ Z 0 = ⊤ →
      ∀ z : Z, Z.coact z = z ⊗ₜ[k] 1)
    (e : H) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  classical
  by_contra h
  rw [not_or] at h
  obtain ⟨B, Z, hB, hZ, hZB, z, hz⟩ :=
    SatakeCategory.exists_simple_nontrivial_of_idempotent (k := k) he h.1 h.2
  refine hz (htriv Z hZ (eq_top_iff.2 fun v _ => ?_) z)
  rw [FDComod.mem_weightSpace_iff_coeffs]
  ext χ
  rw [FDComod.monoidAlgebraCoeffs_coact, Finsupp.single_apply]
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ξ => ?_)
  have hmem := hZB (FDComod.coeffMap_mem_coeffSpan Z ξ v)
  rw [map_sub, FDComod.apply_act, sub_eq_zero]
  change (φ (FDComod.coeffMap Z ξ v)).coeff χ = _
  rw [map_eq_counit_of_finite φ B hmem, FDComod.counit_coeffMap,
    AddMonoidAlgebra.coe_algebraMap]
  by_cases hχ : (0 : X) = χ <;> simp [hχ, AddMonoidAlgebra.coeff_single]

end LanglandsSatake

end
