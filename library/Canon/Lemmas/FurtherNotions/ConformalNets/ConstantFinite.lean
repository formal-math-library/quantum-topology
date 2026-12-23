import Canon.Lemmas.ConformalNet.MuIndexStandardForm
import Canon.Lemmas.ConformalNet.TrivialNet
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantNet
import Canon.Lemmas.VonNeumann.MinimalIndex

/-!
# Finiteness of the constant nets

A commutative finite net has finite-dimensional algebras, since its summands are scalar. So the
constant net of the functions on a set is finite exactly when the set is.

## Main results

* `FurtherNotions.ConformalNets.isFinite_constantNet_iff`: finite constant nets.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The only von Neumann algebra on `ℂ` consists of all operators. -/
private theorem algebra_line_eq (M : VonNeumannAlgebra ℂ) : M = allOperators ℂ := by
  have h : ∀ (N : VonNeumannAlgebra ℂ) (x : ℂ →L[ℂ] ℂ), x ∈ N := fun N x => by
    have hx : x = algebraMap ℂ (ℂ →L[ℂ] ℂ) (x 1) :=
      ContinuousLinearMap.ext_ring (by simp [Algebra.algebraMap_eq_smul_one])
    rw [hx]
    exact N.toStarSubalgebra.toSubalgebra.algebraMap_mem (x 1)
  exact SetLike.ext fun x => ⟨fun _ => h _ x, fun _ => h _ x⟩

/-- The trivial net is irreducible. -/
theorem isIrreducible_trivial : Net.trivial.IsIrreducible := fun I => by
  have h : (Net.trivial.alg I).alg = allOperators ℂ := algebra_line_eq _
  rw [h]
  exact isFactor_iff_isFactorB.2 isFactor_allOperators

/-- The μ-index of the trivial net is one. -/
theorem muIndex_trivial : Net.trivial.muIndex = 1 :=
  (Net.trivial.muIndex_eq ScalarBimodule.standard).trans
    ((congrArg₂ minimalIndex (algebra_line_eq _) (algebra_line_eq _)).trans
        (minimalIndex_self (H := ℂ) isFactor_allOperators))

variable (ι : Type) [DecidableEq ι]

/-- The functions on a finite set are a finite net. -/
theorem isFinite_constantNet [Finite ι] : (constantNet ι).IsFinite := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have := Fintype.ofFinite ι
  have hv : ∀ z, scalarValue (StarAlgHom.ofId ℂ scalarAlgebra.Elements z) = z :=
    AlgHomClass.commutes scalarValue
  refine ⟨n, fun _ => Net.trivial, fun _ => ⟨Net.isConformal_trivial, isIrreducible_trivial,
    muIndex_trivial.trans_ne ENNReal.one_ne_top⟩,
    fun i I => (StarAlgHom.ofId ℂ scalarAlgebra.Elements).comp (SubsetNet.value (e.symm i)),
    fun _ _ _ _ _ => rfl, fun I => ⟨fun x y h => isCoordinates_value.ext fun k => ?_, fun c => ?_⟩⟩
  · have h1 := congrArg scalarValue (congrFun h (e k))
    change scalarValue (StarAlgHom.ofId ℂ _ (SubsetNet.value (e.symm (e k)) x)) =
      scalarValue (StarAlgHom.ofId ℂ _ (SubsetNet.value (e.symm (e k)) y)) at h1
    rwa [hv, hv, e.symm_apply_apply] at h1
  · obtain ⟨x, hx⟩ := isCoordinates_value.exists_eq (fun k => scalarValue (c (e k)))
      (∑ k, ‖scalarValue (c (e k))‖) fun k =>
        Finset.single_le_sum (f := fun k => ‖scalarValue (c (e k))‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ k)
    exact ⟨x, funext fun i => isCoordinates_scalarValue.ext fun _ => (hv _).trans
      ((hx (e.symm i)).trans (congrArg (fun j => scalarValue (c j)) (e.apply_symm_apply i)))⟩

/-- A commutative finite net has finite-dimensional algebras. -/
theorem finiteDimensional_of_isFinite {C : Net} (h : C.IsFinite) (I : Interval)
    (hc : ∀ x y : (C.alg I).Elements, x * y = y * x) : FiniteDimensional ℂ (C.alg I).Elements := by
  obtain ⟨n, A, hA, π, -, hb⟩ := h
  have hs : ∀ i, Function.Surjective (algebraMap ℂ ((A i).alg I).Elements) := fun i y => by
    have hπ : ∀ y : ((A i).alg I).Elements, ∃ x, π i I x = y := fun y => by
      obtain ⟨x, hx⟩ := (hb I).2 (Function.update (fun _ => 1) i y)
      exact ⟨x, by simpa using congrFun hx i⟩
    obtain ⟨x, rfl⟩ := hπ y
    have hy : (π i I x).1 ∈ ((A i).alg I).alg.commutant := mem_commutant_iff.2 fun z hz => by
      obtain ⟨x', hx'⟩ := hπ ⟨z, hz⟩
      have h := congrArg (π i I) (hc x' x)
      rw [map_mul, map_mul, hx'] at h
      exact congrArg Subtype.val h
    obtain ⟨z, hz⟩ := ((hA i).2.1 I).inter_commutant.subset ⟨(π i I x).2, hy⟩
    exact ⟨z, Subtype.ext hz⟩
  have : ∀ i, FiniteDimensional ℂ ((A i).alg I).Elements := fun i =>
    Module.Finite.of_surjective (Algebra.linearMap ℂ _) (hs i)
  exact FiniteDimensional.of_injective (LinearMap.pi fun i => (π i I).toAlgHom.toLinearMap) (hb I).1

/-- **The functions on a set are a finite net exactly when the set is finite.** -/
theorem isFinite_constantNet_iff : (constantNet ι).IsFinite ↔ Finite ι := by
  refine ⟨fun h => ?_, fun _ => isFinite_constantNet ι⟩
  by_contra hι
  have := not_finite_iff_infinite.1 hι
  exact DiagonalOperators.not_finiteDimensional_diagonal (ι := ι)
    (finiteDimensional_of_isFinite h ⟨0, 1, one_pos⟩ isCoordinates_value.comm)

end FurtherNotions.ConformalNets
