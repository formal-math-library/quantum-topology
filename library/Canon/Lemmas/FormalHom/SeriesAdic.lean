import Canon.Lemmas.FormalHom.Sequence
import Canon.Hadic.FormalSeries
import Canon.Lemmas.Hadic.FormalSeries
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The module of formal series of vectors

For a module `V` over a commutative ring `k`, the module `V[[ℏ]] = FormalHom.Series V` over
`k⟦X⟧` is `X`-adically separated and complete, and it is torsion free when `k` is a domain and
`V` is torsion free.  The file also identifies the algebra of series of endomorphisms of `V`
with the algebra of endomorphisms of `V[[ℏ]]` over `k⟦X⟧`, and defines the tensor product of two
formal vectors.

## Main definitions and results

* `FormalHom.Series.exists_eq_X_pow_smul_iff`: a series is divisible by `Xⁿ` exactly when its
  first `n` coefficients vanish.
* `FormalHom.Series.isAdicComplete`, `FormalHom.Series.isTorsionFree`.
* `FormalHom.Series.endAlgEquiv`: the series of endomorphisms of `V` are the endomorphisms of
  `V[[ℏ]]`.
* `FormalHom.Series.tmul`: the tensor product of two formal vectors, bilinear over `k⟦X⟧`.
* `FormalHom.Series.endEquiv_rTensor_mul_lTensor_tmul`: `(a ⊗ 1)(1 ⊗ b)(v ⊗ w) = a v ⊗ b w`.
-/

open PowerSeries
open scoped TensorProduct

namespace FormalHom

namespace Series

variable {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The coefficients of `Xⁿ • y` are those of `y` moved up by `n` degrees. -/
theorem coeff_X_pow_smul (n : ℕ) (y : Series V) (j : ℕ) :
    (((X : k⟦X⟧) ^ n) • y).coeff j = if n ≤ j then y.coeff (j - n) else 0 := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, coeff_X_smul]
    rcases j with _ | j
    · simp
    · rw [shift_succ, ih]
      simp

/-- The coefficients of a finite sum of formal series of vectors. -/
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Series V) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, Pi.add_apply, ih]

/-- A formal series of vectors is divisible by `Xⁿ` exactly when its first `n` coefficients
vanish. -/
theorem exists_eq_X_pow_smul_iff (v : Series V) (n : ℕ) :
    (∃ y : Series V, v = ((X : k⟦X⟧) ^ n) • y) ↔ ∀ j < n, v.coeff j = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ j hj
    rw [coeff_X_pow_smul, if_neg (by omega)]
  · intro h
    refine ⟨mk fun j => v.coeff (j + n), Series.ext (funext fun j => ?_)⟩
    rw [coeff_X_pow_smul, coeff_mk]
    split_ifs with hj
    · rw [Nat.sub_add_cancel hj]
    · exact h j (by omega)

/-- A formal series of vectors is divisible by `X` exactly when its constant term vanishes. -/
theorem exists_eq_X_smul_iff (v : Series V) :
    (∃ y : Series V, v = (X : k⟦X⟧) • y) ↔ v.coeff 0 = 0 := by
  have h := exists_eq_X_pow_smul_iff (k := k) v 1
  rw [pow_one] at h
  rw [h]
  exact ⟨fun h => h 0 Nat.zero_lt_one, fun h j hj => by rwa [Nat.lt_one_iff.1 hj]⟩

/-- The module `V[[ℏ]]` is `X`-adically separated and complete. -/
instance isAdicComplete : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Series V) where
  toIsHausdorff := (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).2 fun x hx =>
    Series.ext (funext fun m =>
      (exists_eq_X_pow_smul_iff x (m + 1)).1 (hx (m + 1)) m (Nat.lt_succ_self m))
  toIsPrecomplete := (Hadic.isPrecomplete_span_iff (X : k⟦X⟧)).2 fun b => by
    refine ⟨mk fun m => ∑ i ∈ Finset.range (m + 1), (b i).coeff (m - i), fun n => ?_⟩
    refine (exists_eq_X_pow_smul_iff _ n).2 fun j hj => ?_
    rw [coeff_sub, Pi.sub_apply, coeff_mk, coeff_sum, sub_eq_zero]
    have hsub : Finset.range (j + 1) ⊆ Finset.range n := Finset.range_subset_range.2 (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [coeff_X_pow_smul, if_pos (by have := Finset.mem_range.1 hi; omega)]
    · intro i _ hi
      rw [coeff_X_pow_smul, if_neg fun h => hi (Finset.mem_range.2 (by omega))]

/-- Over a domain `k`, the module `V[[ℏ]]` of a torsion free module `V` is torsion free over
`k⟦X⟧`. -/
instance isTorsionFree [IsDomain k] [Module.IsTorsionFree k V] :
    Module.IsTorsionFree k⟦X⟧ (Series V) :=
  Module.IsTorsionFree.of_smul_eq_zero fun c v h =>
    (applySeries_scalar_eq_zero_iff c v.coeff).1 (by rw [← coeff_smul, h, coeff_zero])

/-- The constant term of `c • v` is the constant term of `c` times the constant term of `v`. -/
theorem coeff_zero_smul (c : k⟦X⟧) (v : Series V) :
    (c • v).coeff 0 = constantCoeff c • v.coeff 0 := by
  rw [coeff_smul_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    coeff_zero_eq_constantCoeff_apply]

/-- The constant term of the image of a formal vector under a series of endomorphisms is the
image of its constant term under the constant term of the series. -/
theorem coeff_zero_endEquiv (a : PowerSeries (Module.End k V)) (v : Series V) :
    (endEquiv a v).coeff 0 = constantCoeff a (v.coeff 0) := by
  rw [endEquiv_apply, coeff_ofHom, applySeries_zero, ofSeries_apply,
    coeff_zero_eq_constantCoeff_apply]

/-- The ring of formal series of endomorphisms of `V`, as an algebra over `k⟦X⟧`, is the algebra
of endomorphisms of the `k⟦X⟧`-module `V[[ℏ]]`. -/
noncomputable def endAlgEquiv :
    Hadic.FormalSeries (Module.End k V) ≃ₐ[k⟦X⟧] Module.End k⟦X⟧ (Series V) :=
  AlgEquiv.ofRingEquiv (f := Hadic.FormalSeries.toPowerSeries.trans endEquiv) fun r => by
    rw [RingEquiv.trans_apply, Hadic.FormalSeries.algebraMap_apply]
    exact endEquiv_map_algebraMap r

/-- The endomorphism of `V[[ℏ]]` of a formal series of endomorphisms is that of its power
series. -/
theorem endAlgEquiv_apply (a : Hadic.FormalSeries (Module.End k V)) :
    endAlgEquiv a = endEquiv (Hadic.FormalSeries.toPowerSeries a) := rfl

/-- The tensor product of two formal series of vectors: the coefficient of `ℏⁿ` is the sum of
the `vᵢ ⊗ wⱼ` with `i + j = n`. -/
noncomputable def tmul (k : Type*) [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (v : Series V) (w : Series W) : Series (V ⊗[k] W) :=
  mk fun n => ∑ p ∈ Finset.antidiagonal n, v.coeff p.1 ⊗ₜ[k] w.coeff p.2

/-- The coefficient of `ℏⁿ` in the tensor product of two formal series of vectors. -/
theorem coeff_tmul (v : Series V) (w : Series W) (n : ℕ) :
    (tmul k v w).coeff n = ∑ p ∈ Finset.antidiagonal n, v.coeff p.1 ⊗ₜ[k] w.coeff p.2 := rfl

/-- The tensor product with a formal vector `v` on the left is the `k⟦X⟧`-linear map of the
series of the linear maps `w ↦ vᵢ ⊗ w`. -/
theorem tmul_eq_ofHom_mk (v : Series V) (w : Series W) :
    tmul k v w = ofHom (fun i => TensorProduct.mk k V W (v.coeff i)) w :=
  rfl

/-- The tensor product with a formal vector `w` on the right is the `k⟦X⟧`-linear map of the
series of the linear maps `v ↦ v ⊗ wⱼ`. -/
theorem tmul_eq_ofHom_mk_flip (v : Series V) (w : Series W) :
    tmul k v w = ofHom (fun j => (TensorProduct.mk k V W).flip (w.coeff j)) v := by
  refine Series.ext (funext fun n => ?_)
  rw [coeff_tmul, coeff_ofHom, applySeries_apply, ← Finset.Nat.sum_antidiagonal_swap]
  rfl

/-- The tensor product of formal vectors is linear over `k⟦X⟧` in the first factor. -/
theorem smul_tmul (c : k⟦X⟧) (v : Series V) (w : Series W) :
    tmul k (c • v) w = c • tmul k v w := by
  rw [tmul_eq_ofHom_mk_flip, tmul_eq_ofHom_mk_flip, map_smul]

/-- The tensor product of formal vectors is linear over `k⟦X⟧` in the second factor. -/
theorem tmul_smul (c : k⟦X⟧) (v : Series V) (w : Series W) :
    tmul k v (c • w) = c • tmul k v w := by
  rw [tmul_eq_ofHom_mk, tmul_eq_ofHom_mk, map_smul]

/-- The tensor product of formal vectors is additive in the first factor. -/
theorem add_tmul (v v' : Series V) (w : Series W) :
    tmul k (v + v') w = tmul k v w + tmul k v' w := by
  rw [tmul_eq_ofHom_mk_flip, tmul_eq_ofHom_mk_flip, tmul_eq_ofHom_mk_flip, map_add]

/-- The tensor product of formal vectors is additive in the second factor. -/
theorem tmul_add (v : Series V) (w w' : Series W) :
    tmul k v (w + w') = tmul k v w + tmul k v w' := by
  rw [tmul_eq_ofHom_mk, tmul_eq_ofHom_mk, tmul_eq_ofHom_mk, map_add]

/-- A series of endomorphisms of `W` acting on the second factor of a tensor product of formal
vectors acts on the second vector. -/
theorem endEquiv_lTensor_tmul (b : PowerSeries (Module.End k W)) (v : Series V)
    (w : Series W) :
    endEquiv (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k W V) b) (tmul k v w) =
      tmul k v (endEquiv b w) := by
  rw [tmul_eq_ofHom_mk, tmul_eq_ofHom_mk, endEquiv_apply, endEquiv_apply, ← lTensor_ofSeries,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ofHom_comp, ← ofHom_comp]
  congr 2
  funext n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => LinearMap.ext fun x => ?_
  simp [lTensor]

/-- A series of endomorphisms of `V` acting on the first factor of a tensor product of formal
vectors acts on the first vector. -/
theorem endEquiv_rTensor_tmul (a : PowerSeries (Module.End k V)) (v : Series V)
    (w : Series W) :
    endEquiv (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V W) a) (tmul k v w) =
      tmul k (endEquiv a v) w := by
  rw [tmul_eq_ofHom_mk_flip, tmul_eq_ofHom_mk_flip, endEquiv_apply, endEquiv_apply,
    ← rTensor_ofSeries, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ofHom_comp,
    ← ofHom_comp]
  congr 2
  funext n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => LinearMap.ext fun x => ?_
  simp [rTensor]

/-- A series of endomorphisms of `V` acting on the first factor and a series of endomorphisms
of `W` acting on the second act on the tensor product of two formal vectors factor by factor. -/
theorem endEquiv_rTensor_mul_lTensor_tmul (a : PowerSeries (Module.End k V))
    (b : PowerSeries (Module.End k W)) (v : Series V) (w : Series W) :
    endEquiv (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V W) a *
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k W V) b) (tmul k v w) =
      tmul k (endEquiv a v) (endEquiv b w) := by
  rw [map_mul, Module.End.mul_apply, endEquiv_lTensor_tmul, endEquiv_rTensor_tmul]

end Series

end FormalHom
