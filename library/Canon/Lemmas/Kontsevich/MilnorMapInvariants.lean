/-
The Milnor map of a string link and its Milnor invariants.
-/
import Canon.GroupTheory.FreeGroup.MilnorMap
import Canon.Lemmas.GroupTheory.LieClass
import Canon.Lemmas.Kontsevich.Milnor.TreeLevelCompare
import Canon.Lemmas.Kontsevich.MilnorFiniteType.IsotopyInvariance

/-!
# The Milnor map and the Milnor invariants

The first value `μ_k` of the Milnor map on a string link is an element of `H ⊗ L_k(H)`.  Read as an
element of `H ⊗ H^{⊗ k}` it is the tensor of the Milnor invariants of length `k + 1`.

* `TangleB.IsStringLink.lTensor_toFreeAlgebra_milnorMap`
-/

open FreeLieAlgebra GradedCompletion
open scoped TensorProduct

namespace TangleB.IsStringLink

variable {K : Type*} [Field K] [CharZero K] {m : ℕ} {p : Fin m → ℝ} {T : TangleB m 0}

attribute [local instance] LieRing.ofAssociativeRing in
/-- **The Milnor map is made of the Milnor invariants.**  If the zero-framed longitudes of a string
link lie in `F_k`, its value of the Milnor map is the sum of the tensors
`μ(i₁ ⋯ i_k j) a_j ⊗ X_{i₁} ⋯ X_{i_k}`, where `μ` are the Milnor invariants of length `k + 1`. -/
theorem lTensor_toFreeAlgebra_milnorMap (hT : T.IsStringLink p) {k : ℕ} (hk : 1 ≤ k)
    {w : Fin m → FreeGroup (Fin m)} (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hwk : ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k - 1))
    {μ : (Fin k → Fin m) → Fin m → ℤ}
    (hμ : ∀ i j, hT.IsMilnorInvariant (List.ofFn i) j (μ i j)) :
    LinearMap.lTensor (Fin m →₀ K)
        (toFreeAlgebra K (Fin m) : FreeLieAlgebra K (Fin m) →ₗ[K] FreeAlgebra K (Fin m))
        (FreeGroup.milnorMap K k w) =
      ∑ j, ∑ i : Fin k → Fin m, (μ i j : K) •
        (Finsupp.single j (1 : K) ⊗ₜ[K] (List.ofFn fun l => FreeAlgebra.ι K (i l)).prod) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [FreeGroup.milnorMap, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (FreeGroup.leadsIn_lieClass (K := K) n (hwk j)).2.2
  rw [map_sub, component_one, if_neg (Nat.succ_ne_zero n), sub_zero] at h
  rw [LinearMap.lTensor_tmul]
  refine (congrArg (Finsupp.single j (1 : K) ⊗ₜ[K] ·) (h.trans (FreeAlgebra.eq_sum_repr_ofFn
    (component_mem _ _)))).trans ?_
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := ((hw j).isMilnorInvariant_wordCoeff (I := List.ofFn i) (by simp) (by simp)).eq (hμ i j)
  have hb : FreeAlgebra.basisFreeMonoid K (Fin m) (FreeMonoid.ofList (List.ofFn i)) =
      (List.ofFn fun l => FreeAlgebra.ι K (i l)).prod := by
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList,
      List.map_ofFn]
    rfl
  rw [TensorProduct.tmul_smul, hb, ← hc, ← FreeGroup.wordCoeffL_magnus_intCast,
    FreeAlgebra.wordCoeffL_apply_of_length (w := FreeMonoid.ofList (List.ofFn i))
      List.length_ofFn]

end TangleB.IsStringLink
