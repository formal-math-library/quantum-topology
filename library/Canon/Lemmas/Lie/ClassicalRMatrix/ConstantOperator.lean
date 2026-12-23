import Canon.Lemmas.Lie.ClassicalRMatrix.CartanForm
import Canon.Lemmas.Lie.ClassicalRMatrix.Iterates
import Canon.Lemmas.Lie.ClassicalRMatrix.TripleOperator

/-!
# The operator of a constant r-matrix

For a multiple of the Killing form the operator of the r-matrix of a triple, adapted root vectors
and a compatible Cartan part is the operator of the triple, and the symmetric part of the
r-matrix is the Casimir tensor.

## Main results

* `LieAlgebra.BelavinDrinfeld.casimirTensor_eq_rootVectors`: the Casimir tensor in root vectors.
* `LieAlgebra.BelavinDrinfeld.isTripleOperator_constantRMatrix`: the operator of the r-matrix.
* `LieAlgebra.BelavinDrinfeld.constantRMatrix_add_comm`: its symmetric part.
-/

noncomputable section

open Module LieModule TensorProduct
open LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeldTriple

namespace LieAlgebra.BelavinDrinfeld

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra] [IsTriangularizable K H g]
  {base : (rootSystem H).Base} {B : LinearMap.BilinForm K g} {c : K}
  {e : Dual K H → g}

/-- Normalised root vectors are nonzero root vectors. -/
theorem IsNormalisedRootVectors.mem_and_ne_zero (he : IsNormalisedRootVectors B H e) (k : H.root) :
    e ((rootSystem H).root k) ∈ rootSpace H k.1 ∧ e ((rootSystem H).root k) ≠ 0 :=
  ⟨(he k).1, fun h ↦ zero_ne_one (α := K) (by
    have := (he k).2
    rwa [h, map_zero, LinearMap.zero_apply] at this)⟩

open Classical in
/-- The products of normalised root vectors. -/
theorem IsNormalisedRootVectors.form_apply (hB : ∀ x y, B x y = c * killingForm K g x y)
    (he : IsNormalisedRootVectors B H e) (i j : H.root) :
    B (e ((rootSystem H).root i)) (e ((rootSystem H).root j)) =
      if (rootSystem H).root i = -(rootSystem H).root j then 1 else 0 := by
  split_ifs with h
  · rw [h, hB, LieModule.traceForm_comm, ← hB]
    exact (he j).2
  · rw [hB, killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K g H (he i).1 (he j).1
      (fun h0 ↦ h (DFunLike.coe_injective (eq_neg_of_add_eq_zero_left h0))), mul_zero]

open Classical in
/-- The products with the vector of an opposite root. -/
theorem IsNormalisedRootVectors.form_neg_apply (hB : ∀ x y, B x y = c * killingForm K g x y)
    (he : IsNormalisedRootVectors B H e) (i j : H.root) :
    B (e (-(rootSystem H).root i)) (e ((rootSystem H).root j)) = if i = j then 1 else 0 := by
  let := (rootSystem H).indexNeg
  rw [← root_neg, he.form_apply hB]
  refine if_congr ?_ rfl rfl
  rw [root_neg, neg_inj, EmbeddingLike.apply_eq_iff_eq]

/-- Root vectors are orthogonal to the Cartan subalgebra. -/
theorem IsNormalisedRootVectors.form_cartan (hB : ∀ x y, B x y = c * killingForm K g x y)
    (he : IsNormalisedRootVectors B H e) (i : H.root) {x : g} (hx : x ∈ H) :
    B (e ((rootSystem H).root i)) x = 0 ∧ B x (e ((rootSystem H).root i)) = 0 := by
  have h : killingForm K g (e ((rootSystem H).root i)) x = 0 := by
    refine killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K g H (he i).1
      (β := (0 : H → K)) (by rw [rootSpace_zero_eq]; exact hx) ?_
    rw [add_zero]
    exact fun h0 ↦ (rootSystem H).ne_zero i (DFunLike.coe_injective h0)
  exact ⟨by rw [hB, h, mul_zero], by rw [hB, LieModule.traceForm_comm, h, mul_zero]⟩

omit [CharZero K] [IsKilling K g] [H.IsCartanSubalgebra] [IsTriangularizable K H g]
  [FiniteDimensional K g] in
/-- The operator of a Cartan tensor on the Cartan subalgebra. -/
theorem tensorOperator_map_incl_apply (t : H ⊗[K] H) (x : H) :
    B.tensorOperator (TensorProduct.map (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g) t) x =
      (LinearMap.BilinForm.tensorOperator
        (B.compl₁₂ (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g)) t x : g) := by
  induction t with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp [map_add, hs, ht]

omit [CharZero K] [IsKilling K g] [H.IsCartanSubalgebra] [IsTriangularizable K H g]
  [FiniteDimensional K g] in
/-- The operator of a Cartan tensor vanishes on the orthogonal of the Cartan subalgebra. -/
theorem tensorOperator_map_incl_eq_zero (t : H ⊗[K] H) {x : g} (hx : ∀ a ∈ H, B a x = 0) :
    B.tensorOperator (TensorProduct.map (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g) t) x = 0 := by
  induction t with
  | zero => simp
  | tmul a b => simp [hx (a : g) a.2]
  | add s t hs ht => simp [map_add, hs, ht]

open Classical in
/-- The Casimir tensor is the sum of its Cartan component and of the symmetrised products of
opposite normalised root vectors. -/
theorem casimirTensor_eq_rootVectors (base : (rootSystem H).Base) (hc : c ≠ 0)
    (hB : ∀ x y, B x y = c * killingForm K g x y) (he : IsNormalisedRootVectors B H e) :
    casimirTensor B =
      TensorProduct.map (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g) (cartanCasimir B H) +
        ∑ β : H.root, if base.IsPos β then
          e ((rootSystem H).root β) ⊗ₜ[K] e (-(rootSystem H).root β) +
            e (-(rootSystem H).root β) ⊗ₜ[K] e ((rootSystem H).root β)
          else 0 := by
  let := (rootSystem H).indexNeg
  obtain ⟨hnd, -, -⟩ := nondegenerate_of_eq_mul hc hB
  have hbij : Function.Bijective B := (B.toDual hnd).bijective
  refine (LinearMap.BilinForm.tensorOperator_bijective hbij).1 ?_
  rw [LinearMap.BilinForm.tensorOperator_casimirTensor hbij]
  refine linearMap_ext_rootVectors base he.mem_and_ne_zero (fun x hx ↦ ?_) fun k ↦ ?_
  · have h0 : ∀ β, B (e ((rootSystem H).root β)) x = 0 ∧ B (e (-(rootSystem H).root β)) x = 0 :=
      fun β ↦ ⟨(he.form_cartan hB β hx).1, by
        rw [← root_neg]; exact (he.form_cartan hB (-β) hx).1⟩
    rw [map_add, LinearMap.add_apply, tensorOperator_map_incl_apply _ ⟨x, hx⟩, cartanCasimir,
      LinearMap.BilinForm.tensorOperator_casimirTensor (bijective_restrict hc hB),
      map_sum, LinearMap.sum_apply]
    simp only [Module.End.one_apply]
    rw [Finset.sum_eq_zero fun β _ ↦ ?_, add_zero]
    split_ifs
    · simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.tensorOperator_tmul, (h0 β).1,
        (h0 β).2, zero_smul, add_zero]
    · simp only [map_zero, LinearMap.zero_apply]
  · rw [map_add, LinearMap.add_apply,
      tensorOperator_map_incl_eq_zero _ fun a ha ↦ (he.form_cartan hB k ha).2, zero_add,
      map_sum, LinearMap.sum_apply, Module.End.one_apply]
    have hterm : ∀ β : H.root, B.tensorOperator (if base.IsPos β then
        e ((rootSystem H).root β) ⊗ₜ[K] e (-(rootSystem H).root β) +
          e (-(rootSystem H).root β) ⊗ₜ[K] e ((rootSystem H).root β) else 0)
        (e ((rootSystem H).root k)) =
        (if base.IsPos β ∧ β = -k then e ((rootSystem H).root k) else 0) +
          (if base.IsPos β ∧ β = k then e ((rootSystem H).root k) else 0) := fun β ↦ by
      by_cases hp : base.IsPos β
      · rw [if_pos hp, map_add, LinearMap.add_apply, LinearMap.BilinForm.tensorOperator_tmul,
          LinearMap.BilinForm.tensorOperator_tmul, he.form_apply hB, he.form_neg_apply hB]
        congr 1
        · by_cases h : β = -k
          · subst h
            rw [if_pos (root_neg k), if_pos ⟨hp, rfl⟩, one_smul, root_neg, neg_neg]
          · rw [if_neg, if_neg (not_and_of_not_right _ h), zero_smul]
            rw [← root_neg k]
            exact fun h' ↦ h ((rootSystem H).root.injective h')
        · by_cases h : β = k
          · subst h
            rw [if_pos rfl, if_pos ⟨hp, rfl⟩, one_smul]
          · rw [if_neg h, if_neg (not_and_of_not_right _ h), zero_smul]
      · rw [if_neg hp, if_neg (fun h ↦ hp h.1), if_neg (fun h ↦ hp h.1), map_zero,
          LinearMap.zero_apply, add_zero]
    rw [Finset.sum_congr rfl fun β _ ↦ hterm β, Finset.sum_add_distrib]
    simp only [and_comm (a := base.IsPos _), ite_and, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    by_cases hk : base.IsPos k
    · rw [if_pos hk, if_neg fun h ↦ (RootPairing.Base.IsPos.neg_iff_not base k).mp h hk, zero_add]
    · rw [if_neg hk, if_pos ((RootPairing.Base.IsPos.neg_iff_not base k).mpr hk), add_zero]

variable {T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot base)} {r₀ : H ⊗[K] H}

open Classical in
/-- The r-matrix as a finite sum. -/
theorem constantRMatrix_eq_sum : constantRMatrix base T e r₀ =
    TensorProduct.map (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g) r₀ +
      ∑ β : H.root, (if base.IsPos β then
        e (-(rootSystem H).root β) ⊗ₜ[K] e ((rootSystem H).root β) else 0) +
      ∑ p ∈ T.iterates, (e (-(rootSystem H).root p.1) ⊗ₜ[K] e p.2.2 -
        e p.2.2 ⊗ₜ[K] e (-(rootSystem H).root p.1)) := by
  rw [constantRMatrix, finsum_mem_eq_finite_toFinset_sum _ T.finite_iterates]
  rfl

/-- The symmetric part of the r-matrix is the Casimir tensor. -/
theorem constantRMatrix_add_comm (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y)
    (he : IsNormalisedRootVectors B H e)
    (hr : r₀ + TensorProduct.comm K H H r₀ = cartanCasimir B H) :
    constantRMatrix base T e r₀ + TensorProduct.comm K g g (constantRMatrix base T e r₀) =
      casimirTensor B := by
  classical
  rw [casimirTensor_eq_rootVectors base hc hB he, constantRMatrix_eq_sum, ← hr]
  simp only [map_add, map_sum, TensorProduct.map_comm, apply_ite (TensorProduct.comm K g g),
    TensorProduct.comm_tmul, map_zero, map_sub, Finset.sum_sub_distrib]
  rw [show ∑ β : H.root, (if base.IsPos β then
      e ((rootSystem H).root β) ⊗ₜ[K] e (-(rootSystem H).root β) +
        e (-(rootSystem H).root β) ⊗ₜ[K] e ((rootSystem H).root β) else 0) =
    ∑ β : H.root, (if base.IsPos β then
      e ((rootSystem H).root β) ⊗ₜ[K] e (-(rootSystem H).root β) else 0) +
    ∑ β : H.root, (if base.IsPos β then
      e (-(rootSystem H).root β) ⊗ₜ[K] e ((rootSystem H).root β) else 0) by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> simp]
  abel

/-- The operator of the r-matrix maps the Cartan subalgebra as the operator of the Cartan part. -/
theorem tensorOperator_constantRMatrix_cartan (hB : ∀ x y, B x y = c * killingForm K g x y)
    (he : IsNormalisedRootVectors B H e)
    {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
      rootSubalgebra (simpleRoot base) T.target} (hθ : T.IsTransport θ) (x : H) :
    B.tensorOperator (constantRMatrix base T e r₀) x =
      (LinearMap.BilinForm.tensorOperator
        (B.compl₁₂ (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g)) r₀ x : g) := by
  classical
  let := (rootSystem H).indexNeg
  have h0 : ∀ β, B (e ((rootSystem H).root β)) x = 0 := fun β ↦ (he.form_cartan hB β x.2).1
  have h0' : ∀ β, B (e (-(rootSystem H).root β)) x = 0 := fun β ↦ by rw [← root_neg]; exact h0 _
  rw [constantRMatrix_eq_sum, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    tensorOperator_map_incl_apply, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  rw [Finset.sum_eq_zero fun β _ ↦ ?_, Finset.sum_eq_zero fun p hp ↦ ?_, add_zero, add_zero]
  · obtain ⟨j, hj, -⟩ := hθ.exists_root_pow (mem_iterates.mp hp).2.2
    simp only [← hj, map_sub, LinearMap.sub_apply, LinearMap.BilinForm.tensorOperator_tmul,
      h0' p.1, h0 j, zero_smul, sub_self]
  · split_ifs
    · simp only [LinearMap.BilinForm.tensorOperator_tmul, h0' β, zero_smul]
    · simp only [map_zero, LinearMap.zero_apply]

open Classical in
/-- The operator of the r-matrix on a root vector. -/
theorem tensorOperator_constantRMatrix_root (hB : ∀ x y, B x y = c * killingForm K g x y)
    (he : IsNormalisedRootVectors B H e)
    {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
      rootSubalgebra (simpleRoot base) T.target} (hθ : T.IsTransport θ) (k : H.root) :
    B.tensorOperator (constantRMatrix base T e r₀) (e ((rootSystem H).root k)) =
      (if base.IsPos k then e ((rootSystem H).root k) else 0) +
        ∑ p ∈ T.iterates with p.1 = k, e p.2.2 -
        ∑ p ∈ T.iterates with p.2.2 = -(rootSystem H).root k, e (-(rootSystem H).root p.1) := by
  let := (rootSystem H).indexNeg
  rw [constantRMatrix_eq_sum, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    tensorOperator_map_incl_eq_zero _ fun a ha ↦ (he.form_cartan hB k ha).2, zero_add,
    map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_filter,
    Finset.sum_filter, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single k]
    · split_ifs
      · simp only [LinearMap.BilinForm.tensorOperator_tmul, ← root_neg, he.form_apply hB,
          if_true, one_smul]
      · simp
    · intro β _ hβ
      split_ifs
      · simp only [LinearMap.BilinForm.tensorOperator_tmul, ← root_neg, he.form_apply hB]
        rw [if_neg, zero_smul]
        exact fun h ↦ hβ (neg_injective ((rootSystem H).root.injective h))
      · simp
    · simp
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨j, hj, -⟩ := hθ.exists_root_pow (mem_iterates.mp hp).2.2
    simp only [map_sub, LinearMap.sub_apply, LinearMap.BilinForm.tensorOperator_tmul, ← hj,
      ← root_neg, he.form_apply hB, EmbeddingLike.apply_eq_iff_eq, neg_inj, ite_smul, one_smul,
      zero_smul]

omit [CharZero K] [IsTriangularizable K H g] in
/-- The Cartan part is compatible exactly when the operator pairs related simple roots. -/
theorem restrict_tensorOperator_pair_iff (hc : c ≠ 0)
    (hB : ∀ x y, B x y = c * killingForm K g x y)
    (hr : r₀ + TensorProduct.comm K H H r₀ = cartanCasimir B H) (μ ν : Dual K H) :
    LinearMap.BilinForm.tensorOperator (B.compl₁₂ (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g)) r₀
        ((cartanEquivDual H).symm μ - (cartanEquivDual H).symm ν) = (cartanEquivDual H).symm μ ↔
      TensorProduct.lid K H (ν.rTensor H r₀) + TensorProduct.rid K H (μ.lTensor H r₀) = 0 := by
  rw [rid_lTensor_eq_lid_rTensor_comm, map_sub, ← smul_eq_zero_iff_right hc, smul_add,
    ← tensorOperator_restrict_symm hB, ← tensorOperator_restrict_symm hB,
    eq_sub_of_add_eq' hr, map_sub, LinearMap.sub_apply, cartanCasimir,
    LinearMap.BilinForm.tensorOperator_casimirTensor (bijective_restrict hc hB),
    Module.End.one_apply]
  have aux : ∀ a b m : H, a - b = m ↔ b + (m - a) = 0 := fun a b m ↦
    ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [← sub_eq_zero, ← neg_eq_zero, ← h]; abel⟩
  exact aux _ _ _

/-- The operator of the r-matrix of adapted root vectors and a compatible Cartan part is the
operator of the triple. -/
theorem isTripleOperator_constantRMatrix (hc : c ≠ 0)
    (hB : ∀ x y, B x y = c * killingForm K g x y) (he : IsNormalisedRootVectors B H e)
    {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
      rootSubalgebra (simpleRoot base) T.target} (hθ : T.IsTransport θ)
    (hr₀ : IsCompatibleCartanPart T r₀) :
    IsTripleOperator T e (B.tensorOperator (constantRMatrix base T e r₀)) := by
  classical
  let := (rootSystem H).indexNeg
  set F := B.tensorOperator (constantRMatrix base T e r₀) with hF
  have hroot := tensorOperator_constantRMatrix_root (r₀ := r₀) hB he hθ
  rw [← hF] at hroot
  -- a positive root is no negated iterate, and a negative one is no source of iterates
  have hpos : ∀ k, base.IsPos k → F (e ((rootSystem H).root k)) =
      e ((rootSystem H).root k) + ∑ p ∈ T.iterates with p.1 = k, e p.2.2 := fun k hk ↦ by
    have hempty : (T.iterates.filter fun p ↦ p.2.2 = -(rootSystem H).root k) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun p hp h ↦ ?_
      obtain ⟨hp1, -, hp3⟩ := mem_iterates.mp hp
      obtain ⟨j, hj, hpj⟩ := hθ.exists_root_pow hp3
      rw [← hj, ← root_neg] at h
      exact (RootPairing.Base.IsPos.neg_iff_not base k).mp
        ((rootSystem H).root.injective h ▸ hpj.mp hp1) hk
    rw [hroot, if_pos hk, hempty, Finset.sum_empty, sub_zero]
  have hneg : ∀ k, ¬ base.IsPos k → F (e ((rootSystem H).root k)) =
      -∑ p ∈ T.iterates with p.2.2 = -(rootSystem H).root k,
        e (-(rootSystem H).root p.1) := fun k hk ↦ by
    have hempty : (T.iterates.filter fun p ↦ p.1 = k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p hp h ↦ hk (h ▸ (mem_iterates.mp hp).1)
    rw [hroot, if_neg hk, hempty, Finset.sum_empty, add_zero, zero_sub]
  refine ⟨fun x hx ↦ ?_, fun k y h ↦ ?_, fun k hk hout ↦ ?_, fun k hk hout ↦ ?_, fun γ ↦ ?_⟩
  · have := tensorOperator_constantRMatrix_cartan (r₀ := r₀) hB he hθ ⟨x, hx⟩
    rw [hF, this]
    exact SetLike.coe_mem _
  · obtain ⟨j, rfl, hkj⟩ := hθ.exists_root h
    refine ⟨e ((rootSystem H).root k) - e ((rootSystem H).root j), ?_⟩
    suffices hsuff : F (e ((rootSystem H).root k) - e ((rootSystem H).root j)) =
        e ((rootSystem H).root k) from ⟨hsuff, by rw [hsuff]; abel⟩
    by_cases hk : base.IsPos k
    · have hj := hkj.mp hk
      rw [map_sub, hpos k hk, hpos j hj, sum_iterates_source hk hj h]
      abel
    · have hj : ¬ base.IsPos j := fun hj ↦ hk (hkj.mpr hj)
      have hneg' : T.Maps ((rootSystem H).root (-k)) ((rootSystem H).root (-j)) := by
        rw [root_neg, root_neg]; exact T.maps_neg h
      rw [map_sub, hneg k hk, hneg j hj, ← root_neg j, sum_iterates_target
        ((RootPairing.Base.IsPos.neg_iff_not base k).mpr hk) hneg'
        (fun i ↦ e (-(rootSystem H).root i)), root_neg, neg_neg]
      abel
  · refine ⟨e ((rootSystem H).root k), ?_⟩
    rw [hpos k hk, iterates_source_eq_empty hout, Finset.sum_empty, add_zero]
    exact ⟨rfl, sub_self _⟩
  · refine ⟨-e ((rootSystem H).root k), ?_⟩
    rw [map_neg, hneg k hk, iterates_target_eq_empty fun x hx ↦ hout (-x) ?_, Finset.sum_empty,
      neg_zero]
    · simp
    · simpa using T.maps_neg hx
  · refine ⟨(((cartanEquivDual H).symm (simpleRoot base γ) -
      (cartanEquivDual H).symm (simpleRoot base (T.map γ)) : H) : g), ?_⟩
    rw [hF, tensorOperator_constantRMatrix_cartan hB he hθ,
      (restrict_tensorOperator_pair_iff hc hB hr₀.1 _ _).mpr (hr₀.2 γ)]
    refine ⟨rfl, ?_⟩
    push_cast
    abel

end LieAlgebra.BelavinDrinfeld
