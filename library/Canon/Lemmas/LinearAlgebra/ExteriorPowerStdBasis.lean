/-
Ordered wedges of the standard basis of `Rᵈ`, and coordinates on `⋀^p Rᵈ ⊗ M`.
-/
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Ordered wedges of the standard basis

For a commutative ring `R`, the exterior power `⋀^p Rᵈ` is free on the ordered wedges
`e_S = e_{i_1} ∧ ⋯ ∧ e_{i_p}`, one for each subset `S = {i_1 < ⋯ < i_p}` of `Fin d`. This file
names that basis, the resulting coordinates `⋀^p Rᵈ ⊗ M ≃ ⊕_{|S| = p} M`, and computes the
product of a basis vector `e_j` with an ordered wedge `e_S`, on either side:

* `e_j ∧ e_S = 0` and `e_S ∧ e_j = 0` for `j ∈ S`;
* `e_j ∧ e_S = (-1)^{#{i ∈ S | i < j}} e_{S ∪ {j}}` for `j ∉ S`;
* `e_S ∧ e_j = (-1)^{#{i ∈ S | j < i}} e_{S ∪ {j}}` for `j ∉ S`.

These are the signs of Koszul differentials.
-/

noncomputable section

open TensorProduct

universe u v

namespace exteriorPower

variable (R : Type u) [CommRing R] {d : ℕ}

/-- The basis of ordered wedges `e_S = e_{i_1} ∧ ⋯ ∧ e_{i_p}` of `⋀^p Rᵈ`, indexed by the
subsets `S = {i_1 < ⋯ < i_p}` of `Fin d` with `p` elements: Mathlib's basis of an exterior
power, built on the standard basis of `Rᵈ`. -/
def stdBasis (d p : ℕ) : Module.Basis (Set.powersetCard (Fin d) p) R (⋀[R]^p (Fin d → R)) :=
  (Pi.basisFun R (Fin d)).exteriorPower p

variable {R}

/-- In the exterior algebra, `e_S` is the product of the standard basis vectors over the
elements of `S` in increasing order. -/
theorem stdBasis_coe {p : ℕ} (S : Set.powersetCard (Fin d) p) :
    (stdBasis R d p S : ExteriorAlgebra R (Fin d → R)) =
      ((S.val.sort).map fun i => ExteriorAlgebra.ι R (Pi.single i (1 : R))).prod := by
  rw [stdBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe,
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, List.ofFn_eq_map,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, ← Finset.listMap_orderEmbOfFin_finRange S.val S.prop,
    List.map_map]
  simp only [Function.comp_def, Pi.basisFun_apply]

variable (R) in
/-- Coordinates on `⋀^p Rᵈ ⊗ M`: the linear equivalence with `⊕_{|S| = p} M` that reads off
the coefficients in the basis of ordered wedges. -/
def stdCoord (M : Type v) [AddCommGroup M] [Module R M] (d p : ℕ) :
    ⋀[R]^p (Fin d → R) ⊗[R] M ≃ₗ[R] (Set.powersetCard (Fin d) p →₀ M) :=
  (stdBasis R d p).repr.rTensor M ≪≫ₗ TensorProduct.finsuppScalarLeft R M _

section coordinates

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The coordinates of `e_S ⊗ x` are `x` in the spot `S` and `0` elsewhere. -/
theorem stdCoord_stdBasis_tmul {p : ℕ} (S : Set.powersetCard (Fin d) p) (x : M) :
    stdCoord R M d p (stdBasis R d p S ⊗ₜ x) = Finsupp.single S x := by
  ext T
  simp only [stdCoord, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
    Module.Basis.repr_self, TensorProduct.finsuppScalarLeft_apply_tmul_apply,
    Finsupp.single_apply]
  split_ifs <;> simp

/-- The element with coordinates `x` in the spot `S` and `0` elsewhere is `e_S ⊗ x`. -/
theorem stdCoord_symm_single {p : ℕ} (S : Set.powersetCard (Fin d) p) (x : M) :
    (stdCoord R M d p).symm (Finsupp.single S x) = stdBasis R d p S ⊗ₜ x := by
  rw [LinearEquiv.symm_apply_eq, stdCoord_stdBasis_tmul]

end coordinates

/-- The subset `S ∪ {j}` with `p + 1` elements, for `S` with `p` elements and `j ∉ S`. -/
def insertIdx {p : ℕ} (S : Set.powersetCard (Fin d) p) (j : Fin d) (hj : j ∉ S.val) :
    Set.powersetCard (Fin d) (p + 1) :=
  Set.powersetCard.ofCard (s := insert j S.val) (by rw [Finset.card_insert_of_notMem hj, S.prop])

/-- The set `S ∪ {j}` determines `j` among the elements outside `S`. -/
theorem insertIdx_injective {p : ℕ} (S : Set.powersetCard (Fin d) p) {j k : Fin d}
    (hj : j ∉ S.val) (hk : k ∉ S.val) (h : insertIdx S j hj = insertIdx S k hk) : j = k := by
  have hm : j ∈ (insertIdx S k hk).val := by
    rw [← h]
    exact Finset.mem_insert_self j S.val
  rcases Finset.mem_insert.mp hm with hm | hm
  · exact hm
  · exact absurd hm hj

/-- The sorted list of `S ∪ {j}`, for `j ∉ S`: the elements of `S` below `j`, then `j`, then
the elements of `S` above `j`. -/
theorem sort_insert (S : Finset (Fin d)) (j : Fin d) (hj : j ∉ S) :
    (insert j S).sort = S.sort.filter (· < j) ++ j :: S.sort.filter (j < ·) := by
  have hS := (Finset.sortedLT_sort S).pairwise
  refine (Finset.sortedLT_sort _).pairwise.eq_of_mem_iff ?_ fun a => ?_
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hS.filter _, ⟨fun a ha => ?_, hS.filter _⟩, fun a ha b hb => ?_⟩
    · simpa using (List.mem_filter.mp ha).2
    · simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons] at ha hb
      rcases hb with rfl | hb
      · exact ha.2
      · exact ha.2.trans hb.2
  · simp only [Finset.mem_sort, Finset.mem_insert, List.mem_append, List.mem_filter,
      List.mem_cons, decide_eq_true_eq]
    rcases lt_trichotomy a j with h | rfl | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp [hj]
    · simp [h, h.ne', not_lt_of_gt h]

/-- The sorted list of `S`, for `j ∉ S`: the elements of `S` below `j`, then those above. -/
theorem sort_split (S : Finset (Fin d)) (j : Fin d) (hj : j ∉ S) :
    S.sort = S.sort.filter (· < j) ++ S.sort.filter (j < ·) := by
  have hS := (Finset.sortedLT_sort S).pairwise
  refine hS.eq_of_mem_iff ?_ fun a => ?_
  · rw [List.pairwise_append]
    refine ⟨hS.filter _, hS.filter _, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact ha.2.trans hb.2
  · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    rcases lt_trichotomy a j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp only [lt_irrefl, and_false, or_false, iff_false, Finset.mem_sort]
      exact hj
    · simp [h, not_lt_of_gt h]

/-- The sorted list of `S` has `#{i ∈ S | i < j}` entries below `j`. -/
theorem length_filter_sort (S : Finset (Fin d)) (j : Fin d) :
    (S.sort.filter (· < j)).length = (S.filter (· < j)).card := by
  rw [Finset.card_def, Finset.filter_val, ← Finset.sort_eq S (· ≤ ·), Multiset.filter_coe,
    Multiset.coe_card]

/-- Moving `e_j` into an ordered product of basis vectors past its first `k` factors costs
`(-1)^k`. -/
theorem ι_mul_prod_append (j : Fin d) (l₁ l₂ : List (Fin d)) :
    ExteriorAlgebra.ι R (Pi.single j (1 : R)) *
        ((l₁ ++ l₂).map fun i => ExteriorAlgebra.ι R (Pi.single i (1 : R))).prod =
      (-1 : R) ^ l₁.length •
        ((l₁ ++ j :: l₂).map fun i => ExteriorAlgebra.ι R (Pi.single i (1 : R))).prod := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _),
      neg_mul, mul_assoc, ih, mul_smul_comm, pow_succ, mul_neg_one, neg_smul, ← neg_smul]

/-- A product of `n` vectors commutes with a vector up to the sign `(-1)^n`. -/
theorem prod_map_ι_mul_ι (v : Fin d → R) (l : List (Fin d → R)) :
    (l.map (ExteriorAlgebra.ι R)).prod * ExteriorAlgebra.ι R v =
      (-1 : R) ^ l.length • (ExteriorAlgebra.ι R v * (l.map (ExteriorAlgebra.ι R)).prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc,
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a v), neg_mul, mul_assoc,
      pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- For `j ∈ S`, the product `e_j ∧ e_S` vanishes. -/
theorem ι_mul_stdBasis_of_mem {p : ℕ} (S : Set.powersetCard (Fin d) p) (j : Fin d)
    (hj : j ∈ S.val) :
    ExteriorAlgebra.ι R (Pi.single j (1 : R)) *
      (stdBasis R d p S : ExteriorAlgebra R (Fin d → R)) = 0 := by
  obtain ⟨l₁, l₂, h⟩ := List.append_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hj)
  rw [stdBasis_coe, h]
  have := ι_mul_prod_append (R := R) j l₁ (j :: l₂)
  simp only [List.map_cons, List.map_append, List.prod_append, List.prod_cons] at this ⊢
  rw [this, ← mul_assoc (ExteriorAlgebra.ι R _), ExteriorAlgebra.ι_sq_zero, zero_mul,
    mul_zero, smul_zero]

/-- For `j ∉ S`, `e_j ∧ e_S = (-1)^{#{i ∈ S | i < j}} e_{S ∪ {j}}`. -/
theorem ι_mul_stdBasis_of_notMem {p : ℕ} (S : Set.powersetCard (Fin d) p) (j : Fin d)
    (hj : j ∉ S.val) :
    ExteriorAlgebra.ι R (Pi.single j (1 : R)) *
        (stdBasis R d p S : ExteriorAlgebra R (Fin d → R)) =
      (-1 : R) ^ (S.val.filter (· < j)).card •
        (stdBasis R d (p + 1) (insertIdx S j hj) : ExteriorAlgebra R (Fin d → R)) := by
  rw [stdBasis_coe, stdBasis_coe, ← length_filter_sort]
  change _ = _ • ((Finset.sort (insert j S.val)).map _).prod
  rw [sort_insert S.val j hj]
  conv_lhs => rw [sort_split S.val j hj]
  exact ι_mul_prod_append j _ _

/-- Multiplying `e_S` by `e_j` on the right differs from the left by the sign `(-1)^p`. -/
theorem stdBasis_mul_ι {p : ℕ} (S : Set.powersetCard (Fin d) p) (j : Fin d) :
    (stdBasis R d p S : ExteriorAlgebra R (Fin d → R)) *
        ExteriorAlgebra.ι R (Pi.single j (1 : R)) =
      (-1 : R) ^ p • (ExteriorAlgebra.ι R (Pi.single j (1 : R)) *
        (stdBasis R d p S : ExteriorAlgebra R (Fin d → R))) := by
  have h := prod_map_ι_mul_ι (Pi.single j (1 : R)) ((S.val.sort).map fun i => Pi.single i (1 : R))
  rw [List.map_map, List.length_map, Finset.length_sort, S.prop] at h
  rw [stdBasis_coe]
  exact h

/-- For `j ∈ S`, the product `e_S ∧ e_j` vanishes. -/
theorem stdBasis_mul_ι_of_mem {p : ℕ} (S : Set.powersetCard (Fin d) p) (j : Fin d)
    (hj : j ∈ S.val) :
    (stdBasis R d p S : ExteriorAlgebra R (Fin d → R)) *
      ExteriorAlgebra.ι R (Pi.single j (1 : R)) = 0 := by
  rw [stdBasis_mul_ι, ι_mul_stdBasis_of_mem S j hj, smul_zero]

/-- For `j ∉ S`, `e_S ∧ e_j = (-1)^p (-1)^{#{i ∈ S | i < j}} e_{S ∪ {j}}`; the two signs
together are `(-1)^{#{i ∈ S | j < i}}`. -/
theorem stdBasis_mul_ι_of_notMem {p : ℕ} (S : Set.powersetCard (Fin d) p) (j : Fin d)
    (hj : j ∉ S.val) :
    (stdBasis R d p S : ExteriorAlgebra R (Fin d → R)) *
        ExteriorAlgebra.ι R (Pi.single j (1 : R)) =
      (-1 : R) ^ p • (-1 : R) ^ (S.val.filter (· < j)).card •
        (stdBasis R d (p + 1) (insertIdx S j hj) : ExteriorAlgebra R (Fin d → R)) := by
  rw [stdBasis_mul_ι, ι_mul_stdBasis_of_notMem S j hj]

/-- Left multiplication by `e_j`, as a map `⋀^p Rᵈ → ⋀^(p+1) Rᵈ`, kills `e_S` for `j ∈ S`. -/
theorem restrict_mulLeft_stdBasis_of_mem {p : ℕ} (S : Set.powersetCard (Fin d) p) (j : Fin d)
    (hj : j ∈ S.val)
    (h : ∀ x ∈ ⋀[R]^p (Fin d → R),
      LinearMap.mulLeft R (ExteriorAlgebra.ι R (Pi.single j 1 : Fin d → R)) x ∈
        ⋀[R]^(p + 1) (Fin d → R)) :
    (LinearMap.mulLeft R (ExteriorAlgebra.ι R (Pi.single j 1 : Fin d → R))).restrict h
      (stdBasis R d p S) = 0 :=
  Subtype.ext (ι_mul_stdBasis_of_mem S j hj)

/-- Left multiplication by `e_j`, as a map `⋀^p Rᵈ → ⋀^(p+1) Rᵈ`, sends `e_S` to
`(-1)^{#{i ∈ S | i < j}} e_{S ∪ {j}}` for `j ∉ S`. -/
theorem restrict_mulLeft_stdBasis_of_notMem {p : ℕ} (S : Set.powersetCard (Fin d) p)
    (j : Fin d) (hj : j ∉ S.val)
    (h : ∀ x ∈ ⋀[R]^p (Fin d → R),
      LinearMap.mulLeft R (ExteriorAlgebra.ι R (Pi.single j 1 : Fin d → R)) x ∈
        ⋀[R]^(p + 1) (Fin d → R)) :
    (LinearMap.mulLeft R (ExteriorAlgebra.ι R (Pi.single j 1 : Fin d → R))).restrict h
        (stdBasis R d p S) =
      (-1 : R) ^ (S.val.filter (· < j)).card • stdBasis R d (p + 1) (insertIdx S j hj) :=
  Subtype.ext (by
    rw [Submodule.coe_smul]
    exact ι_mul_stdBasis_of_notMem S j hj)

/-- Right multiplication by `e_j`, as a map `⋀^p Rᵈ → ⋀^(p+1) Rᵈ`, kills `e_S` for
`j ∈ S`. -/
theorem restrict_mulRight_stdBasis_of_mem {p : ℕ} (S : Set.powersetCard (Fin d) p)
    (j : Fin d) (hj : j ∈ S.val)
    (h : ∀ x ∈ ⋀[R]^p (Fin d → R),
      LinearMap.mulRight R (ExteriorAlgebra.ι R (Pi.single j 1 : Fin d → R)) x ∈
        ⋀[R]^(p + 1) (Fin d → R)) :
    (LinearMap.mulRight R (ExteriorAlgebra.ι R (Pi.single j 1 : Fin d → R))).restrict h
      (stdBasis R d p S) = 0 :=
  Subtype.ext (stdBasis_mul_ι_of_mem S j hj)

/-- Right multiplication by `e_j`, as a map `⋀^p Rᵈ → ⋀^(p+1) Rᵈ`, sends `e_S` to
`(-1)^p (-1)^{#{i ∈ S | i < j}} e_{S ∪ {j}}` for `j ∉ S`. -/
theorem restrict_mulRight_stdBasis_of_notMem {p : ℕ} (S : Set.powersetCard (Fin d) p)
    (j : Fin d) (hj : j ∉ S.val)
    (h : ∀ x ∈ ⋀[R]^p (Fin d → R),
      LinearMap.mulRight R (ExteriorAlgebra.ι R (Pi.single j 1 : Fin d → R)) x ∈
        ⋀[R]^(p + 1) (Fin d → R)) :
    (LinearMap.mulRight R (ExteriorAlgebra.ι R (Pi.single j 1 : Fin d → R))).restrict h
        (stdBasis R d p S) =
      (-1 : R) ^ p • (-1 : R) ^ (S.val.filter (· < j)).card •
        stdBasis R d (p + 1) (insertIdx S j hj) :=
  Subtype.ext (by
    rw [Submodule.coe_smul, Submodule.coe_smul]
    exact stdBasis_mul_ι_of_notMem S j hj)

end exteriorPower
