/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Exterior
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.GradedBasis
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.SemiInvariant

/-!
# Eigenvalues of the Casimir operator on twisted images of the exterior algebra

The exterior algebra of a semisimple Lie algebra is spanned by the products of distinct members of a
basis of weight vectors.  A twisted map that kills the ideal of the positive root vectors takes such
a product to a vector whose weight is that of the character minus a sum of distinct positive roots.
So the eigenvalues of the Casimir operator on its image are at most the value at the character.

## Main results

* `exists_nonneg_of_isTwisted_exterior`, `exists_pos_of_isTwisted_exterior`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

section Monomial

variable {K L I : Type*} [Field K] [LieRing L] [LieAlgebra K L] (v : I → L)

/-- The product of members of a family in the exterior algebra. -/
def exteriorMonomial (l : List I) : ExteriorAlgebra K L :=
  (l.map fun i => ExteriorAlgebra.ι K (v i)).prod

theorem exteriorMonomial_cons (i : I) (l : List I) :
    exteriorMonomial (K := K) v (i :: l) = ExteriorAlgebra.ι K (v i) * exteriorMonomial v l := by
  rw [exteriorMonomial, List.map_cons, List.prod_cons, exteriorMonomial]

variable {v}

/-- Every factor of a product can be moved to the front. -/
theorem exists_exteriorMonomial_eq {i : I} {l : List I} (h : i ∈ l) :
    ∃ w, exteriorMonomial (K := K) v l = ExteriorAlgebra.ι K (v i) * w := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons j l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, exteriorMonomial_cons v _ l⟩
    · obtain ⟨w, hw⟩ := ih h
      refine ⟨-(ExteriorAlgebra.ι K (v j) * w), ?_⟩
      rw [exteriorMonomial_cons, hw, mul_neg, ← mul_assoc, ← mul_assoc, eq_neg_iff_add_eq_zero,
        ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]

/-- A product with a repeated factor vanishes. -/
theorem exteriorMonomial_eq_zero {l : List I} (h : ¬l.Nodup) :
    exteriorMonomial (K := K) v l = 0 := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons j l ih =>
    rw [exteriorMonomial_cons]
    by_cases hj : j ∈ l
    · obtain ⟨w, hw⟩ := exists_exteriorMonomial_eq (K := K) (v := v) hj
      rw [hw, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    · rw [ih fun hl => h (List.nodup_cons.2 ⟨hj, hl⟩), mul_zero]

/-- The products with a vector are combinations of nonempty products. -/
theorem ι_mul_mem_span (hv : Submodule.span K (Set.range v) = ⊤) (a : L) {w : ExteriorAlgebra K L}
    (hw : w ∈ Submodule.span K (Set.range (exteriorMonomial (K := K) v))) :
    ExteriorAlgebra.ι K a * w ∈ Submodule.span K (exteriorMonomial v '' {l | l ≠ []}) := by
  have h := Submodule.apply_mem_map₂
    ((LinearMap.mul K (ExteriorAlgebra K L)) ∘ₗ ExteriorAlgebra.ι K)
    (hv ▸ Submodule.mem_top : a ∈ Submodule.span K (Set.range v)) hw
  rw [Submodule.map₂_span_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
  exact ⟨i :: l, List.cons_ne_nil i l, exteriorMonomial_cons v i l⟩

/-- The products of members of a spanning family span. -/
theorem span_exteriorMonomial (hv : Submodule.span K (Set.range v) = ⊤) :
    Submodule.span K (Set.range (exteriorMonomial (K := K) v)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun w => ?_
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)
  | add w w' hw hw' => exact add_mem hw hw'
  | ι_mul w a hw => exact Submodule.span_mono (Set.image_subset_range _ _) (ι_mul_mem_span hv a hw)

end Monomial

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

section Weight

/-- The products of weight vectors are weight vectors. -/
theorem exteriorAction_exteriorMonomial (h : H) (l : List (Fin (finrank K H) ⊕ H.root)) :
    exteriorAction (h : L) (exteriorMonomial (K := K) (casimirFamily H) l) =
      (l.map casimirWeight).sum h • exteriorMonomial (casimirFamily H) l := by
  induction l with
  | nil => exact (exteriorAction_one _).trans (zero_smul K _).symm
  | cons i l ih =>
    rw [exteriorMonomial_cons, exteriorAction_ι_mul, ih, lie_casimirFamily, map_smul,
      smul_mul_assoc, mul_smul_comm, ← add_smul, List.map_cons, List.sum_cons, LinearMap.add_apply]

open scoped Classical in
/-- The weight of a product of distinct weight vectors. -/
theorem sum_map_casimirWeight {l : List (Fin (finrank K H) ⊕ H.root)} (hl : l.Nodup) :
    (l.map casimirWeight).sum = -∑ α : H.root with
      Sum.inr ((rootSystem H).reflectionPerm α α) ∈ l, (rootSystem H).root α := by
  let := (rootSystem H).indexNeg
  have h : l.toFinset = Finset.univ.filter (· ∈ l) := by ext; simp
  rw [← List.sum_toFinset _ hl, h, Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter,
    ← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.neg H.root)]
  refine (add_eq_right.2 (Finset.sum_eq_zero fun k _ => ite_self _)).trans
    (Finset.sum_congr rfl fun α _ => ?_)
  rw [apply_ite Neg.neg, neg_zero]
  refine if_congr Iff.rfl ?_ rfl
  exact ((rootSystem H).root_reflectionPerm α α).trans (RootPairing.reflection_apply_self _ α)

theorem positiveVectors_subset_parabolic {b : (rootSystem H).Base} {θ : H}
    (hθ : ∀ α : H.root, b.IsPos α → ∃ n : ℕ, (rootSystem H).root α θ = n) :
    positiveVectors b ⊆ parabolic (K := K) (θ : L) := by
  rintro x ⟨α, hα, hx⟩
  exact mem_parabolic_of_mem_rootSpace (hθ α hα) hx

end Weight

theorem span_casimirFamily : Submodule.span K (Set.range (casimirFamily H)) = ⊤ :=
  Submodule.eq_top_iff'.2 fun y => sum_killingForm_smul_casimirFamily (H := H) y ▸
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable {b : (rootSystem H).Base} {κ : Dual K H} {θ : H}
  {A : Type*} [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A]

/-- The eigenvalue of the Casimir operator on the image of a stable part of the exterior algebra is
the value at the weight of a product whose image does not vanish. -/
theorem exists_of_isTwisted_exterior (hκ : IsDominantWeight H b κ) (hA : IsLocallyFinite b θ A)
    (hθ : ∀ α : H.root, b.IsPos α → ∃ n : ℕ, (rootSystem H).root α θ = n)
    {φ : ExteriorAlgebra K L →ₗ[K] A} (hφ : IsTwisted θ κ (fun z => exteriorAction z) φ)
    (hx : ∀ x ∈ positiveVectors b, ∀ w, φ (ExteriorAlgebra.ι K x * w) = 0)
    {S : Set (List (Fin (finrank K H) ⊕ H.root))}
    (hS : ∀ x ∈ positiveVectors b,
      ∀ w ∈ Submodule.span K (exteriorMonomial (K := K) (casimirFamily H) '' S),
        exteriorAction x w ∈ Submodule.span K (exteriorMonomial (casimirFamily H) '' S)) {c : K}
    (hc : LinearMap.range φ ≤ (casimirEnd H A).maxGenEigenspace c) {w : ExteriorAlgebra K L}
    (hw : w ∈ Submodule.span K (exteriorMonomial (casimirFamily H) '' S)) (h0 : φ w ≠ 0) :
    ∃ l ∈ S, φ (exteriorMonomial (casimirFamily H) l) ≠ 0 ∧
      ∃ q : ℚ, 0 ≤ q ∧ c = casimirValue b κ - q ∧
        ((∃ α : H.root, Sum.inr ((rootSystem H).reflectionPerm α α) ∈ l ∧ κ (coroot α.1) ≠ 0) →
          0 < q) := by
  classical
  set Y := Submodule.span K (exteriorMonomial (K := K) (casimirFamily H) '' S)
  have hX : ∀ x ∈ positiveVectors b, ∀ a ∈ Y.map φ, ⁅x, a⁆ ∈ Y.map φ := by
    rintro x hx _ ⟨w, hw, rfl⟩
    rw [hφ x (positiveVectors_subset_parabolic hθ hx)]
    exact add_mem (Submodule.mem_map_of_mem (hS x hx w hw))
      (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hw))
  have hX0 : Y.map φ ≠ ⊥ :=
    fun h => h0 ((Submodule.eq_bot_iff _).1 h _ (Submodule.mem_map_of_mem hw))
  obtain ⟨μ, ⟨l, hl, hl0, rfl⟩, rfl, -⟩ := exists_primitive hA hX
    (W := {μ | ∃ l ∈ S, φ (exteriorMonomial (casimirFamily H) l) ≠ 0 ∧
      μ = κ + (l.map casimirWeight).sum}) (by
    rw [Submodule.map_span_le]
    rintro _ ⟨l, hl, rfl⟩
    by_cases hl0 : φ (exteriorMonomial (casimirFamily H) l) = 0
    · rw [hl0]
      exact zero_mem _
    · refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ⟨l, hl, hl0, rfl⟩
        ⟨Submodule.mem_map_of_mem (Submodule.subset_span ⟨l, hl, rfl⟩),
          mem_weightPart.2 fun h => ?_⟩)
      rw [hφ h (coe_mem_parabolic h), exteriorAction_exteriorMonomial, cartanForm_coe, map_smul,
        ← add_smul, add_comm, LinearMap.add_apply]) hX0 (LinearMap.map_le_range.trans hc)
  have hnodup : l.Nodup := by
    by_contra h
    exact hl0 (by rw [exteriorMonomial_eq_zero h, map_zero])
  obtain ⟨q, hq, h, hq0⟩ := exists_casimirValue_sub b hκ
    (A := {α | Sum.inr ((rootSystem H).reflectionPerm α α) ∈ l}) fun α hα => by
      let := (rootSystem H).indexNeg
      by_contra hpos
      obtain ⟨w, hw⟩ := exists_exteriorMonomial_eq (K := K) (v := casimirFamily H)
        (Finset.mem_filter.1 hα).2
      exact hl0 (hw ▸ hx _ ⟨-α, (RootPairing.Base.IsPos.neg_iff_not b α).2 hpos,
        rootVector_mem (-α)⟩ w)
  refine ⟨l, hl, hl0, q, hq, ?_, fun ⟨α, hα, hα0⟩ => hq0 ⟨α, by simpa using hα, hα0⟩⟩
  rw [sum_map_casimirWeight hnodup, ← sub_eq_add_neg, h]

/-- The eigenvalues of the Casimir operator on the image of a twisted map that kills the ideal of
the positive root vectors are at most the value at the character. -/
theorem exists_nonneg_of_isTwisted_exterior
    (hκ : IsDominantWeight H b κ) (hA : IsLocallyFinite b (principalElement b) A)
    {φ : ExteriorAlgebra K L →ₗ[K] A}
    (hφ : IsTwisted (principalElement b) κ (fun z => exteriorAction z) φ)
    (hx : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ∀ w,
      φ (ExteriorAlgebra.ι K x * w) = 0) {c : K}
    (hc : LinearMap.range φ ≤ (casimirEnd H A).maxGenEigenspace c) (h0 : φ ≠ 0) :
    ∃ q : ℚ, 0 ≤ q ∧ c = casimirValue b κ - q := by
  have htop : Submodule.span K (exteriorMonomial (K := K) (casimirFamily H) '' Set.univ) = ⊤ := by
    rw [Set.image_univ, span_exteriorMonomial span_casimirFamily]
  obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
    by_contra! h
    exact h0 (LinearMap.ext h)
  obtain ⟨-, -, -, q, hq, h, -⟩ := exists_of_isTwisted_exterior hκ hA
    (fun α hα => ⟨(b.height α).toNat, by
      rw [root_principalElement, ← Int.cast_natCast, Int.toNat_of_nonneg (le_of_lt hα)]⟩) hφ
    (fun x ⟨α, hα, hxα⟩ => hx α hα x hxα) (S := Set.univ)
    (fun _ _ _ _ => htop ▸ Submodule.mem_top) hc (htop ▸ Submodule.mem_top) hw
  exact ⟨q, hq, h⟩

/-- A dominant weight that vanishes at the coroot of a positive root vanishes at the coroots of the
simple roots in it. -/
theorem root_apply_eq_zero (hκ : IsDominantWeight H b κ)
    (hθκ : ∀ i ∈ b.support, κ (coroot i.1) = 0 → (rootSystem H).root i θ = 0) {α : H.root}
    (hα : b.IsPos α) (h0 : κ (coroot α.1) = 0) : (rootSystem H).root α θ = 0 := by
  choose c hc hcμ using exists_forall_dualForm_root (H := H)
  choose! k hk using hκ
  obtain ⟨f, hf⟩ := exists_root_eq_sum_nat hα
  have h1 : (∑ i ∈ b.support, f i * (c i * k i) : ℚ) = 0 := by
    have h2 := hcμ α κ
    rw [h0, mul_zero, hf, map_sum] at h2
    rw [← Rat.cast_inj (α := K), Rat.cast_zero, ← h2, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_nsmul, hcμ, hk i (RootPairing.Base.isPos_of_mem_support hi), nsmul_eq_mul]
    push_cast
    rfl
  rw [hf, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (hc i).le (Nat.cast_nonneg _))).1 h1 i hi
  rw [LinearMap.smul_apply]
  rcases mul_eq_zero.1 h3 with h | h
  · rw [Nat.cast_eq_zero.1 h, zero_smul]
  · rw [hθκ i hi (by
      rw [hk i (RootPairing.Base.isPos_of_mem_support hi),
        Nat.cast_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (hc i).ne'), Nat.cast_zero]), smul_zero]

/-- The eigenvalues of the Casimir operator on the image of a twisted map that kills the ideal of a
parabolic subalgebra are less than the value at the character, unless the map kills all products
with vectors. -/
theorem exists_pos_of_isTwisted_exterior
    (hθ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 ∨ (rootSystem H).root i θ = 1)
    (hθκ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 ↔ κ (coroot i.1) = 0)
    (hκ : IsDominantWeight H b κ) (hA : IsLocallyFinite b θ A)
    {φ : ExteriorAlgebra K L →ₗ[K] A} (hφ : IsTwisted θ κ (fun z => exteriorAction z) φ)
    (hx : ∀ z ∈ parabolic (K := K) (θ : L), ∀ w, φ (ExteriorAlgebra.ι K z * w) = 0) {c : K}
    (hc : LinearMap.range φ ≤ (casimirEnd H A).maxGenEigenspace c) {y : L} {w : ExteriorAlgebra K L}
    (h0 : φ (ExteriorAlgebra.ι K y * w) ≠ 0) :
    ∃ q : ℚ, 0 < q ∧ c = casimirValue b κ - q := by
  have hpos := fun α (hα : b.IsPos α) => exists_nat_root_apply (fun i hi => (hθ i hi).elim
    (fun h => ⟨0, h.trans Nat.cast_zero.symm⟩) fun h => ⟨1, h.trans Nat.cast_one.symm⟩) hα
  have hmem : ∀ (y : L) w, ExteriorAlgebra.ι K y * w ∈
      Submodule.span K (exteriorMonomial (K := K) (casimirFamily H) '' {l | l ≠ []}) := fun y w =>
    ι_mul_mem_span span_casimirFamily y
      (span_exteriorMonomial (K := K) (span_casimirFamily (H := H)) ▸ Submodule.mem_top)
  obtain ⟨l, hl, hl0, q, -, h, hq⟩ := exists_of_isTwisted_exterior hκ hA hpos hφ
    (fun x hxα => hx x (positiveVectors_subset_parabolic hpos hxα)) (S := {l | l ≠ []})
    (fun x _ w hw => by
      refine (Submodule.map_span_le _ _ _).2 ?_ (Submodule.mem_map_of_mem hw)
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨i, l, rfl⟩ := List.exists_cons_of_ne_nil hl
      rw [exteriorMonomial_cons, exteriorAction_ι_mul]
      exact add_mem (hmem _ _) (hmem _ _)) hc (hmem y w) h0
  refine ⟨q, hq ?_, h⟩
  obtain ⟨i, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  have hi : casimirFamily H i ∉ parabolic (K := K) (θ : L) := fun hi =>
    hl0 (by rw [exteriorMonomial_cons, hx _ hi])
  rcases i with k | α
  · exact absurd (coe_mem_parabolic _) hi
  · let := (rootSystem H).indexNeg
    have hα : b.IsPos (-α) := (RootPairing.Base.IsPos.neg_iff_not b α).2 fun hα =>
      hi (positiveVectors_subset_parabolic hpos ⟨α, hα, rootVector_mem α⟩)
    refine ⟨-α, List.mem_cons.2 (Or.inl (congrArg Sum.inr (neg_neg α))), fun h => hi ?_⟩
    have h1 := root_apply_eq_zero hκ (fun i hi => (hθκ i hi).2) hα h
    have h2 := ((rootSystem H).root_reflectionPerm α α).trans
      (RootPairing.reflection_apply_self _ α)
    have h3 := (LinearMap.congr_fun h2 θ).symm.trans h1
    exact mem_parabolic_of_mem_rootSpace ⟨0, (neg_eq_zero.1 h3).trans Nat.cast_zero.symm⟩
      (rootVector_mem α)

end FurtherTheory.GinzburgKazhdan.Generation
