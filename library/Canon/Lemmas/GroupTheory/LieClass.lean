import Canon.GroupTheory.FreeGroup.LieClass
import Canon.Lemmas.GroupTheory.MagnusLie

/-!
# Lemmas on the class of an element of a free group in the free Lie algebra

Over a field of characteristic zero, the Lie element with which the Magnus expansion of an
element of the `k`-th term of the lower central series of a free group leads in degree `k` is
its class `FreeGroup.lieClass`.
-/

open GradedCompletion

namespace FreeGroup

open FreeLieAlgebra

variable {K : Type*} [Field K] [CharZero K] {X : Type*}

/-- The class is a Lie element of degree `k`, for every `g`. -/
theorem lieClass_mem (k : ℕ) (g : FreeGroup X) : lieClass K k g ∈ gradedPart K X k := by
  rw [lieClass]
  split_ifs with h
  · exact h.choose_spec.1
  · exact Submodule.zero_mem _

/-- Over a field of characteristic zero, a Lie element of degree `k` whose noncommutative
polynomial is the term of degree `k` of the Magnus expansion of `g` is the class of `g`. -/
theorem lieClass_eq_of_toFreeAlgebra_eq {k : ℕ} {g : FreeGroup X} {ℓ : FreeLieAlgebra K X}
    (hℓ : ℓ ∈ gradedPart K X k)
    (h : toFreeAlgebra K X ℓ = component (FreeAlgebra.gradedPart K X) k
      (magnus K X g : (GradedCompletion (FreeAlgebra.gradedPart K X))ˣ)) :
    lieClass K k g = ℓ := by
  have hex : ∃ ℓ' ∈ gradedPart K X k, toFreeAlgebra K X ℓ' =
      component (FreeAlgebra.gradedPart K X) k
        (magnus K X g : (GradedCompletion (FreeAlgebra.gradedPart K X))ˣ) := ⟨ℓ, hℓ, h⟩
  rw [lieClass, dif_pos hex]
  exact eq_of_toFreeAlgebra_eq hex.choose_spec.1 hℓ (hex.choose_spec.2.trans h.symm)

/-- Over a field of characteristic zero, if `g` leads in degree `n` with the Lie element `ℓ`,
then `ℓ` is the class of `g` in degree `n`. -/
theorem LeadsIn.lieClass_eq {n : ℕ} {g : FreeGroup X} {ℓ : FreeLieAlgebra K X}
    (h : LeadsIn K X n g ℓ) : lieClass K n g = ℓ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ ℓ' ∈ gradedPart K X 0, ℓ' = 0 := fun ℓ' hℓ' => by
      rwa [gradedPart_zero, Submodule.mem_bot] at hℓ'
    rw [h0 _ (lieClass_mem 0 g), h0 _ h.2.1]
  · refine lieClass_eq_of_toFreeAlgebra_eq h.2.1 ?_
    rw [h.2.2, map_sub, component_one, if_neg hn.ne', sub_zero]

/-- Over a field of characteristic zero, an element of the term `F_{k+1}` of the lower central
series leads in degree `k + 1` with its class. -/
theorem leadsIn_lieClass (k : ℕ) {g : FreeGroup X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    LeadsIn K X (k + 1) g (lieClass K (k + 1) g) := by
  obtain ⟨ℓ, hℓ⟩ := exists_leadsIn_of_mem_lowerCentralSeries (R := K) k hg
  rwa [hℓ.lieClass_eq]

/-- Over a field of characteristic zero the classes of the elements of `F_{k+1}` span the
homogeneous part of degree `k + 1` of the free Lie algebra: the map of `F_{k+1} / F_{k+2}`
tensored with the field to that part is onto. -/
theorem span_lieClass_image (k : ℕ) :
    Submodule.span K (lieClass K (k + 1) ''
        ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k : Set (FreeGroup X))) =
      gradedPart K X (k + 1) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨g, -, rfl⟩
    exact lieClass_mem (k + 1) g
  · rw [gradedPart_succ_eq_leftNormed]
    induction k with
    | zero =>
      rw [leftNormed, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨FreeGroup.of x, Subgroup.mem_top _, (leadsIn_of x).lieClass_eq⟩
    | succ k ih =>
      rw [leftNormed, Submodule.span_le]
      rintro _ ⟨⟨t, x⟩, ht, rfl⟩
      have ht' : t ∈ Submodule.span K (lieClass K (k + 1) ''
          ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k : Set (FreeGroup X))) := ih ht
      change ⁅t, FreeLieAlgebra.of K x⁆ ∈ _
      clear ht
      induction ht' using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨g, hg, rfl⟩ := hs
        refine Submodule.subset_span ⟨g * FreeGroup.of x * g⁻¹ * (FreeGroup.of x)⁻¹, ?_, ?_⟩
        · exact Subgroup.commutator_mem_commutator hg (Subgroup.mem_top _)
        · exact ((leadsIn_lieClass k hg).commutator (leadsIn_of x)).lieClass_eq
      | zero => rw [zero_lie]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
      | smul r a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ r ha

end FreeGroup
