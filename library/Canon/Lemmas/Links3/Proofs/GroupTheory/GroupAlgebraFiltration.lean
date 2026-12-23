/-
The two filtrations of a group algebra by a series of subgroups agree.
-/
import Canon.Other.Proofs.Lemmas.Algebra.GroupAlgebraWeight
import Canon.Published3.GroupTheory.GroupAlgebraFiltration

/-!
# The filtration of a group algebra that a series of subgroups induces

`Canon.weightSubmodule R N w` and `Published3.groupAlgebraFiltration R N w` are spanned by the
products of elements `g - 1` of total weight at least `w`.  The first also allows factors of weight
zero, with `g` in `N 0`, which the published series of subgroups, starting with `N 1`, do not have.

## Main results

* `Published3.Links.GroupAlgebraFiltration.weightSubmodule_eq`: the filtrations agree if
  `N 0 ≤ N 1`, so for every descending series.
* `Published3.Links.GroupAlgebraFiltration.weightSubmodule_eq_iff`: they agree exactly when the
  elements of `N 0` keep the terms of the published filtration.
-/

namespace Published3.Links.GroupAlgebraFiltration

open MonoidAlgebra

variable {R G : Type*} [CommRing R] [Group G] {N : ℕ → Subgroup G}

/-- The published filtration lies in the other one. -/
theorem groupAlgebraFiltration_le (w : ℕ) :
    groupAlgebraFiltration R N w ≤ Canon.weightSubmodule R N w :=
  Submodule.span_mono fun _ ⟨l, hl, hw, e⟩ =>
    ⟨l, fun p hp => (hl p hp).2, hw, by rw [e, Canon.augmentationProd, List.map_map]; rfl⟩

/-- A product with one more factor. -/
theorem of_sub_one_mul_mem {r w : ℕ} {g : G} (hr : 1 ≤ r) (hg : g ∈ N r) {x : MonoidAlgebra R G}
    (hx : x ∈ groupAlgebraFiltration R N w) :
    (of R G g - 1) * x ∈ groupAlgebraFiltration R N (r + w) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l, hl, hw, rfl⟩ := h
    exact Submodule.subset_span ⟨(r, g) :: l, List.forall_mem_cons.2 ⟨⟨hr, hg⟩, hl⟩,
      by simpa using hw, by simp⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- The published filtration descends. -/
theorem groupAlgebraFiltration_anti {v w : ℕ} (h : v ≤ w) :
    groupAlgebraFiltration R N w ≤ groupAlgebraFiltration R N v :=
  Submodule.span_mono fun _ ⟨l, hl, hw, e⟩ => ⟨l, hl, h.trans hw, e⟩

/-- **The filtrations agree exactly when the elements of `N 0` keep the terms of the published
one.** -/
theorem weightSubmodule_eq_iff : (∀ w, Canon.weightSubmodule R N w = groupAlgebraFiltration R N w) ↔
    ∀ g ∈ N 0, ∀ w, ∀ x ∈ groupAlgebraFiltration R N w,
      of R G g * x ∈ groupAlgebraFiltration R N w := by
  constructor
  · intro h g hg w x hx
    have h1 : (of R G g - 1) * x ∈ Canon.weightSubmodule R N w := by
      clear h
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨l, hl, hw, rfl⟩ := h
        exact Submodule.subset_span ⟨(0, g) :: l,
          List.forall_mem_cons.2 ⟨hg, fun p hp => (hl p hp).2⟩, by simpa using hw,
          by simp [Canon.augmentationProd, Function.comp_def]⟩
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
    rw [h, sub_mul, one_mul] at h1
    simpa using add_mem h1 hx
  · intro h w
    refine le_antisymm (Submodule.span_le.2 ?_) (groupAlgebraFiltration_le w)
    rintro _ ⟨l, hl, hw, rfl⟩
    refine groupAlgebraFiltration_anti hw ?_
    clear hw
    induction l with
    | nil => exact Submodule.subset_span ⟨[], by simp, by simp, by simp [Canon.augmentationProd]⟩
    | cons p l ih =>
      obtain ⟨hp, hl⟩ := List.forall_mem_cons.1 hl
      rw [List.map_cons, List.map_cons, List.sum_cons, Canon.augmentationProd_cons]
      rcases Nat.eq_zero_or_pos p.1 with h0 | h0
      · rw [h0] at hp ⊢
        rw [zero_add, sub_mul, one_mul]
        exact sub_mem (h _ hp _ _ (ih hl)) (ih hl)
      · exact of_sub_one_mul_mem h0 hp (ih hl)

/-- **The filtrations agree for every series with `N 0 ≤ N 1`**, so for every descending one. -/
theorem weightSubmodule_eq (h : N 0 ≤ N 1) (w : ℕ) :
    Canon.weightSubmodule R N w = groupAlgebraFiltration R N w := by
  refine weightSubmodule_eq_iff.2 (fun g hg w x hx => ?_) w
  have h1 := groupAlgebraFiltration_anti (Nat.le_add_left w 1) (of_sub_one_mul_mem le_rfl (h hg) hx)
  simpa [sub_mul] using add_mem h1 hx

end Published3.Links.GroupAlgebraFiltration
