import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Ordered monomials in operators acting on a tensor by the Leibniz rule

Let operators `A j` on `V`, `B j` on `W` and `C j = A j ⊗ 1 + 1 ⊗ B j` on `V ⊗ W` be given. If
the `A j v` are coordinates relative to `v` and the ordered monomials of length at most `M` in
the `B j` applied to `w` are independent, then so are those of length at most `M + 1` in the
`C j` applied to `v ⊗ w`, in characteristic zero: the part `A a v ⊗ _` of the monomial of `u` is
the monomial of `u` with one `a` removed, as often as `a` occurs in `u`.

## Main results

* `TensorProduct.prod_map_tmul_sub_mem`: the expansion of a monomial.
* `TensorProduct.linearIndependent_prod_map_tmul`: the independence.
-/

noncomputable section

open scoped TensorProduct

namespace TensorProduct

variable {k J V W : Type*} [Field k] [LinearOrder J] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {A : J → Module.End k V} {B : J → Module.End k W}
  {C : J → Module.End k (V ⊗[k] W)}

/-- An ordered monomial on `v ⊗ w` is its terms with at most one factor on `v`, up to tensors
with monomials shorter by at least two on `w`. -/
theorem prod_map_tmul_sub_mem (hC : ∀ j x y, C j (x ⊗ₜ[k] y) = A j x ⊗ₜ y + x ⊗ₜ B j y)
    (v : V) (w : W) : ∀ {u : List J}, u.Pairwise (· ≤ ·) →
      (u.map C).prod (v ⊗ₜ[k] w) - v ⊗ₜ (u.map B).prod w -
          (u.map fun j => A j v ⊗ₜ[k] ((u.erase j).map B).prod w).sum ∈
        Submodule.span k {z | ∃ (x : V) (t : List J),
          t.Sublist u ∧ t.length + 2 ≤ u.length ∧ x ⊗ₜ[k] (t.map B).prod w = z}
  | [], _ => by simp
  | a :: u, hu => by
    obtain ⟨ha, htail⟩ := List.pairwise_cons.1 hu
    set S := Submodule.span k {z | ∃ (x : V) (t : List J),
      t.Sublist (a :: u) ∧ t.length + 2 ≤ (a :: u).length ∧ x ⊗ₜ[k] (t.map B).prod w = z}
    have hmem : ∀ x (t : List J), t.Sublist (a :: u) → t.length + 2 ≤ (a :: u).length →
        x ⊗ₜ[k] (t.map B).prod w ∈ S := fun x t h h' =>
      Submodule.subset_span ⟨x, t, h, h', rfl⟩
    have hcons : ∀ x (t : List J), C a (x ⊗ₜ[k] (t.map B).prod w) =
        A a x ⊗ₜ (t.map B).prod w + x ⊗ₜ ((a :: t).map B).prod w := fun x t => by
      rw [hC, List.map_cons, List.prod_cons, Module.End.mul_apply]
    have hrest := (Submodule.span_le (p := S.comap (C a))).2 (by
      rintro _ ⟨x, t, ht, hlen, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hcons]
      refine add_mem (hmem _ t (ht.trans (List.sublist_cons_self a u)) ?_)
        (hmem _ _ (ht.cons_cons a) ?_) <;> simp <;> omega) (prod_map_tmul_sub_mem hC v w htail)
    rw [Submodule.mem_comap, map_sub, map_sub, hcons, map_list_sum, List.map_map] at hrest
    have hone : ∀ j ∈ u, C a (A j v ⊗ₜ[k] ((u.erase j).map B).prod w) -
        A j v ⊗ₜ[k] (((a :: u).erase j).map B).prod w ∈ S := by
      intro j hj
      have herase : a :: u.erase j = (a :: u).erase j := by
        by_cases hja : j = a
        · subst hja
          rw [List.erase_cons_head]
          cases u with
          | nil => simp at hj
          | cons c u =>
            have hc : c = j := le_antisymm
              ((List.mem_cons.1 hj).elim (fun h => h.ge) ((List.pairwise_cons.1 htail).1 j))
              (ha c List.mem_cons_self)
            subst hc
            rw [List.erase_cons_head]
        · rw [List.erase_cons_tail (by simpa using Ne.symm hja)]
      rw [hcons, herase, add_sub_cancel_right]
      have := List.length_pos_of_mem hj
      refine hmem _ _ (List.erase_sublist.trans (List.sublist_cons_self a u)) ?_
      rw [List.length_erase_of_mem hj, List.length_cons]
      omega
    have hsum : (u.map fun j => C a (A j v ⊗ₜ[k] ((u.erase j).map B).prod w)).sum -
        (u.map fun j => A j v ⊗ₜ[k] (((a :: u).erase j).map B).prod w).sum ∈ S := by
      rw [show ∀ f g : J → V ⊗[k] W, (u.map f).sum - (u.map g).sum =
        (u.map fun j => f j - g j).sum from fun f g => by
          simpa using (Multiset.sum_map_sub (m := ↑u) (f := f) (g := g)).symm]
      exact S.list_sum_mem (by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
        exact hone j hj)
    convert add_mem hrest hsum using 1
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.erase_cons_head,
      Module.End.mul_apply, Function.comp_def]
    abel

/-- **Independence of ordered monomials on a tensor.** -/
theorem linearIndependent_prod_map_tmul [CharZero k]
    (hC : ∀ j x y, C j (x ⊗ₜ[k] y) = A j x ⊗ₜ y + x ⊗ₜ B j y) {v : V} (hv0 : v ≠ 0) {w : W}
    (ξ : J → V →ₗ[k] k) (hv : ∀ j, ξ j v = 0)
    (hξ : ∀ i j, ξ j (A i v) = if i = j then 1 else 0) {M : ℕ}
    (hB : LinearIndependent k fun u : {u : List J // u.Pairwise (· ≤ ·) ∧ u.length ≤ M} =>
      (u.1.map B).prod w) :
    LinearIndependent k fun u : {u : List J // u.Pairwise (· ≤ ·) ∧ u.length ≤ M + 1} =>
      (u.1.map C).prod (v ⊗ₜ[k] w) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  by_contra! hne
  obtain ⟨u₀, hu₀, hmax⟩ := (s.filter fun u => g u ≠ 0).exists_max_image (fun u => u.1.length)
    (hne.imp fun u hu => Finset.mem_filter.2 hu)
  obtain ⟨hu₀s, hg₀⟩ := Finset.mem_filter.1 hu₀
  obtain ⟨_ | ⟨a, t⟩, hsorted, hlen⟩ := u₀
  · have hw0 : w ≠ 0 := by simpa using hB.ne_zero ⟨[], List.Pairwise.nil, Nat.zero_le M⟩
    have hvw : v ⊗ₜ[k] w ≠ 0 := fun h => by
      obtain ⟨c, hc⟩ := Module.Projective.exists_dual_ne_zero k hv0
      have h1 := congrArg ((TensorProduct.lid k W).toLinearMap ∘ₗ c.rTensor W) h
      simp [hc, hw0] at h1
    rw [Finset.sum_eq_single_of_mem _ hu₀s fun u hu hu' => ?_] at hg
    · simp only [List.map_nil, List.prod_nil, Module.End.one_apply, smul_eq_zero] at hg
      exact hg.elim hg₀ hvw
    · by_contra h
      have hu0 : g u ≠ 0 := fun h0 => h (by rw [h0, zero_smul])
      have := hmax u (Finset.mem_filter.2 ⟨hu, hu0⟩)
      exact hu' (Subtype.ext (List.length_eq_zero_iff.1 (by simpa using this)))
  · obtain ⟨hat, ht⟩ := List.pairwise_cons.1 hsorted
    simp only [List.length_cons] at hlen hmax
    let t₀ : {u : List J // u.Pairwise (· ≤ ·) ∧ u.length ≤ M} := ⟨t, ht, by omega⟩
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (Finsupp.lapply t₀ ∘ₗ hB.repr)
    have hφB : ∀ u : List J, u.Pairwise (· ≤ ·) → u.length ≤ M →
        φ ((u.map B).prod w) = if u = t then 1 else 0 := by
      intro u hu hu'
      have h := LinearMap.congr_fun hφ ⟨_, Submodule.subset_span ⟨⟨u, hu, hu'⟩, rfl⟩⟩
      refine h.trans ?_
      rw [LinearMap.comp_apply, hB.repr_eq_single ⟨u, hu, hu'⟩ _ rfl, Finsupp.lapply_apply,
        Finsupp.single_apply]
      exact if_congr (Subtype.ext_iff) rfl rfl
    set Φ : V ⊗[k] W →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map (ξ a) φ
    have hval : ∀ u : List J, u.Pairwise (· ≤ ·) → u.length ≤ t.length + 1 →
        Φ ((u.map C).prod (v ⊗ₜ[k] w)) = if u = a :: t then (u.count a : k) else 0 := by
      intro u hu hul
      have hker := (Submodule.span_le (p := LinearMap.ker Φ)).2 (by
        rintro _ ⟨x, r, hr, hrl, rfl⟩
        have hrt : r ≠ t := fun h => by subst h; omega
        simp [Φ, hφB r (hu.sublist hr) (by omega), hrt]) (prod_map_tmul_sub_mem hC v w hu)
      rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add] at hker
      rw [hker, map_list_sum, List.map_map,
        show Φ (v ⊗ₜ (u.map B).prod w) = 0 by simp [Φ, hv]]
      rw [add_zero, show (u.map (Φ ∘ fun j => A j v ⊗ₜ[k] ((u.erase j).map B).prod w)) =
        u.map fun j => if j = a then φ (((u.erase a).map B).prod w) else 0 from
          List.map_congr_left fun j _ => by
            by_cases hja : j = a
            · subst hja; simp [Φ, hξ]
            · simp [Φ, hξ, hja]]
      rw [List.sum_map_eq_nsmul_single a _ fun j hj _ => if_neg hj, if_pos rfl, nsmul_eq_mul]
      by_cases hau : a ∈ u
      · rw [hφB _ (hu.sublist List.erase_sublist)
          (by rw [List.length_erase_of_mem hau]; omega)]
        have hiff : u.erase a = t ↔ u = a :: t := by
          refine ⟨fun h => ?_, fun h => by rw [h, List.erase_cons_head]⟩
          have hp := List.perm_cons_erase hau
          rw [h] at hp
          exact hp.eq_of_pairwise
            (fun _ _ _ _ => le_antisymm) hu hsorted
        simp only [hiff, mul_ite, mul_one, mul_zero]
      · rw [List.count_eq_zero_of_not_mem hau, Nat.cast_zero, zero_mul,
          if_neg (fun h => hau (by rw [h]; exact List.mem_cons_self))]
    have h := congrArg Φ hg
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem _ hu₀s fun u hu hu' => ?_, map_smul,
      smul_eq_mul, hval _ hsorted le_rfl, if_pos rfl, mul_eq_zero, Nat.cast_eq_zero,
      List.count_cons_self] at h
    · exact h.elim hg₀ (Nat.succ_ne_zero _)
    · by_cases hgu : g u = 0
      · rw [hgu, zero_smul, map_zero]
      · rw [map_smul, hval _ u.2.1 (hmax u (Finset.mem_filter.2 ⟨hu, hgu⟩)),
          if_neg (fun h => hu' (Subtype.ext h)), smul_zero]

end TensorProduct
