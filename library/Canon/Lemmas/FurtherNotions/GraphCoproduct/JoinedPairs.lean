import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ContractStruts
import Canon.Lemmas.LMO.ForestClosure
import Canon.Lemmas.LMO.Respects

/-!
# Joining legs in pairs

The element `T_{2c}^c` is the sum of all ways of joining `2c` legs in pairs by edges without
vertices. It does not depend on the order of the legs, and gluing two of its legs to each other
gives `δ + 2(c - 1)` times the same sum on the other legs, when a circle counts `δ`.

## Main results

* `FurtherNotions.GraphCoproduct.relabelLegs_forest_two_mul`: the order of the legs does not matter.
* `FurtherNotions.GraphCoproduct.contract_swap_forest`: gluing two legs to each other.
-/

noncomputable section

open Jacobi

namespace FurtherNotions.GraphCoproduct

variable {R : Type*} [CommRing R]

section Symmetry

open LMO forest tree

variable (R)

/-- If the exchanges of neighbouring legs change an element by elements of a submodule that is
closed under renaming the legs, then all permutations of the legs do. -/
theorem relabelLegs_sub_mem {m : ℕ} (P : Submodule R (Space R (Fin (m + 1))))
    (hP : ∀ (σ : Equiv.Perm (Fin (m + 1))), ∀ x ∈ P, Space.relabelLegs R σ x ∈ P)
    {x : Space R (Fin (m + 1))}
    (hx : ∀ j : Fin m, x - Space.relabelLegs R (Equiv.swap j.castSucc j.succ) x ∈ P)
    (σ : Equiv.Perm (Fin (m + 1))) : x - Space.relabelLegs R σ x ∈ P := by
  have hσ : σ ∈ Submonoid.closure
      (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hσ using Submonoid.closure_induction with
  | mem σ h =>
    obtain ⟨j, rfl⟩ := h
    exact hx j
  | one =>
    rw [show (1 : Equiv.Perm (Fin (m + 1))) = Equiv.refl _ from rfl, relabelLegs_refl, sub_self]
    exact P.zero_mem
  | mul σ τ _ _ hσ hτ =>
    rw [show σ * τ = τ.trans σ from rfl, ← relabelLegs_relabelLegs,
      show x - Space.relabelLegs R σ (Space.relabelLegs R τ x) = x - Space.relabelLegs R σ x +
        Space.relabelLegs R σ (x - Space.relabelLegs R τ x) by rw [map_sub]; abel]
    exact P.add_mem hσ (hP σ _ hτ)

variable [Algebra ℚ R]

/-- Sums of ways of joining the legs in pairs do not depend on the order of the legs. -/
theorem relabelLegs_forest_two_mul (c : ℕ) {α β : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    [Fintype β] [LinearOrder β] [DecidableEq β] (e : α ≃ β) (h : Fintype.card α = 2 * c) :
    Space.relabelLegs R e (forest R c α) = forest R c β := by
  have h' : Fintype.card β = 2 * c := (Fintype.card_congr e).symm.trans h
  let i := Fintype.orderIsoFinOfCardEq α h
  let j := Fintype.orderIsoFinOfCardEq β h'
  have key : ∀ σ : Equiv.Perm (Fin (2 * c)), Space.relabelLegs R σ (forest R c (Fin (2 * c))) =
      forest R c (Fin (2 * c)) := by
    rcases c with _ | c
    · intro σ
      rw [show σ = Equiv.refl _ from Equiv.ext fun x => x.elim0, relabelLegs_refl]
    · intro σ
      have := relabelLegs_sub_mem R (m := 2 * c + 1) ⊥ (fun σ x hx => by
        rw [(Submodule.mem_bot R).1 hx, map_zero]; exact Submodule.zero_mem _)
        (x := forest R (c + 1) (Fin (2 * c + 1 + 1))) (fun l => by
          rw [forest_sub_swap R (relabelLegs_finRotate_tree R) (tree_sub_swap R),
            forest_eq_zero R (c + 1) (Fin (2 * c + 1)) (by rw [Fintype.card_fin]; omega), map_zero,
            map_zero]
          exact Submodule.zero_mem _) σ
      exact (sub_eq_zero.1 ((Submodule.mem_bot R).1 this)).symm
  rw [← forest_orderIso R c i, ← forest_orderIso R c j, relabelLegs_relabelLegs]
  conv_rhs => rw [← key (i.toEquiv.trans (e.trans j.toEquiv.symm)), relabelLegs_relabelLegs]
  rw [Equiv.trans_assoc, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]

end Symmetry

section Contraction

open LMO forest tree FiniteTypeFoundations

/-- An edge joining two legs is the only graph without trivalent vertices on these legs. -/
theorem eq_strutsGraph (D : Diagram (Fin 0) (Unit ⊕ Unit)) : D = strutsGraph Unit := by
  refine Diagram.ext ?_
  rintro (⟨v, _⟩ | l)
  · exact v.elim0
  · rcases h : D.pair (Sum.inr l) with ⟨v, _⟩ | l'
    · exact v.elim0
    · have hne : l' ≠ l := fun e => D.pair_ne (Sum.inr l) (by rw [h, e])
      rcases l with _ | _ <;> rcases l' with _ | _
      · exact absurd rfl hne
      · rfl
      · rfl
      · exact absurd rfl hne

variable (R)

/-- Joining the ends of an edge gives a circle. -/
theorem contract_swap_strutsGraph (δ : R) :
    Space.contract R δ Sum.swap Sum.swap_swap ((strutsGraph Unit).cls R) =
      haveI : IsEmpty {l : Unit ⊕ Unit // l.swap = l} := ⟨by rintro ⟨_ | _, h⟩ <;> cases h⟩
      δ • (Diagram.nil (Fin 0) _).cls R := by
  have h : (strutsGraph Unit).glueLoops Sum.swap = 1 := by decide
  rw [Space.contract_cls, h, pow_one]
  congr 2
  have : IsEmpty {l : Unit ⊕ Unit // l.swap = l} := ⟨by rintro ⟨_ | _, h⟩ <;> cases h⟩
  exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact isEmptyElim l]

variable [Algebra ℚ R]

/-- The element `T` on two legs is the edge that joins them. -/
theorem treeOn_eq_relabelLegs {β : Type} [Fintype β] [LinearOrder β] [DecidableEq β]
    (u : Unit ⊕ Unit ≃ β) :
    treeOn R β = Space.relabelLegs R u ((strutsGraph Unit).cls R) := by
  obtain ⟨E, hE⟩ := treeOn_two R β ((Fintype.card_congr u).symm.trans rfl)
  rw [hE, ← eq_strutsGraph (E.relabelLegs u.symm), ← Space.relabelLegs_cls,
    relabelLegs_relabelLegs, Equiv.symm_trans_self, relabelLegs_refl]

/-- The term of an edge `{x, b}` in the sum of all ways of joining `2c + 2` legs in pairs, when
`x` is glued to `x'`. -/
theorem contract_swap_term (δ : R) (c : ℕ) {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    (h : Fintype.card α = 2 * (c + 1)) {x x' b : α} (hx' : x ≠ x') (hb : x ≠ b) :
    Space.contract R δ (Equiv.swap x x') (Equiv.swap_apply_self x x')
        (Space.relabelLegs R (Equiv.sumCompl (· ∈ ({x, b} : Finset α)))
          (Space.union R (treeOn R {a // a ∈ ({x, b} : Finset α)})
            (forest R c {a // a ∉ ({x, b} : Finset α)}))) =
      (if b = x' then δ else 1) • forest R c {l // Equiv.swap x x' l = l} := by
  have hc : Fintype.card {a // a ∉ ({x, b} : Finset α)} = 2 * c := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hb, h]
    omega
  let u : Unit ⊕ Unit ≃ {a // a ∈ ({x, b} : Finset α)} :=
    { toFun := Sum.elim (fun _ => ⟨x, by simp⟩) fun _ => ⟨b, by simp⟩
      invFun := fun a => if a.1 = x then Sum.inl () else Sum.inr ()
      left_inv := by rintro (_ | _) <;> simp [hb.symm]
      right_inv := by
        rintro ⟨a, ha⟩
        obtain rfl | rfl : a = x ∨ a = b := by simpa using ha
        · simp
        · simp [hb.symm] }
  let g : {a // a ∉ ({x, b} : Finset α)} ⊕ (Unit ⊕ Unit) ≃ α :=
    (Equiv.sumComm _ _).trans ((Equiv.sumCongr u (Equiv.refl _)).trans (Equiv.sumCompl _))
  have hg : Space.relabelLegs R (Equiv.sumCompl (· ∈ ({x, b} : Finset α)))
      (Space.union R (treeOn R {a // a ∈ ({x, b} : Finset α)})
        (forest R c {a // a ∉ ({x, b} : Finset α)})) = Space.relabelLegs R g
      (Space.union R (forest R c {a // a ∉ ({x, b} : Finset α)}) ((strutsGraph Unit).cls R)) := by
    rw [treeOn_eq_relabelLegs R u, Space.union_relabelLegs_left, relabelLegs_relabelLegs,
      ← Space.union_comm R (forest R c {a // a ∉ ({x, b} : Finset α)}), relabelLegs_relabelLegs]
  have hout : ∀ a : {a // a ∉ ({x, b} : Finset α)}, a.1 ≠ x ∧ a.1 ≠ b := fun a => by
    simpa [not_or] using a.2
  by_cases hbx : b = x'
  · subst hbx
    have hswap : ∀ z, Equiv.swap x b (g z) = g (Sum.map id Sum.swap z) := by
      rintro (a | _ | _)
      · exact Equiv.swap_apply_of_ne_of_ne (hout a).1 (hout a).2
      · exact Equiv.swap_apply_left x b
      · exact Equiv.swap_apply_right x b
    rw [hg, if_pos rfl, Space.contract_relabelLegs R δ g
      (sumMap_sumMap (fun _ => rfl) Sum.swap_swap) _ hswap,
      contract_union δ (fun _ => rfl) Sum.swap_swap, contract_id, contract_swap_strutsGraph,
      map_smul, map_smul, map_smul, Space.union_relabelLegs_left, relabelLegs_relabelLegs,
      relabelLegs_relabelLegs, union_nil_right, relabelLegs_forest_two_mul R c _ hc]
  · let e : Unit ↪ {a // a ∉ ({x, b} : Finset α)} :=
      ⟨fun _ => ⟨x', by simp [hx'.symm, Ne.symm hbx]⟩, fun _ _ _ => rfl⟩
    have hswap : ∀ z, Equiv.swap x x' (g z) = g (strutMatching e z) := by
      rintro (a | _ | _)
      · by_cases ha : ∃ k, e k = a
        · obtain ⟨k, rfl⟩ := ha
          rw [strutMatching_inl_apply]
          exact Equiv.swap_apply_right x x'
        · rw [strutMatching_inl_of_not_exists e ha]
          exact Equiv.swap_apply_of_ne_of_ne (hout a).1 fun h' => ha ⟨(), Subtype.ext h'.symm⟩
      · exact Equiv.swap_apply_left x x'
      · exact Equiv.swap_apply_of_ne_of_ne hb.symm hbx
    rw [hg, if_neg hbx, one_smul, Space.contract_relabelLegs R δ g (strutMatching_strutMatching e) _
      hswap, contract_union_struts, relabelLegs_relabelLegs, relabelLegs_forest_two_mul R c _ hc]

/-- **Joining two legs** of the sum of all ways of joining `2c + 2` legs in pairs gives `δ + 2c`
times the sum of all ways of joining the other legs in pairs. -/
theorem contract_swap_forest (δ : R) (c : ℕ) {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    (h : Fintype.card α = 2 * (c + 1)) {x x' : α} (hx' : x ≠ x') :
    Space.contract R δ (Equiv.swap x x') (Equiv.swap_apply_self x x') (forest R (c + 1) α) =
      (δ + 2 * (c : R)) • forest R c {l // Equiv.swap x x' l = l} := by
  have hsub : (Finset.univ.erase x).image (fun b => ({x, b} : Finset α)) ⊆
      Finset.univ.filter (fun B => 2 ≤ B.card ∧ x ∈ B) := by
    intro B hB
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(Finset.card_pair (Finset.ne_of_mem_erase hb).symm).ge, by simp⟩
  rw [forest_succ_eq_sum_base R c α x, ← Finset.sum_subset hsub, Finset.sum_image, map_sum,
    Finset.sum_congr rfl fun b hb =>
      contract_swap_term R δ c h hx' (Finset.ne_of_mem_erase hb).symm, ← Finset.sum_smul]
  · congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hx'.symm, Finset.mem_univ x'⟩), if_pos rfl,
      Finset.sum_congr rfl fun b hb => if_neg (Finset.ne_of_mem_erase hb), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hx'.symm, Finset.mem_univ x'⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, h, nsmul_one,
      show 2 * (c + 1) - 1 - 1 = 2 * c by omega, Nat.cast_mul, Nat.cast_ofNat]
  · intro b hb b' hb' hbb
    have h1 : b ∈ ({x, b'} : Finset α) := by
      rw [← show ({x, b} : Finset α) = {x, b'} from hbb]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    exact h1.resolve_left (Finset.ne_of_mem_erase hb)
  · intro B hB hB'
    obtain ⟨h2, hx⟩ := (Finset.mem_filter.1 hB).2
    have h3 : B.card ≠ 2 := by
      intro h2
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1
        (show (B.erase x).card = 1 by rw [Finset.card_erase_of_mem hx, h2])
      refine hB' (Finset.mem_image.2 ⟨b, ?_, ?_⟩)
      · have hbB : b ∈ B.erase x := by rw [hb]; simp
        exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hbB, Finset.mem_univ b⟩
      · rw [show ({x, b} : Finset α) = insert x (B.erase x) by rw [hb], Finset.insert_erase hx]
    have hle := Finset.card_le_univ B
    rw [forest_eq_zero R c {a // a ∉ B}
      (by rw [Fintype.card_subtype_compl, Fintype.card_coe, h]; omega), map_zero, map_zero]

end Contraction

end FurtherNotions.GraphCoproduct
