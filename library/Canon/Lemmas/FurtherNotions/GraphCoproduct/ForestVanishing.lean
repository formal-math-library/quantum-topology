import Canon.Lemmas.FurtherNotions.GraphCoproduct.Close
import Canon.Lemmas.FurtherNotions.GraphCoproduct.JoinedPairs

/-!
# Forests are invisible in low degrees

Let a circle count `-2n`. For `n < a` the element `T_m^a`, glued along all its legs to any graph,
gives a combination of graphs of degree more than `n`. By the relations between the elements
`T_m^a` this comes down to the sum of all ways of joining `2a` legs in pairs. When two of these
legs are glued to each other, a multiple of such a sum for fewer legs is left, and the factor is
zero for `a = n + 1`. Otherwise the `2a` legs are glued to edges without vertices, which can be
taken away, or to vertices. If there are at most `2n` vertices, two of the legs are glued to one
vertex, and the terms cancel.

## Main definitions and results

* `FurtherNotions.GraphCoproduct.negligible`: the elements that are invisible in degrees at most `n`.
* `FurtherNotions.GraphCoproduct.forest_mem_negligible`: the elements `T_m^a` are such for `n < a`.
* `FurtherNotions.GraphCoproduct.mk_contract_union_forest_eq_zero`: the same in terms of gluings.
-/

noncomputable section

open Jacobi

namespace FurtherNotions.GraphCoproduct

variable {R : Type*} [CommRing R]

section Negligible

variable (R) (n : ℕ)

/-- The elements all of whose closures vanish in degrees at most `n` when a circle counts `-2n`:
whatever they are glued to, nothing is left. -/
def negligible (α : Type) [DecidableEq α] [Fintype α] : Submodule R (Space R α) where
  carrier := {x | ∀ (M : Type) [DecidableEq M] [Fintype M] (m : α ⊕ M → α ⊕ M) (hm : IsPairing m)
    (y : Space R M),
      Space.Truncated.mk R n (close (-2 * (n : R)) m hm (Space.union R x y)) = 0}
  add_mem' hx hx' M _ _ m hm y := by
    rw [map_add, LinearMap.add_apply, map_add, map_add, hx, hx', add_zero]
  zero_mem' M _ _ m hm y := by rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
  smul_mem' r x hx M _ _ m hm y := by
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, hx, smul_zero]

variable {R n} {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

/-- Renaming the legs of a negligible element. -/
theorem relabelLegs_mem_negligible (e : α ≃ β) {x : Space R α} (hx : x ∈ negligible R n α) :
    Space.relabelLegs R e x ∈ negligible R n β := by
  intro M _ _ m hm y
  let E := Equiv.sumCongr e (Equiv.refl M)
  have hE : ∀ l, m (E l) = E (E.symm (m (E l))) := fun l => (E.apply_symm_apply _).symm
  rw [Space.union_relabelLegs_left, close_relabelLegs E (hm.of_equiv E.symm fun l => ?_) hm hE]
  · exact hx M _ _ y
  · rw [E.apply_symm_apply]

/-- A fork grafted at a leg of a negligible element. -/
theorem graft_mem_negligible (l : α) {x : Space R α} (hx : x ∈ negligible R n α) :
    Space.graft R l x ∈ negligible R n (α ⊕ Unit) := by
  intro M _ _ m hm y
  let e : Unit ↪ (α ⊕ Unit) ⊕ M := ⟨fun _ => Sum.inl (Sum.inl l), fun _ _ _ => rfl⟩
  obtain ⟨J, hJ, h₁, h₂⟩ := exists_isPairing_struts e hm
  set s := (FiniteTypeFoundations.strutsGraph Unit).cls R
  let F := (Equiv.sumAssoc (α ⊕ Unit) M (Unit ⊕ Unit)).trans
    ((Equiv.sumAssoc α Unit (M ⊕ (Unit ⊕ Unit))).trans
      ((Equiv.sumCongr (Equiv.refl α) (Equiv.sumComm Unit (M ⊕ (Unit ⊕ Unit)))).trans
        (Equiv.sumAssoc α (M ⊕ (Unit ⊕ Unit)) Unit).symm))
  have hF : Space.relabelLegs R F (Space.union R (Space.union R (Space.graft R l x) y) s) =
      Space.graft R (Sum.inl l) (Space.union R x (Space.union R y s)) := by
    rw [Space.graft_union_left, ← Space.union_assoc, LMO.relabelLegs_relabelLegs]
  let J₁ : (α ⊕ (M ⊕ (Unit ⊕ Unit))) ⊕ Unit → (α ⊕ (M ⊕ (Unit ⊕ Unit))) ⊕ Unit :=
    fun z => F (J (F.symm z))
  have hJ₁ : ∀ z, J₁ (F z) = F (J z) := fun z => by simp only [J₁, Equiv.symm_apply_apply]
  have hl : J₁ (Sum.inl (Sum.inl l)) = Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))) :=
    congrArg F (h₁ ())
  let A := Equiv.sumAssoc α (M ⊕ (Unit ⊕ Unit)) Unit
  have hA : ∀ z, J₁ (A.symm z) = A.symm (A (J₁ (A.symm z))) := fun z => (A.symm_apply_apply _).symm
  have hJ₂ : IsPairing J₁ := hJ.of_equiv F hJ₁
  rw [← close_union_struts e hm hJ h₁ h₂, ← close_relabelLegs F hJ hJ₂ hJ₁, hF,
    close_graft_add hJ₂ Sum.inl_ne_inr hl, Space.graft_union_right,
    close_relabelLegs A.symm (hJ₂.of_equiv A fun z => by rw [A.symm_apply_apply]) hJ₂ hA, map_neg,
    hx, neg_zero]

/-- An element of which two legs are glued to each other and what is left is negligible. -/
theorem mk_close_eq_zero_of_contract {x : Space R α} {l l' : α}
    (hx : Space.contract R (-2 * (n : R)) (Equiv.swap l l') (Equiv.swap_apply_self l l') x ∈
      negligible R n {a // Equiv.swap l l' a = a}) {M : Type} [DecidableEq M] [Fintype M]
    {m : α ⊕ M → α ⊕ M} (hm : IsPairing m) (h : m (Sum.inl l) = Sum.inl l') (y : Space R M) :
    Space.Truncated.mk R n (close (-2 * (n : R)) m hm (Space.union R x y)) = 0 := by
  have h₁ := FiniteTypeFoundations.sumMap_sumMap (Equiv.swap_apply_self l l')
    (fun _ : M => rfl : ∀ z : M, id (id z) = z)
  have h₂ : ∀ z, Sum.map (Equiv.swap l l') id z ≠ z → m z = Sum.map (Equiv.swap l l') id z := by
    rintro (a | b) hz
    · by_cases hl : a = l
      · rw [hl, h, Sum.map_inl, Equiv.swap_apply_left]
      by_cases hl' : a = l'
      · rw [hl', ← h, (hm _).1, h, Sum.map_inl, Equiv.swap_apply_right]
      · exact absurd (congrArg Sum.inl (Equiv.swap_apply_of_ne_of_ne hl hl')) hz
    · exact absurd rfl hz
  obtain ⟨m₂, hm₂, h₃⟩ := hm.exists_restrict h₁ h₂
  rw [← close_contract h₁ hm₂ hm h₂ h₃, FiniteTypeFoundations.contract_union _
    (Equiv.swap_apply_self l l') fun _ => rfl]
  set E := FiniteTypeFoundations.sumInvFixed (m := Equiv.swap l l') (n := (id : M → M))
  rw [close_relabelLegs E (hm₂.of_equiv E.symm fun z => ?_) hm₂
    fun z => (E.apply_symm_apply _).symm]
  · exact hx _ _ _ _
  · rw [E.apply_symm_apply]

end Negligible

section Forest

open LMO forest tree

variable [Algebra ℚ R]

/-- The number of legs left when two legs are glued to each other. -/
theorem card_swap_fixed {α : Type*} [Fintype α] [DecidableEq α] {l l' : α} (h : l ≠ l') :
    Fintype.card {z // Equiv.swap l l' z = z} + 2 = Fintype.card α := by
  rw [← Equiv.Perm.card_support_swap h, Fintype.card_subtype]
  exact Finset.card_filter_add_card_filter_not _

/-- The sum of all ways of joining `2a` legs in pairs is negligible for `n < a`. -/
theorem forest_mem_negligible_two_mul {n : ℕ} (a : ℕ) (h : n < a) (α : Type) [Fintype α]
    [LinearOrder α] [DecidableEq α] (hα : Fintype.card α = 2 * a) :
    forest R a α ∈ negligible R n α := by
  induction a generalizing α with
  | zero => omega
  | succ c ih =>
    suffices H : ∀ (N : ℕ) (M : Type) [DecidableEq M] [Fintype M], Fintype.card M = N →
        ∀ (m : α ⊕ M → α ⊕ M) (hm : IsPairing m) (k : ℕ) (G : Diagram (Fin k) M),
          Space.Truncated.mk R n (close (-2 * (n : R)) m hm
            (Space.union R (forest R (c + 1) α) (Space.of R k G))) = 0 by
      intro M _ _ m hm y
      induction y using Space.induction_on with
      | h0 => rw [map_zero, map_zero, map_zero]
      | hof k G => exact H _ M rfl m hm k G
      | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
      | hsmul r x hx => rw [map_smul, map_smul, map_smul, hx, smul_zero]
    intro N
    induction N using Nat.strong_induction_on with
    | _ N IH =>
    intro M _ _ hM m hm k G
    by_cases hA : ∃ l l', m (Sum.inl l) = Sum.inl l'
    · obtain ⟨l, l', hl⟩ := hA
      have hne : l ≠ l' := fun e => (hm (Sum.inl l)).2 (by rw [hl, e])
      refine mk_close_eq_zero_of_contract ?_ hm hl _
      rw [contract_swap_forest R _ c hα hne]
      by_cases hc : n = c
      · rw [hc, neg_mul, neg_add_cancel, zero_smul]
        exact Submodule.zero_mem _
      · have := card_swap_fixed hne
        exact Submodule.smul_mem _ _ (ih (by omega) _ (by omega))
    · have hp : ∀ l, ∃ p, m (Sum.inl l) = Sum.inr p := fun l => by
        rcases h : m (Sum.inl l) with l' | p
        · exact absurd ⟨l, l', h⟩ hA
        · exact ⟨p, rfl⟩
      choose p hp using hp
      by_cases hk : 2 * n < k
      · have h0 := union_mem_trivalentPart R (forest_mem_trivalentPart R (c + 1) α)
          (Space.of_mem_trivalentPart R k G)
        rw [hα, Nat.sub_self, Nat.zero_add] at h0
        exact Space.Truncated.mk_eq_zero_of_mem R hk (relabelLegs_mem_trivalentPart R _
          (contract_mem_trivalentPart R _ m (fun l => (hm l).1) h0))
      by_cases hB : ∃ l q, G.pair (Sum.inr (p l)) = Sum.inr q
      · obtain ⟨l, q, hq⟩ := hB
        obtain ⟨m', hm', G', h'⟩ := exists_close_union_eq_of_strut (-2 * (n : R)) hm G (hp l) hq
        have hne : p l ≠ q := fun e => G.pair_ne (Sum.inr (p l)) (by rw [hq, e])
        have := card_swap_fixed hne
        rw [h']
        exact IH _ (by omega) _ rfl m' hm' k G'
      · have hv : ∀ l, ∃ v : Fin k × Fin 3, G.pair (Sum.inr (p l)) = Sum.inl v := fun l => by
          rcases h : G.pair (Sum.inr (p l)) with v | q
          · exact ⟨v, rfl⟩
          · exact absurd ⟨l, q, h⟩ hB
        choose v hv using hv
        obtain ⟨l, l', hne, hl⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun l => (v l).1)
          (by rw [Fintype.card_fin, hα]; omega)
        have hv' : ∀ l, G.pair (Sum.inl (v l)) = Sum.inr (p l) := fun l => by
          rw [← hv, G.pair_pair]
        have hi : (v l).2 ≠ (v l').2 := fun hi => hne <| Sum.inl_injective <| by
          have hl' := hv' l'
          rw [← show v l = v l' from Prod.ext hl hi, hv'] at hl'
          rw [← (hm (Sum.inl l)).1, hp, Sum.inr_injective hl', ← hp, (hm _).1]
        have hl' : G.pair (Sum.inl ((v l).1, (v l').2)) = Sum.inr (p l') := by
          rw [hl]
          exact hv' l'
        rw [close_union_eq_zero_of_vertex _ hm (relabelLegs_forest_two_mul R (c + 1) _ hα) G (hp l)
          (hp l') hi (hv' l) hl', map_zero]

/-- The element `T_m^a` is negligible for `n < a`. -/
theorem forest_mem_negligible {n a : ℕ} (h : n < a) (α : Type) [Fintype α] [LinearOrder α]
    [DecidableEq α] : forest R a α ∈ negligible R n α := by
  suffices H : ∀ N, forest R a (Fin N) ∈ negligible R n (Fin N) by
    rw [← forest_orderIso R a (Fintype.orderIsoFinOfCardEq α rfl)]
    exact relabelLegs_mem_negligible _ (H _)
  intro N
  induction N with
  | zero =>
    rw [forest_eq_zero R a _ (by rw [Fintype.card_fin]; omega)]
    exact Submodule.zero_mem _
  | succ N ih =>
    by_cases hN : N + 1 = 2 * a
    · exact forest_mem_negligible_two_mul a h _ (by rw [Fintype.card_fin, hN])
    have hs := relabelLegs_sub_mem R (negligible R n (Fin (N + 1)))
      (fun σ x hx => relabelLegs_mem_negligible σ hx) (x := forest R a (Fin (N + 1))) fun j => by
        rw [forest_sub_swap R (relabelLegs_finRotate_tree R) (tree_sub_swap R)]
        exact relabelLegs_mem_negligible _ (graft_mem_negligible _ ih)
    let Φ := ∑ σ : Equiv.Perm (Fin (N + 1)),
      (negligible R n (Fin (N + 1))).mkQ ∘ₗ Space.relabelLegs R σ
    have hΦ : ∀ (σ : Equiv.Perm (Fin (N + 1))) (x : Space R (Fin (N + 1))),
        Φ (Space.relabelLegs R σ x) = Φ x := fun σ x => by
      rw [LinearMap.sum_apply, LinearMap.sum_apply]
      refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
      rw [LinearMap.comp_apply, relabelLegs_relabelLegs]
      rfl
    have h0 := apply_forest_eq_zero_of_ne R a (Fin (N + 1)) Φ hΦ
      (by rw [Fintype.card_fin]; exact hN)
    have h1 : ∀ σ : Equiv.Perm (Fin (N + 1)), ((negligible R n (Fin (N + 1))).mkQ ∘ₗ
        Space.relabelLegs R σ) (forest R a (Fin (N + 1))) =
          (negligible R n (Fin (N + 1))).mkQ (forest R a (Fin (N + 1))) := fun σ =>
      ((Submodule.Quotient.eq _).2 (hs σ)).symm
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul R] at h0
    have hu : IsUnit (Fintype.card (Equiv.Perm (Fin (N + 1))) : R) := by
      simpa only [map_natCast] using
        (IsUnit.mk0 (Fintype.card (Equiv.Perm (Fin (N + 1))) : ℚ)
          (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).map (algebraMap ℚ R)
    exact (Submodule.Quotient.mk_eq_zero _).1 (hu.smul_eq_zero.1 h0)

variable (R) in
/-- **Gluing the element `T_m^a` to anything** gives zero in degrees at most `n`, for `n < a`, when
a circle counts `-2n`. -/
theorem mk_contract_union_forest_eq_zero {n a : ℕ} (h : n < a) {α M : Type} [Fintype α]
    [LinearOrder α] [DecidableEq α] [Fintype M] [DecidableEq M] (m : α ⊕ M → α ⊕ M)
    (hm : ∀ l, m (m l) = l) [IsEmpty {l // m l = l}] (y : Space R M) :
    Space.Truncated.mk R n (Space.relabelLegs R (Equiv.equivOfIsEmpty _ Empty)
      (Space.contract R (-2 * (n : R)) m hm (Space.union R (forest R a α) y))) = 0 := by
  have hm' : IsPairing m := fun l => ⟨hm l, fun h => isEmptyElim (⟨l, h⟩ : {l // m l = l})⟩
  rw [← forest_mem_negligible h α M m hm' y, close, LinearMap.comp_apply,
    Subsingleton.elim (noLegs m _) (Equiv.equivOfIsEmpty _ Empty)]

end Forest

end FurtherNotions.GraphCoproduct
