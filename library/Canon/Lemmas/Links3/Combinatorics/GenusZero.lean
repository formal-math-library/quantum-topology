/-
Pairs of permutations of genus zero, by computations.
-/
import Canon.Lemmas.CombinatorialMap.OrbitCount

/-!
# Genus zero by a computation

A pair of permutations has genus zero when their cycles satisfy Euler's formula for the sphere. Here
the formula is put into forms that a computation can check.

## Main results

* `Published3.numPieces`: the number of orbits of two permutations, found by a search, and
  `Published3.isGenusZero_iff_numPieces`.
* `Published3.isGenusZero_of_labels`: a shorter check, from labels of the cycles.
* `Published3.isGenusZero_congr`: a bijection that carries one pair to another one.
-/

open Equiv Equiv.Perm

namespace Published3

variable {H : Type*} [DecidableEq H]

/-- One step of the search for an orbit: the points reached so far and their images. -/
def spread (f g : Perm H) (S : Finset H) : Finset H := S ∪ (S.image f ∪ S.image g)

/-- The number of orbits of two permutations of a finite type: the sets reached from the points. -/
def numPieces [Fintype H] (f g : Perm H) : ℕ :=
  (Finset.univ.image fun h => (spread f g)^[Fintype.card H] {h}).card

variable (f g : Perm H)

/-- A point is reached from itself. -/
theorem mem_iterate_spread (n : ℕ) (x : H) : x ∈ (spread f g)^[n] {x} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.mem_union_left _ ih

/-- The points reached from `x` lie in its orbit. -/
theorem rel_of_mem_iterate_spread (n : ℕ) (x y : H) (h : y ∈ (spread f g)^[n] {x}) :
    (SameCycle.setoid f ⊔ SameCycle.setoid g) x y := by
  induction n generalizing y with
  | zero =>
    rw [Function.iterate_zero, id, Finset.mem_singleton] at h
    exact h ▸ Setoid.refl' _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    simp only [spread, Finset.mem_union, Finset.mem_image] at h
    rcases h with h | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact ih y h
    · exact Setoid.trans' _ (ih z hz) ((le_sup_left : SameCycle.setoid f ≤ _) ⟨1, rfl⟩)
    · exact Setoid.trans' _ (ih z hz) ((le_sup_right : SameCycle.setoid g ≤ _) ⟨1, rfl⟩)

variable [Fintype H]

/-- After as many steps as there are points the search is complete. -/
theorem spread_iterate_card (x : H) :
    spread f g ((spread f g)^[Fintype.card H] {x}) = (spread f g)^[Fintype.card H] {x} := by
  have key : ∀ n : ℕ, n + 1 ≤ ((spread f g)^[n] {x}).card ∨
      spread f g ((spread f g)^[n] {x}) = (spread f g)^[n] {x} := by
    intro n
    induction n with
    | zero => exact Or.inl (by simp)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · by_cases hs : spread f g ((spread f g)^[n] {x}) = (spread f g)^[n] {x}
        · exact Or.inr (by rw [hs, hs])
        · have h1 : ((spread f g)^[n] {x}).card < (spread f g ((spread f g)^[n] {x})).card :=
            Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, Ne.symm hs⟩)
          exact Or.inl (by omega)
      · exact Or.inr (by rw [h, h])
  rcases key (Fintype.card H) with h | h
  · have := Finset.card_le_univ ((spread f g)^[Fintype.card H] {x})
    omega
  · exact h

/-- The points reached from `x` are those of its orbit. -/
theorem mem_iterate_spread_card_iff (x y : H) :
    y ∈ (spread f g)^[Fintype.card H] {x} ↔ (SameCycle.setoid f ⊔ SameCycle.setoid g) x y := by
  refine ⟨rel_of_mem_iterate_spread f g _ x y, fun h => ?_⟩
  set S := (spread f g)^[Fintype.card H] {x} with hS
  have hstep : ∀ z ∈ S, f z ∈ S ∧ g z ∈ S := fun z hz => by
    rw [hS, ← spread_iterate_card f g x]
    exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)),
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))⟩
  have hpow : ∀ k : Perm H, (∀ z ∈ S, k z ∈ S) → ∀ a b, k.SameCycle a b → a ∈ S → b ∈ S := by
    intro k hk a b hab ha
    obtain ⟨i, rfl⟩ := hab.exists_nat_pow_eq
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hk _ (ih ⟨i, by simp⟩)
  have hiff : ∀ a b, (SameCycle.setoid f ⊔ SameCycle.setoid g) a b → (a ∈ S ↔ b ∈ S) := by
    intro a b hab
    rw [Setoid.sup_eq_eqvGen] at hab
    induction hab with
    | rel a b hr =>
      rcases hr with hr | hr
      · exact ⟨hpow f (fun z hz => (hstep z hz).1) a b hr,
          hpow f (fun z hz => (hstep z hz).1) b a hr.symm⟩
      · exact ⟨hpow g (fun z hz => (hstep z hz).2) a b hr,
          hpow g (fun z hz => (hstep z hz).2) b a hr.symm⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (hiff x y h).1 (mem_iterate_spread f g _ x)

/-- **The search counts the orbits.** -/
theorem card_orbits_eq_numPieces :
    Nat.card (Quotient (SameCycle.setoid f ⊔ SameCycle.setoid g)) = numPieces f g := by
  classical
  let F : Quotient (SameCycle.setoid f ⊔ SameCycle.setoid g) →
      {S // S ∈ Finset.univ.image fun h => (spread f g)^[Fintype.card H] {h}} :=
    Quotient.lift (fun x => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩) fun a b h => by
      refine Subtype.ext (Finset.ext fun z => ?_)
      show z ∈ (spread f g)^[Fintype.card H] {a} ↔ z ∈ (spread f g)^[Fintype.card H] {b}
      rw [mem_iterate_spread_card_iff, mem_iterate_spread_card_iff]
      exact ⟨Setoid.trans' _ (Setoid.symm' _ h), Setoid.trans' _ h⟩
  have hF : Function.Bijective F := by
    constructor
    · intro p q
      induction p using Quotient.inductionOn with
      | h a =>
        induction q using Quotient.inductionOn with
        | h b =>
          intro h
          have h1 : (spread f g)^[Fintype.card H] {a} = (spread f g)^[Fintype.card H] {b} :=
            congrArg Subtype.val h
          refine Quotient.sound ((mem_iterate_spread_card_iff f g a b).1 ?_)
          rw [h1]
          exact mem_iterate_spread f g _ b
    · rintro ⟨S, hS⟩
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
      exact ⟨Quotient.mk _ x, rfl⟩
  rw [Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-- **Genus zero by a search.** -/
theorem isGenusZero_iff_numPieces :
    CombinatorialMapB.IsGenusZero f g ↔
      numPieces f f + numPieces g g + numPieces (f * g) (f * g) =
        Fintype.card H + 2 * numPieces f g := by
  rw [CombinatorialMapB.isGenusZero_iff, Nat.card_eq_fintype_card (α := H),
    ← card_orbits_eq_numPieces, ← card_orbits_eq_numPieces, ← card_orbits_eq_numPieces,
    ← card_orbits_eq_numPieces, sup_idem, sup_idem, sup_idem]

/-- A label that is constant along the cycles of a permutation counts some of them. -/
theorem le_card_cycles {α : Type*} [Finite α] {a : ℕ} (σ : Perm α) (v : α → Fin a)
    (h : (∀ x, v (σ x) = v x) ∧ ∀ k, ∃ x, v x = k) :
    a ≤ Nat.card (Quotient (SameCycle.setoid σ)) := by
  rw [← Nat.card_fin a]
  refine Nat.card_le_card_of_surjective
    (Quotient.lift v fun x y hxy => ?_ : Quotient (SameCycle.setoid σ) → Fin a) fun k => ?_
  · obtain ⟨i, rfl⟩ := (hxy : σ.SameCycle x y).exists_nat_pow_eq
    clear hxy
    induction i with
    | zero => rfl
    | succ i ih => rw [ih, pow_succ', Perm.mul_apply, h.1]
  · obtain ⟨x, rfl⟩ := h.2 k
    exact ⟨Quotient.mk _ x, rfl⟩

/-- **Genus zero from labels.**  Labels of the cycles of `f`, of `g` and of `f * g` and steps that
lead from each point to the point `o`, with enough labels, show that the pair has genus zero. -/
theorem isGenusZero_of_labels {a b c : ℕ} (u : H → Fin a) (v : H → Fin b) (w : H → Fin c)
    (r : H → ℕ) (o : H) (hu : (∀ h, u (f h) = u h) ∧ ∀ k, ∃ h, u h = k)
    (hv : (∀ h, v (g h) = v h) ∧ ∀ k, ∃ h, v h = k)
    (hw : (∀ h, w (f (g h)) = w h) ∧ ∀ k, ∃ h, w h = k)
    (hr : ∀ h, h = o ∨ r (f h) < r h ∨ r (g h) < r h) (habc : Fintype.card H + 2 ≤ a + b + c) :
    CombinatorialMapB.IsGenusZero f g := by
  have h1 := le_card_cycles f u hu
  have h2 := le_card_cycles g v hv
  have h3 := le_card_cycles (f * g) w hw
  have h4 : Nat.card (Quotient (SameCycle.setoid f ⊔ SameCycle.setoid g)) ≤ 1 := by
    have key : ∀ k h, r h ≤ k → (SameCycle.setoid f ⊔ SameCycle.setoid g) h o := by
      intro k
      induction k with
      | zero =>
        intro h hk
        rcases hr h with rfl | hh | hh
        exacts [Setoid.refl' _ _, by omega, by omega]
      | succ k ih =>
        intro h hk
        rcases hr h with rfl | hh | hh
        · exact Setoid.refl' _ _
        · exact Setoid.trans' _ ((le_sup_left : SameCycle.setoid f ≤ _) ⟨1, rfl⟩)
            (ih (f h) (by omega))
        · exact Setoid.trans' _ ((le_sup_right : SameCycle.setoid g ≤ _) ⟨1, rfl⟩)
            (ih (g h) (by omega))
    rw [Finite.card_le_one_iff_subsingleton]
    refine ⟨fun p q => ?_⟩
    induction p using Quotient.inductionOn with
    | h p =>
      induction q using Quotient.inductionOn with
      | h q => exact Quotient.sound (Setoid.trans' _ (key _ p le_rfl)
          (Setoid.symm' _ (key _ q le_rfl)))
  obtain ⟨k, hk⟩ := exists_genus f g
  rw [CombinatorialMapB.isGenusZero_iff]
  rw [Nat.card_eq_fintype_card (α := H)] at hk ⊢
  omega

omit [DecidableEq H] [Fintype H] in
/-- **A bijection that carries one pair of permutations to another one keeps genus zero.** -/
theorem isGenusZero_congr {K : Type*} {f g : Perm H} {f' g' : Perm K} (e : H ≃ K)
    (hf : ∀ h, f' (e h) = e (f h)) (hg : ∀ h, g' (e h) = e (g h)) :
    CombinatorialMapB.IsGenusZero f g ↔ CombinatorialMapB.IsGenusZero f' g' := by
  have h1 : f' = e.permCongr f := Equiv.ext fun k => by
    obtain ⟨h, rfl⟩ := e.surjective k
    simp [hf]
  have h2 : g' = e.permCongr g := Equiv.ext fun k => by
    obtain ⟨h, rfl⟩ := e.surjective k
    simp [hg]
  have h3 : f' * g' = e.permCongr (f * g) := by
    rw [h1, h2]
    exact (map_mul e.permCongrHom f g).symm
  have key := CombinatorialMapB.numOrbits_image_permCongr e
  have k1 := key {f}
  have k2 := key {g}
  have k3 := key {f * g}
  have k4 := key {f, g}
  rw [Set.image_singleton] at k1 k2 k3
  rw [Set.image_pair] at k4
  rw [CombinatorialMapB.IsGenusZero, CombinatorialMapB.IsGenusZero, h3, h1, h2, k1, k2, k3, k4,
    Nat.card_congr e]

end Published3
