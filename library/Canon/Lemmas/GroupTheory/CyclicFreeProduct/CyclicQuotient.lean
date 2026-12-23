import Canon.Lemmas.GroupTheory.CyclicFreeProduct.Words
import Canon.Lemmas.GroupTheory.TrianglePowers
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent

/-!
# Quotients by powers of letter words are not cyclic

In the free product of a free group and finite cyclic groups a word with each finite order letter at
most once, of infinite order, raised to a power `δ` with `|δ| ≥ 2`, is killed by a homomorphism
whose image is not cyclic, unless the product is itself cyclic.

## Main results

* `Group.IsLetterWord.exists_hom_not_isCyclic`
-/

namespace Group

variable {O J : Type} [Group O] {ρ : ℕ} {f : FreeGroup (Fin ρ) →* O} {c : J → O} {α : J → ℕ}
  {P : J → Prop}

/-- A homomorphism with two values that generate a group that is not cyclic has an image that is
not cyclic. -/
theorem not_isCyclic_range_of_mem {G : Type} [Group G] {Φ : O →* G} {g h : G} (hg : g ∈ Φ.range)
    (hh : h ∈ Φ.range) (hgh : ¬ IsCyclic (Subgroup.closure ({g, h} : Set G))) :
    ¬ IsCyclic Φ.range := fun _ =>
  hgh (Subgroup.isCyclic_of_le (H' := Φ.range) ((Subgroup.closure_le _).2 (Set.insert_subset hg
    (Set.singleton_subset_iff.2 hh))))

/-- **Powers of letter words.** Unless the free product is cyclic, a homomorphism that kills the
`δ`-th power of a letter word of infinite order has an image that is not cyclic, for `|δ| ≥ 2`. -/
theorem IsLetterWord.exists_hom_not_isCyclic
    (hfree : ∀ (G : Type) [Group G] (φ : FreeGroup (Fin ρ) →* G) (C : J → G),
      (∀ k, C k ^ α k = 1) → ∃ Φ : O →* G, Φ.comp f = φ ∧ ∀ k, Φ (c k) = C k)
    (hc : ∀ k, c k ^ α k = 1) (hα : ∀ k, 0 < α k) {t : O} (ht : IsLetterWord f c α P t)
    (hinf : ¬ IsOfFinOrder t) {δ : ℤ} (hδ : 2 ≤ δ.natAbs) (hne : 2 ≤ ρ ∨ ∃ k, 2 ≤ α k) :
    ∃ (G : Type) (_ : Group G) (Φ : O →* G), Φ (t ^ δ) = 1 ∧ ¬ IsCyclic Φ.range := by
  classical
  obtain ⟨β, n, u, letter, e, hinj, -, he, rfl⟩ := ht
  have hpow : ∀ {G : Type} [Group G] (w : G), w ^ δ.natAbs = 1 → w ^ δ = 1 := fun {G} _ w hw =>
    orderOf_dvd_iff_zpow_eq_one.1 (Int.natCast_dvd.2 (orderOf_dvd_of_pow_eq_one hw))
  have hα2 : ∀ m, 2 ≤ α (letter m) := fun m => by
    have h1 := hα (letter m)
    by_contra h
    exact he m ((show α (letter m) = 1 by omega) ▸ one_dvd _)
  by_cases hρ : 2 ≤ ρ
  · -- the free part has two abelian coordinates
    have : NeZero δ.natAbs := ⟨by omega⟩
    let i₀ : Fin ρ := ⟨0, by omega⟩
    let A := Multiplicative (ZMod δ.natAbs × ZMod δ.natAbs)
    obtain ⟨Φ, hΦf, -⟩ := hfree A (FreeGroup.lift fun i =>
      if i = i₀ then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1)) (fun _ => 1)
      fun _ => one_pow _
    have hgen : ∀ i, Φ (f (FreeGroup.of i)) =
        if i = i₀ then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1) := fun i => by
      rw [← MonoidHom.comp_apply, hΦf, FreeGroup.lift_apply_of]
    have hexp : ∀ a : A, a ^ δ.natAbs = 1 := fun a => by
      refine Multiplicative.toAdd.injective ?_
      rw [toAdd_pow, toAdd_one]
      exact Prod.ext (by rw [Prod.smul_fst, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)
        (by rw [Prod.smul_snd, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)
    refine ⟨A, inferInstance, Φ, by rw [map_zpow]; exact hpow _ (hexp _), fun hcyc => ?_⟩
    have htop : Φ.range = ⊤ := by
      refine eq_top_iff.2 fun a _ => ?_
      have ha : a = Φ (f (FreeGroup.of i₀)) ^ (a.toAdd.1.val : ℕ) *
          Φ (f (FreeGroup.of ⟨1, by omega⟩)) ^ (a.toAdd.2.val : ℕ) := by
        rw [hgen, hgen, if_pos rfl, if_neg (by simp [i₀, Fin.ext_iff])]
        refine Multiplicative.toAdd.injective ?_
        rw [toAdd_mul, toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd]
        exact Prod.ext (by simp) (by simp)
      rw [ha]
      exact mul_mem (pow_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩) _)
        (pow_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩) _)
    have : IsCyclic A :=
      isCyclic_of_surjective Φ.range.subtype fun a => ⟨⟨a, htop ▸ Subgroup.mem_top a⟩, rfl⟩
    have h1 := Nat.le_of_dvd (by omega)
      ((IsCyclic.exponent_eq_card (α := A)) ▸ Monoid.exponent_dvd_of_forall_pow_eq_one hexp)
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod] at h1
    nlinarith
  have hzp : ρ = 1 → ∀ w : FreeGroup (Fin ρ), ∃ (i : Fin ρ) (j : ℤ), FreeGroup.of i ^ j = w := by
    rintro rfl w
    refine ⟨default, Subgroup.mem_zpowers_iff.1 ?_⟩
    rw [Subgroup.zpowers_eq_closure, ← Set.range_unique (f := @FreeGroup.of (Fin 1)),
      FreeGroup.closure_range_of]
    trivial
  rcases n with - | - | n
  · -- no letters
    simp only [List.ofFn_zero, List.prod_nil, mul_one] at hinf ⊢
    obtain rfl | rfl : ρ = 0 ∨ ρ = 1 := by omega
    · exact absurd (by rw [Subsingleton.elim β 1, map_one]; exact IsOfFinOrder.one) hinf
    obtain ⟨k, hk⟩ := hne.resolve_left hρ
    obtain ⟨l, j, rfl⟩ := hzp rfl β
    obtain rfl : l = 0 := Subsingleton.elim _ _
    have hj : j ≠ 0 := by
      rintro rfl
      exact hinf (by rw [zpow_zero, map_one]; exact IsOfFinOrder.one)
    have hjδ : 2 ≤ j.natAbs * δ.natAbs := by
      have := Int.natAbs_pos.2 hj
      nlinarith
    have h1 : ∀ {a : ℕ}, 2 ≤ a → ¬ a ∣ 1 := fun ha h => by have := Nat.le_of_dvd one_pos h; omega
    obtain ⟨G, hG, g, h, hg, hh, -, hgh⟩ :=
      exists_triangle_powers (c := 2) (e := 1) (f := 1) hjδ hk le_rfl (h1 hjδ) (h1 hk)
    obtain ⟨Φ, hΦf, hΦc⟩ := hfree G (FreeGroup.lift fun _ => g) (fun l => if l = k then h else 1)
      fun l => by
        split
        · subst l; exact hh
        · exact one_pow _
    have hval : Φ (f (FreeGroup.of 0)) = g := by
      rw [← MonoidHom.comp_apply, hΦf, FreeGroup.lift_apply_of]
    refine ⟨G, hG, Φ, ?_, not_isCyclic_range_of_mem ⟨_, hval⟩ ⟨c k, by rw [hΦc, if_pos rfl]⟩ hgh⟩
    rw [map_zpow, map_zpow, map_zpow, hval, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one,
      Int.natCast_dvd, Int.natAbs_mul]
    exact orderOf_dvd_of_pow_eq_one hg
  · -- one letter
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hinf ⊢
    have hfin : IsOfFinOrder (f (u 0) * c (letter 0) ^ e 0 * (f (u 0))⁻¹) := by
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨α (letter 0), hα _, ?_⟩
      rw [conj_pow, ← pow_mul, mul_comm (e 0), pow_mul, hc, one_pow, mul_one, mul_inv_cancel]
    obtain rfl | rfl : ρ = 0 ∨ ρ = 1 := by omega
    · exact absurd (by rwa [Subsingleton.elim β 1, map_one, one_mul]) hinf
    obtain ⟨l, j, rfl⟩ := hzp rfl β
    obtain ⟨l', i, hi⟩ := hzp rfl (u 0)
    obtain rfl : l = 0 := Subsingleton.elim _ _
    obtain rfl : l' = 0 := Subsingleton.elim _ _
    have hj : j ≠ 0 := by
      rintro rfl
      exact hinf (by rwa [zpow_zero, map_one, one_mul])
    have hj1 := Int.natAbs_pos.2 hj
    obtain ⟨G, hG, g, h, hg, hh, hgh', hgh⟩ := exists_triangle_powers (a := j.natAbs + 1)
      (e := j.natAbs) (by omega) (hα2 0) hδ
      (fun hd => by have := Nat.le_of_dvd hj1 hd; omega) (he 0)
    set W := g ^ j.sign
    obtain ⟨Φ, hΦf, hΦc⟩ := hfree G (FreeGroup.lift fun _ => W)
      (fun l => if l = letter 0 then W ^ (-i) * h * (W ^ (-i))⁻¹ else 1) fun l => by
        split
        · subst l; rw [conj_pow, hh, mul_one, mul_inv_cancel]
        · exact one_pow _
    have hval : Φ (f (FreeGroup.of 0)) = W := by
      rw [← MonoidHom.comp_apply, hΦf, FreeGroup.lift_apply_of]
    have hW : W ∈ Φ.range := ⟨_, hval⟩
    refine ⟨G, hG, Φ, ?_, not_isCyclic_range_of_mem (g := g) ?_ ?_ hgh⟩
    · simp only [← hi, map_zpow, map_mul, map_pow, map_inv, hval, hΦc, if_true]
      refine hpow _ ?_
      rw [conj_pow, show W ^ j = g ^ j.natAbs by
        rw [← zpow_mul, Int.sign_mul_self_eq_natAbs, zpow_natCast]]
      convert hgh' using 2
      group
    · have hs : j.sign * j.sign = 1 := by
        rcases lt_or_gt_of_ne hj with h' | h'
        · rw [Int.sign_eq_neg_one_of_neg h']; rfl
        · rw [Int.sign_eq_one_of_pos h']; rfl
      rw [show g = W ^ j.sign by rw [← zpow_mul, hs, zpow_one]]
      exact zpow_mem hW _
    · have h2 : W ^ (-i) * h * (W ^ (-i))⁻¹ ∈ Φ.range := ⟨c (letter 0), by rw [hΦc, if_pos rfl]⟩
      rw [show h = (W ^ (-i))⁻¹ * (W ^ (-i) * h * (W ^ (-i))⁻¹) * W ^ (-i) by group]
      exact mul_mem (mul_mem (inv_mem (zpow_mem hW _)) h2) (zpow_mem hW _)
  · -- two letters
    obtain ⟨G, hG, g, h, hg, hh, hgh', hgh⟩ :=
      exists_triangle_powers (hα2 0) (hα2 1) hδ (he 0) (he 1)
    have h01 : letter 1 ≠ letter 0 := fun h' => by simpa using hinj h'
    obtain ⟨Φ, hΦf, hΦc⟩ := hfree G 1
      (fun l => if l = letter 0 then g else if l = letter 1 then h else 1) fun l => by
        split
        · subst l; exact hg
        split
        · subst l; exact hh
        · exact one_pow _
    have hf1 : ∀ w, Φ (f w) = 1 := fun w => by
      rw [← MonoidHom.comp_apply, hΦf, MonoidHom.one_apply]
    refine ⟨G, hG, Φ, ?_, not_isCyclic_range_of_mem ⟨c (letter 0), by rw [hΦc, if_pos rfl]⟩
      ⟨c (letter 1), by rw [hΦc, if_neg h01, if_pos rfl]⟩ hgh⟩
    rw [map_zpow]
    refine hpow _ ?_
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    simp only [map_mul, map_inv, map_pow, hf1, map_list_prod, List.map_ofFn, one_mul, inv_one,
      mul_one, hΦc, if_true, Fin.succ_zero_eq_one, if_neg h01]
    rw [List.prod_eq_one (fun w hw => ?_), mul_one]
    · exact hgh'
    obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hw
    have hm0 : letter m.succ.succ ≠ letter 0 := fun h' => Fin.succ_ne_zero _ (hinj h')
    have hm1 : letter m.succ.succ ≠ letter 1 := fun h' =>
      Fin.succ_ne_zero m (Fin.succ_injective _ ((hinj h').trans Fin.succ_zero_eq_one.symm))
    simp [hf1, hΦc, if_neg hm0, if_neg hm1]

end Group
