/-
Central elements in amalgams and HNN extensions of groups with trivial centre.
-/
import Canon.Lemmas.GroupTheory.PushoutCentre
import Mathlib.GroupTheory.HNNExtension
import Mathlib.Tactic.Group

/-!
# Central elements of splittings over subgroups without centre

An amalgam of two groups with trivial centre along injective homomorphisms has trivial centre.
An HNN extension of a group with trivial centre has a non-trivial central element only if both
associated subgroups are the whole base, and then the base is the kernel of the exponent of the
stable letter.

## Main results

* `Monoid.PushoutI.center_eq_bot_of_bool`
* `HNNExtension.eq_top_of_mem_center`
* `HNNExtension.exists_of_mul_zpow`
-/

open Function

namespace Monoid.PushoutI

variable {G : Bool → Type*} {H : Type*} [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

/-- An amalgam of two groups with trivial centre along injective homomorphisms has trivial
centre. -/
theorem center_eq_bot_of_bool (hφ : ∀ i, Injective (φ i))
    (hG : ∀ i, Subgroup.center (G i) = ⊥) : Subgroup.center (PushoutI φ) = ⊥ := by
  have back : ∀ i (g : G i), of (φ := φ) i g ∈ Subgroup.center (PushoutI φ) → g = 1 := by
    intro i g hg
    refine Subgroup.mem_bot.1 ((hG i).le (Subgroup.mem_center_iff.2 fun g' => ?_))
    refine of_injective hφ i ?_
    rw [map_mul, map_mul, Subgroup.mem_center_iff.1 hg]
  refine (Subgroup.eq_bot_iff_forall _).2 fun z hz => ?_
  by_cases hs : ∃ j, (φ j).range = ⊤
  · obtain ⟨j, hj⟩ := hs
    have hsurj : ∀ x : PushoutI φ, x ∈ (of (φ := φ) (!j)).range := by
      intro x
      induction x using induction_on with
      | of i g =>
        by_cases hi : i = j
        · subst hi
          obtain ⟨c, rfl⟩ := (hj.ge trivial : g ∈ (φ i).range)
          exact ⟨φ (!i) c, (of_apply_eq_base φ _ c).trans (of_apply_eq_base φ _ c).symm⟩
        · obtain rfl : i = !j := by cases i <;> cases j <;> simp_all
          exact ⟨g, rfl⟩
      | base c => exact ⟨φ (!j) c, of_apply_eq_base φ _ c⟩
      | mul x y hx hy => exact mul_mem hx hy
    obtain ⟨g, rfl⟩ := hsurj z
    rw [back _ g hz, map_one]
  · push Not at hs
    obtain ⟨c, rfl⟩ := mem_range_base_of_mem_center hφ hs hz
    have := back true (φ true c) (by rwa [of_apply_eq_base])
    rw [← of_apply_eq_base φ true c, this, map_one]

end Monoid.PushoutI

namespace HNNExtension

open NormalWord

variable {G : Type*} [Group G] {A B : Subgroup G} {φ : A ≃* B}

/-- The exponent of the stable letter. -/
theorem exists_exponent : ∃ f : HNNExtension G A B φ →* Multiplicative ℤ,
    (∀ g, f (of g) = 1) ∧ f t = Multiplicative.ofAdd 1 :=
  ⟨lift 1 (Multiplicative.ofAdd 1) fun a => by simp, fun g => by simp, by simp⟩

/-- The product of the letters of a word. -/
private def letters (L : List (ℤˣ × G)) : HNNExtension G A B φ :=
  (L.map fun x => t ^ (x.1 : ℤ) * of x.2).prod

private theorem letters_append (L L' : List (ℤˣ × G)) :
    (letters (L ++ L') : HNNExtension G A B φ) = letters L * letters L' := by
  simp [letters]

private theorem letters_concat_mul (L : List (ℤˣ × G)) (u : ℤˣ) (g d : G) :
    (letters (L ++ [(u, g * d)]) : HNNExtension G A B φ) = letters (L ++ [(u, g)]) * of d := by
  simp [letters, mul_assoc]

private theorem chain_concat {L : List (ℤˣ × G)} {u : ℤˣ} {g : G}
    (h : (L ++ [(u, g)]).IsChain fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) (g' : G) :
    (L ++ [(u, g')]).IsChain fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1 := by
  rw [List.isChain_append] at h ⊢
  refine ⟨h.1, List.isChain_singleton _, fun x hx y hy => ?_⟩
  obtain rfl : (u, g') = y := by simpa using hy
  exact h.2.2 x hx (u, g) (by simp)

/-- A conjugate of the base by a stable letter whose domain is the whole base. -/
private theorem exists_conj_eq {u : ℤˣ} (hu : toSubgroup A B u = ⊤) (g : G) :
    ∃ g' : G, t ^ (u : ℤ) * (of g : HNNExtension G A B φ) * (t ^ (u : ℤ))⁻¹ = of g' := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨φ ⟨g, hu.ge trivial⟩, by simpa using (equiv_eq_conj (φ := φ) ⟨g, hu.ge trivial⟩).symm⟩
  · exact ⟨φ.symm ⟨g, hu.ge trivial⟩,
      by simpa using (equiv_symm_eq_conj (φ := φ) ⟨g, hu.ge trivial⟩).symm⟩

/-- A reduced word for a central element begins with a stable letter whose target is the whole
base, and ends with the same one. -/
private theorem first_eq_last_of_mem_center {g : G} {L : List (ℤˣ × G)}
    (hc : L.IsChain fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) {u₁ : ℤˣ} {g₁ : G}
    {L₁ : List (ℤˣ × G)} (hL₁ : L = (u₁, g₁) :: L₁) {L₀ : List (ℤˣ × G)} {u : ℤˣ} {gn : G}
    (hL₀ : L = L₀ ++ [(u, gn)])
    (hz : (of g * letters L : HNNExtension G A B φ) ∈ Subgroup.center _) :
    toSubgroup A B (-u₁) = ⊤ ∧ u₁ = u := by
  classical
  have hcomm := Subgroup.mem_center_iff.1 hz
  have htop : toSubgroup A B (-u₁) = ⊤ := by
    refine eq_top_iff.2 fun d _ => ?_
    set d' := g * d * g⁻¹ with hd'
    let w₁ : ReducedWord G A B := ⟨d' * g, L, hc⟩
    let w₂ : ReducedWord G A B :=
      ⟨g, L₀ ++ [(u, gn * d')], chain_concat (hL₀ ▸ hc) _⟩
    have he : w₁.prod φ = w₂.prod φ := by
      show of (d' * g) * letters L = of g * letters (L₀ ++ [(u, gn * d')])
      rw [letters_concat_mul, ← hL₀, map_mul, mul_assoc, ← mul_assoc (of g) (letters L)]
      exact hcomm (of d')
    have hm := (ReducedWord.map_fst_eq_and_of_prod_eq φ he).2 u₁ (by simp [w₁, hL₁])
    have : (d' * g)⁻¹ * g = d⁻¹ := by rw [hd']; group
    refine inv_mem_iff.1 ?_
    rw [← this]
    exact hm
  refine ⟨htop, by_contra fun hne => ?_⟩
  have hu : u = -u₁ := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
      simp_all
  obtain ⟨M, hM⟩ : ∃ M, L₁ = M ++ [(u, gn)] := by
    rcases List.eq_nil_or_concat L₁ with rfl | ⟨M, x, rfl⟩
    · rw [hL₁] at hL₀
      rcases L₀ with _ | ⟨y, L₀⟩ <;> simp_all
    · rw [List.concat_eq_append] at *
      rw [hL₁, ← List.cons_append] at hL₀
      obtain ⟨-, h⟩ := List.append_inj' hL₀ rfl
      exact ⟨M, by rw [h]⟩
  subst hM
  obtain ⟨y, hy⟩ := exists_conj_eq (φ := φ) (u := u) (hu ▸ htop) (gn * g)
  -- the word conjugated by its first letter
  have hz' : (of g * letters L : HNNExtension G A B φ) = of g₁ * letters M * of y := by
    set K : HNNExtension G A B φ := of g * t ^ (u₁ : ℤ)
    have hK : of g * letters L = K⁻¹ * (of g * letters L) * K := by
      rw [mul_assoc, ← hcomm K, inv_mul_cancel_left]
    refine hK.trans ?_
    have hu' : (u : ℤ) = -(u₁ : ℤ) := by rw [hu, Units.val_neg]
    rw [← hy, hu', hL₁, hu]
    simp [K, letters, mul_assoc, zpow_neg]
  have hc₁ : (M ++ [(u, gn)]).IsChain fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1 :=
    (List.isChain_cons.1 (hL₁ ▸ hc)).2
  have hcM := (List.isChain_append.1 hc₁).1
  let w : ReducedWord G A B := ⟨g, L, hc⟩
  have key : ∀ w' : ReducedWord G A B, w'.toList.length = M.length →
      w'.prod φ ≠ of g * letters L := fun w' hl he => by
    have := congrArg List.length (ReducedWord.map_fst_eq_and_of_prod_eq φ
      (show w.prod φ = w'.prod φ from he.symm)).1
    simp [w, hL₁, hl] at this
    omega
  rcases List.eq_nil_or_concat M with rfl | ⟨M₀, ⟨v, m⟩, rfl⟩
  · refine key ⟨g₁ * y, [], List.isChain_nil⟩ rfl (hz' ▸ ?_)
    simp [ReducedWord.prod, letters]
  · rw [List.concat_eq_append] at hcM key hz'
    refine key ⟨g₁, M₀ ++ [(v, m * y)], chain_concat hcM _⟩ (by simp) (hz' ▸ ?_)
    show of g₁ * letters _ = _
    rw [letters_concat_mul, mul_assoc]

/-- An HNN extension of a group with trivial centre has a non-trivial central element only if
both associated subgroups are everything. -/
theorem eq_top_of_mem_center (hG : Subgroup.center G = ⊥) {z : HNNExtension G A B φ}
    (hz : z ∈ Subgroup.center (HNNExtension G A B φ)) (hz1 : z ≠ 1) : A = ⊤ ∧ B = ⊤ := by
  classical
  obtain ⟨d⟩ := NormalWord.TransversalPair.nonempty G A B
  have split : ∀ x ∈ Subgroup.center (HNNExtension G A B φ), x ≠ 1 →
      ∃ (g : G) (L₁ L₀ : List (ℤˣ × G)) (u : ℤˣ) (g₁ gn : G), (u, g₁) :: L₁ = L₀ ++ [(u, gn)] ∧
        ((u, g₁) :: L₁).IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) ∧
        toSubgroup A B (-u) = ⊤ ∧ of g * letters ((u, g₁) :: L₁) = x := by
    intro x hx hx1
    set w := x • (NormalWord.empty : NormalWord d)
    have hprod : of w.head * letters w.toList = x :=
      show w.prod φ = x by simp [w]
    have hne : w.toList ≠ [] := fun hL => by
      rw [hL] at hprod
      simp only [letters, List.map_nil, List.prod_nil, mul_one] at hprod
      refine hx1 ?_
      have h1 : w.head = 1 :=
        Subgroup.mem_bot.1 (hG.le (Subgroup.mem_center_iff.2 fun g' => of_injective φ
          (by rw [map_mul, map_mul, hprod, Subgroup.mem_center_iff.1 hx])))
      rw [← hprod, h1, map_one]
    obtain ⟨⟨u₁, g₁⟩, L₁, hL'⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨L₀, ⟨un, gn⟩, hL⟩ := (List.eq_nil_or_concat w.toList).resolve_left hne
    rw [List.concat_eq_append] at hL
    obtain ⟨h, rfl⟩ := first_eq_last_of_mem_center (g := w.head) w.chain hL' hL (hprod ▸ hx)
    exact ⟨w.head, L₁, L₀, u₁, g₁, gn, hL' ▸ hL, hL' ▸ w.chain, h, hL' ▸ hprod⟩
  obtain ⟨g, L₁, L₀, u, g₁, gn, hL, hc, hu, hp⟩ := split z hz hz1
  obtain ⟨g', L₁', L₀', v, g₁', gn', hL', hc', hv, hp'⟩ :=
    split z⁻¹ (inv_mem hz) (inv_ne_one.2 hz1)
  suffices hne : u ≠ v by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp_all [toSubgroup_one, toSubgroup_neg_one]
  rintro rfl
  -- otherwise the two words follow each other
  have hcat : (L₀ ++ [(u, gn * g')] ++ (u, g₁') :: L₁').IsChain
      fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1 :=
    List.isChain_append.2 ⟨chain_concat (hL ▸ hc) _, hc', fun x hx y hy => by
      obtain rfl : (u, gn * g') = x := by simpa using hx
      obtain rfl : (u, g₁') = y := by simpa using hy
      exact fun _ => rfl⟩
  have h1 := ReducedWord.toList_eq_nil_of_mem_of_range φ ⟨g, _, hcat⟩ ⟨1, ?_⟩
  · simp at h1
  show of (1 : G) = of g * letters _
  rw [map_one, letters_append, letters_concat_mul, ← hL]
  simp only [mul_assoc, hp']
  rw [← mul_assoc, hp, mul_inv_cancel]

/-- If both associated subgroups are the whole base, every element is one of the base times a
power of the stable letter. -/
theorem exists_of_mul_zpow (hA : A = ⊤) (hB : B = ⊤) (x : HNNExtension G A B φ) :
    ∃ (g : G) (n : ℤ), x = of g * t ^ n := by
  have conj : ∀ (n : ℤ) (g : G), ∃ g', t ^ n * of g = (of g' : HNNExtension G A B φ) * t ^ n := by
    intro n
    induction n using Int.induction_on with
    | zero => exact fun g => ⟨g, by simp⟩
    | succ k ih =>
      intro g
      obtain ⟨g', hg'⟩ := ih (φ ⟨g, hA.ge trivial⟩ : G)
      refine ⟨g', ?_⟩
      rw [zpow_add_one, mul_assoc, t_mul_of ⟨g, hA.ge trivial⟩, ← mul_assoc, hg', mul_assoc]
    | pred k ih =>
      intro g
      obtain ⟨g', hg'⟩ := ih (φ.symm ⟨g, hB.ge trivial⟩ : G)
      refine ⟨g', ?_⟩
      rw [zpow_sub_one, mul_assoc, inv_t_mul_of ⟨g, hB.ge trivial⟩, ← mul_assoc, hg', mul_assoc]
  induction x using induction_on with
  | of g => exact ⟨g, 0, by simp⟩
  | t => exact ⟨1, 1, by simp⟩
  | mul x y hx hy =>
    obtain ⟨⟨g, n, rfl⟩, ⟨g', n', rfl⟩⟩ := hx, hy
    obtain ⟨g'', h⟩ := conj n g'
    exact ⟨g * g'', n + n', by
      rw [mul_assoc, ← mul_assoc (t ^ n), h, map_mul, zpow_add, mul_assoc, mul_assoc]⟩
  | inv x hx =>
    obtain ⟨g, n, rfl⟩ := hx
    obtain ⟨g', h⟩ := conj (-n) g⁻¹
    exact ⟨g', -n, by rw [mul_inv_rev, ← zpow_neg, ← map_inv, h]⟩

/-- If both associated subgroups are the whole base, the base is the kernel of the exponent. -/
theorem mem_range_of_of_exponent_eq_one (hA : A = ⊤) (hB : B = ⊤)
    {f : HNNExtension G A B φ →* Multiplicative ℤ} (hf : ∀ g, f (of g) = 1)
    (ht : f t = Multiplicative.ofAdd 1) {x : HNNExtension G A B φ} (hx : f x = 1) :
    x ∈ (of (φ := φ)).range := by
  obtain ⟨g, n, rfl⟩ := exists_of_mul_zpow hA hB x
  rw [map_mul, hf, one_mul, map_zpow, ht, ← ofAdd_zsmul, ofAdd_eq_one, zsmul_one] at hx
  exact ⟨g, by simp [Int.cast_id ▸ hx]⟩

end HNNExtension
