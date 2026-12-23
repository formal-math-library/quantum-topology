/-
Vertices with two ends in a pair of permutations, and counts of classes.
-/
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.CombinatorialMap.Orbits
import Canon.Diagram.Reidemeister

/-!
# Vertices with two ends

For a rotation `σ` and an involution `α` of a finite type of darts, the number
`excess σ α = 2 P - F`, with `P` the orbits of the pair and `F` the cycles of `σ * α`, does not
change when a two-cycle of `σ` is taken out of its arc (`Diagram.detach`), nor when the passage
through it changes places with a neighbouring passage.

## Main results

* `FurtherTheory.TwoValent.excess_detach`: taking a two-valent vertex out of its arc.
* `FurtherTheory.TwoValent.excess_slide`: sliding a two-valent vertex past a neighbour.
* `FurtherTheory.TwoValent.card_quotient_eq_of_classifier`: counting classes by a classifier.
-/

open Equiv Equiv.Perm

namespace FurtherTheory.TwoValent

variable {A B K : Type*}

/-- A surjection whose fibres are the classes of a relation counts them. -/
theorem card_quotient_eq_of_classifier (s : Setoid A) (c : A → K) (hsurj : Function.Surjective c)
    (h : ∀ a b, c a = c b ↔ s a b) : Nat.card (Quotient s) = Nat.card K :=
  Nat.card_congr (Equiv.ofBijective (Quotient.lift c fun a b hab => (h a b).2 hab)
    ⟨fun p q => Quotient.inductionOn₂ p q fun a b hab => Quotient.sound ((h a b).1 hab),
      fun k => (hsurj k).elim fun a ha => ⟨Quotient.mk _ a, ha⟩⟩)

/-- A map that intertwines the steps of two pairs of permutations respects their orbits. -/
theorem sup_le_comap [Finite A] {σ α : Perm A} {σ' α' : Perm B} (φ : A → B)
    (hσ : ∀ a, σ' (φ a) = φ (σ a)) (hα : ∀ a, α' (φ a) = φ (α a)) :
    SameCycle.setoid σ ⊔ SameCycle.setoid α ≤
      Setoid.comap φ (SameCycle.setoid σ' ⊔ SameCycle.setoid α') :=
  sup_le
    (sameCycle_setoid_le_of_step σ _ fun a =>
      (le_sup_left : SameCycle.setoid σ' ≤ _) (⟨1, by rw [zpow_one, hσ]⟩ : σ'.SameCycle _ _))
    (sameCycle_setoid_le_of_step α _ fun a =>
      (le_sup_right : SameCycle.setoid α' ≤ _) (⟨1, by rw [zpow_one, hα]⟩ : α'.SameCycle _ _))

/-- An injection that intertwines two permutations respects and reflects their cycles. -/
theorem sameCycle_map_iff {σ : Perm A} {σ' : Perm B} {φ : A → B} (hφ : Function.Injective φ)
    (h : ∀ a, σ' (φ a) = φ (σ a)) {a b : A} : σ'.SameCycle (φ a) (φ b) ↔ σ.SameCycle a b := by
  have hz : ∀ (i : ℤ) a, (σ' ^ i) (φ a) = φ ((σ ^ i) a) := by
    intro i
    induction i using Int.induction_on with
    | zero => intro a; rfl
    | succ i ih =>
      intro a
      rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, h, ih]
    | pred i ih =>
      intro a
      rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ← ih]
      congr 1
      rw [Perm.inv_eq_iff_eq, h, Perm.coe_inv, Equiv.apply_symm_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hφ (by rw [← hz, hi])⟩, fun ⟨i, hi⟩ => ⟨i, by rw [hz, hi]⟩⟩

/-- A conjugation respects and reflects the orbits of a pair. -/
theorem sup_comap_of_equiv [Finite A] [Finite B] {σ α : Perm A} {σ' α' : Perm B} (φ : A ≃ B)
    (hσ : ∀ a, σ' (φ a) = φ (σ a)) (hα : ∀ a, α' (φ a) = φ (α a)) {a b : A} :
    (SameCycle.setoid σ' ⊔ SameCycle.setoid α') (φ a) (φ b) ↔
      (SameCycle.setoid σ ⊔ SameCycle.setoid α) a b := by
  refine ⟨fun h => ?_, fun h => sup_le_comap φ hσ hα h⟩
  have back : ∀ (g : Perm A) (g' : Perm B), (∀ a, g' (φ a) = φ (g a)) →
      ∀ y, g (φ.symm y) = φ.symm (g' y) := fun g g' hg y => by
    rw [Equiv.eq_symm_apply, ← hg, Equiv.apply_symm_apply]
  have h' := sup_le_comap φ.symm (back σ σ' hσ) (back α α' hα) h
  simpa only [Setoid.comap_rel, Equiv.symm_apply_apply] using h'

/-- Twice the pieces less the faces of a pair of permutations. -/
noncomputable def excess (σ α : Perm A) : ℤ :=
  2 * (Nat.card (Quotient (SameCycle.setoid σ ⊔ SameCycle.setoid α)) : ℤ) -
    Nat.card (Quotient (SameCycle.setoid (σ * α)))

/-- Conjugate pairs have the same excess. -/
theorem excess_congr [Finite A] [Finite B] {σ α : Perm A} {σ' α' : Perm B} (φ : A ≃ B)
    (hσ : ∀ a, σ' (φ a) = φ (σ a)) (hα : ∀ a, α' (φ a) = φ (α a)) :
    excess σ' α' = excess σ α := by
  have h1 : Nat.card (Quotient (SameCycle.setoid σ' ⊔ SameCycle.setoid α')) =
      Nat.card (Quotient (SameCycle.setoid σ ⊔ SameCycle.setoid α)) :=
    (Nat.card_congr (Quotient.congr φ fun a b => (sup_comap_of_equiv φ hσ hα).symm)).symm
  have h2 : Nat.card (Quotient (SameCycle.setoid (σ' * α'))) =
      Nat.card (Quotient (SameCycle.setoid (σ * α))) :=
    (Nat.card_congr (Quotient.congr φ fun a b => (sameCycle_map_iff φ.injective fun a => by
      rw [Perm.mul_apply, Perm.mul_apply, hα, hσ]).symm)).symm
  rw [excess, excess, h1, h2]

variable [DecidableEq A]

/-- Taking `a` and `b` out of their arcs, as a conjugation. -/
def detachPerm (α : Perm A) (a b : A) : Perm A := swap a (α b) * α * swap a (α b)

/-- As a function it is `Diagram.detach`. -/
theorem coe_detachPerm (α : Perm A) (a b : A) : ⇑(detachPerm α a b) = Diagram.detach α a b := rfl

/-- A fixed-point-free involution stays one. -/
theorem detachPerm_spec {α : Perm A} (hα : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d) (a b : A) :
    (∀ d, detachPerm α a b (detachPerm α a b d) = d) ∧ ∀ d, detachPerm α a b d ≠ d := by
  refine ⟨fun d => by simp [detachPerm, hα], fun d h => hne (swap a (α b) d) ?_⟩
  have := congrArg (swap a (α b)) h
  simpa [detachPerm] using this

/-- `a` and `b` become partners. -/
theorem detachPerm_apply {α : Perm A} (hα : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d) {a b : A}
    (hab : a ≠ b) : detachPerm α a b a = b := by
  rw [detachPerm, Perm.mul_apply, Perm.mul_apply, swap_apply_left, hα,
    swap_apply_of_ne_of_ne (Ne.symm hab) fun h => hne b h.symm]

/-- Partners other than `a` and `b` and away from them stay partners. -/
theorem detachPerm_of_pair {α : Perm A} (hα : ∀ d, α (α d) = d) {a b x y : A} (h : α x = y)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : detachPerm α a b x = y := by
  have hx : x ≠ α b := fun e => hyb (by rw [← h, e, hα])
  have hy : y ≠ α b := fun e => hxb (α.injective (h.trans e))
  rw [detachPerm, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hxa hx, h,
    swap_apply_of_ne_of_ne hya hy]

variable [Finite A]

/-- **Taking out a vertex with two ends.**  If `σ` exchanges `a` and `b`, taking them out of
their arcs keeps `2 P - F`: either nothing changes, or the vertex becomes a circle of its own,
one piece and two faces more. -/
theorem excess_detach {σ α : Perm A} {a b : A} (hab : a ≠ b) (hσa : σ a = b) (hσb : σ b = a)
    (hα : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d) :
    excess σ (detachPerm α a b) = excess σ α := by
  by_cases hloop : α a = b
  · have hba : α b = a := by rw [← hloop, hα]
    have : detachPerm α a b = α := by simp [detachPerm, hba, swap_self, ← Perm.one_def]
    rw [this]
  set β := detachPerm α a b with hβ
  set a' := α a with ha'
  set b' := α b with hb'
  have hαa' : α a' = a := hα a
  have hαb' : α b' = b := hα b
  have n1 : a' ≠ a := hne a
  have n2 : a' ≠ b := hloop
  have n3 : b' ≠ b := hne b
  have n4 : b' ≠ a := fun h => hloop (by rw [ha', ← h, hαb'])
  have n5 : a' ≠ b' := fun h => hab (α.injective h)
  have hβa : β a = b := detachPerm_apply hα hne hab
  obtain ⟨hβinv, -⟩ := detachPerm_spec hα hne a b
  have hβb : β b = a := by rw [← hβa, hβinv]
  have hβa' : β a' = b' := by
    rw [hβ, detachPerm, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne n1 n5, hαa',
      swap_apply_left]
  have hβo : ∀ d, d ≠ a → d ≠ b → d ≠ a' → d ≠ b' → β d = α d := fun d h1 h2 h3 h4 =>
    detachPerm_of_pair hα rfl h1 h2 (fun h => h3 (by rw [ha', ← h, hα]))
      (fun h => h4 (by rw [hb', ← h, hα]))
  have hprod : σ * β = σ * α * swap a b' * swap b a' := by
    rw [mul_assoc (σ * α), mul_assoc σ α]
    refine congrArg (σ * ·) (Equiv.ext fun d => ?_)
    rw [Perm.mul_apply, Perm.mul_apply]
    rcases eq_or_ne d a with rfl | h1
    · rw [hβa, swap_apply_of_ne_of_ne hab n1.symm, swap_apply_left, hαb']
    rcases eq_or_ne d b with rfl | h2
    · rw [hβb, swap_apply_left, swap_apply_of_ne_of_ne n1 n5, hαa']
    rcases eq_or_ne d a' with rfl | h3
    · rw [hβa', swap_apply_right, swap_apply_of_ne_of_ne hab.symm n3.symm]
    rcases eq_or_ne d b' with rfl | h4
    · rw [swap_apply_of_ne_of_ne h2 h3, swap_apply_right,
        show β b' = a' by rw [← hβa', hβinv]]
    rw [swap_apply_of_ne_of_ne h2 h3, swap_apply_of_ne_of_ne h1 h4, hβo d h1 h2 h3 h4]
  have c1 := card_cycles_mul_swap_of_sameCycle (σ * α) (x := a) (y := b')
    (SameCycle.symm ⟨1, by rw [zpow_one, Perm.mul_apply, hαb', hσb]⟩) n4.symm
  have c2 := card_cycles_mul_swap_of_sameCycle (σ * α * swap a b') (x := b) (y := a')
    (SameCycle.symm ⟨1, by
      rw [zpow_one, Perm.mul_apply, swap_apply_of_ne_of_ne n1 n5, Perm.mul_apply, hαa', hσa]⟩)
    n2.symm
  rw [← hprod] at c2
  have hle : SameCycle.setoid σ ⊔ SameCycle.setoid β ≤
      SameCycle.setoid σ ⊔ SameCycle.setoid α := by
    set s := SameCycle.setoid σ ⊔ SameCycle.setoid α
    have eα : ∀ d, s d (α d) := fun d =>
      (le_sup_right : SameCycle.setoid α ≤ s) (⟨1, by simp⟩ : α.SameCycle d (α d))
    have eab : s a b := (le_sup_left : SameCycle.setoid σ ≤ s)
      (⟨1, by simpa using hσa⟩ : σ.SameCycle a b)
    refine sup_le le_sup_left (sameCycle_setoid_le_of_step β _ fun d => ?_)
    rcases eq_or_ne d a with rfl | h1
    · rw [hβa]; exact eab
    rcases eq_or_ne d b with rfl | h2
    · rw [hβb]; exact s.symm eab
    have j : s a' b' := s.trans (s.symm (eα a)) (s.trans eab (eα b))
    rcases eq_or_ne d a' with rfl | h3
    · rw [hβa']; exact j
    rcases eq_or_ne d b' with rfl | h4
    · rw [show β b' = a' by rw [← hβa', hβinv]]; exact s.symm j
    rw [hβo d h1 h2 h3 h4]; exact eα d
  have key := Setoid.card_quotient_eq_add_one_of_merge
    (SameCycle.setoid σ ⊔ SameCycle.setoid β) (SameCycle.setoid σ ⊔ SameCycle.setoid α) a a' hle
    ((le_sup_right : SameCycle.setoid α ≤ _) (⟨1, by simp [ha']⟩ : α.SameCycle a a')) ?_ ?_
  · rw [excess, excess, key]
    omega
  · intro h
    let pair : Setoid A := Setoid.ker fun d => decide (d = a ∨ d = b)
    have hle' : SameCycle.setoid σ ⊔ SameCycle.setoid β ≤ pair := by
      refine sup_le (sameCycle_setoid_le_of_step _ _ fun d => ?_)
        (sameCycle_setoid_le_of_step _ _ fun d => ?_)
      · show decide _ = decide _
        refine decide_eq_decide.2 ⟨?_, ?_⟩
        · rintro (rfl | rfl)
          exacts [Or.inr hσa, Or.inl hσb]
        · rintro (h | h)
          exacts [Or.inr (σ.injective (h.trans hσb.symm)), Or.inl (σ.injective (h.trans hσa.symm))]
      · show decide _ = decide _
        refine decide_eq_decide.2 ⟨?_, ?_⟩
        · rintro (rfl | rfl)
          exacts [Or.inr hβa, Or.inl hβb]
        · rintro (h | h)
          exacts [Or.inr (β.injective (h.trans hβb.symm)), Or.inl (β.injective (h.trans hβa.symm))]
    have := hle' h
    simp only [pair, Setoid.ker_def, true_or, decide_true] at this
    rcases of_decide_eq_true this.symm with h' | h'
    exacts [n1 h', n2 h']
  · set r := SameCycle.setoid σ ⊔ SameCycle.setoid β
    let m : Setoid A := ⟨_, Setoid.merge_equivalence r a a'⟩
    have hm : SameCycle.setoid σ ⊔ SameCycle.setoid α ≤ m := by
      have eσ : ∀ d, r d (σ d) := fun d =>
        (le_sup_left : SameCycle.setoid σ ≤ r) (⟨1, by simp⟩ : σ.SameCycle d (σ d))
      have eβ : ∀ d, r d (β d) := fun d =>
        (le_sup_right : SameCycle.setoid β ≤ r) (⟨1, by simp⟩ : β.SameCycle d (β d))
      have eba : r b a := by simpa [hσb] using eσ b
      have eb' : r b' a' := by simpa [show β b' = a' by rw [← hβa', hβinv]] using eβ b'
      refine sup_le (sameCycle_setoid_le_of_step _ _ fun d => Or.inl (eσ d))
        (sameCycle_setoid_le_of_step _ _ fun d => ?_)
      rcases eq_or_ne d a with rfl | h1
      · exact Or.inr (Or.inl ⟨r.refl _, r.refl _⟩)
      rcases eq_or_ne d b with rfl | h2
      · exact Or.inr (Or.inl ⟨eba, eb'⟩)
      rcases eq_or_ne d a' with rfl | h3
      · rw [hαa']; exact Or.inr (Or.inr ⟨r.refl _, r.refl _⟩)
      rcases eq_or_ne d b' with rfl | h4
      · rw [hαb']; exact Or.inr (Or.inr ⟨eb', eba⟩)
      refine Or.inl ?_
      simpa [hβo d h1 h2 h3 h4] using eβ d
    exact fun u v huv => hm huv

/-- **Sliding a vertex with two ends.**  If the arc from `v` ends at an end `w` of a vertex `w`,
`z` with two ends, exchanging the passage `u`, `v` with `w`, `z` along the strand keeps
`2 P - F`. -/
theorem excess_slide {σ α : Perm A} {u v w z : A} (hwz : w ≠ z) (huv : u ≠ v) (huw : u ≠ w)
    (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) (hσw : σ w = z) (hσz : σ z = w)
    (hα : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d) (hvw' : α v = w) :
    excess σ (swap v z * swap u w * α * (swap v z * swap u w)) = excess σ α := by
  set τ := swap v z * swap u w with hτ
  have hτinv : τ * τ = 1 := by
    ext d
    simp only [hτ, Perm.mul_apply, Perm.one_apply]
    rcases eq_or_ne d u with rfl | h1
    · simp [swap_apply_of_ne_of_ne hvw.symm hwz, swap_apply_of_ne_of_ne huv huz]
    rcases eq_or_ne d w with rfl | h2
    · simp [swap_apply_of_ne_of_ne huv huz, swap_apply_of_ne_of_ne hvw.symm hwz]
    rcases eq_or_ne d v with rfl | h3
    · simp [swap_apply_of_ne_of_ne huv.symm hvw, swap_apply_of_ne_of_ne huz.symm hwz.symm]
    rcases eq_or_ne d z with rfl | h4
    · simp [swap_apply_of_ne_of_ne huz.symm hwz.symm, swap_apply_of_ne_of_ne huv.symm hvw]
    simp [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h3 h4]
  have hττ : ∀ d, τ (τ d) = d := fun d => by rw [← Perm.mul_apply, hτinv, Perm.one_apply]
  set β := τ * α * τ with hβ
  have hβinv : ∀ d, β (β d) = d := fun d => by simp [hβ, Perm.mul_apply, hττ, hα]
  have hβne : ∀ d, β d ≠ d := fun d h => hne (τ d) (by
    have := congrArg τ h
    simpa [hβ, Perm.mul_apply, hττ] using this)
  have tz : τ z = v := by simp [hτ, swap_apply_of_ne_of_ne huz.symm hwz.symm]
  have tw : τ w = u := by simp [hτ, swap_apply_of_ne_of_ne huv huz]
  rw [← excess_detach hwz hσw hσz hα hne, ← excess_detach hwz hσw hσz hβinv hβne]
  refine congrArg (excess σ) (Equiv.ext fun d => ?_)
  have hβz : β z = u := by rw [hβ, Perm.mul_apply, Perm.mul_apply, tz, hvw', tw]
  set s := swap w (α z) with hs
  have hwv : swap w u * τ = swap v z := by
    rw [hτ, swap_comm u w]
    ext x
    simp only [Perm.mul_apply]
    rcases eq_or_ne x u with rfl | h1
    · rw [swap_apply_right, swap_apply_of_ne_of_ne hvw.symm hwz, swap_apply_left,
        swap_apply_of_ne_of_ne huv huz]
    rcases eq_or_ne x w with rfl | h2
    · rw [swap_apply_left, swap_apply_of_ne_of_ne huv huz, swap_apply_right,
        swap_apply_of_ne_of_ne hvw.symm hwz]
    rw [swap_apply_of_ne_of_ne h2 h1]
    rcases eq_or_ne x v with rfl | h3
    · rw [swap_apply_left, swap_apply_of_ne_of_ne hwz.symm huz.symm]
    rcases eq_or_ne x z with rfl | h4
    · rw [swap_apply_right, swap_apply_of_ne_of_ne hvw huv.symm]
    rw [swap_apply_of_ne_of_ne h3 h4, swap_apply_of_ne_of_ne h2 h1]
  have htv : τ * swap w u = swap v z := by
    have := congrArg (fun p : Perm A => p⁻¹) hwv
    simpa [mul_inv_rev, inv_eq_of_mul_eq_one_right hτinv] using this
  show (swap w (β z) * β * swap w (β z)) d = (s * α * s) d
  rw [hβz, hβ, show swap w u * (τ * α * τ) * swap w u = swap w u * τ * α * (τ * swap w u) by
    simp only [mul_assoc], hwv, htv]
  -- both are `α` with its arcs at `v`, `w`, `z` paired anew
  have hαw : α w = v := by rw [← hvw', hα]
  simp only [Perm.mul_apply, hs]
  set Z := α z with hZ
  have hαZ : α Z = z := hα z
  have nZz : Z ≠ z := hne z
  have nZv : Z ≠ v := fun h => hwz (by rw [← hαZ, h, hvw'])
  have nZw : Z ≠ w := fun h => hvz (by rw [← hαZ, h, hαw])
  rcases eq_or_ne d v with rfl | h1
  · rw [swap_apply_left, ← hZ, swap_apply_of_ne_of_ne nZv nZz, swap_apply_of_ne_of_ne hvw
      nZv.symm, hvw', swap_apply_left]
  rcases eq_or_ne d z with rfl | h2
  · rw [swap_apply_right, hvw', swap_apply_of_ne_of_ne hvw.symm hwz,
      swap_apply_of_ne_of_ne hwz.symm nZz.symm, ← hZ, swap_apply_right]
  rcases eq_or_ne d w with rfl | h3
  · rw [swap_apply_of_ne_of_ne h1 h2, hαw, swap_apply_left, swap_apply_left, hαZ,
      swap_apply_of_ne_of_ne hwz.symm nZz.symm]
  rcases eq_or_ne d Z with rfl | h4
  · rw [swap_apply_of_ne_of_ne h1 h2, hαZ, swap_apply_right, swap_apply_right, hαw,
      swap_apply_of_ne_of_ne hvw nZv.symm]
  rw [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h3 h4,
    swap_apply_of_ne_of_ne (fun h => h3 (by rw [← hvw', ← h, hα]))
      (fun h => h4 (by rw [hZ, ← h, hα])),
    swap_apply_of_ne_of_ne (fun h => h1 (by rw [← hαw, ← h, hα]))
      (fun h => h2 (by rw [← hαZ, ← h, hα]))]

omit [DecidableEq A] in
/-- Circles put next to a map, each with two ends and two faces, keep `2 P - F`. -/
theorem excess_sum_circles [Fintype K] [DecidableEq K] (σ α : Perm A) (J : Perm K)
    (hJ : ∀ k, J (J k) = k) (hJne : ∀ k, J k ≠ k) :
    excess (Equiv.Perm.sumCongr σ J) (Equiv.Perm.sumCongr α J) = excess σ α := by
  set S := Equiv.Perm.sumCongr σ J
  set T := Equiv.Perm.sumCongr α J
  set s := SameCycle.setoid σ ⊔ SameCycle.setoid α
  have hJJ : J * J = 1 := Equiv.ext fun k => hJ k
  have hST : S * T = Equiv.Perm.sumCongr (σ * α) 1 := by
    rw [Perm.sumCongr_mul, hJJ]
  have hP : Nat.card (Quotient (SameCycle.setoid S ⊔ SameCycle.setoid T)) =
      Nat.card (Quotient s ⊕ Quotient (SameCycle.setoid J)) := by
    let c : A ⊕ K → Quotient s ⊕ Quotient (SameCycle.setoid J) :=
      Sum.map (Quotient.mk s) (Quotient.mk _)
    refine card_quotient_eq_of_classifier _ c ?_ fun x y => ⟨fun h => ?_, fun h => ?_⟩
    · rintro (q | q) <;> induction q using Quotient.inductionOn with
        | h a => first | exact ⟨Sum.inl a, rfl⟩ | exact ⟨Sum.inr a, rfl⟩
    · rcases x with x | x <;> rcases y with y | y <;>
        simp only [c, Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
      · exact sup_le_comap (σ' := S) (α' := T) Sum.inl (fun _ => rfl) (fun _ => rfl)
          (Quotient.exact h)
      · exact sup_le_comap (σ := J) (α := J) (σ' := S) (α' := T) Sum.inr (fun _ => rfl)
          (fun _ => rfl) ((le_sup_left : SameCycle.setoid J ≤ _) (Quotient.exact h))
    · refine (sup_le (sameCycle_setoid_le_of_step S (Setoid.ker c) fun z => ?_)
        (sameCycle_setoid_le_of_step T (Setoid.ker c) fun z => ?_) :
          SameCycle.setoid S ⊔ SameCycle.setoid T ≤ Setoid.ker c) h
      · rcases z with a | k
        · exact congrArg Sum.inl (Quotient.sound ((le_sup_left : SameCycle.setoid σ ≤ s)
            (⟨1, by simp⟩ : σ.SameCycle a (σ a))))
        · exact congrArg Sum.inr (Quotient.sound (⟨1, by simp⟩ : J.SameCycle k (J k)))
      · rcases z with a | k
        · exact congrArg Sum.inl (Quotient.sound ((le_sup_right : SameCycle.setoid α ≤ s)
            (⟨1, by simp⟩ : α.SameCycle a (α a))))
        · exact congrArg Sum.inr (Quotient.sound (⟨1, by simp⟩ : J.SameCycle k (J k)))
  have hF : Nat.card (Quotient (SameCycle.setoid (S * T))) =
      Nat.card (Quotient (SameCycle.setoid (σ * α)) ⊕ K) := by
    let c : A ⊕ K → Quotient (SameCycle.setoid (σ * α)) ⊕ K := Sum.map (Quotient.mk _) id
    refine card_quotient_eq_of_classifier _ c ?_ fun x y => ⟨fun h => ?_, fun h => ?_⟩
    · rintro (q | k)
      · induction q using Quotient.inductionOn with | h a => exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr k, rfl⟩
    · rcases x with x | x <;> rcases y with y | y <;>
        simp only [c, Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
          id_eq] at h
      · exact (sameCycle_map_iff (σ := σ * α) (σ' := S * T) Sum.inl_injective
          (fun _ => rfl)).2 (Quotient.exact h)
      · rw [h]
    · refine (sameCycle_setoid_le_of_step (S * T) (Setoid.ker c) fun z => ?_) h
      rw [hST]
      rcases z with a | k
      · exact congrArg Sum.inl
          (Quotient.sound (⟨1, by simp⟩ : (σ * α).SameCycle a ((σ * α) a)))
      · exact rfl
  have hK := CombinatorialMapB.two_mul_numOrbits_involution J hJ hJne
  rw [CombinatorialMapB.numOrbits_singleton, ← Nat.card_eq_fintype_card] at hK
  simp only [excess, hP, hF, Nat.card_sum, Nat.cast_add, s]
  omega

end FurtherTheory.TwoValent
