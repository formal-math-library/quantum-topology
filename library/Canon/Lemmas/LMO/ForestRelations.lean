import Canon.Lemmas.Combinatorics.WordsSwap
import Canon.Lemmas.LMO.ForestSymm
import Canon.Lemmas.LMO.UnionGraft

/-!
# Rotation and exchange of neighbouring legs for the elements `T_m^n`

The element `T_m^n` of Le, Murakami and Ohtsuki (`LMO.forest`) is a sum of disjoint unions of the
elements `T_m` (`LMO.tree`). Here the two relations of `T_m`, invariance under rotating the legs
(Proposition 2.6) and the difference under exchanging two neighbouring legs (Proposition 2.7),
are carried over to `T_m^n` (Proposition 2.8). Both relations of `T_m` are hypotheses of the
results of this file.

The recursion of `T_m^(n+1)` is a sum over the block `B` of a point `x₀` of the union of `T` on
`B` with `T^n` on the other points, and the point `x₀` may be chosen freely
(`LMO.forest_succ_eq_sum_base`).

* For the rotation, `x₀` is the least point: a bijection that moves the least point to the top
  and keeps the order of the other points rotates the block of `x₀` and keeps the order of the
  other points.
* For the exchange of two neighbouring legs `x ⋖ x'`, `x₀` is a third point. The terms whose
  block contains exactly one of `x`, `x'` cancel in pairs; in the other terms the two legs lie
  together in the block, where the relation of `T` applies, or together outside it, where the
  relation of `T^n` applies by induction.

## Main results

* `LMO.forest_rotate`: `T_m^n` is invariant under rotating its legs.
* `LMO.forest_sub_swap`: `T_(m+1)^n` minus the same with the legs `j`, `j + 1` exchanged is
  `T_m^n` with a fork grafted at its leg `j`.
-/

noncomputable section

namespace LMO

open Jacobi

open tree forest

variable (R : Type*) [CommRing R]

/-! ### Blocks -/

/-- Renaming the legs of a term of the recursion of `T_m^n` along a bijection that carries the
block `B` to the block `B'`. -/
theorem relabelLegs_sumCompl_union {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (B : Finset α) (B' : Finset β) (hB : ∀ a, a ∈ B ↔ e a ∈ B')
    (T : Space R {a // a ∈ B}) (F : Space R {a // a ∉ B}) :
    Space.relabelLegs R e (Space.relabelLegs R (Equiv.sumCompl (· ∈ B)) (Space.union R T F)) =
      Space.relabelLegs R (Equiv.sumCompl (· ∈ B'))
        (Space.union R (Space.relabelLegs R (e.subtypeEquiv hB) T)
          (Space.relabelLegs R (e.subtypeEquiv fun a => not_congr (hB a)) F)) := by
  have h : (Equiv.sumCompl (· ∈ B)).trans e =
      ((e.subtypeEquiv hB).sumCongr (e.subtypeEquiv fun a => not_congr (hB a))).trans
        (Equiv.sumCompl (· ∈ B')) := by
    ext (a | a) <;> rfl
  rw [Space.union_relabelLegs, relabelLegs_relabelLegs, relabelLegs_relabelLegs, h]

variable [Algebra ℚ R]

/-! ### Rotation -/

/-- The element `T` is carried along a bijection that moves the least point to the top and keeps
the order of the other points, given the invariance of `T_m` under rotation. The predicate `p`
marks the point that is moved, if there is one. -/
theorem relabelLegs_treeOn_of_rotate
    (hA1 : ∀ k : ℕ, Space.relabelLegs R (finRotate (k + 2)) (tree R k) = tree R k)
    {α β : Type} [Fintype α] [LinearOrder α] [DecidableEq α] [Fintype β] [LinearOrder β]
    [DecidableEq β] (e : α ≃ β) (p : α → Prop) (hp : ∀ a, p a → ∀ a', a ≤ a')
    (he : ∀ a a', e a < e a' ↔ (a < a' ∧ ¬ p a) ∨ (¬ p a ∧ p a')) :
    Space.relabelLegs R e (treeOn R α) = treeOn R β := by
  by_cases hex : ∃ a, p a
  swap
  · have he' : ∀ a a', e a < e a' ↔ a < a' := fun a a' => by
      rw [he]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact h
        · exact absurd ⟨a', h⟩ hex
      · exact fun h => Or.inl ⟨h, fun hpa => hex ⟨a, hpa⟩⟩
    exact relabelLegs_treeOn R (OrderIso.ofRelIsoLT ⟨e, he' _ _⟩)
  obtain ⟨a₀, ha₀⟩ := hex
  have hc : Fintype.card α = Fintype.card β := Fintype.card_congr e
  by_cases h2 : 2 ≤ Fintype.card α
  swap
  · unfold treeOn
    rw [dif_neg h2, dif_neg (by omega), map_zero]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card α = k + 2 := ⟨Fintype.card α - 2, by omega⟩
  have hk' : Fintype.card β = k + 2 := hc ▸ hk
  set ια := Fintype.orderIsoFinOfCardEq α hk with hια
  have hmark : ∀ a, p a → a = ια 0 := fun a ha => le_antisymm (hp a ha _) (by
    have h0 : (0 : Fin (k + 2)) ≤ ια.symm a := Fin.zero_le _
    simpa using ια.monotone h0)
  have hp0 : p (ια 0) := hmark a₀ ha₀ ▸ ha₀
  let g : Fin (k + 2) ≃ β := (finRotate (k + 2)).trans (ια.toEquiv.trans e)
  have hg : StrictMono g := by
    intro i i' hii'
    change e (ια (finRotate (k + 2) i)) < e (ια (finRotate (k + 2) i'))
    rw [he]
    have hi : i ≠ Fin.last (k + 1) := fun h => by
      rw [h] at hii'
      exact absurd hii' (not_lt.mpr (Fin.le_last _))
    have hri : ((finRotate (k + 2) i : Fin (k + 2)) : ℕ) = i + 1 := coe_finRotate_of_ne_last hi
    have hnp : ¬ p (ια (finRotate (k + 2) i)) := fun hpi => by
      have := ια.injective (hmark _ hpi)
      rw [Fin.ext_iff, hri] at this
      simp at this
    by_cases hi' : i' = Fin.last (k + 1)
    · right
      refine ⟨hnp, ?_⟩
      rw [hi', finRotate_last]
      exact hp0
    · left
      refine ⟨ια.strictMono ?_, hnp⟩
      rw [Fin.lt_def, hri, coe_finRotate_of_ne_last hi']
      exact Nat.succ_lt_succ hii'
  have hgι : (⟨g, fun {a b} => hg.le_iff_le⟩ : Fin (k + 2) ≃o β) =
      Fintype.orderIsoFinOfCardEq β hk' := Subsingleton.elim _ _
  have hge : g = (Fintype.orderIsoFinOfCardEq β hk').toEquiv := by rw [← hgι]
  rw [treeOn_eq R α k hk, treeOn_eq R β k hk', relabelLegs_relabelLegs, ← hge]
  conv_lhs => rw [← hA1 k]
  rw [relabelLegs_relabelLegs]

/-- `T_m^n` is carried along a bijection that moves the least point to the top and keeps the
order of the other points, given the invariance of `T_m` under rotation. -/
theorem relabelLegs_forest_of_rotate
    (hA1 : ∀ k : ℕ, Space.relabelLegs R (finRotate (k + 2)) (tree R k) = tree R k)
    (n : ℕ) {α β : Type} [Fintype α] [LinearOrder α] [DecidableEq α] [Fintype β] [LinearOrder β]
    [DecidableEq β] (e : α ≃ β) (p : α → Prop) (hp : ∀ a, p a → ∀ a', a ≤ a')
    (he : ∀ a a', e a < e a' ↔ (a < a' ∧ ¬ p a) ∨ (¬ p a ∧ p a')) :
    Space.relabelLegs R e (forest R n α) = forest R n β := by
  by_cases hex : ∃ a, p a
  swap
  · have he' : ∀ a a', e a < e a' ↔ a < a' := fun a a' => by
      rw [he]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact h
        · exact absurd ⟨a', h⟩ hex
      · exact fun h => Or.inl ⟨h, fun hpa => hex ⟨a, hpa⟩⟩
    exact forest_orderIso R n (OrderIso.ofRelIsoLT ⟨e, he' _ _⟩)
  obtain ⟨a₀, ha₀⟩ := hex
  have hmark : ∀ a, p a → a = a₀ := fun a ha => le_antisymm (hp a ha _) (hp a₀ ha₀ _)
  cases n with
  | zero =>
    have : Nonempty α := ⟨a₀⟩
    have : Nonempty β := ⟨e a₀⟩
    have hα : Fintype.card α ≠ 0 := Fintype.card_ne_zero
    have hβ : Fintype.card β ≠ 0 := Fintype.card_ne_zero
    rw [forest, dif_neg hα, forest, dif_neg hβ, map_zero]
  | succ n =>
    rw [forest_succ_eq_sum_base R n α a₀, forest_succ_eq_sum_base R n β (e a₀), map_sum]
    refine Finset.sum_nbij' (fun B => B.map e.toEmbedding) (fun B' => B'.map e.symm.toEmbedding)
      ?_ ?_ ?_ ?_ ?_
    · intro B hB
      rw [Finset.mem_filter] at hB ⊢
      exact ⟨Finset.mem_univ _, by rw [Finset.card_map]; exact hB.2.1,
        Finset.mem_map_of_mem _ hB.2.2⟩
    · intro B' hB'
      rw [Finset.mem_filter] at hB' ⊢
      refine ⟨Finset.mem_univ _, by rw [Finset.card_map]; exact hB'.2.1, ?_⟩
      rw [Finset.mem_map_equiv]
      simpa using hB'.2.2
    · intro B _
      ext a
      simp
    · intro B' _
      ext b
      simp
    · intro B hB
      have ha₀B : a₀ ∈ B := (Finset.mem_filter.mp hB).2.2
      have hBe : ∀ a, a ∈ B ↔ e a ∈ B.map e.toEmbedding := fun a => by simp
      let ec : {a // a ∉ B} ≃ {b // b ∉ B.map e.toEmbedding} :=
        e.subtypeEquiv fun a => not_congr (hBe a)
      have hc : ∀ c c' : {a // a ∉ B}, ec c < ec c' ↔ c < c' := fun c c' =>
        (he c.1 c'.1).trans
          ⟨fun h => h.elim (fun h => h.1) fun h => absurd (hmark _ h.2 ▸ ha₀B) c'.2,
            fun h => Or.inl ⟨h, fun hc => c.2 (hmark _ hc ▸ ha₀B)⟩⟩
      rw [relabelLegs_sumCompl_union R e B _ hBe,
        relabelLegs_treeOn_of_rotate R hA1 (e.subtypeEquiv hBe) (fun b => p b.1)
          (fun b hb b' => hp b.1 hb b'.1) (fun b b' => he b.1 b'.1),
        ← forest_orderIso R n (OrderIso.ofRelIsoLT ⟨ec, hc _ _⟩)]
      rfl

/-- Proposition 2.6 for `T_m^n`: invariance under rotating the legs. -/
theorem forest_rotate
    (hA1 : ∀ k : ℕ, Space.relabelLegs R (finRotate (k + 2)) (tree R k) = tree R k)
    (n m : ℕ) :
    Space.relabelLegs R (finRotate m) (forest R n (Fin m)) = forest R n (Fin m) := by
  have h : Space.relabelLegs R (finRotate m).symm (forest R n (Fin m)) = forest R n (Fin m) := by
    refine relabelLegs_forest_of_rotate R hA1 n (finRotate m).symm (fun a => (a : ℕ) = 0)
      (fun a ha a' => ?_) (fun a a' => ?_)
    · rw [Fin.le_def, ha]
      exact Nat.zero_le _
    · cases m with
      | zero => exact a.elim0
      | succ m =>
        have hs : ∀ i : Fin (m + 1), (finRotate (m + 1)).symm i = i - 1 := fun i => by
          rw [Equiv.symm_apply_eq, finRotate_apply, sub_add_cancel]
        rw [hs, hs, Fin.lt_def, Fin.lt_def, Fin.coe_sub_one, Fin.coe_sub_one]
        have h0 : ∀ i : Fin (m + 1), i = 0 ↔ (i : ℕ) = 0 := fun i => Fin.ext_iff
        have ha := a.isLt
        have ha' := a'.isLt
        simp only [h0]
        split_ifs <;> omega
  conv_lhs => rw [← h]
  rw [relabelLegs_relabelLegs, Equiv.symm_trans_self, relabelLegs_refl]

/-! ### Forks -/

/-- A naming `ε` of the legs of a graph with a fork grafted at its leg `x₁`, by the points of an
ordered set `α`: `ε` keeps the order of the old legs, and the new leg lies immediately below the
leg `x₁` at which the fork is grafted. -/
structure IsFork {α α' : Type*} [LinearOrder α] [LinearOrder α'] (ε : α' ⊕ Unit ≃ α) (x₁ : α') :
    Prop where
  /-- The naming keeps the order of the old legs. -/
  lt_iff : ∀ a b : α', ε (Sum.inl a) < ε (Sum.inl b) ↔ a < b
  /-- The new leg lies immediately below the leg at which the fork is grafted. -/
  covBy : ε (Sum.inr ()) ⋖ ε (Sum.inl x₁)

/-- On the points `0, …, n`, the naming in which the new leg is `j` and the old legs `j, …, n - 1`
become `j + 1, …, n` is such a naming, for the fork grafted at the leg `j`. -/
theorem isFork_graftEquiv {n : ℕ} (j : Fin n) : IsFork (graftEquiv j.castSucc) j where
  lt_iff a b := by
    rw [graftEquiv_inl, graftEquiv_inl]
    exact (Fin.strictMono_succAbove _).lt_iff_lt
  covBy := by
    rw [graftEquiv_inr, graftEquiv_inl, Fin.succAbove_of_le_castSucc _ _ le_rfl]
    refine ⟨Fin.castSucc_lt_succ, fun c h₁ h₂ => ?_⟩
    rw [Fin.lt_def] at h₁ h₂
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega

/-- On the points `0, …, n` there is only one such naming. -/
theorem IsFork.eq_graftEquiv {n : ℕ} {φ : Fin n ⊕ Unit ≃ Fin (n + 1)} {j : Fin n}
    (h : IsFork φ j) : φ = graftEquiv j.castSucc := by
  have hf : StrictMono fun i => φ (Sum.inl i) := fun a b hab => (h.lt_iff a b).mpr hab
  have hr : Set.range (fun i => φ (Sum.inl i)) = Set.range (φ (Sum.inr ())).succAbove := by
    rw [Fin.range_succAbove]
    ext b
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩ hb
      exact Sum.inl_ne_inr (φ.injective hb)
    · intro hb
      rcases hφ : φ.symm b with i | u
      · exact ⟨i, by rw [← hφ, Equiv.apply_symm_apply]⟩
      · exact absurd (by rw [← φ.apply_symm_apply b, hφ]) hb
  have hfs : ∀ i, φ (Sum.inl i) = (φ (Sum.inr ())).succAbove i :=
    congrFun ((hf.range_inj (Fin.strictMono_succAbove _)).mp hr)
  have hp : φ (Sum.inr ()) = j.castSucc := by
    have hc := h.covBy
    rw [hfs] at hc
    rcases lt_or_ge j.castSucc (φ (Sum.inr ())) with hlt | hle
    · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at hc
      exact absurd hc.lt (not_lt.mpr hlt.le)
    · rw [Fin.succAbove_of_le_castSucc _ _ hle] at hc
      rcases hle.lt_or_eq with hlt | heq
      · exact absurd Fin.castSucc_lt_succ (hc.2 hlt)
      · exact heq
  ext (i | u)
  · rw [hfs, hp, graftEquiv_inl]
  · rw [graftEquiv_inr, hp]

/-! ### Exchanging two neighbouring legs -/

/-- Proposition 2.7 for the element `T` on any ordered set of legs. -/
theorem treeOn_sub_swap
    (hA1 : ∀ k : ℕ, Space.relabelLegs R (finRotate (k + 2)) (tree R k) = tree R k)
    (hA2 : ∀ (k : ℕ) (j : Fin (k + 2)),
      tree R (k + 1) - Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (tree R (k + 1)) =
        Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (tree R k)))
    {α α' : Type} [Fintype α] [LinearOrder α] [DecidableEq α] [Fintype α'] [LinearOrder α']
    [DecidableEq α'] (ε : α' ⊕ Unit ≃ α) (x₁ : α') (hε : IsFork ε x₁) :
    treeOn R α - Space.relabelLegs R (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁))) (treeOn R α) =
      Space.relabelLegs R ε (Space.graft R x₁ (treeOn R α')) := by
  have hc : Fintype.card α = Fintype.card α' + 1 := by
    rw [← Fintype.card_congr ε, Fintype.card_sum, Fintype.card_unit]
  have hpos : 0 < Fintype.card α' := Fintype.card_pos_iff.mpr ⟨x₁⟩
  by_cases h2 : 2 ≤ Fintype.card α'
  swap
  · have hα : Fintype.card α = 0 + 2 := by omega
    have hT' : treeOn R α' = 0 := by
      unfold treeOn
      rw [dif_neg h2]
    rw [hT', map_zero, map_zero, treeOn_eq R α 0 hα, relabelLegs_relabelLegs, sub_eq_zero]
    set ι := Fintype.orderIsoFinOfCardEq α hα
    have hlt := ι.symm.strictMono hε.covBy.lt
    have h0 : ε (Sum.inr ()) = ι 0 := by
      rw [← ι.symm_apply_eq, Fin.ext_iff]
      have := (ι.symm (ε (Sum.inl x₁))).isLt
      rw [Fin.lt_def] at hlt
      simp only [Fin.val_zero]
      omega
    have h1 : ε (Sum.inl x₁) = ι 1 := by
      rw [← ι.symm_apply_eq, Fin.ext_iff]
      have := (ι.symm (ε (Sum.inl x₁))).isLt
      rw [Fin.lt_def] at hlt
      simp only [Fin.val_one]
      omega
    have hsw : ι.toEquiv.trans (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁))) =
        (finRotate 2).trans ι.toEquiv := by
      rw [h0, h1]
      ext i
      fin_cases i <;> simp
    rw [hsw, ← relabelLegs_relabelLegs, hA1 0]
  · obtain ⟨k, hk⟩ : ∃ k, Fintype.card α' = k + 2 := ⟨Fintype.card α' - 2, by omega⟩
    have hkα : Fintype.card α = (k + 1) + 2 := by omega
    set ι' := Fintype.orderIsoFinOfCardEq α' hk
    set ι := Fintype.orderIsoFinOfCardEq α hkα
    set j := ι'.symm x₁ with hj
    let φ : Fin (k + 2) ⊕ Unit ≃ Fin (k + 1 + 2) :=
      (Equiv.sumCongr ι'.toEquiv (Equiv.refl Unit)).trans (ε.trans ι.symm.toEquiv)
    have hφl : ∀ a, φ (Sum.inl a) = ι.symm (ε (Sum.inl (ι' a))) := fun a => rfl
    have hφr : φ (Sum.inr ()) = ι.symm (ε (Sum.inr ())) := rfl
    have hφ : IsFork φ j := by
      refine ⟨fun a b => ?_, ?_⟩
      · rw [hφl, hφl, ι.symm.lt_iff_lt, hε.lt_iff, ι'.lt_iff_lt]
      · rw [hφl, hφr, hj, OrderIso.apply_symm_apply, apply_covBy_apply_iff]
        exact hε.covBy
    have hφe := hφ.eq_graftEquiv
    have hx : ε (Sum.inr ()) = ι j.castSucc := by
      rw [← ι.symm_apply_eq, ← hφr, hφe, graftEquiv_inr]
    have hx' : ε (Sum.inl x₁) = ι j.succ := by
      have h : φ (Sum.inl j) = j.succ := by
        rw [hφe, graftEquiv_inl, Fin.succAbove_of_le_castSucc _ _ le_rfl]
      rw [← ι.symm_apply_eq, ← h, hφl, hj, OrderIso.apply_symm_apply]
    have hεφ : (Equiv.sumCongr ι'.toEquiv (Equiv.refl Unit)).trans ε =
        (graftEquiv j.castSucc).trans ι.toEquiv := by
      rw [← hφe]
      ext s
      simp [φ]
    have hsw : ι.toEquiv.trans (Equiv.swap (ι j.castSucc) (ι j.succ)) =
        (Equiv.swap j.castSucc j.succ).trans ι.toEquiv := by
      ext i
      simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, Equiv.swap_apply_def,
        EmbeddingLike.apply_eq_iff_eq]
      split_ifs <;> rfl
    have hg := Space.graft_relabelLegs R j ι'.toEquiv (tree R k)
    rw [show ι'.toEquiv j = x₁ from ι'.apply_symm_apply x₁] at hg
    rw [treeOn_eq R α (k + 1) hkα, treeOn_eq R α' k hk, relabelLegs_relabelLegs, hx, hx', hsw,
      ← relabelLegs_relabelLegs, ← map_sub, hA2 k j, relabelLegs_relabelLegs, ← hεφ,
      ← relabelLegs_relabelLegs, hg]

section sub

variable {α α' : Type*} (ε : α' ⊕ Unit ≃ α) (P' : α' → Prop) (P : α → Prop)
  (h : ∀ a', P' a' ↔ P (ε (Sum.inl a')))

/-- The old legs with the property `P'` are the legs with the property `P`, when the new leg does
not have the property `P`. -/
def oldEquiv (hx : ¬ P (ε (Sum.inr ()))) : {a' // P' a'} ≃ {a // P a} :=
  Equiv.ofBijective (fun b => ⟨ε (Sum.inl b.1), (h b.1).mp b.2⟩)
    ⟨fun _ _ hbb' => Subtype.ext (Sum.inl_injective (ε.injective (congrArg Subtype.val hbb'))),
      fun a => by
        rcases hs : ε.symm a.1 with a' | u
        · have ha : ε (Sum.inl a') = a.1 := by rw [← hs, Equiv.apply_symm_apply]
          exact ⟨⟨a', (h a').mpr (ha ▸ a.2)⟩, Subtype.ext ha⟩
        · have ha : ε (Sum.inr ()) = a.1 := by rw [← hs, Equiv.apply_symm_apply]
          exact absurd (ha ▸ a.2) hx⟩

/-- The old legs with the property `P'`, together with the new leg, are the legs with the
property `P`, when the new leg has the property `P`. -/
def forkEquiv (hx : P (ε (Sum.inr ()))) : {a' // P' a'} ⊕ Unit ≃ {a // P a} :=
  Equiv.ofBijective
    (Sum.elim (fun b => ⟨ε (Sum.inl b.1), (h b.1).mp b.2⟩) fun _ => ⟨ε (Sum.inr ()), hx⟩)
    ⟨by
      rintro (b | u) (b' | u') hbb'
      · exact congrArg Sum.inl
          (Subtype.ext (Sum.inl_injective (ε.injective (congrArg Subtype.val hbb'))))
      · exact absurd (ε.injective (congrArg Subtype.val hbb')) Sum.inl_ne_inr
      · exact absurd (ε.injective (congrArg Subtype.val hbb')) Sum.inr_ne_inl
      · rfl,
      fun a => by
        rcases hs : ε.symm a.1 with a' | u
        · have ha : ε (Sum.inl a') = a.1 := by rw [← hs, Equiv.apply_symm_apply]
          exact ⟨Sum.inl ⟨a', (h a').mpr (ha ▸ a.2)⟩, Subtype.ext ha⟩
        · have ha : ε (Sum.inr ()) = a.1 := by rw [← hs, Equiv.apply_symm_apply]
          exact ⟨Sum.inr (), Subtype.ext ha⟩⟩

end sub

/-- A term of the recursion whose block contains exactly one of two neighbouring legs: exchanging
the two legs gives the term of the image block. -/
theorem relabelLegs_swap_term (n : ℕ) {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    {x x' : α} (hxx' : x ⋖ x') (B : Finset α) (hB : ¬ (x ∈ B ↔ x' ∈ B)) :
    Space.relabelLegs R (Equiv.swap x x')
        (Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
          (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B}))) =
      Space.relabelLegs R (Equiv.sumCompl (· ∈ B.map (Equiv.swap x x').toEmbedding))
        (Space.union R (treeOn R {a // a ∈ B.map (Equiv.swap x x').toEmbedding})
          (forest R n {a // a ∉ B.map (Equiv.swap x x').toEmbedding})) := by
  have hBσ : ∀ a, a ∈ B ↔ Equiv.swap x x' a ∈ B.map (Equiv.swap x x').toEmbedding :=
    fun a => by simp
  let eb : {a // a ∈ B} ≃ {a // a ∈ B.map (Equiv.swap x x').toEmbedding} :=
    (Equiv.swap x x').subtypeEquiv hBσ
  let ec : {a // a ∉ B} ≃ {a // a ∉ B.map (Equiv.swap x x').toEmbedding} :=
    (Equiv.swap x x').subtypeEquiv fun a => not_congr (hBσ a)
  have hlt : ∀ a b : α, ¬ (a = x ∧ b = x') → ¬ (a = x' ∧ b = x) →
      (Equiv.swap x x' a < Equiv.swap x x' b ↔ a < b) := fun a b hab hba => by
    convert EulerianWords.swap_lt_swap_iff hxx'.lt (fun h => hxx'.2 h.1 h.2)
      (fun h => hxx'.2 h.1 h.2) (fun h => hba ⟨h.2, h.1⟩) (fun h => hab ⟨h.2, h.1⟩)
  have hb : ∀ b b' : {a // a ∈ B}, eb b < eb b' ↔ b < b' := fun b b' =>
    hlt b.1 b'.1 (fun h => hB ⟨fun _ => h.2 ▸ b'.2, fun _ => h.1 ▸ b.2⟩)
      (fun h => hB ⟨fun _ => h.1 ▸ b.2, fun _ => h.2 ▸ b'.2⟩)
  have hc : ∀ c c' : {a // a ∉ B}, ec c < ec c' ↔ c < c' := fun c c' =>
    hlt c.1 c'.1
      (fun h => hB ⟨fun hx => absurd (h.1 ▸ hx) c.2, fun hx' => absurd (h.2 ▸ hx') c'.2⟩)
      (fun h => hB ⟨fun hx => absurd (h.2 ▸ hx) c'.2, fun hx' => absurd (h.1 ▸ hx') c.2⟩)
  rw [relabelLegs_sumCompl_union R (Equiv.swap x x') B _ hBσ,
    ← relabelLegs_treeOn R (OrderIso.ofRelIsoLT ⟨eb, hb _ _⟩),
    ← forest_orderIso R n (OrderIso.ofRelIsoLT ⟨ec, hc _ _⟩)]
  rfl

/-- Exchanging two neighbouring legs permutes the terms of the recursion whose blocks contain
exactly one of the two legs. -/
theorem sum_relabelLegs_swap_term (n : ℕ) {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    {x x' : α} (hxx' : x ⋖ x') (x₀ : α) (hx₀ : x₀ ≠ x) (hx₀' : x₀ ≠ x') :
    ∑ B ∈ ((Finset.univ : Finset (Finset α)).filter (fun B => 2 ≤ B.card ∧ x₀ ∈ B)).filter
          (fun B => ¬ (x ∈ B ↔ x' ∈ B)),
        Space.relabelLegs R (Equiv.swap x x')
          (Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
            (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B}))) =
      ∑ B ∈ ((Finset.univ : Finset (Finset α)).filter (fun B => 2 ≤ B.card ∧ x₀ ∈ B)).filter
          (fun B => ¬ (x ∈ B ↔ x' ∈ B)),
        Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
          (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B})) := by
  have hmap : ∀ B ∈ ((Finset.univ : Finset (Finset α)).filter
        (fun B => 2 ≤ B.card ∧ x₀ ∈ B)).filter (fun B => ¬ (x ∈ B ↔ x' ∈ B)),
      B.map (Equiv.swap x x').toEmbedding ∈
        ((Finset.univ : Finset (Finset α)).filter (fun B => 2 ≤ B.card ∧ x₀ ∈ B)).filter
          (fun B => ¬ (x ∈ B ↔ x' ∈ B)) := by
    intro B hB
    rw [Finset.mem_filter, Finset.mem_filter] at hB ⊢
    refine ⟨⟨Finset.mem_univ _, by rw [Finset.card_map]; exact hB.1.2.1, ?_⟩, ?_⟩
    · rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hx₀ hx₀']
      exact hB.1.2.2
    · rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact fun h => hB.2 h.symm
  have hinv : ∀ B : Finset α,
      (B.map (Equiv.swap x x').toEmbedding).map (Equiv.swap x x').toEmbedding = B := fun B => by
    ext a
    simp
  exact Finset.sum_nbij' (fun B => B.map (Equiv.swap x x').toEmbedding)
    (fun B => B.map (Equiv.swap x x').toEmbedding) hmap hmap (fun B _ => hinv B)
    (fun B _ => hinv B)
    (fun B hB => relabelLegs_swap_term R n hxx' B (Finset.mem_filter.mp hB).2)

/-- A term of the recursion whose block contains both exchanged legs: the difference is the
corresponding term with one leg less, with a fork grafted at a leg of its block. -/
theorem term_sub_swap_of_mem
    (hA1 : ∀ k : ℕ, Space.relabelLegs R (finRotate (k + 2)) (tree R k) = tree R k)
    (hA2 : ∀ (k : ℕ) (j : Fin (k + 2)),
      tree R (k + 1) - Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (tree R (k + 1)) =
        Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (tree R k)))
    (n : ℕ) {α α' : Type} [Fintype α] [LinearOrder α] [DecidableEq α] [Fintype α'] [LinearOrder α']
    [DecidableEq α'] (ε : α' ⊕ Unit ≃ α) (x₁ : α') (hε : IsFork ε x₁)
    (B : Finset α) (B' : Finset α') (hB' : ∀ a', a' ∈ B' ↔ ε (Sum.inl a') ∈ B)
    (hx : ε (Sum.inr ()) ∈ B) (hx' : ε (Sum.inl x₁) ∈ B) :
    Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
          (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B})) -
        Space.relabelLegs R (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁)))
          (Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
            (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B}))) =
      Space.relabelLegs R ε (Space.graft R x₁
        (Space.relabelLegs R (Equiv.sumCompl (· ∈ B'))
          (Space.union R (treeOn R {a // a ∈ B'}) (forest R n {a // a ∉ B'})))) := by
  have hσB : ∀ a, a ∈ B ↔ Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁)) a ∈ B := fun a => by
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]
      exact iff_of_true hx hx'
    · rw [h2]
      exact iff_of_true hx' hx
    · rfl
  have h1 : (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁))).subtypeEquiv
      (fun a => not_congr (hσB a)) = Equiv.refl {a // a ∉ B} := by
    ext c
    exact Equiv.swap_apply_of_ne_of_ne (fun h => c.2 (h ▸ hx)) (fun h => c.2 (h ▸ hx'))
  have h2 : (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁))).subtypeEquiv hσB =
      Equiv.swap (⟨ε (Sum.inr ()), hx⟩ : {a // a ∈ B}) ⟨ε (Sum.inl x₁), hx'⟩ := by
    ext b
    simp only [Equiv.subtypeEquiv_apply, Equiv.swap_apply_def, Subtype.ext_iff]
    split_ifs <;> rfl
  have hx₁ : x₁ ∈ B' := (hB' x₁).mpr hx'
  let u : {a' // a' ∈ B'} ⊕ Unit ≃ {a // a ∈ B} := forkEquiv ε (· ∈ B') (· ∈ B) hB' hx
  have hu : IsFork u ⟨x₁, hx₁⟩ :=
    ⟨fun a b => hε.lt_iff a.1 b.1, ⟨hε.covBy.lt, fun c hc hc' => hε.covBy.2 hc hc'⟩⟩
  let v : {a' // a' ∉ B'} ≃ {a // a ∉ B} :=
    oldEquiv ε (· ∉ B') (· ∉ B) (fun a' => not_congr (hB' a')) (not_not.mpr hx)
  have hv : ∀ c c', v c < v c' ↔ c < c' := fun c c' => hε.lt_iff c.1 c'.1
  have hT := treeOn_sub_swap R hA1 hA2 u ⟨x₁, hx₁⟩ hu
  have hF := forest_orderIso R n (OrderIso.ofRelIsoLT ⟨v, hv _ _⟩)
  have hg := Space.graft_relabelLegs R (Sum.inl ⟨x₁, hx₁⟩) (Equiv.sumCompl (· ∈ B'))
    (Space.union R (treeOn R {a // a ∈ B'}) (forest R n {a // a ∉ B'}))
  rw [Equiv.sumCompl_apply_inl] at hg
  have hE : ((Equiv.sumAssoc {a' // a' ∈ B'} Unit {a' // a' ∉ B'}).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm Unit _)).trans
        (Equiv.sumAssoc _ _ Unit).symm)).trans
      (((Equiv.sumCompl (· ∈ B')).sumCongr (Equiv.refl Unit)).trans ε) =
      (u.sumCongr v).trans (Equiv.sumCompl (· ∈ B)) := by
    ext ((b | w) | c) <;> rfl
  have hL : Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
          (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B})) -
        Space.relabelLegs R (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁)))
          (Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
            (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B}))) =
      Space.relabelLegs R ((u.sumCongr v).trans (Equiv.sumCompl (· ∈ B)))
        (Space.union R (Space.graft R ⟨x₁, hx₁⟩ (treeOn R {a // a ∈ B'}))
          (forest R n {a // a ∉ B'})) := by
    rw [relabelLegs_sumCompl_union R _ B B hσB, h1, relabelLegs_refl, h2, ← map_sub,
      ← LinearMap.sub_apply, ← map_sub]
    rw [show treeOn R {a // a ∈ B} - Space.relabelLegs R
        (Equiv.swap (⟨ε (Sum.inr ()), hx⟩ : {a // a ∈ B}) ⟨ε (Sum.inl x₁), hx'⟩)
        (treeOn R {a // a ∈ B}) = _ from hT, ← hF]
    rw [show (OrderIso.ofRelIsoLT ⟨v, hv _ _⟩).toEquiv = v from rfl, Space.union_relabelLegs,
      relabelLegs_relabelLegs]
  rw [hL, hg, Space.graft_union_left, relabelLegs_relabelLegs, relabelLegs_relabelLegs, hE]

/-- A term of the recursion whose block contains neither of the exchanged legs: the difference
is the corresponding term with one leg less, with a fork grafted at a leg outside its block,
given the same relation for the elements on the complements of the blocks. -/
theorem term_sub_swap_of_notMem (n : ℕ) {α α' : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    [Fintype α'] [LinearOrder α'] [DecidableEq α'] (ε : α' ⊕ Unit ≃ α) (x₁ : α')
    (hε : IsFork ε x₁) (B : Finset α) (B' : Finset α')
    (hB' : ∀ a', a' ∈ B' ↔ ε (Sum.inl a') ∈ B)
    (hx : ε (Sum.inr ()) ∉ B) (hx' : ε (Sum.inl x₁) ∉ B)
    (ih : ∀ (w : {a' // a' ∉ B'} ⊕ Unit ≃ {a // a ∉ B}) (y : {a' // a' ∉ B'}), IsFork w y →
      forest R n {a // a ∉ B} -
          Space.relabelLegs R (Equiv.swap (w (Sum.inr ())) (w (Sum.inl y)))
            (forest R n {a // a ∉ B}) =
        Space.relabelLegs R w (Space.graft R y (forest R n {a' // a' ∉ B'}))) :
    Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
          (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B})) -
        Space.relabelLegs R (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁)))
          (Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
            (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B}))) =
      Space.relabelLegs R ε (Space.graft R x₁
        (Space.relabelLegs R (Equiv.sumCompl (· ∈ B'))
          (Space.union R (treeOn R {a // a ∈ B'}) (forest R n {a // a ∉ B'})))) := by
  have hσB : ∀ a, a ∈ B ↔ Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁)) a ∈ B := fun a => by
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]
      exact iff_of_false hx hx'
    · rw [h2]
      exact iff_of_false hx' hx
    · rfl
  have h1 : (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁))).subtypeEquiv hσB =
      Equiv.refl {a // a ∈ B} := by
    ext b
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ b.2)) (fun h => hx' (h ▸ b.2))
  have h2 : (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁))).subtypeEquiv
      (fun a => not_congr (hσB a)) =
      Equiv.swap (⟨ε (Sum.inr ()), hx⟩ : {a // a ∉ B}) ⟨ε (Sum.inl x₁), hx'⟩ := by
    ext c
    simp only [Equiv.subtypeEquiv_apply, Equiv.swap_apply_def, Subtype.ext_iff]
    split_ifs <;> rfl
  have hx₁ : x₁ ∉ B' := fun h => hx' ((hB' x₁).mp h)
  let u : {a' // a' ∈ B'} ≃ {a // a ∈ B} := oldEquiv ε (· ∈ B') (· ∈ B) hB' hx
  have hu : ∀ b b', u b < u b' ↔ b < b' := fun b b' => hε.lt_iff b.1 b'.1
  let v : {a' // a' ∉ B'} ⊕ Unit ≃ {a // a ∉ B} :=
    forkEquiv ε (· ∉ B') (· ∉ B) (fun a' => not_congr (hB' a')) hx
  have hv : IsFork v ⟨x₁, hx₁⟩ :=
    ⟨fun a b => hε.lt_iff a.1 b.1, ⟨hε.covBy.lt, fun c hc hc' => hε.covBy.2 hc hc'⟩⟩
  have hF := ih v ⟨x₁, hx₁⟩ hv
  have hT := relabelLegs_treeOn R (OrderIso.ofRelIsoLT ⟨u, hu _ _⟩)
  have hg := Space.graft_relabelLegs R (Sum.inr ⟨x₁, hx₁⟩) (Equiv.sumCompl (· ∈ B'))
    (Space.union R (treeOn R {a // a ∈ B'}) (forest R n {a // a ∉ B'}))
  rw [Equiv.sumCompl_apply_inr] at hg
  have hE : (Equiv.sumAssoc {a' // a' ∈ B'} {a' // a' ∉ B'} Unit).symm.trans
      (((Equiv.sumCompl (· ∈ B')).sumCongr (Equiv.refl Unit)).trans ε) =
      (u.sumCongr v).trans (Equiv.sumCompl (· ∈ B)) := by
    ext (b | (c | w)) <;> rfl
  have hL : Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
          (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B})) -
        Space.relabelLegs R (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁)))
          (Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
            (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B}))) =
      Space.relabelLegs R ((u.sumCongr v).trans (Equiv.sumCompl (· ∈ B)))
        (Space.union R (treeOn R {a // a ∈ B'})
          (Space.graft R ⟨x₁, hx₁⟩ (forest R n {a // a ∉ B'}))) := by
    rw [relabelLegs_sumCompl_union R _ B B hσB, h1, relabelLegs_refl, h2, ← map_sub, ← map_sub]
    rw [show forest R n {a // a ∉ B} - Space.relabelLegs R
        (Equiv.swap (⟨ε (Sum.inr ()), hx⟩ : {a // a ∉ B}) ⟨ε (Sum.inl x₁), hx'⟩)
        (forest R n {a // a ∉ B}) = _ from hF, ← hT]
    rw [show (OrderIso.ofRelIsoLT ⟨u, hu _ _⟩).toEquiv = u from rfl, Space.union_relabelLegs,
      relabelLegs_relabelLegs]
  rw [hL, hg, Space.graft_union_right, relabelLegs_relabelLegs, relabelLegs_relabelLegs, hE]

/-- Proposition 2.8 for `T_m^n` on any ordered sets of legs: the difference between `T_m^n` and
the same with two neighbouring legs exchanged is `T_(m-1)^n` with a fork grafted at a leg. -/
theorem forest_sub_swap_of_isFork
    (hA1 : ∀ k : ℕ, Space.relabelLegs R (finRotate (k + 2)) (tree R k) = tree R k)
    (hA2 : ∀ (k : ℕ) (j : Fin (k + 2)),
      tree R (k + 1) - Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (tree R (k + 1)) =
        Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (tree R k)))
    (n : ℕ) : ∀ {α α' : Type} [Fintype α] [LinearOrder α] [DecidableEq α] [Fintype α']
      [LinearOrder α'] [DecidableEq α'] (ε : α' ⊕ Unit ≃ α) (x₁ : α'), IsFork ε x₁ →
      forest R n α -
          Space.relabelLegs R (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl x₁))) (forest R n α) =
        Space.relabelLegs R ε (Space.graft R x₁ (forest R n α')) := by
  induction n with
  | zero =>
    intro α α' _ _ _ _ _ _ ε x₁ _
    have : Nonempty α := ⟨ε (Sum.inr ())⟩
    have : Nonempty α' := ⟨x₁⟩
    rw [forest, dif_neg Fintype.card_ne_zero, forest, dif_neg Fintype.card_ne_zero, map_zero,
      map_zero, map_zero, sub_zero]
  | succ n ih =>
    intro α α' _ _ _ _ _ _ ε x₁ hε
    have hc : Fintype.card α = Fintype.card α' + 1 := by
      rw [← Fintype.card_congr ε, Fintype.card_sum, Fintype.card_unit]
    by_cases hx₀ : ∃ x₀ : α, x₀ ≠ ε (Sum.inr ()) ∧ x₀ ≠ ε (Sum.inl x₁)
    swap
    · have hle : Fintype.card α ≤ 2 := by
        rw [← Finset.card_univ]
        refine le_trans (Finset.card_le_card (t := {ε (Sum.inr ()), ε (Sum.inl x₁)})
          fun a _ => ?_) Finset.card_le_two
        by_contra ha
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        exact hx₀ ⟨a, ha.1, ha.2⟩
      cases n with
      | zero =>
        rw [forest_one, forest_one]
        exact treeOn_sub_swap R hA1 hA2 ε x₁ hε
      | succ n =>
        rw [forest_eq_zero R (n + 1 + 1) α (by omega),
          forest_eq_zero R (n + 1 + 1) α' (by omega), map_zero, map_zero, map_zero, sub_zero]
    obtain ⟨x₀, hx₀x, hx₀x'⟩ := hx₀
    obtain ⟨x₀', hx₀'⟩ : ∃ x₀' : α', ε (Sum.inl x₀') = x₀ := by
      rcases hs : ε.symm x₀ with a' | u
      · exact ⟨a', by rw [← hs, Equiv.apply_symm_apply]⟩
      · exact absurd (by rw [← hs, Equiv.apply_symm_apply]) hx₀x
    let π : α → α' := fun a => Sum.elim id (fun _ => x₁) (ε.symm a)
    have hπl : ∀ a', π (ε (Sum.inl a')) = a' := fun a' => by simp [π]
    have hπr : π (ε (Sum.inr ())) = x₁ := by simp [π]
    have hsplit : ∀ a b c : Space R α, b = 0 → a = c → a + b = c := fun a b c hb ha => by
      rw [hb, add_zero, ha]
    rw [forest_succ_eq_sum_base R n α x₀, forest_succ_eq_sum_base R n α' x₀', map_sum, map_sum,
      map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not _
        (fun B : Finset α => (ε (Sum.inr ()) ∈ B ↔ ε (Sum.inl x₁) ∈ B))]
    apply hsplit
    · rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact (sum_relabelLegs_swap_term R n hε.covBy x₀ hx₀x hx₀x').symm
    · refine Finset.sum_nbij' (fun B => Finset.univ.filter fun a' => ε (Sum.inl a') ∈ B)
        (fun B' => Finset.univ.filter fun a => π a ∈ B') ?_ ?_ ?_ ?_ ?_
      · intro B hB
        rw [Finset.mem_filter, Finset.mem_filter] at hB
        obtain ⟨⟨-, hB2, hB0⟩, hBP⟩ := hB
        rw [Finset.mem_filter]
        have h0 : x₀' ∈ Finset.univ.filter fun a' => ε (Sum.inl a') ∈ B := by
          rw [Finset.mem_filter, hx₀']
          exact ⟨Finset.mem_univ _, hB0⟩
        refine ⟨Finset.mem_univ _, ?_, h0⟩
        obtain ⟨b, hbB, hb⟩ := Finset.exists_mem_ne hB2 x₀
        rw [Nat.succ_le_iff, Finset.one_lt_card]
        rcases hs : ε.symm b with b' | u
        · have hb' : ε (Sum.inl b') = b := by rw [← hs, Equiv.apply_symm_apply]
          refine ⟨x₀', h0, b', ?_, fun h => hb ?_⟩
          · rw [Finset.mem_filter, hb']
            exact ⟨Finset.mem_univ _, hbB⟩
          · rw [← hb', ← h, hx₀']
        · have hb' : ε (Sum.inr ()) = b := by rw [← hs, Equiv.apply_symm_apply]
          refine ⟨x₀', h0, x₁, ?_, fun h => hx₀x' ?_⟩
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hBP.mp (hb' ▸ hbB)⟩
          · rw [← hx₀', h]
      · intro B' hB'
        rw [Finset.mem_filter] at hB'
        obtain ⟨-, hB2, hB0⟩ := hB'
        rw [Finset.mem_filter, Finset.mem_filter]
        have h0 : x₀ ∈ Finset.univ.filter fun a => π a ∈ B' := by
          rw [Finset.mem_filter, ← hx₀', hπl]
          exact ⟨Finset.mem_univ _, hB0⟩
        refine ⟨⟨Finset.mem_univ _, ?_, h0⟩, ?_⟩
        · obtain ⟨b', hbB, hb⟩ := Finset.exists_mem_ne hB2 x₀'
          rw [Nat.succ_le_iff, Finset.one_lt_card]
          refine ⟨x₀, h0, ε (Sum.inl b'), ?_, fun h => hb ?_⟩
          · rw [Finset.mem_filter, hπl]
            exact ⟨Finset.mem_univ _, hbB⟩
          · rw [← hx₀'] at h
            exact (Sum.inl_injective (ε.injective h)).symm
        · rw [Finset.mem_filter, Finset.mem_filter, hπl, hπr]
          simp only [Finset.mem_univ, true_and]
      · intro B hB
        have hBP := (Finset.mem_filter.mp hB).2
        ext a
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        rcases hs : ε.symm a with a' | u
        · have ha : ε (Sum.inl a') = a := by rw [← hs, Equiv.apply_symm_apply]
          rw [← ha, hπl]
        · have ha : ε (Sum.inr ()) = a := by rw [← hs, Equiv.apply_symm_apply]
          rw [← ha, hπr]
          exact hBP.symm
      · intro B' _
        ext a'
        rw [Finset.mem_filter, Finset.mem_filter, hπl]
        simp only [Finset.mem_univ, true_and]
      · intro B hB
        have hBP := (Finset.mem_filter.mp hB).2
        have hB' : ∀ a', a' ∈ Finset.univ.filter (fun a' => ε (Sum.inl a') ∈ B) ↔
            ε (Sum.inl a') ∈ B := fun a' => by
          rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
        by_cases hx : ε (Sum.inr ()) ∈ B
        · exact term_sub_swap_of_mem R hA1 hA2 n ε x₁ hε B _ hB' hx (hBP.mp hx)
        · exact term_sub_swap_of_notMem R n ε x₁ hε B _ hB' hx (fun h => hx (hBP.mpr h))
            (fun w y hw => ih w y hw)

/-- Proposition 2.8: exchanging the neighbouring legs `j`, `j + 1` of `T_(m+1)^n`. The difference
is `T_m^n` with a fork grafted at its leg `j`; the new leg is named `j` and the old legs
`j, …, m - 1` are renamed `j + 1, …, m`. -/
theorem forest_sub_swap
    (hA1 : ∀ k : ℕ, Space.relabelLegs R (finRotate (k + 2)) (tree R k) = tree R k)
    (hA2 : ∀ (k : ℕ) (j : Fin (k + 2)),
      tree R (k + 1) - Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (tree R (k + 1)) =
        Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (tree R k)))
    (n m : ℕ) (j : Fin m) :
    forest R n (Fin (m + 1)) -
        Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (forest R n (Fin (m + 1))) =
      Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (forest R n (Fin m))) := by
  have h := forest_sub_swap_of_isFork R hA1 hA2 n (graftEquiv j.castSucc) j (isFork_graftEquiv j)
  rwa [graftEquiv_inr, graftEquiv_inl, Fin.succAbove_of_le_castSucc _ _ le_rfl] at h

end LMO
