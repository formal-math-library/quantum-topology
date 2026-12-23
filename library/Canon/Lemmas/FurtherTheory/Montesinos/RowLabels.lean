/-
Region labels of a closed row of tangles.
-/
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.FurtherTheory.Montesinos.Labels

/-!
# Region labels of a closed row of tangles

In the numerator closure of a row of three or more tangles the regions are those above and below
the row, those between two neighbours and those inside the tangles.  Two crossings with a common
pair of opposite regions lie in one tangle, or between the regions above and below the row.

## Main results

* `FurtherTheory.Montesinos.sameTwistRegion_or`
-/

namespace FurtherTheory.Montesinos

open Diagram Diagram.Montesinos
open Sum (inl inr)

variable {n : ℕ}

/-- The regions of a closed row of tangles: those above and below the row, those between two
neighbours, and those inside a tangle. -/
inductive RowRegion (n : ℕ)
  /-- The region above the row. -/
  | above
  /-- The region below the row. -/
  | below
  /-- The region on the left of the `k`-th tangle. -/
  | gap (k : Fin (n + 1))
  /-- A region inside the `k`-th tangle. -/
  | inside (k : Fin (n + 1)) (v : ℕ)

/-- The region of the row for the label `v` of the `k`-th tangle. -/
def rowRegion (u : ZMod 4 → ℕ) (k : Fin (n + 1)) (v : ℕ) : RowRegion n :=
  if v = u 0 then .above else if v = u 2 then .below else if v = u 1 then .gap k else
    if v = u 3 then .gap (k + 1) else .inside k v

/-- The regions outside the sides of the `k`-th tangle. -/
def outer (k : Fin (n + 1)) : ZMod 4 → RowRegion n := ![.above, .gap k, .below, .gap (k + 1)]

/-- The region of the row outside a side of a tangle. -/
theorem rowRegion_apply {u : ZMod 4 → ℕ} (hu : u.Injective) (k : Fin (n + 1)) (a : ZMod 4) :
    rowRegion u k (u a) = outer k a := by
  have h : ∀ i j : ZMod 4, i ≠ j → u i ≠ u j := fun i j hij hh => hij (hu hh)
  rcases (by decide : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) a with rfl | rfl | rfl | rfl
  · exact if_pos rfl
  · rw [rowRegion, if_neg (h _ _ (by decide)), if_neg (h _ _ (by decide)), if_pos rfl]
    rfl
  · rw [rowRegion, if_neg (h _ _ (by decide)), if_pos rfl]
    rfl
  · rw [rowRegion, if_neg (h _ _ (by decide)), if_neg (h _ _ (by decide)),
      if_neg (h _ _ (by decide)), if_pos rfl]
    rfl

/-- A region of a tangle is outside one of its sides or inside the tangle. -/
theorem rowRegion_cases (u : ZMod 4 → ℕ) (k : Fin (n + 1)) (v : ℕ) :
    (∃ a, v = u a) ∨ rowRegion u k v = .inside k v := by
  unfold rowRegion
  split_ifs with h₀ h₂ h₁ h₃
  exacts [.inl ⟨_, h₀⟩, .inl ⟨_, h₂⟩, .inl ⟨_, h₁⟩, .inl ⟨_, h₃⟩, .inr rfl]

/-- Which regions outside the sides of two tangles are the same. -/
theorem outer_eq {k k' : Fin (n + 1)} {a b : ZMod 4} (h : outer k a = outer k' b) :
    (a = b ∧ (a = 0 ∨ a = 2 ∨ k = k')) ∨ (a = 1 ∧ b = 3 ∧ k = k' + 1) ∨
      (a = 3 ∧ b = 1 ∧ k + 1 = k') := by
  have hall : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases hall a with rfl | rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl | rfl <;>
    simp [outer] at h ⊢ <;> simp [h]

/-- Equal regions of two tangles are outside their sides or have the same label in one tangle. -/
theorem rowRegion_eq {u u' : ZMod 4 → ℕ} (hu : u.Injective) (hu' : u'.Injective)
    {k k' : Fin (n + 1)} {v v' : ℕ} (h : rowRegion u k v = rowRegion u' k' v') :
    (∃ a b, v = u a ∧ v' = u' b ∧ outer k a = outer k' b) ∨ k = k' ∧ v = v' := by
  have hne : ∀ (k k' : Fin (n + 1)) a v, outer k a ≠ .inside k' v := fun k k' a v => by
    rcases (by decide : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) a with
      rfl | rfl | rfl | rfl <;> simp [outer]
  rcases rowRegion_cases u k v with ⟨a, rfl⟩ | hv <;>
    rcases rowRegion_cases u' k' v' with ⟨b, rfl⟩ | hv'
  · rw [rowRegion_apply hu, rowRegion_apply hu'] at h
    exact .inl ⟨a, b, rfl, rfl, h⟩
  · rw [rowRegion_apply hu, hv'] at h
    exact absurd h (hne _ _ _ _)
  · rw [rowRegion_apply hu', hv] at h
    exact absurd h.symm (hne _ _ _ _)
  · rw [hv, hv', RowRegion.inside.injEq] at h
    exact .inr h

variable {S : Set (ZMod 4)} {P : PD} {X : Fin (n + 1) → TangleB.PD 2 2}
  {ρ : ∀ k, Fin (X k).numCrossings → P.Crossing} {γ : ∀ k, (X k).Crossing → ZMod 4 → ℕ}
  {u : Fin (n + 1) → ZMod 4 → ℕ}

/-- The region of the row at a corner of a crossing. -/
noncomputable def cornerRegion (h : IsClosedRow P X ρ) (γ : ∀ k, (X k).Crossing → ZMod 4 → ℕ)
    (u : Fin (n + 1) → ZMod 4 → ℕ) (d : P.Dart) : RowRegion n :=
  rowRegion (u ((Equiv.ofBijective _ h.bijective).symm d.1).1)
    ((Equiv.ofBijective _ h.bijective).symm d.1).1
    (γ _ ((Equiv.ofBijective _ h.bijective).symm d.1).2 d.2)

/-- The region at a corner of a crossing of the `k`-th tangle. -/
theorem cornerRegion_apply (h : IsClosedRow P X ρ) (k : Fin (n + 1)) (c : (X k).Crossing)
    (i : ZMod 4) : cornerRegion h γ u (ρ k c, i) = rowRegion (u k) k (γ k c i) := by
  have e : (Equiv.ofBijective _ h.bijective).symm (ρ k c) = ⟨k, c⟩ :=
    (Equiv.ofBijective _ h.bijective).symm_apply_apply ⟨k, c⟩
  unfold cornerRegion
  rw [e]

/-- The labels at the arc of a crossing that ends at an end of the tangle. -/
theorem IsStrung.of_edge_inr {T : TangleB.PD 2 2} {γ : T.Crossing → ZMod 4 → ℕ} {u : ZMod 4 → ℕ}
    (hγ : IsStrung S T γ u) {c : T.Crossing} {i : ZMod 4} {z : Fin 2 ⊕ Fin 2}
    (h : T.edge (inl (c, i)) = inr z) : γ c i = u (place z) ∧ γ c (i + 1) = u (place z + 1) := by
  have := hγ.edge (inl (c, i))
  rw [h] at this
  simp only [sides, Sum.elim_inl, Sum.elim_inr, Prod.swap_prod_mk, Prod.mk.injEq] at this
  exact ⟨this.2.symm, this.1.symm⟩

/-- The region of a corner stays the same along the boundary walk of a region. -/
theorem cornerRegion_nextCorner (h : IsClosedRow P X ρ) (hX : ∀ k, IsLinked (X k))
    (hγ : ∀ k, IsStrung S (X k) (γ k) (u k)) (d : P.Dart) :
    cornerRegion h γ u (P.nextCorner d) = cornerRegion h γ u d := by
  obtain ⟨c, i⟩ := d
  obtain ⟨⟨k, c⟩, rfl⟩ := h.bijective.2 c
  simp only
  have hend : ∀ k z, ∃ d, (X k).edge (inr z) = inl d ∧ (X k).edge (inl d) = inr z := fun k z => by
    rcases e : (X k).edge (inr z) with d | z'
    · exact ⟨d, rfl, by rw [← e, (X k).edge_edge]⟩
    · exact absurd e ((hX k).edge_ne_inr _ _)
  have hnext : ∀ d, P.edge (ρ k c, i) = d → P.nextCorner (ρ k c, i) = (d.1, d.2 + 1) := by
    rintro _ rfl
    rfl
  rcases e : (X k).edge (inl (c, i)) with ⟨c', j⟩ | z
  · have he := (hγ k).edge (inl (c, i))
    rw [e] at he
    simp only [sides, Sum.elim_inl, Prod.swap_prod_mk, Prod.mk.injEq] at he
    rw [hnext _ (h.inner k c i c' j e), cornerRegion_apply, cornerRegion_apply, he.2]
  have hi := (hγ k).of_edge_inr e
  have hright : ∀ z z', (z = endNE ∧ z' = endNW ∨ z = endSE ∧ z' = endSW) →
      (X k).edge (inl (c, i)) = inr z →
        rowRegion (u (k + 1)) (k + 1) (u (k + 1) (place z' + 1)) =
          rowRegion (u k) k (u k (place z)) →
        cornerRegion h γ u (P.nextCorner (ρ k c, i)) = cornerRegion h γ u (ρ k c, i) := by
    intro z z' hz e hr
    obtain ⟨⟨c', j⟩, h₁, h₂⟩ := hend (k + 1) z'
    rw [hnext _ (h.join k c i z z' hz e c' j h₁), cornerRegion_apply, cornerRegion_apply,
      ((hγ k).of_edge_inr e).1, ((hγ (k + 1)).of_edge_inr h₂).2, hr]
  have hleft : ∀ z z', (z' = endNE ∧ z = endNW ∨ z' = endSE ∧ z = endSW) →
      (X k).edge (inl (c, i)) = inr z →
        rowRegion (u (k - 1)) (k - 1) (u (k - 1) (place z' + 1)) =
          rowRegion (u k) k (u k (place z)) →
        cornerRegion h γ u (P.nextCorner (ρ k c, i)) = cornerRegion h γ u (ρ k c, i) := by
    intro z z' hz e hr
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (sub_add_cancel k 1).symm⟩
    rw [add_sub_cancel_right] at hr
    obtain ⟨⟨c', j⟩, h₁, h₂⟩ := hend k z'
    have := h.join k c' j z' z hz h₂ c i (by rw [← e, (X (k + 1)).edge_edge])
    rw [hnext (ρ k c', j) (by rw [← this, P.edge_edge]), cornerRegion_apply, cornerRegion_apply,
      ((hγ _).of_edge_inr e).1, ((hγ k).of_edge_inr h₂).2, hr]
  have hv := fun k : Fin (n + 1) => rowRegion_apply (hγ k).injective k
  rcases (by decide : ∀ z, z = endNE ∨ z = endSE ∨ z = endNW ∨ z = endSW) z with
    rfl | rfl | rfl | rfl
  · exact hright _ endNW (.inl ⟨rfl, rfl⟩) e ((hv _ 1).trans (hv k 3).symm)
  · exact hright _ endSW (.inr ⟨rfl, rfl⟩) e ((hv _ 2).trans (hv k 2).symm)
  · exact hleft _ endNE (.inl ⟨rfl, rfl⟩) e ((hv _ 0).trans (hv k 0).symm)
  · refine hleft _ endSE (.inr ⟨rfl, rfl⟩) e ((hv _ 3).trans (Eq.trans ?_ (hv k 1).symm))
    exact congrArg RowRegion.gap (sub_add_cancel k 1)

/-- Strung crossings of a tangle are in one twist region of the row. -/
theorem sameTwistRegion_of_bigon (h : IsClosedRow P X ρ) {k : Fin (n + 1)}
    {c c' : (X k).Crossing} (hc : Relation.EqvGen (Bigon (X k)) c c') :
    P.SameTwistRegion (ρ k c) (ρ k c') := by
  induction hc with
  | rel c c' hc =>
    obtain ⟨i, j, h₁, h₂⟩ := hc
    have e₁ := h.inner k _ _ _ _ h₁
    have e₂ := h.inner k _ _ _ _ h₂
    have n₁ : P.nextCorner (ρ k c, i) = (ρ k c', j + 1) := by
      rw [PD.nextCorner_apply, e₁]
      rfl
    have n₂ : P.nextCorner (ρ k c', j + 1) = (ρ k c, i) := by
      rw [PD.nextCorner_apply, e₂]
      exact Prod.ext rfl (sub_add_cancel i 1)
    exact .rel _ _ ⟨(ρ k c, i), rfl, by rw [n₁], by rw [n₁, n₂]⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- **Crossings of a closed row of three or more tangles with a common pair of opposite regions**
lie in one twist region, unless these are the regions above and below the row. -/
theorem sameTwistRegion_or (h : IsClosedRow P X ρ) (hX : ∀ k, IsLinked (X k))
    (hγ : ∀ k, IsStrung S (X k) (γ k) (u k)) (hn : 2 ≤ n) {k k' : Fin (n + 1)}
    {c : (X k).Crossing} {c' : (X k').Crossing} {i j : ZMod 4} (hi : i ∈ S)
    (h₁ : P.nextCorner.SameCycle (ρ k c, i) (ρ k' c', j))
    (h₂ : P.nextCorner.SameCycle (ρ k c, i + 2) (ρ k' c', j + 2)) :
    P.SameTwistRegion (ρ k c) (ρ k' c') ∨ (γ k c i = u k 0 ∧ γ k c (i + 2) = u k 2) ∨
      γ k c i = u k 2 ∧ γ k c (i + 2) = u k 0 := by
  have hcycle : ∀ {d d'}, P.nextCorner.SameCycle d d' →
      cornerRegion h γ u d = cornerRegion h γ u d' := by
    intro d d' hd
    obtain ⟨m, -, rfl⟩ := hd.exists_pow_eq'
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, cornerRegion_nextCorner h hX hγ]
      exact ih (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))
  have g₁ := hcycle h₁
  have g₂ := hcycle h₂
  rw [cornerRegion_apply, cornerRegion_apply] at g₁ g₂
  have hk₁ : ∀ k : Fin (n + 1), k + 1 ≠ k := fun k hk => by
    have : (1 : Fin (n + 1)) = 0 := by simpa using hk
    simp [Fin.ext_iff] at this
    omega
  have hk₂ : ∀ k : Fin (n + 1), k + 1 + 1 ≠ k := fun k hk => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have : (1 : Fin (m + 2 + 1)) + 1 = 0 := by simpa [add_assoc] using hk
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by simp)
  by_cases hkk : k = k'
  · subst hkk
    have key : ∀ {v v'}, rowRegion (u k) k v = rowRegion (u k) k v' → v = v' := by
      intro v v' hv
      rcases rowRegion_eq (hγ k).injective (hγ k).injective hv with ⟨a, b, rfl, rfl, hab⟩ | hv
      · rcases outer_eq hab with ⟨rfl, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
        exacts [rfl, absurd h.symm (hk₁ k), absurd h (hk₁ k)]
      · exact hv.2
    exact .inl (sameTwistRegion_of_bigon h ((hγ k).strung c c' j i hi (key g₁) (key g₂)))
  · obtain ⟨a, b, ha, -, hab⟩ := (rowRegion_eq (hγ k).injective (hγ k').injective g₁).resolve_right
      fun h => hkk h.1
    obtain ⟨a', b', ha', -, hab'⟩ :=
      (rowRegion_eq (hγ k).injective (hγ k').injective g₂).resolve_right fun h => hkk h.1
    have haa : a ≠ a' := fun h => (hγ k).ne c i (by rw [ha, ha', h])
    have e := (by decide : ∀ i a a' : ZMod 4, (a = i ∨ a = i + 2) → (a' = i + 2 ∨ a' = i + 2 + 2) →
      a ≠ a' → a' = a + 2) i a a' ((hγ k).parity c i a ha) ((hγ k).parity c (i + 2) a' ha') haa
    subst e
    have e₃ : (1 : ZMod 4) + 2 = 3 := by decide
    have e₁ : (3 : ZMod 4) + 2 = 1 := by decide
    rcases outer_eq hab with ⟨-, rfl | rfl | h⟩ | ⟨rfl, -, hk⟩ | ⟨rfl, -, hk⟩
    · exact .inr (.inl ⟨ha, ha'⟩)
    · exact .inr (.inr ⟨ha, ha'⟩)
    · exact absurd h hkk
    · rcases outer_eq (e₃ ▸ hab') with ⟨-, h | h | h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
      exacts [absurd h (by decide), absurd h (by decide), absurd h hkk, absurd h (by decide),
        absurd (hk ▸ h) (hk₂ k')]
    · rcases outer_eq (e₁ ▸ hab') with ⟨-, h | h | h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
      exacts [absurd h (by decide), absurd h (by decide), absurd h hkk,
        absurd (hk ▸ h).symm (hk₂ k), absurd h (by decide)]

end FurtherTheory.Montesinos
