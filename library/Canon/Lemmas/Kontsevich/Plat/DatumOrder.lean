/-
The components of a plat datum: the permutation of the pairs, base pairs and the lists of edges.
-/
import Canon.Lemmas.Kontsevich.Plat.Datum

/-!
# The components of a plat datum

A plat datum uses the combinatorics of the plat closure of the chord algebra
(`Canon.Lemmas.StrandChord.PlatBase`): the map `StrandChord.Plat.rho τ` of the pairs along the
closed curves and the lists `StrandChord.Plat.edgeOrder τ f i` of their strands. Two things are
particular to the data: the map of the pairs is packed into a permutation
`Kontsevich.Plat.slotPerm τ`, and the base pairs come with a component map `g`
(`Kontsevich.Plat.IsBase τ f g`). This file links them with the plat closure and gives the facts
on the lists of edges of the picture of a plat datum that its Morse-likeness and the count of the
critical points need.

## Main results

* `Kontsevich.Plat.slot_partner`, `Kontsevich.Plat.partner_mod_two`,
  `Kontsevich.Plat.eq_or_eq_partner_of_slot_eq`: the two places of a pair.
* `Kontsevich.Plat.edgeSucc_of_even`, `Kontsevich.Plat.edgeSucc_of_odd`,
  `Kontsevich.Plat.edgeSucc_mod_two`: the next edge along a plat; ascending and descending edges
  alternate.
* `Kontsevich.Plat.coe_slotPerm`, `Kontsevich.Plat.minimalPeriod_slotPerm`,
  `Kontsevich.Plat.sameCycle_slotPerm_iff`: when the permutation of the places keeps their
  parity, the permutation of the pairs is `rho τ`, its periods are the periods of the closed
  curves and its cycles are the orbits of `rho τ`.
* `Kontsevich.Plat.IsBase.strandChord`, `Kontsevich.Plat.IsBase.apply_slot`,
  `Kontsevich.Plat.exists_isBase`: base pairs with a component map are base pairs of the plat
  closure, the component map being the closed curve of a strand; conversely base pairs of the
  plat closure have a component map.
* `Kontsevich.Plat.IsBase.nodup_edgeOrder`, `Kontsevich.Plat.IsBase.mem_edgeOrder_iff`,
  `Kontsevich.Plat.IsBase.formPerm_edgeOrder`, `Kontsevich.Plat.length_edgeOrder_eq`,
  `Kontsevich.Plat.edgeOrder_ne_nil`: the lists of edges.
* `Kontsevich.Plat.Datum.nodup_picture_order`, `Kontsevich.Plat.Datum.mem_picture_order`,
  `Kontsevich.Plat.Datum.picture_succ`, `Kontsevich.Plat.Datum.length_picture_order`,
  `Kontsevich.Plat.Datum.picture_order_ne_nil`: the same for the picture of a plat datum.
-/

noncomputable section

namespace Kontsevich

namespace Plat

open LinkInvariance StrandChord.Plat

variable {n k : ℕ}

/-! ### The two places of a pair -/

/-- The number of the other place of a pair. -/
theorem val_partner (j : Fin (2 * n)) :
    ((partner j : Fin (2 * n)) : ℕ) = if (j : ℕ) % 2 = 0 then (j : ℕ) + 1 else (j : ℕ) - 1 := by
  unfold partner
  split_ifs with h
  · rw [val_odd, val_slot]
    omega
  · rw [val_even, val_slot]
    omega

/-- The two places of a pair have the same pair. -/
@[simp]
theorem slot_partner (j : Fin (2 * n)) : slot (partner j) = slot j := by
  refine Fin.ext ?_
  rw [val_slot, val_slot, val_partner]
  split_ifs <;> omega

/-- The other place of a pair has the other parity. -/
theorem partner_mod_two (j : Fin (2 * n)) :
    ((partner j : Fin (2 * n)) : ℕ) % 2 = 1 - (j : ℕ) % 2 := by
  rw [val_partner]
  split_ifs <;> omega

/-- The other place of a pair is another place. -/
theorem partner_ne (j : Fin (2 * n)) : partner j ≠ j := by
  intro h
  have h1 := partner_mod_two j
  rw [h] at h1
  omega

/-- Places of one pair are equal or partners. -/
theorem eq_or_eq_partner_of_slot_eq {p q : Fin (2 * n)} (h : slot p = slot q) :
    p = q ∨ p = partner q := by
  have h1 : (p : ℕ) / 2 = (q : ℕ) / 2 := congrArg Fin.val h
  by_cases hpq : (p : ℕ) = q
  · exact Or.inl (Fin.ext hpq)
  · refine Or.inr (Fin.ext ?_)
    rw [val_partner]
    split_ifs <;> omega

/-- Places of one pair and of the same parity are equal. -/
theorem eq_of_slot_eq_of_mod_two_eq {p q : Fin (2 * n)} (h : slot p = slot q)
    (h2 : (p : ℕ) % 2 = (q : ℕ) % 2) : p = q := by
  have h1 : (p : ℕ) / 2 = (q : ℕ) / 2 := congrArg Fin.val h
  exact Fin.ext (by omega)

/-! ### The next edge along a plat -/

/-- After a descending edge comes the strand that starts at the other place of its cup. -/
theorem edgeSucc_of_odd (τ : Equiv.Perm (Fin (2 * n))) {e : Fin (2 * n)}
    (h : (e : ℕ) % 2 = 1) : edgeSucc τ e = partner e :=
  if_neg (by omega)

/-! ### The permutation of the pairs -/

section Parity

variable {τ : Equiv.Perm (Fin (2 * n))} (hτ : ∀ a, ((τ a : Fin (2 * n)) : ℕ) % 2 = (a : ℕ) % 2)

include hτ

/-- When the permutation of the places keeps their parity, the permutation of the pairs along a
plat is the map `rho τ` of the pairs. -/
theorem coe_slotPerm : ⇑(slotPerm τ) = rho τ := by
  have hb : Function.Bijective (rho τ) :=
    Finite.injective_iff_bijective.mp (rho_injective hτ)
  unfold slotPerm
  rw [dif_pos hb, Equiv.coe_ofBijective]

/-- When the permutation of the places keeps their parity, the permutation of the pairs sends a
pair to the pair after it along the plat. -/
theorem slotPerm_apply (s : Fin n) : slotPerm τ s = rho τ s :=
  congrFun (coe_slotPerm hτ) s

/-- The period of a base pair under the permutation of the pairs is the number of pairs on its
closed curve. -/
theorem minimalPeriod_slotPerm (f : Fin k → Fin n) (i : Fin k) :
    Function.minimalPeriod (slotPerm τ) (f i) = period τ f i := by
  unfold period
  rw [coe_slotPerm hτ]

/-- Two pairs lie in one cycle of the permutation of the pairs exactly when the second is reached
from the first along the plat. -/
theorem sameCycle_slotPerm_iff (s t : Fin n) :
    (slotPerm τ).SameCycle s t ↔ ∃ m : ℕ, (rho τ)^[m] s = t := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    refine ⟨m, ?_⟩
    rw [← coe_slotPerm hτ, Equiv.Perm.iterate_eq_pow]
    exact hm
  · rintro ⟨m, hm⟩
    refine ⟨(m : ℤ), ?_⟩
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, coe_slotPerm hτ]
    exact hm

/-- After an ascending edge comes the strand that arrives at the other place of its cap. -/
theorem edgeSucc_of_even {e : Fin (2 * n)} (h : (e : ℕ) % 2 = 0) :
    edgeSucc τ e = τ.symm (partner (τ e)) := by
  unfold edgeSucc
  rw [if_pos h, odd_rho hτ, even_slot h]

/-- Along a plat ascending and descending edges alternate. -/
theorem edgeSucc_mod_two (e : Fin (2 * n)) :
    ((edgeSucc τ e : Fin (2 * n)) : ℕ) % 2 = 1 - (e : ℕ) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one (e : ℕ) with h | h
  · rw [edgeSucc_of_even hτ h, val_symm_mod_two hτ, partner_mod_two, hτ]
  · rw [edgeSucc_of_odd τ h, partner_mod_two]

/-- The list of the edges of a component has twice as many edges as the cycle of its base pair
has pairs. -/
theorem length_edgeOrder_eq (f : Fin k → Fin n) (i : Fin k) :
    (edgeOrder τ f i).length = 2 * Function.minimalPeriod (slotPerm τ) (f i) := by
  rw [length_edgeOrder, minimalPeriod_slotPerm hτ]

/-- The list of the edges of a component is not empty. -/
theorem edgeOrder_ne_nil (f : Fin k → Fin n) (i : Fin k) : edgeOrder τ f i ≠ [] := by
  intro h
  have h1 := congrArg List.length h
  rw [length_edgeOrder, List.length_nil] at h1
  have h2 : 0 < period τ f i :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_rho hτ (f i))
  omega

end Parity

/-! ### Base pairs -/

/-- Base pairs that meet every cycle of the permutation of the pairs exactly once have a
component map. -/
theorem exists_isBase {τ : Equiv.Perm (Fin (2 * n))} {f : Fin k → Fin n}
    (hf : ∀ s, ∃! i, (slotPerm τ).SameCycle (f i) s) : ∃ g, IsBase τ f g :=
  ⟨fun s => (hf s).exists.choose, fun s _ =>
    ⟨fun h => h ▸ (hf s).exists.choose_spec, fun h => (hf s).unique (hf s).exists.choose_spec h⟩⟩

namespace IsBase

variable {τ : Equiv.Perm (Fin (2 * n))} {f : Fin k → Fin n} {g : Fin n → Fin k}

/-- Base pairs with a component map, for a permutation of the places that keeps their parity,
are base pairs of the plat closure. -/
theorem strandChord (h : IsBase τ f g)
    (hτ : ∀ a, ((τ a : Fin (2 * n)) : ℕ) % 2 = (a : ℕ) % 2) : StrandChord.Plat.IsBase τ f where
  parity := hτ
  existsUnique j :=
    ⟨g j, (sameCycle_slotPerm_iff hτ _ _).mp ((h j (g j)).mp rfl), fun i hi =>
      ((h j i).mpr ((sameCycle_slotPerm_iff hτ _ _).mpr hi)).symm⟩

/-- The component map of base pairs gives, at the pair of a strand, the closed curve of the
strand in the plat closure. -/
theorem apply_slot (h : IsBase τ f g) (hτ : ∀ a, ((τ a : Fin (2 * n)) : ℕ) % 2 = (a : ℕ) % 2)
    (e : Fin (2 * n)) : g (slot e) = (h.strandChord hτ).edgeComp e :=
  ((h.strandChord hτ).edgeComp_eq
    ((sameCycle_slotPerm_iff hτ _ _).mp ((h (slot e) (g (slot e))).mp rfl))).symm

/-- No list of edges of a component repeats an edge. -/
theorem nodup_edgeOrder (h : IsBase τ f g)
    (hτ : ∀ a, ((τ a : Fin (2 * n)) : ℕ) % 2 = (a : ℕ) % 2) (i : Fin k) :
    (edgeOrder τ f i).Nodup :=
  (h.strandChord hτ).nodup_edgeOrder i

/-- The list of a component consists of the edges whose pair the component map sends to the
component. -/
theorem mem_edgeOrder_iff (h : IsBase τ f g)
    (hτ : ∀ a, ((τ a : Fin (2 * n)) : ℕ) % 2 = (a : ℕ) % 2) (e : Fin (2 * n)) (i : Fin k) :
    e ∈ edgeOrder τ f i ↔ g (slot e) = i := by
  rw [(h.strandChord hτ).mem_edgeOrder_iff, h.apply_slot hτ]

/-- The edge after an edge in the cyclic order of the list of its component is the next edge
along the plat. -/
theorem formPerm_edgeOrder (h : IsBase τ f g)
    (hτ : ∀ a, ((τ a : Fin (2 * n)) : ℕ) % 2 = (a : ℕ) % 2) (e : Fin (2 * n)) :
    (edgeOrder τ f (g (slot e))).formPerm e = edgeSucc τ e := by
  rw [h.apply_slot hτ]
  exact (h.strandChord hτ).formPerm_edgeOrder e

end IsBase

/-! ### The picture of a plat datum -/

namespace Datum

variable (D : Datum n) {f : Fin k → Fin n} {g : Fin n → Fin k}

/-- No list of edges of the picture of a plat datum repeats an edge. -/
theorem nodup_picture_order (hD : D.IsPlat) (hf : IsBase D.τ f g) (i : Fin k) :
    ((D.picture f g).order i).Nodup :=
  hf.nodup_edgeOrder hD.parity i

/-- The list of a component of the picture of a plat datum consists of the edges of the
component. -/
theorem mem_picture_order (hD : D.IsPlat) (hf : IsBase D.τ f g) (e : Fin (2 * n))
    (i : Fin k) : e ∈ (D.picture f g).order i ↔ (D.picture f g).comp e = i :=
  hf.mem_edgeOrder_iff hD.parity e i

/-- The edge after an edge of the picture of a plat datum is the next edge along the plat: after
an ascending strand the strand joined to it by a cap, after a descending strand the strand joined
to it by a cup. -/
theorem picture_succ (hD : D.IsPlat) (hf : IsBase D.τ f g) (e : Fin (2 * n)) :
    (D.picture f g).succ e = edgeSucc D.τ e :=
  hf.formPerm_edgeOrder hD.parity e

/-- A component of the picture of a plat datum has twice as many edges as the cycle of its base
pair has pairs. -/
theorem length_picture_order (hD : D.IsPlat) (f : Fin k → Fin n) (g : Fin n → Fin k)
    (i : Fin k) : ((D.picture f g).order i).length = 2 * D.period f i :=
  length_edgeOrder_eq hD.parity f i

/-- Every component of the picture of a plat datum has an edge. -/
theorem picture_order_ne_nil (hD : D.IsPlat) (f : Fin k → Fin n) (g : Fin n → Fin k)
    (i : Fin k) : (D.picture f g).order i ≠ [] :=
  edgeOrder_ne_nil hD.parity f i

end Datum

end Plat

end Kontsevich

end
