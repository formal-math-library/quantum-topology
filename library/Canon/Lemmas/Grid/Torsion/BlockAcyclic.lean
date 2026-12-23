/-
The component of the count of one `X` from the block states to the others is a quasi-isomorphism.
-/
import Canon.Lemmas.Grid.Torsion.BlockStates
import Canon.Lemmas.Grid.Torsion.BlockWeight
import Canon.Lemmas.Grid.Torsion.Matching

/-!
# The block cone

For a diagram with a block in the upper right corner of the grid, the strip consists of the
squares in the first `o` columns and the last one in the rows above `o`.  It has at least two
points of every state on its lines, and exchanging the last two of these matches the states.  The
potential of weights that vanish on the strip, refined by the position of the other points in
it, decreases along all other rectangles.  So the complex made of the block states, the count
with the top right `X` to the other states and these other states has no homology.

## Main results

* `Grid.Diagram.IsInsertion.mem_range_blockCone`: the acyclicity.
* `Grid.Diagram.IsInsertion.exists_blockState_preimage`: the block states inject on homology.
-/

open Fin

namespace Grid

open Diagram

variable {o k : ℕ}

/-- A vertical line of the strip. -/
def IsStripCol (c : Fin (o + 1 + k)) : Prop :=
  (c : ℕ) ≤ o ∨ c = blockTop o k

instance : DecidablePred (IsStripCol (o := o) (k := k)) := fun c => by
  unfold IsStripCol
  infer_instance

/-- A horizontal line of the strip. -/
def IsStripRow (r : Fin (o + 1 + k)) : Prop :=
  o < (r : ℕ) ∨ (r : ℕ) = 0

instance : DecidablePred (IsStripRow (o := o) (k := k)) := fun r => by
  unfold IsStripRow
  infer_instance

/-- A square of the strip. -/
def IsStripCell (c r : Fin (o + 1 + k)) : Prop :=
  ((c : ℕ) < o ∨ c = blockTop o k) ∧ o < (r : ℕ)

instance (c r : Fin (o + 1 + k)) : Decidable (IsStripCell c r) := by
  unfold IsStripCell
  infer_instance

/-- The position of a vertical line in the strip, from the left. -/
def stripPos (c : Fin (o + 1 + k)) : ℕ :=
  if (c : ℕ) ≤ o then c + 1 else 0

/-- The height of a horizontal line in the strip. -/
def stripHeight (r : Fin (o + 1 + k)) : ℕ :=
  if o < (r : ℕ) then r - o else k + 1

/-- The lines on which a state has its points in the strip. -/
def stripLines (x : Equiv.Perm (Fin (o + 1 + k))) : Finset (Fin (o + 1 + k)) :=
  Finset.univ.filter fun c => IsStripCol c ∧ IsStripRow (x c)

theorem mem_stripLines {x : Equiv.Perm (Fin (o + 1 + k))} {c : Fin (o + 1 + k)} :
    c ∈ stripLines x ↔ IsStripCol c ∧ IsStripRow (x c) := by
  simp [stripLines]

theorem stripPos_injOn {c c' : Fin (o + 1 + k)} (hc : IsStripCol c) (hc' : IsStripCol c')
    (h : stripPos c = stripPos c') : c = c' := by
  unfold stripPos at h
  simp only [IsStripCol, Fin.ext_iff, val_blockTop] at *
  split_ifs at h <;> omega

theorem stripHeight_injOn {r r' : Fin (o + 1 + k)} (hr : IsStripRow r) (hr' : IsStripRow r')
    (h : stripHeight r = stripHeight r') : r = r' := by
  have := r.isLt
  have := r'.isLt
  unfold stripHeight at h
  simp only [IsStripRow, Fin.ext_iff] at *
  split_ifs at h <;> omega

theorem stripLines_mul_swap {x : Equiv.Perm (Fin (o + 1 + k))} {a b : Fin (o + 1 + k)}
    (ha : a ∈ stripLines x) (hb : b ∈ stripLines x) :
    stripLines (x * Equiv.swap a b) = stripLines x := by
  ext c
  simp only [mem_stripLines, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at *
  split_ifs with h1 h2
  · subst h1; tauto
  · subst h2; tauto
  · rfl

/-- There are at least two points in the strip. -/
theorem two_le_card_stripLines (hk : k ≠ 0) (x : Equiv.Perm (Fin (o + 1 + k))) :
    2 ≤ (stripLines x).card := by
  set C := Finset.univ.filter (IsStripCol (o := o) (k := k))
  set R := Finset.univ.filter fun r : Fin (o + 1 + k) => ¬ IsStripRow r
  have hC : o + 2 ≤ C.card := by
    have hs : insert (blockTop o k) (Finset.univ.map (castAddEmb k : Fin (o + 1) ↪ _)) ⊆ C := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and] at hc
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, IsStripCol]
      rcases hc with rfl | ⟨i, rfl⟩
      · exact Or.inr rfl
      · left
        have := i.isLt
        simp only [castAddEmb_apply, val_castAdd]
        omega
    refine le_trans ?_ (Finset.card_le_card hs)
    rw [Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have := i.isLt
    have := congrArg Fin.val hi
    simp only [castAddEmb_apply, val_castAdd, val_blockTop] at this
    omega
  have hR : R.card ≤ o := by
    calc R.card ≤ (Finset.Icc 1 o).card :=
        Finset.card_le_card_of_injOn Fin.val (fun r hr => by
          replace hr := (Finset.mem_filter.1 hr).2
          simp only [IsStripRow] at hr
          simp only [Finset.coe_Icc, Set.mem_Icc]
          omega) Fin.val_injective.injOn
      _ = o := by simp
  have hsplit : C.card ≤ (stripLines x).card + R.card := by
    have : C ⊆ stripLines x ∪ R.map x.symm.toEmbedding := fun c hc => by
      simp only [C, Finset.mem_filter] at hc
      by_cases h : IsStripRow (x c)
      · exact Finset.mem_union_left _ (mem_stripLines.2 ⟨hc.2, h⟩)
      · refine Finset.mem_union_right _ (Finset.mem_map.2 ⟨x c, ?_, x.symm_apply_apply c⟩)
        simp [R, h]
    refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_map]
  omega

open Classical in
/-- The last two lines of a set, from the left. -/
noncomputable def lastTwo (s : Finset (Fin (o + 1 + k))) :
    Fin (o + 1 + k) × Fin (o + 1 + k) :=
  if h : ∃ p : Fin (o + 1 + k) × Fin (o + 1 + k), p.1 ∈ s ∧ p.2 ∈ s ∧
      stripPos p.1 < stripPos p.2 ∧ ∀ c ∈ s, c ≠ p.1 → c ≠ p.2 → stripPos c < stripPos p.1 then
    h.choose
  else (blockTop o k, blockTop o k)

theorem lastTwo_spec (hk : k ≠ 0) (x : Equiv.Perm (Fin (o + 1 + k))) :
    (lastTwo (stripLines x)).1 ∈ stripLines x ∧ (lastTwo (stripLines x)).2 ∈ stripLines x ∧
      stripPos (lastTwo (stripLines x)).1 < stripPos (lastTwo (stripLines x)).2 ∧
      ∀ c ∈ stripLines x, c ≠ (lastTwo (stripLines x)).1 → c ≠ (lastTwo (stripLines x)).2 →
        stripPos c < stripPos (lastTwo (stripLines x)).1 := by
  classical
  have hne : (stripLines x).Nonempty :=
    Finset.card_pos.1 ((two_le_card_stripLines hk x).trans_lt' (by omega))
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image _ stripPos hne
  have hne' : ((stripLines x).erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hb]
    have := two_le_card_stripLines hk x
    omega
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image _ stripPos hne'
  obtain ⟨hab, ha⟩ := Finset.mem_erase.1 ha
  have hlt : ∀ {c d}, c ∈ stripLines x → d ∈ stripLines x → c ≠ d → stripPos c ≤ stripPos d →
      stripPos c < stripPos d := fun hc hd hcd hle => lt_of_le_of_ne hle fun h =>
    hcd (stripPos_injOn (mem_stripLines.1 hc).1 (mem_stripLines.1 hd).1 h)
  have hex : ∃ p : Fin (o + 1 + k) × Fin (o + 1 + k), p.1 ∈ stripLines x ∧ p.2 ∈ stripLines x ∧
      stripPos p.1 < stripPos p.2 ∧
      ∀ c ∈ stripLines x, c ≠ p.1 → c ≠ p.2 → stripPos c < stripPos p.1 :=
    ⟨(a, b), ha, hb, hlt ha hb hab (hbmax a ha), fun c hc hca hcb =>
      hlt hc ha hca (hamax c (Finset.mem_erase.2 ⟨hcb, hc⟩))⟩
  rw [lastTwo, dif_pos hex]
  exact hex.choose_spec

/-- The state with the points of the last two lines in the strip exchanged. -/
noncomputable def stripPartner (x : Equiv.Perm (Fin (o + 1 + k))) :
    Equiv.Perm (Fin (o + 1 + k)) :=
  x * Equiv.swap (lastTwo (stripLines x)).1 (lastTwo (stripLines x)).2

/-- Of the last two points in the strip, the left one is the lower one. -/
def IsLower (x : Equiv.Perm (Fin (o + 1 + k))) : Prop :=
  stripHeight (x (lastTwo (stripLines x)).1) < stripHeight (x (lastTwo (stripLines x)).2)

theorem stripLines_stripPartner (hk : k ≠ 0) (x : Equiv.Perm (Fin (o + 1 + k))) :
    stripLines (stripPartner x) = stripLines x :=
  stripLines_mul_swap (lastTwo_spec hk x).1 (lastTwo_spec hk x).2.1

theorem stripPartner_stripPartner (hk : k ≠ 0) (x : Equiv.Perm (Fin (o + 1 + k))) :
    stripPartner (stripPartner x) = x := by
  rw [stripPartner, stripLines_stripPartner hk, stripPartner]
  simp [mul_assoc]

theorem isLower_stripPartner (hk : k ≠ 0) (x : Equiv.Perm (Fin (o + 1 + k))) :
    IsLower (stripPartner x) ↔ ¬ IsLower x := by
  obtain ⟨h1, h2, hlt, -⟩ := lastTwo_spec hk x
  have hne := fun h => hlt.ne (congrArg stripPos (x.injective (stripHeight_injOn
    (mem_stripLines.1 h1).2 (mem_stripLines.1 h2).2 h)))
  unfold IsLower
  rw [stripLines_stripPartner hk, stripPartner]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, not_lt]
  exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (Ne.symm hne)⟩

/-- The second rank: the points in the strip but the last two, weighted by their positions. -/
noncomputable def stripRank (x : Equiv.Perm (Fin (o + 1 + k))) : ℤ :=
  -∑ c ∈ (stripLines x) \ {(lastTwo (stripLines x)).1, (lastTwo (stripLines x)).2},
    (stripHeight (x c) : ℤ) * ((o : ℤ) + 2 - stripPos c)

theorem stripRank_stripPartner (hk : k ≠ 0) (x : Equiv.Perm (Fin (o + 1 + k))) :
    stripRank (stripPartner x) = stripRank x := by
  unfold stripRank
  rw [stripLines_stripPartner hk]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun c hc => ?_)
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  rw [stripPartner, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc.2.1 hc.2.2]

section Rectangles

variable {x : Equiv.Perm (Fin (o + 1 + k))} {a b : Fin (o + 1 + k)}

/-- A rectangle inside the strip ascends in it. -/
theorem strip_of_forall_isStripCell (hab : a ≠ b)
    (h : ∀ c r, InArc a b c → InArc (x a) (x b) r → IsStripCell c r) :
    a ∈ stripLines x ∧ b ∈ stripLines x ∧ stripPos a < stripPos b ∧
      stripHeight (x a) < stripHeight (x b) := by
  have hx : x a ≠ x b := fun e => hab (x.injective e)
  have hA := h a (x a) (inArc_left hab) (inArc_left hx)
  have hc : ¬ InArc a b (castAdd k (last o)) := fun hc => by
    have := (h _ (x a) hc (inArc_left hx)).1
    simp only [IsStripCell, Fin.ext_iff, val_castAdd, val_last, val_blockTop] at *
    omega
  have hr : ¬ InArc (x a) (x b) (castAdd k (last o)) := fun hr => by
    have := (h a _ (inArc_left hab) hr).2
    simp only [val_castAdd, val_last] at this
    omega
  have hr0 : ¬ InArc (x a) (x b) ⟨0, by omega⟩ := fun hr => by
    have := (h a _ (inArc_left hab) hr).2
    simp only at this
    omega
  have := a.isLt
  have := b.isLt
  have := (x a).isLt
  have := (x b).isLt
  simp only [IsStripCell, InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, val_castAdd, val_last,
    val_blockTop, ne_eq] at hA hc hr hr0 hab hx
  simp only [mem_stripLines, IsStripCol, IsStripRow, stripPos, stripHeight, Fin.ext_iff,
    val_blockTop]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | omega | (split_ifs <;> omega)

/-- An ascending pair of neighbours in the strip spans an empty rectangle inside it. -/
theorem rect_of_isLower (hk : k ≠ 0) (hlow : IsLower x) :
    ((lastTwo (stripLines x)).1 ≠ (lastTwo (stripLines x)).2) ∧
      (∀ i, InOpenArc (lastTwo (stripLines x)).1 (lastTwo (stripLines x)).2 i →
        ¬ InOpenArc (x (lastTwo (stripLines x)).1) (x (lastTwo (stripLines x)).2) (x i)) ∧
      ∀ c r, InArc (lastTwo (stripLines x)).1 (lastTwo (stripLines x)).2 c →
        InArc (x (lastTwo (stripLines x)).1) (x (lastTwo (stripLines x)).2) r →
          IsStripCell c r := by
  obtain ⟨h1, h2, hlt, hmax⟩ := lastTwo_spec hk x
  set a := (lastTwo (stripLines x)).1
  set b := (lastTwo (stripLines x)).2
  change stripHeight (x a) < stripHeight (x b) at hlow
  have := (x a).isLt
  have := (x b).isLt
  have := a.isLt
  have := b.isLt
  simp only [mem_stripLines, IsStripCol, IsStripRow, Fin.ext_iff, val_blockTop] at h1 h2
  unfold stripPos at hlt
  unfold stripHeight at hlow
  refine ⟨fun h => by rw [h] at hlt; omega, fun i hi hi' => ?_, fun c r hc hr => ?_⟩
  · have := i.isLt
    have := (x i).isLt
    simp only [InOpenArc, Fin.lt_def] at hi hi'
    have hmem : i ∈ stripLines x := by
      simp only [mem_stripLines, IsStripCol, IsStripRow, Fin.ext_iff, val_blockTop]
      split_ifs at hlt hlow <;> omega
    have hpos := hmax i hmem (fun h => by subst h; omega) (fun h => by subst h; omega)
    unfold stripPos at hpos
    split_ifs at hlt hlow hpos <;> omega
  · have := c.isLt
    have := r.isLt
    simp only [InArc, Fin.lt_def, Fin.le_def] at hc hr
    simp only [IsStripCell, Fin.ext_iff, val_blockTop]
    split_ifs at hlt hlow <;> omega

/-- Off the last two lines the second rank goes down along an ascending exchange. -/
theorem stripRank_mul_swap_lt (hk : k ≠ 0) (ha : a ∈ stripLines x) (hb : b ∈ stripLines x)
    (hpos : stripPos a < stripPos b) (hh : stripHeight (x a) < stripHeight (x b))
    (hne : (a, b) ≠ lastTwo (stripLines x)) :
    stripRank (x * Equiv.swap a b) < stripRank x := by
  classical
  obtain ⟨h1, h2, h12, hmax⟩ := lastTwo_spec hk x
  unfold stripRank
  rw [stripLines_mul_swap ha hb]
  set p := (lastTwo (stripLines x)).1
  set q := (lastTwo (stripLines x)).2
  set s := stripLines x \ {p, q}
  have hs : ∀ c, c ∈ s ↔ c ∈ stripLines x ∧ c ≠ p ∧ c ≠ q := by simp [s]
  have has : a ∈ s := by
    refine (hs a).2 ⟨ha, fun e => ?_, fun e => ?_⟩
    · subst e
      refine hne (Prod.ext rfl ?_)
      by_contra hbq
      exact absurd (hmax b hb (fun e => by rw [e] at hpos; omega) hbq) (not_lt.2 hpos.le)
    · subst e
      rcases eq_or_ne b p with rfl | hbp
      · omega
      · have := hmax b hb hbp (fun e => by rw [e] at hpos; omega)
        omega
  have hea : stripPos a ≤ o + 1 := by unfold stripPos; split_ifs <;> omega
  have hab : a ≠ b := fun e => by rw [e] at hpos; omega
  have hoff : ∀ c ∈ s, c ≠ a → c ≠ b →
      (stripHeight ((x * Equiv.swap a b) c) : ℤ) * ((o : ℤ) + 2 - stripPos c) -
        (stripHeight (x c) : ℤ) * ((o : ℤ) + 2 - stripPos c) = 0 := by
    intro c _ hca hcb
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hca hcb, sub_self]
  rw [neg_lt_neg_iff, ← sub_pos, ← Finset.sum_sub_distrib]
  by_cases hbs : b ∈ s
  · rw [Finset.sum_eq_add a b hab (fun c hc hne' => hoff c hc hne'.1 hne'.2)
      (fun h => absurd has h) (fun h => absurd hbs h)]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have h3 : (0 : ℤ) < (stripHeight (x b) : ℤ) - stripHeight (x a) := by omega
    have h4 : (0 : ℤ) < (stripPos b : ℤ) - stripPos a := by omega
    linarith [mul_pos h3 h4]
  · rw [Finset.sum_eq_single a (fun c hc hca => hoff c hc hca fun e => hbs (e ▸ hc))
      (fun h => absurd has h), Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have h3 : (0 : ℤ) < (stripHeight (x b) : ℤ) - stripHeight (x a) := by omega
    have h4 : (0 : ℤ) < (o : ℤ) + 2 - stripPos a := by omega
    linarith [mul_pos h3 h4]

end Rectangles

namespace Diagram

variable {H : Diagram (o + 1 + k)} {x : Equiv.Perm (Fin (o + 1 + k))}
  {a b : Fin (o + 1 + k)}

/-- The rank of a state: the potential of the weights, shifted off the block states by the weight
of the top right square, then the second rank. -/
noncomputable def blockRank (w : Fin (o + 1 + k) → Fin (o + 1 + k) → ℤ)
    (x : Equiv.Perm (Fin (o + 1 + k))) : Lex (ℤ × ℤ) :=
  toLex (weightPotential w x + (if IsBlockState x then 0 else w (blockTop o k) (blockTop o k)),
    stripRank x)

/-- The `X`s of the strip are that of the top right square. -/
theorem IsInsertion.eq_blockTop_of_isStripCell (hH : H.IsInsertion) {c : Fin (o + 1 + k)}
    (h : IsStripCell c (H.X c)) : c = blockTop o k := by
  rcases h.1 with hc | hc
  · have := hH.X_le c hc
    have := h.2
    omega
  · exact hc

/-- The strip has no `O`. -/
theorem IsInsertion.not_isStripCell_O (hH : H.IsInsertion) (c : Fin (o + 1 + k)) :
    ¬ IsStripCell c (H.O c) := by
  rintro ⟨hc | rfl, h⟩
  · have := hH.O_le c hc
    omega
  · have := hH.O_top
    omega

/-- **An ascending pair reaches the top right square exactly from a block state to another
state.** -/
theorem IsInsertion.inArc_blockTop_iff (hH : H.IsInsertion) (hlow : IsLower x) :
    (InArc (lastTwo (stripLines x)).1 (lastTwo (stripLines x)).2 (blockTop o k) ∧
      InArc (x (lastTwo (stripLines x)).1) (x (lastTwo (stripLines x)).2) (blockTop o k)) ↔
        IsBlockState x := by
  have hk := hH.k_ne_zero
  obtain ⟨ha, hb, hpos, hmax⟩ := lastTwo_spec hk x
  set a := (lastTwo (stripLines x)).1
  set b := (lastTwo (stripLines x)).2
  change stripHeight (x a) < stripHeight (x b) at hlow
  simp only [mem_stripLines, IsStripCol, IsStripRow, Fin.ext_iff, val_blockTop] at ha hb
  have := a.isLt
  have := b.isLt
  have := (x a).isLt
  have := (x b).isLt
  simp only [InArc, Fin.lt_def, Fin.le_def, val_blockTop]
  constructor
  · intro htop i hi
    unfold stripPos at hpos
    unfold stripHeight at hlow
    by_contra hxi
    have hxb : (x b : ℕ) = 0 := by split_ifs at hpos hlow <;> omega
    have hpa : stripPos a = 0 := by
      unfold stripPos
      split_ifs at hpos hlow ⊢ <;> omega
    have hrest : ∀ c : Fin (o + 1 + k), (c : ℕ) ≤ o → c ≠ b → 1 ≤ (x c : ℕ) ∧ (x c : ℕ) ≤ o := by
      intro c hc hcb
      have hca : c ≠ a := fun h => by
        subst h
        rw [stripPos, if_pos hc] at hpa
        omega
      have hnot : c ∉ stripLines x := fun h => by
        have := hmax c h hca hcb
        omega
      rw [mem_stripLines, not_and] at hnot
      have := hnot (Or.inl hc)
      simp only [IsStripRow] at this
      omega
    have hia : i ≠ a := fun h => by subst h; omega
    have hib : i ≠ b := fun h => by subst h; split_ifs at hpos <;> omega
    have hxi0 : (x i : ℕ) ≠ 0 := fun h => hib (x.injective (Fin.ext (h.trans hxb.symm)))
    set s := (Finset.univ.filter fun c : Fin (o + 1 + k) => (c : ℕ) ≤ o).erase b
    have hscard : o ≤ s.card := by
      refine le_trans ?_ Finset.pred_card_le_card_erase
      have h1 : (Finset.univ.map (castAddEmb k : Fin (o + 1) ↪ _)) ⊆
          Finset.univ.filter fun c : Fin (o + 1 + k) => (c : ℕ) ≤ o := by
        intro c hc
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, castAddEmb_apply, val_castAdd]
        omega
      have := Finset.card_le_card h1
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
      omega
    have his : i ∉ s := by
      simp only [s, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcard : (insert i s).card ≤ (Finset.Icc 1 o).card := by
      refine Finset.card_le_card_of_injOn (fun c => (x c : ℕ)) (fun c hc => ?_)
        (Fin.val_injective.comp x.injective).injOn
      simp only [Finset.mem_coe, Finset.mem_Icc]
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hc) with rfl | hc
      · omega
      · exact hrest c (Finset.mem_filter.1 (Finset.mem_erase.1 hc).2).2 (Finset.mem_erase.1 hc).1
    rw [Finset.card_insert_of_notMem his, Nat.card_Icc] at hcard
    omega
  · intro hx
    have hout : ∀ c : Fin (o + 1 + k), IsStripCol c → IsStripRow (x c) →
        (c : ℕ) ≤ o → (x c : ℕ) = 0 := by
      intro c _ hr hc
      have := hx.le_of_le hc
      simp only [IsStripRow] at hr
      omega
    have hb0 : (b : ℕ) ≤ o := by
      unfold stripPos at hpos
      split_ifs at hpos <;> omega
    have hxb := hout b (Or.inl hb0) hb.2 hb0
    have ha0 : (a : ℕ) = o + k := by
      rcases ha.1 with h | h
      · have hxa := hout a (Or.inl h) ha.2 h
        rw [show x a = x b from Fin.ext (hxa.trans hxb.symm)] at hlow
        omega
      · exact h
    have := hx a (by omega)
    omega

/-- A matched exchange leaves the block states. -/
theorem IsInsertion.not_isBlockState_stripPartner (hH : H.IsInsertion) (hlow : IsLower x) :
    ¬ IsBlockState (stripPartner x) := by
  intro hy
  have hk := hH.k_ne_zero
  obtain ⟨ha, hb, hpos, -⟩ := lastTwo_spec hk (stripPartner x)
  have hnl := fun h => (isLower_stripPartner hk x).1 h hlow
  set y := stripPartner x
  set a := (lastTwo (stripLines y)).1
  set b := (lastTwo (stripLines y)).2
  simp only [mem_stripLines, IsStripCol, IsStripRow, Fin.ext_iff, val_blockTop] at ha hb
  apply hnl
  change stripHeight (y a) < stripHeight (y b)
  unfold stripPos at hpos
  have hb0 : (b : ℕ) ≤ o := by split_ifs at hpos <;> omega
  have hyb := hy.le_of_le hb0
  have := (y a).isLt
  unfold stripHeight
  rcases ha.1 with h | h
  · have hya := hy.le_of_le h
    have hab : (y a : ℕ) ≠ (y b : ℕ) := fun e => by
      have := y.injective (Fin.ext e)
      rw [this] at hpos
      omega
    omega
  · have hk' : 0 < k := Nat.pos_of_ne_zero hk
    have := hy a (by omega)
    split_ifs <;> omega

/-- The weights of the squares of a rectangle, that of the top right square left out. -/
def offTop (w : Fin (o + 1 + k) → Fin (o + 1 + k) → ℤ) (x : Equiv.Perm (Fin (o + 1 + k)))
    (a b : Fin (o + 1 + k)) : ℤ :=
  ∑ c, ∑ r, if (InArc a b c ∧ InArc (x a) (x b) r) ∧ ¬ (c = blockTop o k ∧ r = blockTop o k)
    then w c r else 0

/-- The change of the potential along a rectangle. -/
theorem weightPotential_sub_eq_offTop {w : Fin (o + 1 + k) → Fin (o + 1 + k) → ℤ}
    (hrow : ∀ r, ∑ c, w c r = 0) (hcol : ∀ c, ∑ r, w c r = 0) (hab : a ≠ b) :
    weightPotential w x - weightPotential w (x * Equiv.swap a b) = offTop w x a b +
      if InArc a b (blockTop o k) ∧ InArc (x a) (x b) (blockTop o k) then
        w (blockTop o k) (blockTop o k) else 0 := by
  rw [weightPotential_sub_swap w hrow hcol x hab, offTop]
  have h : ∀ c r, (if InArc a b c ∧ InArc (x a) (x b) r then w c r else 0) =
      (if (InArc a b c ∧ InArc (x a) (x b) r) ∧ ¬ (c = blockTop o k ∧ r = blockTop o k)
        then w c r else 0) +
      if c = blockTop o k then (if r = blockTop o k then
        (if InArc a b c ∧ InArc (x a) (x b) r then w c r else 0) else 0) else 0 := by
    intro c r
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => h c r]
  simp only [Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single (blockTop o k) (fun c hc => by simp [hc]),
    Fintype.sum_eq_single (blockTop o k) (fun r hr => by simp [hr])]
  simp

/-- The conditions on the weights. -/
structure IsStripWeight (H : Diagram (o + 1 + k))
    (w : Fin (o + 1 + k) → Fin (o + 1 + k) → ℤ) : Prop where
  /-- The sums over the rows vanish. -/
  row_sum : ∀ r, ∑ c, w c r = 0
  /-- The sums over the columns vanish. -/
  col_sum : ∀ c, ∑ r, w c r = 0
  /-- Off the strip and the `X`s the weights are positive. -/
  pos : ∀ c r, r ≠ H.X c → ¬ IsStripCell c r → 1 ≤ w c r
  /-- On the strip they vanish. -/
  eq_zero : ∀ c r, r ≠ H.X c → IsStripCell c r → w c r = 0

/-- Such weights exist for a knot. -/
theorem IsInsertion.exists_isStripWeight (hH : H.IsInsertion)
    (hknot : ∀ i j, H.next.SameCycle i j) : ∃ w, IsStripWeight H w := by
  obtain ⟨w, hr, hc, hfree, hO⟩ :=
    H.exists_lineSum_eq_zero hknot fun c r => if IsStripCell c r then 0 else 1
  refine ⟨w, hr, hc, fun c r hX hs => ?_, fun c r hX hs => ?_⟩
  · by_cases h : r = H.O c
    · exact h ▸ hO c
    · rw [hfree c r h hX, if_neg hs]
  · rw [hfree c r (fun h => hH.not_isStripCell_O c (h ▸ hs)) hX, if_pos hs]

/-- The rectangles that occur, at most the top right `X` inside, do not raise the potential, and
keep it only inside the strip. -/
theorem IsStripWeight.offTop_nonneg_and {w : Fin (o + 1 + k) → Fin (o + 1 + k) → ℤ}
    (hH : H.IsInsertion) (hw : IsStripWeight H w)
    (hX : ∀ c, c ≠ blockTop o k → ¬ (InArc a b c ∧ InArc (x a) (x b) (H.X c))) :
    0 ≤ offTop w x a b ∧
      (offTop w x a b = 0 → ∀ c r, InArc a b c → InArc (x a) (x b) r → IsStripCell c r) := by
  have hnot : ∀ c r, InArc a b c → InArc (x a) (x b) r →
      ¬ (c = blockTop o k ∧ r = blockTop o k) → r ≠ H.X c := by
    intro c r hc hr hne h
    by_cases hct : c = blockTop o k
    · exact hne ⟨hct, by rw [h, hct, hH.X_top]⟩
    · exact hX c hct ⟨hc, h ▸ hr⟩
  have hterm : ∀ c r, 0 ≤ (if (InArc a b c ∧ InArc (x a) (x b) r) ∧
      ¬ (c = blockTop o k ∧ r = blockTop o k) then w c r else 0) := by
    intro c r
    split_ifs with h
    · by_cases hs : IsStripCell c r
      · rw [hw.eq_zero c r (hnot c r h.1.1 h.1.2 h.2) hs]
      · exact le_trans zero_le_one (hw.pos c r (hnot c r h.1.1 h.1.2 h.2) hs)
    · exact le_rfl
  refine ⟨Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun r _ => hterm c r,
    fun h0 c r hc hr => ?_⟩
  by_cases hne : c = blockTop o k ∧ r = blockTop o k
  · refine ⟨Or.inr hne.1, ?_⟩
    rw [hne.2, val_blockTop]
    have := Nat.pos_of_ne_zero hH.k_ne_zero
    omega
  · by_contra hs
    rw [offTop, Finset.sum_eq_zero_iff_of_nonneg
      fun c _ => Finset.sum_nonneg fun r _ => hterm c r] at h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hterm c r).1
      (h0 c (Finset.mem_univ _)) r (Finset.mem_univ _)
    rw [if_pos ⟨⟨hc, hr⟩, hne⟩] at h1
    have := hw.pos c r (hnot c r hc hr hne) hs
    omega

/-- The multiplicities at the `X`s of the rectangles that count. -/
def coneVec (x y : Equiv.Perm (Fin (o + 1 + k))) : Fin (o + 1 + k) → ℤ :=
  if IsBlockState x ∧ ¬ IsBlockState y then Pi.single (blockTop o k) 1 else 0

/-- The coefficients of the block cone. -/
theorem IsInsertion.blockCone_single_apply (hH : H.IsInsertion)
    (x y : Equiv.Perm (Fin (o + 1 + k))) :
    LinearMap.blockCone (H.totalOp 0) (H.totalOp (Pi.single (blockTop o k) 1)) (blockProj o k)
      (Finsupp.single x 1) y =
      if ¬ IsBlockState x ∧ IsBlockState y then 0
      else H.totalOp (coneVec x y) (Finsupp.single x 1) y := by
  rw [LinearMap.blockCone_apply, blockProj_single]
  by_cases hx : IsBlockState x <;> by_cases hy : IsBlockState y <;>
    simp only [hx, hy, if_true, if_false, sub_self, sub_zero, map_zero, add_zero, zero_add,
      Finsupp.add_apply, Finsupp.sub_apply, blockProj_apply, coneVec, not_true, not_false_eq_true,
      and_true, and_false]
  by_cases h : H.totalOp 0 (Finsupp.single x 1) y = 0
  · rw [h, zero_add]
  · obtain ⟨a, b, -, -, hv, rfl⟩ := exists_of_totalOp_ne_zero h
    exact absurd (hH.isBlockState_swap hx hv) hy

/-- A rectangle that counts contains the top right square exactly from a block state to another
state, and no other `X`. -/
theorem IsInsertion.of_rectVec_eq_coneVec (hH : H.IsInsertion) {y : Equiv.Perm (Fin (o + 1 + k))}
    (hv : rectVec H.X x a b = coneVec x y) :
    ((InArc a b (blockTop o k) ∧ InArc (x a) (x b) (blockTop o k)) ↔
      (IsBlockState x ∧ ¬ IsBlockState y)) ∧
      ∀ c, c ≠ blockTop o k → ¬ (InArc a b c ∧ InArc (x a) (x b) (H.X c)) := by
  constructor
  · have := congrFun hv (blockTop o k)
    rw [rectVec, hH.X_top, coneVec] at this
    split_ifs at this with h1 h2 h2
    · exact iff_of_true h1 h2
    · simp at this
    · simp at this
    · exact iff_of_false h1 h2
  · intro c hc h
    have := congrFun hv c
    rw [rectVec, if_pos h, coneVec] at this
    split_ifs at this <;> simp [hc] at this

/-- Along a rectangle that counts the rank goes down, but for the matched exchanges. -/
theorem IsInsertion.blockRank_lt (hH : H.IsInsertion)
    {w : Fin (o + 1 + k) → Fin (o + 1 + k) → ℤ} (hw : IsStripWeight H w) (hab : a ≠ b)
    (hcls : IsBlockState x ∨ ¬ IsBlockState (x * Equiv.swap a b))
    (hv : rectVec H.X x a b = coneVec x (x * Equiv.swap a b)) :
    (IsLower x ∧ (a, b) = lastTwo (stripLines x)) ∨
      blockRank w (x * Equiv.swap a b) < blockRank w x := by
  obtain ⟨htop, hX⟩ := hH.of_rectVec_eq_coneVec hv
  obtain ⟨hnn, hzero⟩ := hw.offTop_nonneg_and hH hX
  have hdiff : weightPotential w x + (if IsBlockState x then 0
      else w (blockTop o k) (blockTop o k)) - (weightPotential w (x * Equiv.swap a b) +
        (if IsBlockState (x * Equiv.swap a b) then 0 else w (blockTop o k) (blockTop o k))) =
      offTop w x a b := by
    have h := weightPotential_sub_eq_offTop hw.row_sum hw.col_sum (x := x) hab
    rw [if_congr htop rfl rfl] at h
    by_cases h1 : IsBlockState x <;> by_cases h2 : IsBlockState (x * Equiv.swap a b) <;>
      simp only [h1, h2, if_true, if_false, and_true, and_false, not_true, not_false_eq_true,
        and_self] at h ⊢ <;> first | omega | exact absurd h2 (hcls.resolve_left h1)
  rcases hnn.lt_or_eq with hlt | heq
  · exact Or.inr (Prod.Lex.toLex_lt_toLex.2 (Or.inl (by omega)))
  · obtain ⟨ha, hb, hpos, hh⟩ := strip_of_forall_isStripCell hab (hzero heq.symm)
    by_cases hlast : (a, b) = lastTwo (stripLines x)
    · refine Or.inl ⟨?_, hlast⟩
      rw [IsLower, ← hlast]
      exact hh
    · exact Or.inr (Prod.Lex.toLex_lt_toLex.2
        (Or.inr ⟨by omega, stripRank_mul_swap_lt hH.k_ne_zero ha hb hpos hh hlast⟩))

/-- The matched exchange keeps the rank and is counted once. -/
theorem IsInsertion.matched_spec (hH : H.IsInsertion)
    {w : Fin (o + 1 + k) → Fin (o + 1 + k) → ℤ} (hw : IsStripWeight H w) (hlow : IsLower x) :
    blockRank w (stripPartner x) = blockRank w x ∧
      LinearMap.blockCone (H.totalOp 0) (H.totalOp (Pi.single (blockTop o k) 1)) (blockProj o k)
        (Finsupp.single x 1) (stripPartner x) = 1 := by
  have hk := hH.k_ne_zero
  obtain ⟨hab, hempty, hcell⟩ := rect_of_isLower hk hlow
  have hy := hH.not_isBlockState_stripPartner hlow
  have htop := hH.inArc_blockTop_iff hlow
  set a := (lastTwo (stripLines x)).1
  set b := (lastTwo (stripLines x)).2
  have hX : ∀ c, c ≠ blockTop o k → ¬ (InArc a b c ∧ InArc (x a) (x b) (H.X c)) :=
    fun c hc h => hc (hH.eq_blockTop_of_isStripCell (hcell c _ h.1 h.2))
  have hv : rectVec H.X x a b = coneVec x (stripPartner x) := by
    funext c
    rw [rectVec, coneVec]
    by_cases hc : c = blockTop o k
    · subst hc
      rw [hH.X_top, if_congr htop rfl rfl]
      by_cases hx : IsBlockState x <;> simp [hx, hy]
    · rw [if_neg (hX c hc)]
      split_ifs <;> simp [hc]
  have hrank : blockRank w (stripPartner x) = blockRank w x := by
    refine Prod.ext ?_ (stripRank_stripPartner hk x)
    have h := weightPotential_sub_eq_offTop hw.row_sum hw.col_sum (x := x) hab
    have h0 : offTop w x a b = 0 := Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun r _ => by
      split_ifs with h
      · refine hw.eq_zero c r (fun e => h.2 ?_) (hcell c r h.1.1 h.1.2)
        have hc := hH.eq_blockTop_of_isStripCell (e ▸ hcell c r h.1.1 h.1.2)
        exact ⟨hc, by rw [e, hc, hH.X_top]⟩
      · rfl
    rw [if_congr htop rfl rfl, h0] at h
    change weightPotential w (stripPartner x) + (if IsBlockState (stripPartner x) then 0 else _) =
      weightPotential w x + if IsBlockState x then 0 else _
    rw [if_neg hy]
    change weightPotential w x - weightPotential w (stripPartner x) = _ at h
    split_ifs at h ⊢ <;> omega
  refine ⟨hrank, ?_⟩
  rw [hH.blockCone_single_apply, if_neg fun h => hy h.2, totalOp_single_one_apply,
    Finset.sum_eq_single a ?_ (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single b ?_ (fun h => absurd (Finset.mem_univ _) h),
    if_pos ⟨⟨hab, hempty, hv⟩, rfl⟩]
  · rw [show H.rectNumO x a b = 0 from Finset.card_eq_zero.2
      (Finset.filter_eq_empty_iff.2 fun c _ h => hH.not_isStripCell_O c (hcell c _ h.1 h.2)),
      pow_zero]
  all_goals
    intro b' _ hne
    first
    | refine Finset.sum_eq_zero fun c' _ => if_neg ?_
    | refine if_neg ?_
  all_goals
    rintro ⟨⟨hab', -, hv'⟩, hy'⟩
    rw [← hy'] at hv'
    have hcls := hy' ▸ hy
    rcases hH.blockRank_lt hw hab' (Or.inr hcls) hv' with ⟨-, h⟩ | h
    · simp only [Prod.ext_iff] at h
      first | exact hne h.1 | exact hne h.2
    · rw [hy', hrank] at h
      exact absurd h (lt_irrefl _)

/-- **The block cone has no homology.** -/
theorem IsInsertion.mem_range_blockCone (hH : H.IsInsertion)
    (hknot : ∀ i j, H.next.SameCycle i j) (z : States (o + 1 + k))
    (hz : LinearMap.blockCone (H.totalOp 0) (H.totalOp (Pi.single (blockTop o k) 1))
      (blockProj o k) z = 0) :
    z ∈ LinearMap.range (LinearMap.blockCone (H.totalOp 0)
      (H.totalOp (Pi.single (blockTop o k) 1)) (blockProj o k)) := by
  have hk := hH.k_ne_zero
  have : NeZero (o + 1 + k) := ⟨by omega⟩
  obtain ⟨w, hw⟩ := hH.exists_isStripWeight hknot
  have hrank : ∀ x, blockRank w (stripPartner x) = blockRank w x := fun x => by
    by_cases hlow : IsLower x
    · exact (hH.matched_spec hw hlow).1
    · have h := (hH.matched_spec hw ((isLower_stripPartner hk x).2 hlow)).1
      rw [stripPartner_stripPartner hk] at h
      exact h.symm
  refine LinearMap.mem_range_of_matching _
    (LinearMap.blockCone_blockCone blockProj_blockProj H.totalOp_zero_comp_self
      (H.totalOp_homotopy _) hH.blockProj_totalOp)
    stripPartner (stripPartner_stripPartner hk) IsLower (isLower_stripPartner hk) (blockRank w)
    hrank (fun x hx => (hH.matched_spec hw hx).2) (fun x y h => ?_) z hz
  rw [hH.blockCone_single_apply] at h
  split_ifs at h with hxy
  · exact absurd rfl h
  · obtain ⟨a, b, hab, -, hv, rfl⟩ := exists_of_totalOp_ne_zero h
    refine (hH.blockRank_lt hw hab ((em _).imp id fun h1 h2 => hxy ⟨h1, h2⟩) hv).imp_left ?_
    rintro ⟨hlow, h1⟩
    refine ⟨hlow, ?_⟩
    rw [stripPartner, ← h1]

/-- **The block states inject on homology.** -/
theorem IsInsertion.exists_blockState_preimage (hH : H.IsInsertion)
    (hknot : ∀ i j, H.next.SameCycle i j) (z : States (o + 1 + k))
    (hz : blockProj o k (H.totalOp 0 z) = H.totalOp 0 z) :
    ∃ a, blockProj o k a = a ∧ H.totalOp 0 a = H.totalOp 0 z := by
  have : NeZero (o + 1 + k) := ⟨by omega⟩
  exact LinearMap.exists_eq_apply_of_blockCone blockProj_blockProj H.totalOp_zero_comp_self
    (H.totalOp_homotopy _) hH.blockProj_totalOp (hH.mem_range_blockCone hknot) z hz

end Diagram

end Grid
