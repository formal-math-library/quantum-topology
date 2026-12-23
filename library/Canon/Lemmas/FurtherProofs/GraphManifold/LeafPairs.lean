/-
Two commuting automorphisms of the order of a simply connected one-manifold.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafLines

/-!
# Commuting automorphisms of leaf orders

Two commuting automorphisms of a leaf order have a common fixed point, or they keep a line that some
product of them moves upwards, or one of them alternates.

## Main definitions

* `LeafOrder.axis e t`: the line through the images of `t` under the powers of `e`.
* `LeafOrder.KeepAxis a b`: the automorphisms `a` and `b` keep such a line.

## Main statements

* `LeafOrder.exists_fixed_or_keepAxis`: the three cases.
* `LeafOrder.exists_isLine_of_forall_ne`: all that commutes with an automorphism without fixed point
  keeps its axis.
-/

namespace FurtherProofs.GraphManifold.LeafOrder

universe u

variable {L : Type u} [PartialOrder L] {J : Set L} {a b e : L ≃o L} {t x y : L} {n k : ℕ}

/-- What lies between the images of `t` under the powers of `e`. -/
def axis (e : L ≃o L) (t : L) : Set L := {x | ∃ n : ℕ, (e ^ n)⁻¹ t ≤ x ∧ x ≤ (e ^ n) t}

theorem pow_le_pow (ht : t ≤ e t) (h : n ≤ k) : (e ^ n) t ≤ (e ^ k) t := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    rw [pow_succ]
    exact (e ^ k).monotone ht

theorem inv_pow_le_inv_pow (ht : t ≤ e t) (h : n ≤ k) : (e ^ k)⁻¹ t ≤ (e ^ n)⁻¹ t := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ?_ ih
    rw [pow_succ', mul_inv_rev]
    exact (e ^ k)⁻¹.monotone (e.symm_apply_le.2 ht)

theorem mem_axis_self : t ∈ axis e t := ⟨0, le_rfl, le_rfl⟩

/-- The axis is kept by what commutes with `e` and does not move `t` further than `e`. -/
theorem apply_mem_axis (h : Commute a e) (h₁ : e⁻¹ t ≤ a t) (h₂ : a t ≤ e t) (hx : x ∈ axis e t) :
    a x ∈ axis e t := by
  obtain ⟨n, hn, hn'⟩ := hx
  refine ⟨n + 1, ?_, ?_⟩
  · refine le_trans ?_ (a.monotone hn)
    rw [pow_succ', mul_inv_rev]
    exact ((e ^ n)⁻¹.monotone h₁).trans_eq (DFunLike.congr_fun (h.pow_right n).inv_right t).symm
  · refine (a.monotone hn').trans ?_
    rw [pow_succ]
    exact (DFunLike.congr_fun (h.pow_right n) t).trans_le ((e ^ n).monotone h₂)

theorem apply_mem_axis_iff (h : Commute a e) (h₁ : e⁻¹ t ≤ a t) (h₂ : a t ≤ e t) :
    a x ∈ axis e t ↔ x ∈ axis e t := by
  refine ⟨fun hx => ?_, apply_mem_axis h h₁ h₂⟩
  have hae : e (a⁻¹ t) = a⁻¹ (e t) := (DFunLike.congr_fun h.inv_left t).symm
  have h₃ : e⁻¹ t ≤ a⁻¹ t := e.symm_apply_le.2 (hae ▸ a.le_symm_apply.2 h₂)
  have hae' : e⁻¹ (a⁻¹ t) = a⁻¹ (e⁻¹ t) := (DFunLike.congr_fun h.inv_inv t).symm
  have h₄ : a⁻¹ t ≤ e t := e.symm_apply_le.1 (hae'.trans_le (a.symm_apply_le.2 h₁))
  simpa using apply_mem_axis h.inv_left h₃ h₄ hx

/-- Two commuting automorphisms keep an axis: some automorphism that commutes with both moves the
whole line upwards. -/
def KeepAxis (a b : L ≃o L) : Prop :=
  ∃ e t, t < e t ∧ Commute a e ∧ Commute b e ∧ (∀ x, a x ∈ axis e t ↔ x ∈ axis e t) ∧
    ∀ x, b x ∈ axis e t ↔ x ∈ axis e t

theorem KeepAxis.inv_left (h : KeepAxis a⁻¹ b) : KeepAxis a b := by
  obtain ⟨e, t, ht, hae, hbe, ha, hb⟩ := h
  refine ⟨e, t, ht, by simpa using hae.inv_left, hbe, fun x => ?_, hb⟩
  simpa using (ha (a x)).symm

theorem KeepAxis.symm (h : KeepAxis a b) : KeepAxis b a := by
  obtain ⟨e, t, ht, hae, hbe, ha, hb⟩ := h
  exact ⟨e, t, ht, hbe, hae, hb, ha⟩

theorem keepAxis_of_le (h : Commute a b) (hno : ¬ ∃ s, a s = s ∧ b s = s) (ha : t ≤ a t)
    (hb : t ≤ b t) : KeepAxis a b := by
  have hba : b t ≤ (a * b) t := (b.monotone ha).trans_eq (DFunLike.congr_fun h t).symm
  have hab : a t ≤ (a * b) t := a.monotone hb
  have hle : (a * b)⁻¹ t ≤ t := (a * b).symm_apply_le.2 (hb.trans hba)
  have hae : Commute a (a * b) := (Commute.refl a).mul_right h
  have hbe : Commute b (a * b) := h.symm.mul_right (.refl b)
  refine ⟨a * b, t, (hb.trans hba).lt_of_ne fun e => hno ⟨t, ?_, ?_⟩, hae, hbe, fun x => ?_,
    fun x => ?_⟩
  · exact (hab.trans e.ge).antisymm ha
  · exact (hba.trans e.ge).antisymm hb
  · exact apply_mem_axis_iff hae (hle.trans ha) hab
  · exact apply_mem_axis_iff hbe (hle.trans hb) hba

/-- Two commuting automorphisms that both move a point to comparable ones keep an axis. -/
theorem keepAxis_of_cmp (h : Commute a b) (hno : ¬ ∃ s, a s = s ∧ b s = s) (ha : Cmp t (a t))
    (hb : Cmp t (b t)) : KeepAxis a b := by
  have key {a : L ≃o L} (h : Commute a b) (hno : ¬ ∃ s, a s = s ∧ b s = s) (ha : t ≤ a t) :
      KeepAxis a b := by
    rcases hb with hb | hb
    · exact keepAxis_of_le h hno ha hb
    · have hno' : ¬ ∃ s, a s = s ∧ b⁻¹ s = s := fun ⟨s, hs, hs'⟩ =>
        hno ⟨s, hs, (b.symm_apply_eq.1 hs').symm⟩
      exact (keepAxis_of_le h.inv_right hno' ha (b.le_symm_apply.2 hb)).symm.inv_left.symm
  rcases ha with ha | ha
  · exact key h hno ha
  · refine (key h.inv_left (fun ⟨s, hs, hs'⟩ => hno ⟨s, ?_, hs'⟩) ?_).inv_left
    exacts [(a.symm_apply_eq.1 hs).symm, a.le_symm_apply.2 ha]

variable [IsLeafOrder L]

theorem isLine_axis (ht : t ≤ e t) : IsLine (axis e t) := by
  have key {x n k} (h : n ≤ k) (hx : (e ^ n)⁻¹ t ≤ x ∧ x ≤ (e ^ n) t) :
      x ∈ Set.Icc ((e ^ k)⁻¹ t) ((e ^ k) t) :=
    ⟨(inv_pow_le_inv_pow ht h).trans hx.1, hx.2.trans (pow_le_pow ht h)⟩
  refine ⟨⟨t, mem_axis_self⟩, ⟨fun x hx y hy z hz => ?_⟩, fun x hx y hy => ?_⟩
  all_goals obtain ⟨⟨n, hn⟩, ⟨k, hk⟩⟩ := And.intro hx hy
  · exact ⟨max n k, (key (le_max_left n k) hn).1.trans hz.1,
      hz.2.trans (key (le_max_right n k) hk).2⟩
  · exact cmp_of_mem_Icc (key (le_max_left n k) hn) (key (le_max_right n k) hk)

/-- An automorphism moves its whole axis upwards. -/
theorem lt_apply_of_mem_axis (ht : t < e t) (hx : x ∈ axis e t) : x < e x := by
  have hex := apply_mem_axis (.refl e) ((e.symm_apply_le.2 ht.le).trans ht.le) le_rfl hx
  by_contra hlt
  have hle : e x ≤ x := ((isLine_axis ht.le).cmp x hx _ hex).elim
    (fun h => (h.eq_or_lt.resolve_right hlt).ge) id
  have hpow (k : ℕ) : (e ^ k) x ≤ x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [pow_succ]; exact ((e ^ k).monotone hle).trans ih
  obtain ⟨n, hn, hn'⟩ := hx
  have h := ((e ^ (n + 1 + n)).monotone hn).trans ((hpow (n + 1 + n)).trans hn')
  rw [pow_add, RelIso.mul_apply, RelIso.apply_inv_self, pow_succ] at h
  exact ((e ^ n).lt_iff_lt.2 ht).not_ge h

/-- An automorphism that moves a point along an axis moves it to a comparable one, or it
alternates. -/
theorem cmp_or_alternates (h : Nested x (a x) ∨ Nested (a x) x) : Cmp x (a x) ∨ Alternates a := by
  rcases h with h | h
  · by_cases hx : x ≤ a x
    exacts [.inl (.inl hx), .inr (alternates_of_nested h hx)]
  · by_cases hx : a x ≤ x
    · exact .inl (.inr hx)
    have h' : Alternates a⁻¹ :=
      alternates_of_nested (x := a x) (by simpa using h) (by simpa using hx)
    exact .inr fun y hy => h' (a y) (by simpa using hy.symm)

/-- An automorphism without fixed point that moves `t` upwards has only one axis. -/
theorem axis_apply (hno : ∀ s, e s ≠ s) (ht : t < e t) (h : Commute b e) :
    axis e (b t) = axis e t := by
  have hbt : b t < e (b t) := (b.lt_iff_lt.2 ht).trans_eq (DFunLike.congr_fun h t)
  have key {t} (ht : t < e t) (x) : e x ∈ axis e t ↔ x ∈ axis e t :=
    apply_mem_axis_iff (.refl e) ((e.symm_apply_le.2 ht.le).trans ht.le) le_rfl
  exact eq_of_invariant (f := fun _ : Unit => e) (isLine_axis hbt.le) (isLine_axis ht.le)
    (fun _ => key hbt) (fun _ => key ht) fun ⟨s, hs⟩ => hno s (hs ())

theorem cmp_of_commute (hno : ∀ s, e s ≠ s) (ht : t < e t) (h : Commute b e) : Cmp t (b t) :=
  (isLine_axis ht.le).cmp t mem_axis_self _ (axis_apply hno ht h ▸ mem_axis_self)

/-- An automorphism that has no fixed point and does not alternate keeps a line, and all
automorphisms that commute with it keep this line, too. -/
theorem exists_isLine_of_forall_ne (hno : ∀ s, e s ≠ s) (he : ¬ Alternates e) :
    ∃ J, IsLine J ∧ ∀ b, Commute b e → ∀ x, b x ∈ J ↔ x ∈ J := by
  have key {e : L ≃o L} (hno : ∀ s, e s ≠ s) {t} (ht : t < e t) {b} (h : Commute b e) (x) :
      b x ∈ axis e t ↔ x ∈ axis e t := by
    conv_lhs => rw [← axis_apply hno ht h]
    refine exists_congr fun n => and_congr ?_ ?_
    · have h' : (e ^ n)⁻¹ (b t) = b ((e ^ n)⁻¹ t) :=
        (DFunLike.congr_fun (h.pow_right n).inv_right t).symm
      rw [h', b.le_iff_le]
    · have h' : (e ^ n) (b t) = b ((e ^ n) t) := (DFunLike.congr_fun (h.pow_right n) t).symm
      rw [h', b.le_iff_le]
  obtain ⟨t, ht⟩ := not_forall_not.1 he
  rcases ht with ht | ht
  · exact ⟨_, isLine_axis ht, fun b => key hno (ht.lt_of_ne (hno t).symm)⟩
  · have ht' : t < e⁻¹ t := e.lt_symm_apply.2 (ht.lt_of_ne (hno t))
    exact ⟨_, isLine_axis ht'.le, fun b h =>
      key (fun s hs => hno s (e.symm_apply_eq.1 hs).symm) ht' h.inv_right⟩

/-- **Two commuting automorphisms have a common fixed point, or keep an axis, or one of them
alternates.** -/
theorem exists_fixed_or_keepAxis (h : Commute a b) :
    (∃ s, a s = s ∧ b s = s) ∨ KeepAxis a b ∨ Alternates a ∨ Alternates b := by
  by_contra! hno
  obtain ⟨hno, hka, ha, hb⟩ := hno
  replace hno : ¬ ∃ s, a s = s ∧ b s = s := fun ⟨s, hs, hs'⟩ => hno s hs hs'
  have key {t} (ha : Cmp t (a t)) (hb : Cmp t (b t)) : False := hka (keepAxis_of_cmp h hno ha hb)
  by_cases hfix : ∃ x, a x = x
  · obtain ⟨x, hx⟩ := hfix
    obtain ⟨s, hs, h₁ | h₁ | h₁ | h₁ | h₁⟩ := exists_nested b a (DFunLike.congr_fun h) hx
    · exact hno ⟨s, hs, h₁⟩
    · exact key (.inl hs.ge) ((cmp_or_alternates (.inl h₁)).resolve_right hb)
    · exact key (.inl hs.ge) ((cmp_or_alternates (.inr h₁)).resolve_right hb)
    · obtain ⟨t, ht, ht'⟩ := h₁.exists_cmp hs
      exact key ht ht'
    · obtain ⟨t, ht, ht'⟩ := h₁.exists_cmp (g := b.dual) (a := a.dual) hs
      exact key ht.symm ht'.symm
  · push Not at hfix
    obtain ⟨t, ht⟩ := not_forall_not.1 ha
    refine key ht ?_
    rcases ht with ht | ht
    · exact cmp_of_commute hfix (ht.lt_of_ne (hfix t).symm) h.symm
    · refine cmp_of_commute (e := a⁻¹) (fun s hs => hfix s (a.symm_apply_eq.1 hs).symm) ?_
        h.symm.inv_right
      exact a.lt_symm_apply.2 (ht.lt_of_ne (hfix t))

end FurtherProofs.GraphManifold.LeafOrder
