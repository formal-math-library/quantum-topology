/-
Alternating automorphisms of the order of a simply connected one-manifold.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafAutomorphism
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Order.SuccPred.LinearLocallyFinite

/-!
# Alternating automorphisms of leaf orders

An automorphism `g` alternates if no point is comparable with its image.  It moves the points of an
axis that turns infinitely often.  What commutes with `g` moves the upper turns of the axis to upper
turns, and they are ordered like the integers.  So a group with `g` in its centre has a homomorphism
to the integers that does not vanish at `g`, and its kernel fixes two different points that are not
separated from above.

## Main definitions

* `LeafOrder.tops g`: the points where the axis of `g` turns downwards.
* `LeafOrder.Top g`: the same points as a type, which is ordered along the axis.

## Main statements

* `LeafOrder.exists_hom_of_alternates`: the homomorphism to the integers.
-/

namespace FurtherProofs.GraphManifold.LeafOrder

universe u

variable {L : Type u} [PartialOrder L] {g : L ≃o L} {p q s t x y z : L} {n k : ℕ}

/-- The automorphisms of the order of the integers are translations. -/
theorem int_orderIso_apply (f : ℤ ≃o ℤ) (n : ℤ) : f n = n + f 0 := by
  have h (n : ℤ) : f (n + 1) = f n + 1 := f.map_succ n
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [h]; omega
  | pred n ih => have := h (-n - 1); rw [sub_add_cancel] at this; omega

/-- The automorphisms of an order like the one of the integers form a group of integers, and only
the identity has a fixed point. -/
theorem exists_hom_int (T : Type*) [LinearOrder T] [LocallyFiniteOrder T] [NoMaxOrder T]
    [NoMinOrder T] [Nonempty T] :
    ∃ f : (T ≃o T) →* Multiplicative ℤ, ∀ g x, f g = 1 ↔ g x = x := by
  let _ := LinearLocallyFiniteOrder.succOrder (ι := T)
  let _ := LinearLocallyFiniteOrder.predOrder (ι := T)
  let e : T ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  let t (g : T ≃o T) : ℤ ≃o ℤ := e.symm.trans (g.trans e)
  have ht (g h : T ≃o T) (n : ℤ) : t (g * h) n = t g (t h n) := by simp [t]
  refine ⟨.mk' (fun g => .ofAdd (t g 0)) fun g h => congrArg Multiplicative.ofAdd ?_, fun g x => ?_⟩
  · exact (ht g h 0).trans ((int_orderIso_apply _ _).trans (add_comm _ _))
  · have h : e (g x) = e x + t g 0 := by rw [← int_orderIso_apply]; simp [t]
    rw [← e.injective.eq_iff, h, add_eq_left]
    rfl

/-- The points where the axis of `g` turns downwards. -/
def tops (g : L ≃o L) : Set L := {p | Nested p (g p) ∧ ∀ t, p < t → ¬ Nested t (g t)}

theorem zpow_succ_apply (g : L ≃o L) (k : ℤ) (x : L) : (g ^ (k + 1)) x = g ((g ^ k) x) := by
  rw [add_comm, zpow_one_add]
  rfl

variable [IsLeafOrder L]

instance : IsTrans L Nested := ⟨fun _ _ _ => Nested.trans⟩

theorem nested_zpow (hx : Nested x (g x)) (k : ℤ) : Nested ((g ^ k) x) ((g ^ (k + 1)) x) := by
  rw [zpow_add_one]
  exact hx.map (g ^ k)

theorem nested_of_between (hx : Nested x (g x)) (hy : Nested y (g y)) (h₁ : Above x y)
    (h₂ : ¬ Above (g x) y) : Nested x y ∧ (y = g x ∨ Nested y (g x)) := by
  by_cases hne : y = g x
  · exact ⟨hne ▸ hx, .inl hne⟩
  have h₃ : Below (g x) y := ⟨hne, h₂⟩
  have h₄ : Below x (g.symm y) := (below_map g).1 (by simpa using h₃)
  have h₅ : Below y (g.symm y) := by simpa using (hy.map g.symm).2
  exact ⟨⟨h₁, (below_iff_of_above h₁ h₄).1 h₅⟩,
    .inr ⟨(above_iff_of_below h₃ ((above_map g).2 h₁)).1 hy.1, h₃⟩⟩

/-- Two points on the axis of `g`: one comes after the other. -/
theorem nested_trichotomy (hg : Alternates g) (hx : Nested x (g x)) (hy : Nested y (g y)) :
    Nested x y ∨ x = y ∨ Nested y x := by
  obtain ⟨k, hk, hk'⟩ := exists_above_and_not (s := fun k : ℤ => (g ^ k) x) (nested_zpow hx)
    (fun k h => hg ((g ^ k) x) (.inl (zpow_succ_apply g k x ▸ h))) y
  have hlt {i j : ℤ} (h : i < j) : Nested ((g ^ i) x) ((g ^ j) x) :=
    Int.rel_of_forall_rel_succ_of_lt Nested (f := fun k : ℤ => (g ^ k) x) (nested_zpow hx) h
  have hz := nested_zpow hx k
  simp only [zpow_succ_apply] at hk' hz
  obtain ⟨h₁, h₂⟩ := nested_of_between hz hy hk hk'
  rw [← zpow_succ_apply] at h₂
  rcases lt_or_ge k 0 with hk | hk
  · right
    rcases (Int.add_one_le_of_lt hk).eq_or_lt with h | h
    · rw [h] at h₂
      exact h₂.imp Eq.symm id
    · exact .inr (h₂.elim (fun e => e ▸ hlt h) fun h₂ => h₂.trans (hlt h))
  · left
    rcases hk.eq_or_lt with rfl | hk
    exacts [h₁, (hlt hk).trans h₁]

/-- The axis of an alternating automorphism turns. -/
theorem exists_top (hg : Alternates g) (hx : Nested x (g x)) :
    ∃ p ∈ tops g, ∃ q, Turn p (g p) p q := by
  obtain ⟨p, q, h⟩ := exists_turn_of_above hx.1 fun h => hg x (.inl h)
  have hgx := g.monotone h.le
  have hp : Above p (g p) := h.above.mono hgx
  refine ⟨p, ⟨⟨hp, hp.ne.symm, fun h' => hx.2.2 (.of_le ?_ hgx)⟩, fun t hpt ht => ?_⟩, q, le_rfl,
    hp, h.facing, fun h' => ?_⟩
  · by_contra h''
    exact hg p (.inr (le_and_lt_of_cmp (.inl h.le) h'' h').2.le)
  · have hxt := h.le.trans hpt.le
    rcases nested_trichotomy hg (hx.map g) ht with h' | rfl | h'
    · exact hg x (.inl (hx.lt_of_le h' hxt).1.le)
    · exact hg x (.inl hxt)
    · exact hpt.not_ge (h.le_of_above hxt h'.1)
  · have hlt := (le_and_lt_of_cmp (.inl hgx) h.not_above h').2
    obtain ⟨w, -, hw, hwg⟩ := h.facing.symm.exists_le hlt
    exact hg p (.inl (hw.le.trans hwg))

/-- Between two points there are finitely many tops. -/
theorem finite_tops (x y : L) : {p ∈ tops g | ¬ Above p x ∧ Above p y}.Finite := by
  obtain ⟨n, h⟩ := exists_zigzag x y
  induction h with
  | refl => simp
  | @step n x y z h _ ih =>
    refine (Set.Finite.union (s := {p ∈ tops g | ¬ Above p x ∧ Above p y}) ?_ ih).subset ?_
    · refine Set.Subsingleton.finite fun p hp q hq => ?_
      have h₁ := le_and_lt_of_cmp h hp.2.1 hp.2.2
      have h₂ := le_and_lt_of_cmp h hq.2.1 hq.2.2
      rcases cmp_of_mem_Icc ⟨h₁.1, h₁.2.le⟩ ⟨h₂.1, h₂.2.le⟩ with h' | h'
      · exact h'.eq_or_lt.resolve_right fun h' => hp.1.2 q h' hq.1.1
      · exact (h'.eq_or_lt.resolve_right fun h' => hq.1.2 p h' hp.1.1).symm
    · intro p hp
      by_cases h' : Above p y
      exacts [.inl ⟨hp.1, hp.2.1, h'⟩, .inr ⟨hp.1, h', hp.2.2⟩]

/-- The powers of an alternating automorphism move every point to the lower sides of two points that
face each other, to one of them forwards and to the other one backwards. -/
theorem exists_forall_not_above (hg : Alternates g) (hp : Nested p (g p)) (h : Facing p q)
    (hq : ¬ Above q (g p)) (x : L) :
    ∃ N : ℤ, ∀ n ≥ N, ¬ Above p ((g ^ (-n)) x) ∧ ¬ Above q ((g ^ n) x) := by
  obtain ⟨k, hk, hk'⟩ := exists_above_and_not (s := fun k : ℤ => (g ^ k) p) (nested_zpow hp)
    (fun k h => hg ((g ^ k) p) (.inl (zpow_succ_apply g k p ▸ h))) x
  have hlt {i j : ℤ} (h : i < j) : Nested ((g ^ i) p) ((g ^ j) p) :=
    Int.rel_of_forall_rel_succ_of_lt Nested (f := fun k : ℤ => (g ^ k) p) (nested_zpow hp) h
  have hqp : Below (g p) q := by
    refine ⟨?_, fun h' => ?_⟩
    · rintro rfl
      obtain ⟨t, -, ht⟩ := h.exists_cmp (a := 1) rfl
      exact hg t ht
    · obtain ⟨-, t, ht, h''⟩ := h
      have hqt := (h'' t le_rfl).1 ht
      exact hg p (.inl (le_and_lt_of_cmp (.inl ht.le) hp.2.2 (h'.mono hqt.le)).1)
  refine ⟨max (k + 2) (2 - k), fun n hn => ⟨fun h' => hk' ?_, fun h' => hq ?_⟩⟩
  · have h₁ := (above_map (g ^ n)).2 h'
    rw [← RelIso.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero] at h₁
    exact (hlt (by omega)).above h₁
  · refine (above_iff_of_below hqp ?_).1 h'
    have h₁ := (above_map (g ^ n)).2 ((hlt (i := 1 - n) (j := k) (by omega)).above hk)
    rwa [← RelIso.mul_apply, ← zpow_add, add_sub_cancel, zpow_one] at h₁

theorem apply_mem_tops {a : L ≃o L} (h : Commute a g) (hp : p ∈ tops g) : a p ∈ tops g := by
  refine ⟨?_, fun t ht ht' => hp.2 (a.symm t) (a.lt_symm_apply.2 ht) ?_⟩
  · exact (DFunLike.congr_fun h p) ▸ hp.1.map a
  · exact (DFunLike.congr_fun h.inv_left t) ▸ ht'.map a.symm

/-- The points where the axis of `g` turns downwards, as a type of its own, which is ordered along
the axis. -/
@[ext]
structure Top (g : L ≃o L) where
  /-- The point of the axis. -/
  point : L
  mem : point ∈ tops g

open Classical in
/-- The order of the turns along the axis. -/
@[instance_reducible]
noncomputable def Top.linearOrder (hg : Alternates g) : LinearOrder (Top g) where
  le p q := p = q ∨ Nested p.point q.point
  lt p q := Nested p.point q.point
  le_refl p := .inl rfl
  le_trans p q r := by
    rintro (rfl | h) (rfl | h')
    exacts [.inl rfl, .inr h', .inr h, .inr (h.trans h')]
  lt_iff_le_not_ge p q := by
    refine ⟨fun h => ⟨.inr h, ?_⟩, fun h => h.1.resolve_left fun e => h.2 (.inl e.symm)⟩
    rintro (rfl | h')
    exacts [h.ne rfl, h.asymm h']
  le_antisymm p q h h' := h.elim id fun h => h'.elim Eq.symm fun h' => absurd h' h.asymm
  le_total p q := by
    rcases nested_trichotomy hg p.mem.1 q.mem.1 with h | h | h
    exacts [.inl (.inr h), .inl (.inl (Top.ext h)), .inr (.inr h)]
  toDecidableLE := Classical.decRel _

/-- A group with the alternating automorphism `ρ h` in its centre has a homomorphism to the integers
whose kernel fixes two points that are not separated. -/
theorem exists_hom_of_nested {G : Type*} [Group G] (ρ : G →* (L ≃o L)) {h : G}
    (hc : ∀ g, Commute g h) (hh : Alternates (ρ h)) (hx : Nested x (ρ h x)) :
    ∃ φ : G →* Multiplicative ℤ, φ h ≠ 1 ∧ (∀ g, φ g ≠ 1 → Alternates (ρ g)) ∧
      ∃ p q, Facing p q ∧ (∀ g, φ g = 1 → ρ g p = p ∧ ρ g q = q) ∧
        ∀ y, ∃ N : ℤ, ∀ n ≥ N, ¬ Above p (ρ (h ^ (-n)) y) ∧ ¬ Above q (ρ (h ^ n) y) := by
  let _ := Top.linearOrder hh
  let _ : LocallyFiniteOrder (Top (ρ h)) := .ofFiniteIcc fun a b => by
    refine ((Set.toFinite {a, b}).union ((finite_tops (g := ρ h) a.point b.point).preimage
      (f := Top.point) fun p _ q _ h => Top.ext h)).subset ?_
    rintro p ⟨rfl | h₁, rfl | h₂⟩
    · simp
    · simp
    · simp
    · exact .inr ⟨p.mem, h₁.2.2, h₂.1⟩
  have hmem (g : G) (p : Top (ρ h)) : ρ g p.point ∈ tops (ρ h) :=
    apply_mem_tops ((hc g).map ρ) p.mem
  have hinv (g : G) (p : L) : ρ g (ρ g⁻¹ p) = p := by simp
  have _ : NoMaxOrder (Top (ρ h)) := ⟨fun p => ⟨⟨_, hmem h p⟩, p.mem.1⟩⟩
  have _ : NoMinOrder (Top (ρ h)) := ⟨fun p => ⟨⟨_, hmem h⁻¹ p⟩, by
    have h' := (hmem h⁻¹ p).1
    rwa [hinv] at h'⟩⟩
  obtain ⟨p, hp, q, hpq⟩ := exists_top hh hx
  have _ : Nonempty (Top (ρ h)) := ⟨p, hp⟩
  obtain ⟨f, hf⟩ := exists_hom_int (Top (ρ h))
  let act (g : G) : Top (ρ h) ≃o Top (ρ h) := {
    toFun p := ⟨ρ g p.point, hmem g p⟩
    invFun p := ⟨ρ g⁻¹ p.point, hmem g⁻¹ p⟩
    left_inv p := Top.ext (by simp)
    right_inv p := Top.ext (hinv g _)
    map_rel_iff' {p q} := or_congr (by simp [Top.ext_iff])
      (and_congr (above_map (ρ g)) (below_map (ρ g))) }
  let φ : G →* Multiplicative ℤ :=
    f.comp (.mk' act fun g g' => RelIso.ext fun p => Top.ext (by simp [act]))
  have hφ {g : G} (hg : φ g = 1) (p : Top (ρ h)) : ρ g p.point = p.point :=
    congrArg Top.point ((hf (act g) p).1 hg)
  refine ⟨φ, fun h' => hp.1.ne (hφ h' ⟨p, hp⟩).symm, fun g hg => ?_, p, q, hpq.facing,
    fun g hg => ?_, fun y => ?_⟩
  · have hgp := hmem g ⟨p, hp⟩
    rcases nested_trichotomy hh hp.1 hgp.1 with h' | h' | h'
    · exact alternates_of_nested h' fun hle => hp.2 _ (hle.lt_of_ne h'.ne) hgp.1
    · exact absurd ((hf (act g) ⟨p, hp⟩).2 (Top.ext h'.symm)) hg
    · refine fun y hy => alternates_of_nested (g := (ρ g)⁻¹) (x := ρ g p) (by simpa using h')
        (fun hle => ?_) (ρ g y) (by simpa using hy.symm)
      exact hgp.2 _ (hle.lt_of_ne (by simpa using h'.ne)) (by simpa using hp.1)
  swap
  · simpa only [map_zpow] using exists_forall_not_above hh hp.1 hpq.facing hpq.not_above y
  have hgp := hφ hg ⟨p, hp⟩
  have hgh : ρ g (ρ h p) = ρ h p := hφ hg ⟨_, hmem h ⟨p, hp⟩⟩
  have h' := hpq.map (ρ g)
  rw [hgh, hgp] at h'
  exact ⟨hgp, (h'.unique hpq).2⟩

/-- **A group with an alternating automorphism in its centre maps to the integers; the kernel fixes
two different points that are not separated from above, and all other elements alternate.**  The
powers of the automorphism move every point to the lower side of one of the two points, the negative
powers to the lower side of the other. -/
theorem exists_hom_of_alternates {G : Type*} [Group G] (ρ : G →* (L ≃o L)) {h : G}
    (hc : ∀ g, Commute g h) (hh : Alternates (ρ h)) (x : L) :
    ∃ φ : G →* Multiplicative ℤ, φ h ≠ 1 ∧ (∀ g, φ g ≠ 1 → Alternates (ρ g)) ∧
      ∃ p q, Facing p q ∧ (∀ g, φ g = 1 → ρ g p = p ∧ ρ g q = q) ∧
        ∀ y, ∃ N : ℤ, ∀ n ≥ N, ¬ Above p (ρ (h ^ (-n)) y) ∧ ¬ Above q (ρ (h ^ n) y) := by
  obtain ⟨s, hs, h₁ | h₁ | h₁ | h₁ | h₁⟩ := exists_nested (x := x) (ρ h) 1 (fun _ => rfl) rfl
  · exact absurd (.inl h₁.ge) (hh s)
  · exact exists_hom_of_nested ρ hc hh h₁
  · have hh' : Alternates (ρ h⁻¹) := fun y hy => hh (ρ h⁻¹ y) (by simpa using hy.symm)
    obtain ⟨φ, hφ, halt, p, q, hpq, h', h''⟩ := exists_hom_of_nested ρ
      (fun g => (hc g).inv_right) hh' (by simpa using h₁.map (ρ h⁻¹))
    refine ⟨φ, by simpa using hφ, halt, q, p, hpq.symm, fun g hg => (h' g hg).symm, fun y => ?_⟩
    simpa only [inv_zpow', neg_neg, and_comm] using h'' y
  · obtain ⟨t, -, ht⟩ := h₁.exists_cmp hs
    exact absurd ht (hh t)
  · obtain ⟨t, -, ht⟩ := h₁.exists_cmp (g := (ρ h).dual) (a := (1 : L ≃o L).dual) hs
    exact absurd ht.symm (hh t)

end FurtherProofs.GraphManifold.LeafOrder
