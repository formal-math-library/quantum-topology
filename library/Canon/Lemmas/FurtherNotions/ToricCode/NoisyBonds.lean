/-
Spin correlations across noisy bonds are at most connection probabilities of percolation.
-/
import Canon.Lemmas.ToricCode.Nishimori
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Noisy bonds and percolation

Spins sit on the vertices of a finite multigraph, and for each edge the product of the spins at its
ends is seen through a channel that reverses it with probability `p`.  The square of the mean of
the product of two spins, averaged over the outcomes, does not decrease if each noisy bond is
replaced by a bond that is seen exactly with probability `(1 - 2 * p) ^ 2` and not at all
otherwise.  With such bonds the mean is one for vertices that are joined by bonds that are seen
and zero for others, so the average is at most the sum of `(1 - 2 * p) ^ (2 * k)` over the trails
of `k` edges between the two vertices, and some of the spins may be held fixed.

## Main results

* `FurtherNotions.ToricCode.noisy_le_erased`: noisy bonds tell less than partly erased ones.
* `FurtherNotions.ToricCode.sum_score_le`: the bound by connections.
* `FurtherNotions.ToricCode.sum_trails_le`: the sum over all trails from a vertex.
-/

open Finset EdgeTrail TorusChain

namespace FurtherNotions.ToricCode

/-! ### One bond -/

/-- The two outcomes of a bond, compared with no bond. -/
theorem div_add_div_eq {m a b c : ℝ} (h0 : m ≠ 0) (h1 : m + b ≠ 0) (h2 : m - b ≠ 0) :
    (a + c) ^ 2 / (m + b) + (a - c) ^ 2 / (m - b) =
      2 * a ^ 2 / m + 2 * (c * m - a * b) ^ 2 / (m * ((m + b) * (m - b))) := by
  field_simp
  ring

/-- **One noisy bond.**  For weights of mass `m` with the integrals `a`, `b`, `c` of a spin `A`, of
the bond `B` and of `A * B`, the square of the mean of `A` after a noisy look at the bond is at most
its value for a bond that is seen exactly with probability `θ ^ 2` and not at all otherwise. -/
theorem noisy_bond_le {m a b c θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hp : 0 ≤ m + b) (hm : 0 ≤ m - b)
    (hp' : m + b = 0 → a + c = 0) (hm' : m - b = 0 → a - c = 0) :
    (a + θ * c) ^ 2 / (m + θ * b) + (a - θ * c) ^ 2 / (m - θ * b) ≤
      (1 - θ ^ 2) * (2 * a ^ 2 / m) +
        θ ^ 2 * ((a + c) ^ 2 / (m + b) + (a - c) ^ 2 / (m - b)) := by
  rcases (show 0 ≤ m by linarith).eq_or_lt with hm0 | hm0
  · have hb : b = 0 := by linarith
    have ha : a = 0 := by linarith [hp' (by linarith), hm' (by linarith)]
    have hc : c = 0 := by linarith [hp' (by linarith)]
    simp [hb, ha, hc]
  -- a bond that is known before
  have hknown : ∀ a' : ℝ, (a' + θ * a') ^ 2 / (m + θ * m) + (a' - θ * a') ^ 2 / (m - θ * m) =
      (1 - θ ^ 2) * (2 * a' ^ 2 / m) + θ ^ 2 * ((a' + a') ^ 2 / (m + m)) := fun a' => by
    have e1 : (a' + θ * a') ^ 2 / (m + θ * m) = (1 + θ) * (a' ^ 2 / m) := by
      have : 1 + θ ≠ 0 := by linarith
      field_simp
    have e2 : (a' - θ * a') ^ 2 / (m - θ * m) = (1 - θ) * (a' ^ 2 / m) := by
      rcases eq_or_ne θ 1 with rfl | hne
      · simp
      · have : 1 - θ ≠ 0 := sub_ne_zero.2 hne.symm
        rw [show m - θ * m = (1 - θ) * m by ring, show a' - θ * a' = (1 - θ) * a' by ring]
        field_simp
    rw [e1, e2]
    field_simp
    ring
  rcases hp.eq_or_lt with hp0 | hp0
  · have hc : c = -a := by linarith [hp' hp0.symm]
    have hb : b = -m := by linarith
    subst hc hb
    have := hknown a
    rw [show a + θ * -a = a - θ * a by ring, show a - θ * -a = a + θ * a by ring,
      show m + θ * -m = m - θ * m by ring, show m - θ * -m = m + θ * m by ring, add_comm, this]
    simp
  rcases hm.eq_or_lt with hm1 | hm1
  · have hc : c = a := by linarith [hm' hm1.symm]
    have hb : b = m := by linarith
    subst hc hb
    rw [hknown c]
    simp
  have hbm : |b| < m := abs_lt.2 ⟨by linarith, by linarith⟩
  have hθb : |θ * b| < m := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg b) h1).trans_lt hbm
  obtain ⟨hθ1, hθ2⟩ := abs_lt.1 hθb
  rw [div_add_div_eq hm0.ne' (by linarith) (by linarith),
    div_add_div_eq hm0.ne' hp0.ne' hm1.ne',
    show θ * c * m - a * (θ * b) = θ * (c * m - a * b) by ring]
  have hden : m * ((m + b) * (m - b)) ≤ m * ((m + θ * b) * (m - θ * b)) := by
    refine mul_le_mul_of_nonneg_left ?_ hm0.le
    have : θ ^ 2 * b ^ 2 ≤ 1 * b ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1) (sq_nonneg b)
    nlinarith
  have hpos : 0 < m * ((m + b) * (m - b)) := by positivity
  have := div_le_div_of_nonneg_left (show 0 ≤ 2 * (θ * (c * m - a * b)) ^ 2 by positivity) hpos hden
  calc _ ≤ 2 * a ^ 2 / m + 2 * (θ * (c * m - a * b)) ^ 2 / (m * ((m + b) * (m - b))) := by
        linarith
    _ = _ := by ring

/-! ### Many bonds -/

section Bonds

variable {X ι : Type*} [Fintype X]

/-- The square of the integral of `A` for the weights `ν`, divided by their mass. -/
noncomputable def score (A ν : X → ℝ) : ℝ := (∑ x, ν x * A x) ^ 2 / ∑ x, ν x

/-- The weights `ν` after a look at the bond `B` with the noise `θ` and the outcome `y`. -/
noncomputable def look (θ y : ℝ) (B : X → ℝ) (ν : X → ℝ) (x : X) : ℝ :=
  ν x * ((1 + y * θ * B x) / 2)

/-- The score summed over the outcomes of noisy looks at the bonds of a list. -/
noncomputable def noisy (A : X → ℝ) (B : ι → X → ℝ) (θ : ℝ) : List ι → (X → ℝ) → ℝ
  | [], ν => score A ν
  | e :: l, ν => noisy A B θ l (look θ 1 (B e) ν) + noisy A B θ l (look θ (-1) (B e) ν)

/-- The score averaged over bonds that are seen exactly with probability `θ ^ 2` and not at all
otherwise. -/
noncomputable def erased (A : X → ℝ) (B : ι → X → ℝ) (θ : ℝ) : List ι → (X → ℝ) → ℝ
  | [], ν => score A ν
  | e :: l, ν => (1 - θ ^ 2) * erased A B θ l ν +
      θ ^ 2 * (erased A B θ l (look 1 1 (B e) ν) + erased A B θ l (look 1 (-1) (B e) ν))

omit [Fintype X] in
/-- Looks at two bonds can be exchanged. -/
theorem look_look (θ y θ' y' : ℝ) (B B' ν : X → ℝ) :
    look θ y B (look θ' y' B' ν) = look θ' y' B' (look θ y B ν) :=
  funext fun x => by simp only [look]; ring

omit [Fintype X] in
/-- Weights stay non-negative. -/
theorem look_nonneg {θ y : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hy : |y| ≤ 1) {B ν : X → ℝ}
    (hB : ∀ x, |B x| ≤ 1) (hν : ∀ x, 0 ≤ ν x) (x : X) : 0 ≤ look θ y B ν x := by
  refine mul_nonneg (hν x) (div_nonneg ?_ two_pos.le)
  have : |y * θ * B x| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg h0]
    exact mul_le_one₀ (mul_le_one₀ hy h0 h1) (abs_nonneg _) (hB x)
  linarith [(abs_le.1 this).1]

/-- **One noisy look** at a bond tells less than an erased bond, for the score. -/
theorem score_look_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (A : X → ℝ) {B ν : X → ℝ}
    (hB : ∀ x, |B x| ≤ 1) (hν : ∀ x, 0 ≤ ν x) :
    score A (look θ 1 B ν) + score A (look θ (-1) B ν) ≤
      (1 - θ ^ 2) * score A ν + θ ^ 2 * (score A (look 1 1 B ν) + score A (look 1 (-1) B ν)) := by
  set m := ∑ x, ν x with hm
  set b := ∑ x, ν x * B x with hb
  set a := ∑ x, ν x * A x with ha
  set c := ∑ x, ν x * B x * A x with hc
  have hlook : ∀ t y : ℝ, ∑ x, look t y B ν x = (m + t * (y * b)) / 2 := fun t y => by
    rw [hm, hb, mul_sum, mul_sum, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun x _ => by simp only [look]; ring
  have hlookA : ∀ t y : ℝ, ∑ x, look t y B ν x * A x = (a + t * (y * c)) / 2 := fun t y => by
    rw [ha, hc, mul_sum, mul_sum, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun x _ => by simp only [look]; ring
  have hscore : ∀ t y : ℝ, score A (look t y B ν) =
      (a + t * (y * c)) ^ 2 / (m + t * (y * b)) / 2 := fun t y => by
    rw [score, hlook, hlookA]
    rcases eq_or_ne (m + t * (y * b)) 0 with h | h
    · simp [h]
    · field_simp
  have hnn : ∀ y : ℝ, |y| ≤ 1 → 0 ≤ m + y * b := fun y hy => by
    have := sum_nonneg fun x (_ : x ∈ univ) => look_nonneg zero_le_one le_rfl hy hB hν x
    rw [hlook] at this
    linarith
  have hzero : ∀ y : ℝ, |y| ≤ 1 → m + y * b = 0 → a + y * c = 0 := fun y hy h => by
    have h2 : ∑ x, look 1 y B ν x = 0 := by rw [hlook, one_mul, h, zero_div]
    rw [sum_eq_zero_iff_of_nonneg fun x _ => look_nonneg zero_le_one le_rfl hy hB hν x] at h2
    have h3 := hlookA 1 y
    rw [sum_eq_zero fun x hx => by rw [h2 x hx, zero_mul]] at h3
    linarith
  have key := noisy_bond_le (m := m) (a := a) (b := b) (c := c) h0 h1
    (by simpa using hnn 1 (by simp)) (by simpa [sub_eq_add_neg] using hnn (-1) (by simp))
    (fun h => by simpa using hzero 1 (by simp) (by simpa using h))
    (fun h => by
      simpa [sub_eq_add_neg] using hzero (-1) (by simp) (by simpa [sub_eq_add_neg] using h))
  simp only [hscore, one_mul, neg_one_mul, mul_neg, ← sub_eq_add_neg]
  rw [score, ← hm, ← ha]
  calc _ = ((a + θ * c) ^ 2 / (m + θ * b) + (a - θ * c) ^ 2 / (m - θ * b)) / 2 := by ring
    _ ≤ _ := by
      refine (div_le_div_of_nonneg_right key two_pos.le).trans_eq ?_
      ring

/-- One noisy look tells less than an erased bond, whatever erased bonds are seen besides. -/
theorem erased_look_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (A : X → ℝ) {B : ι → X → ℝ}
    (hB : ∀ e x, |B e x| ≤ 1) (e : ι) (l : List ι) :
    ∀ {ν : X → ℝ}, (∀ x, 0 ≤ ν x) →
      erased A B θ l (look θ 1 (B e) ν) + erased A B θ l (look θ (-1) (B e) ν) ≤
        (1 - θ ^ 2) * erased A B θ l ν +
          θ ^ 2 * (erased A B θ l (look 1 1 (B e) ν) + erased A B θ l (look 1 (-1) (B e) ν)) := by
  induction l with
  | nil => exact fun hν => score_look_le h0 h1 A (hB e) hν
  | cons e' l ih =>
    intro ν hν
    have hθ : 0 ≤ 1 - θ ^ 2 := sub_nonneg.2 (pow_le_one₀ h0 h1)
    have i0 := mul_le_mul_of_nonneg_left (ih hν) hθ
    have i1 := mul_le_mul_of_nonneg_left
      (ih (look_nonneg zero_le_one le_rfl (by simp) (hB e') hν : ∀ x, 0 ≤ look 1 1 (B e') ν x))
      (sq_nonneg θ)
    have i2 := mul_le_mul_of_nonneg_left
      (ih (look_nonneg zero_le_one le_rfl (by simp) (hB e') hν : ∀ x, 0 ≤ look 1 (-1) (B e') ν x))
      (sq_nonneg θ)
    simp only [erased, look_look _ _ _ _ (B e') (B e)]
    linarith

/-- **Noisy bonds tell less than erased ones.** -/
theorem noisy_le_erased {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (A : X → ℝ) {B : ι → X → ℝ}
    (hB : ∀ e x, |B e x| ≤ 1) (l : List ι) :
    ∀ {ν : X → ℝ}, (∀ x, 0 ≤ ν x) → noisy A B θ l ν ≤ erased A B θ l ν := by
  induction l with
  | nil => exact fun _ => le_rfl
  | cons e l ih =>
    exact fun hν => (add_le_add (ih (look_nonneg h0 h1 (by simp) (hB e) hν))
      (ih (look_nonneg h0 h1 (by simp) (hB e) hν))).trans (erased_look_le h0 h1 A hB e l hν)

/-- **Noisy bonds, all outcomes.**  The score summed over noisy looks is the sum over the sets `S`
of bonds with a negative outcome. -/
theorem noisy_eq_sum [DecidableEq ι] (A : X → ℝ) (B : ι → X → ℝ) (θ : ℝ) {l : List ι}
    (hl : l.Nodup) : ∀ ν : X → ℝ, noisy A B θ l ν = ∑ S ∈ l.toFinset.powerset,
      score A fun x => ν x * ∏ e ∈ l.toFinset, (1 + (if e ∈ S then -1 else 1) * θ * B e x) / 2 := by
  induction l with
  | nil => simp [noisy]
  | cons e l ih =>
    intro ν
    have he : e ∉ l.toFinset := fun h => (List.nodup_cons.1 hl).1 (List.mem_toFinset.1 h)
    rw [noisy, ih (List.nodup_cons.1 hl).2, ih (List.nodup_cons.1 hl).2, List.toFinset_cons,
      sum_powerset_insert he]
    congr 1
    · refine sum_congr rfl fun S hS => congrArg (score A) (funext fun x => ?_)
      rw [prod_insert he, look, mul_assoc, if_neg fun h => he (mem_powerset.1 hS h)]
    · refine sum_congr rfl fun S hS => congrArg (score A) (funext fun x => ?_)
      rw [prod_insert he, look, mul_assoc, if_pos (mem_insert_self e S)]
      congr 2
      refine prod_congr rfl fun e' he' => ?_
      have hne : e' ≠ e := fun h => he (h ▸ he')
      simp [hne]

end Bonds

/-! ### Trails of seen bonds -/

section Trails

variable {V ι : Type*} [DecidableEq V] [Fintype ι] [DecidableEq ι] (s t : ι → V)

open scoped Classical in
/-- The trails from `u` to `v`. -/
noncomputable def trails (u v : V) : Finset (List ι) :=
  (range (Fintype.card ι + 1)).biUnion fun n =>
    (walks s t n u).filter fun l => l.Nodup ∧ IsWalk s t u l v

variable {s t}

/-- The trails are the walks without repeated edges. -/
theorem mem_trails {u v : V} {l : List ι} : l ∈ trails s t u v ↔ l.Nodup ∧ IsWalk s t u l v := by
  simp only [trails, mem_biUnion, mem_range, mem_filter]
  refine ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨l.length, ?_, h.2.mem_walks, h⟩⟩
  exact Nat.lt_succ_of_le h.1.length_le_card

/-- The product of the spins at the ends of an edge. -/
noncomputable def bond (s t : ι → V) (e : ι) (x : V → ZMod 2) : ℝ := spin (x (s e) + x (t e))

/-- The probability that a bond is seen: `1` on `O`, `r` on the list `l`, and `0` elsewhere. -/
noncomputable def seen (r : ℝ) (l : List ι) (O : Finset ι) (e : ι) : ℝ :=
  if e ∈ O then 1 else if e ∈ l then r else 0

/-- Weights that do not change if spins are reversed without reversing the spin at `u` or a bond
of `O`. -/
def Respects (s t : ι → V) (O : Finset ι) (u : V) (ν : (V → ZMod 2) → ℝ) : Prop :=
  ∀ y : V → ZMod 2, y u = 0 → (∀ e ∈ O, y (s e) = y (t e)) → ∀ x, ν (x + y) = ν x

/-- A spin is at most one in absolute value. -/
theorem abs_spin (a : ZMod 2) : |spin a| = 1 := by
  unfold spin
  split_ifs <;> simp

/-- Reversing a spin. -/
theorem spin_add_one (a : ZMod 2) : spin (a + 1) = -spin a := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · simp [spin]
  · rw [show (1 : ZMod 2) + 1 = 0 from rfl]
    simp [spin]

omit [Fintype ι] [DecidableEq ι] in
/-- A walk through a joined list passes through the joint. -/
theorem exists_isWalk_of_append {u v : V} {l l' : List ι} (h : IsWalk s t u (l ++ l') v) :
    ∃ w, IsWalk s t u l w ∧ IsWalk s t w l' v := by
  induction l generalizing u with
  | nil => exact ⟨u, rfl, h⟩
  | cons e l ih =>
    obtain ⟨w, hw, hw'⟩ := ih h.2
    exact ⟨w, ⟨h.1, hw⟩, hw'⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Both ends of an edge of a trail are reached by a trail inside it. -/
theorem exists_trail_to_end {u v w : V} {l : List ι} (hl : l.Nodup) (h : IsWalk s t u l v) {e : ι}
    (he : e ∈ l) (hw : s e = w ∨ t e = w) :
    ∃ l', l'.Nodup ∧ IsWalk s t u l' w ∧ ∀ e' ∈ l', e' ∈ l := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
  obtain ⟨m, h₁, h₂⟩ := exists_isWalk_of_append h
  by_cases hm : w = m
  · exact ⟨l₁, (List.nodup_append.1 hl).1, hm ▸ h₁, fun e' h' => List.mem_append_left _ h'⟩
  · have ho : other s t e m = w := by
      unfold other
      split_ifs with hs
      · exact hw.resolve_left fun h' => hm (h'.symm.trans hs)
      · exact hw.resolve_right fun h' => hm (h'.symm.trans (h₂.1.resolve_left hs))
    refine ⟨l₁ ++ [e], ?_, ho ▸ h₁.concat h₂.1, fun e' h' => ?_⟩
    · rw [List.append_cons] at hl
      exact (List.nodup_append.1 hl).1
    · simp only [List.mem_append, List.mem_cons] at h' ⊢
      tauto

omit [Fintype ι] in
/-- The probability that all bonds of a set are seen, split by whether `e` is seen. -/
theorem prod_seen_cons {r : ℝ} {e : ι} {l : List ι} (hl : (e :: l).Nodup) (O S : Finset ι) :
    (1 - r) * ∏ x ∈ S, seen r l O x + r * ∏ x ∈ S, seen r l (insert e O) x =
      ∏ x ∈ S, seen r (e :: l) O x := by
  have hel : e ∉ l := (List.nodup_cons.1 hl).1
  by_cases he : e ∈ O
  · have h : ∀ x, seen r l O x = seen r (e :: l) O x := fun x => by
      rcases eq_or_ne x e with rfl | hx
      · simp [seen, he]
      · simp [seen, hx]
    simp only [insert_eq_of_mem he, h]
    ring
  have hne : ∀ x ≠ e, seen r l O x = seen r (e :: l) O x ∧
      seen r l (insert e O) x = seen r (e :: l) O x := fun x hx => by
    simp [seen, hx]
  by_cases hS : e ∈ S
  · rw [← mul_prod_erase S _ hS, ← mul_prod_erase S _ hS, ← mul_prod_erase S _ hS,
      prod_congr rfl fun x hx => (hne x (ne_of_mem_erase hx)).1,
      prod_congr rfl fun x hx => (hne x (ne_of_mem_erase hx)).2,
      show seen r l O e = 0 by simp [seen, he, hel],
      show seen r l (insert e O) e = 1 by simp [seen],
      show seen r (e :: l) O e = r by simp [seen, he]]
    ring
  · have hx : ∀ x ∈ S, x ≠ e := fun x hx h => hS (h ▸ hx)
    rw [prod_congr rfl fun x h => (hne x (hx x h)).1, prod_congr rfl fun x h => (hne x (hx x h)).2]
    ring

omit [DecidableEq V] [Fintype ι] in
/-- Looking at a bond keeps the respect for it and for the other bonds. -/
theorem Respects.look {O : Finset ι} {u : V} {ν : (V → ZMod 2) → ℝ} (h : Respects s t O u ν)
    (θ y : ℝ) (e : ι) : Respects s t (insert e O) u (look θ y (bond s t e) ν) := by
  intro z hu hz x
  have h1 := h z hu (fun e' he' => hz e' (mem_insert_of_mem he')) x
  have h2 : bond s t e (x + z) = bond s t e x := by
    rw [bond, bond, Pi.add_apply, Pi.add_apply, hz e (mem_insert_self e O)]
    congr 1
    linear_combination CharTwo.add_self_eq_zero (z (t e))
  rw [FurtherNotions.ToricCode.look, FurtherNotions.ToricCode.look, h1, h2]

omit [Fintype ι] in
/-- **Seen bonds.**  Weights that know the bonds of `O` and are to see those of the list `l` have
a score for the spins at `u` and `v` of at most the sum, over sets of bonds of which every trail
from `u` to `v` contains one, of the probabilities that all bonds of the set are seen. -/
theorem erased_le_sum [Fintype V] {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {u v : V} {κ : Type*}
    {P : Finset κ} {S : κ → Finset ι}
    (hP : ∀ p : List ι, p.Nodup → IsWalk s t u p v → ∃ i ∈ P, ∀ e ∈ S i, e ∈ p) {l : List ι}
    (hl : l.Nodup) : ∀ {O : Finset ι} {ν : (V → ZMod 2) → ℝ}, (∀ x, 0 ≤ ν x) →
      Respects s t O u ν →
      erased (fun x => spin (x u + x v)) (bond s t) θ l ν ≤
        (∑ x, ν x) * ∑ i ∈ P, ∏ e ∈ S i, seen (θ ^ 2) l O e := by
  induction l with
  | nil =>
    intro O ν hν hO
    have hm : 0 ≤ ∑ x, ν x := sum_nonneg fun x _ => hν x
    have hnn : ∀ i, 0 ≤ ∏ e ∈ S i, seen (θ ^ 2) [] O e := fun i =>
      prod_nonneg fun e _ => by unfold seen; split_ifs <;> positivity
    by_cases hex : ∃ p, p.Nodup ∧ IsWalk s t u p v ∧ ∀ e ∈ p, e ∈ O
    · obtain ⟨p, hp, hp', hpO⟩ := hex
      obtain ⟨i, hi, hip⟩ := hP p hp hp'
      have h2 : 1 ≤ ∑ i ∈ P, ∏ e ∈ S i, seen (θ ^ 2) [] O e := by
        refine le_trans (le_of_eq ?_) (single_le_sum (fun i _ => hnn i) hi)
        exact (prod_eq_one fun e he => by simp [seen, hpO e (hip e he)]).symm
      refine le_trans ?_ (le_mul_of_one_le_right hm h2)
      have habs : |∑ x, ν x * spin (x u + x v)| ≤ ∑ x, ν x :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => by
          rw [abs_mul, abs_spin, mul_one, abs_of_nonneg (hν x)])
      refine div_le_of_le_mul₀ hm hm ?_
      rw [← sq_abs, sq]
      exact mul_le_mul habs habs (abs_nonneg _) hm
    · refine le_trans (le_of_eq ?_) (mul_nonneg hm (sum_nonneg fun i _ => hnn i))
      classical
      let y : V → ZMod 2 := fun w =>
        if ∃ p, p.Nodup ∧ IsWalk s t u p w ∧ ∀ e ∈ p, e ∈ O then 0 else 1
      have hy : ∀ e ∈ O, ∀ a b, (s e = a ∨ t e = a) → (s e = b ∨ t e = b) →
          (∃ p, p.Nodup ∧ IsWalk s t u p a ∧ ∀ e ∈ p, e ∈ O) →
            ∃ p, p.Nodup ∧ IsWalk s t u p b ∧ ∀ e ∈ p, e ∈ O := by
        rintro e he a b ha hb ⟨p, hp, hw, hpO⟩
        by_cases hep : e ∈ p
        · obtain ⟨q, hq, hq', hqp⟩ := exists_trail_to_end hp hw hep hb
          exact ⟨q, hq, hq', fun e' h' => hpO e' (hqp e' h')⟩
        · by_cases hab : b = a
          · exact ⟨p, hp, hab ▸ hw, hpO⟩
          · have ho : other s t e a = b := by
              unfold other
              split_ifs with hs
              · exact hb.resolve_left fun h' => hab (h'.symm.trans hs)
              · exact hb.resolve_right fun h' => hab (h'.symm.trans (ha.resolve_left hs))
            refine ⟨p ++ [e], ?_, ho ▸ hw.concat ha, fun e' h' => ?_⟩
            · exact List.nodup_append.2 ⟨hp, List.nodup_singleton e, by
                rintro a ha' b hb' rfl
                exact hep (List.mem_singleton.1 hb' ▸ ha')⟩
            · rcases List.mem_append.1 h' with h' | h'
              · exact hpO e' h'
              · exact List.mem_singleton.1 h' ▸ he
      have hyO : ∀ e ∈ O, y (s e) = y (t e) := fun e he => by
        simp only [y]
        exact if_congr ⟨hy e he _ _ (Or.inl rfl) (Or.inr rfl),
          hy e he _ _ (Or.inr rfl) (Or.inl rfl)⟩ rfl rfl
      have hyu : y u = 0 := if_pos ⟨[], List.nodup_nil, rfl, by simp⟩
      have hyv : y v = 1 := if_neg hex
      have hneg : ∑ x, ν x * spin (x u + x v) = -∑ x, ν x * spin (x u + x v) := by
        conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight y)]
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun x _ => ?_
        show ν (x + y) * spin ((x + y) u + (x + y) v) = _
        rw [hO y hyu hyO x, Pi.add_apply, Pi.add_apply, hyu, hyv, add_zero, ← add_assoc,
          spin_add_one, mul_neg]
      rw [erased, score, show ∑ x, ν x * spin (x u + x v) = 0 by linarith]
      simp
  | cons e l ih =>
    intro O ν hν hO
    have hθ : 0 ≤ 1 - θ ^ 2 := sub_nonneg.2 (pow_le_one₀ h0 h1)
    have hB : ∀ x, |bond s t e x| ≤ 1 := fun x => (abs_spin _).le
    have hl' := (List.nodup_cons.1 hl).2
    have i0 := mul_le_mul_of_nonneg_left (ih hl' hν hO) hθ
    have i1 := ih hl' (look_nonneg zero_le_one le_rfl (by simp) hB hν) (hO.look 1 1 e)
    have i2 := ih hl' (look_nonneg zero_le_one le_rfl (by simp) hB hν) (hO.look 1 (-1) e)
    have hsum : ∑ x, look 1 1 (bond s t e) ν x + ∑ x, look 1 (-1) (bond s t e) ν x =
        ∑ x, ν x := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by simp only [FurtherNotions.ToricCode.look]; ring
    have i3 := mul_le_mul_of_nonneg_left (add_le_add i1 i2) (sq_nonneg θ)
    rw [← add_mul, hsum] at i3
    have hp := sum_congr rfl fun i (_ : i ∈ P) =>
      prod_seen_cons (r := θ ^ 2) hl O (S i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hp
    refine (add_le_add i0 i3).trans_eq ?_
    rw [← hp]
    ring

/-- The score summed over the chains `c` of reversed bonds, each bond being reversed with
probability `p`, is that of noisy looks at all bonds. -/
theorem sum_score_eq [Fintype V] (p : ℝ) (A ν : (V → ZMod 2) → ℝ) :
    ∑ c : ι → ZMod 2, score A (fun x => ν x *
        ∏ e, if c e + (x (s e) + x (t e)) = 1 then p else 1 - p) =
      noisy A (bond s t) (1 - 2 * p) univ.toList ν := by
  rw [noisy_eq_sum _ _ _ (nodup_toList _), toList_toFinset, powerset_univ]
  refine Fintype.sum_equiv ⟨support, chain, chain_support, support_chain⟩ _ _ fun c => ?_
  refine congrArg (score A) (funext fun x => congrArg (ν x * ·) (prod_congr rfl fun e _ => ?_))
  have hs : (if e ∈ support c then (-1 : ℝ) else 1) = spin (c e) := by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c e) with h | h <;> simp [support, spin, h]
  change _ = (1 + (if e ∈ support c then (-1 : ℝ) else 1) * _ * _) / 2
  rw [hs, bond]
  generalize x (s e) + x (t e) = b
  generalize c e = a
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl <;>
    simp [spin, CharTwo.add_self_eq_zero] <;>
    ring

/-- **Noisy bonds and connections.**  For weights that know the bonds of `O`, and all bonds being
reversed with probability `p ≤ 1 / 2`, the score for the spins at `u` and `v` is at most the sum,
over sets of bonds of which every trail from `u` to `v` contains one, of `(1 - 2 * p) ^ 2` to the
number of bonds of the set outside `O`. -/
theorem sum_score_le [Fintype V] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {u v : V} {κ : Type*}
    {P : Finset κ} {S : κ → Finset ι}
    (hP : ∀ q : List ι, q.Nodup → IsWalk s t u q v → ∃ i ∈ P, ∀ e ∈ S i, e ∈ q) {O : Finset ι}
    {ν : (V → ZMod 2) → ℝ} (hν : ∀ x, 0 ≤ ν x) (hO : Respects s t O u ν) :
    ∑ c : ι → ZMod 2, score (fun x => spin (x u + x v)) (fun x => ν x *
        ∏ e, if c e + (x (s e) + x (t e)) = 1 then p else 1 - p) ≤
      (∑ x, ν x) * ∑ i ∈ P, ((1 - 2 * p) ^ 2) ^ #(S i \ O) := by
  have hθ0 : 0 ≤ 1 - 2 * p := by linarith
  have hθ1 : 1 - 2 * p ≤ 1 := by linarith
  rw [sum_score_eq]
  refine (noisy_le_erased hθ0 hθ1 _ (fun e x => (abs_spin _).le) _ hν).trans
    ((erased_le_sum hθ0 hθ1 hP (nodup_toList _) hν hO).trans_eq ?_)
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  simp only [seen, mem_toList, mem_univ, if_true]
  rw [prod_ite, prod_const_one, one_mul, prod_const, sdiff_eq_filter]

/-! ### The number of trails -/

omit [Fintype ι] [DecidableEq ι] in
/-- A walk has one end. -/
theorem isWalk_unique {u v w : V} {l : List ι} (h : IsWalk s t u l v) (h' : IsWalk s t u l w) :
    v = w := by
  induction l generalizing u with
  | nil => exact h.symm.trans h'
  | cons e l ih => exact ih h.2 h'.2

/-- Trails of `n` edges that continue a trail through the edge `e`, with at most `D + 1` edges at
each vertex. -/
theorem card_trails_after_le {D : ℕ} (hD : ∀ v, #{e : ι | s e = v ∨ t e = v} ≤ D + 1) (n : ℕ) :
    ∀ {v : V} {e : ι}, (s e = v ∨ t e = v) →
      #{l ∈ walks s t n v | (e :: l).Nodup} ≤ D ^ n := by
  induction n with
  | zero =>
    intro v e _
    exact (card_filter_le _ _).trans (by simp [walks])
  | succ n ih =>
    intro v e he
    have hsub : {l ∈ walks s t (n + 1) v | (e :: l).Nodup} ⊆
        ((univ.filter fun e' => s e' = v ∨ t e' = v).erase e).biUnion fun e' =>
          {l ∈ walks s t n (other s t e' v) | (e' :: l).Nodup}.image (e' :: ·) := by
      intro l hl
      obtain ⟨hw, hnd⟩ := mem_filter.1 hl
      simp only [walks, mem_biUnion, mem_image] at hw
      obtain ⟨e', he', l, hl', rfl⟩ := hw
      rw [List.nodup_cons] at hnd
      refine mem_biUnion.2 ⟨e', mem_erase.2 ⟨?_, he'⟩, mem_image.2 ⟨l, mem_filter.2 ⟨hl', hnd.2⟩,
        rfl⟩⟩
      rintro rfl
      exact hnd.1 List.mem_cons_self
    refine (card_le_card hsub).trans
      ((card_biUnion_le_card_mul _ _ (D ^ n) fun e' he' => ?_).trans ?_)
    · refine card_image_le.trans (ih ?_)
      have h' := (mem_filter.1 (mem_of_mem_erase he')).2
      unfold other
      split_ifs with h
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [pow_succ']
      refine Nat.mul_le_mul_right _ ?_
      rw [card_erase_of_mem (mem_filter.2 ⟨mem_univ e, he⟩)]
      exact Nat.sub_le_of_le_add (hD v)

/-- There are at most `(D + 1) * D ^ n` trails of `n + 1` edges from a vertex. -/
theorem card_trails_le {D : ℕ} (hD : ∀ v, #{e : ι | s e = v ∨ t e = v} ≤ D + 1) (n : ℕ) (v : V) :
    #{l ∈ walks s t (n + 1) v | l.Nodup} ≤ (D + 1) * D ^ n := by
  have hsub : {l ∈ walks s t (n + 1) v | l.Nodup} ⊆
      (univ.filter fun e' => s e' = v ∨ t e' = v).biUnion fun e' =>
        {l ∈ walks s t n (other s t e' v) | (e' :: l).Nodup}.image (e' :: ·) := by
    intro l hl
    obtain ⟨hw, hnd⟩ := mem_filter.1 hl
    simp only [walks, mem_biUnion, mem_image] at hw
    obtain ⟨e', he', l, hl', rfl⟩ := hw
    exact mem_biUnion.2 ⟨e', he', mem_image.2 ⟨l, mem_filter.2 ⟨hl', hnd⟩, rfl⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ (D ^ n) fun e' _ => ?_).trans
    (Nat.mul_le_mul_right _ (hD v)))
  refine card_image_le.trans (card_trails_after_le hD n ?_)
  unfold other
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

variable (s t) in
/-- The trails that start at a vertex. -/
def trailsFrom (u : V) : Finset (List ι) :=
  (range (Fintype.card ι + 1)).biUnion fun n => {l ∈ walks s t n u | l.Nodup}

/-- The trails between two vertices start at the first one. -/
theorem trails_subset (u v : V) : trails s t u v ⊆ trailsFrom s t u := fun p hp => by
  obtain ⟨hp, hw⟩ := mem_trails.1 hp
  exact mem_biUnion.2 ⟨p.length, mem_range.2 (Nat.lt_succ_of_le hp.length_le_card),
    mem_filter.2 ⟨hw.mem_walks, hp⟩⟩

/-- A sum over the trails from a vertex of a function `F` of their length, with at most `D + 1`
edges at each vertex. -/
theorem sum_trailsFrom_le {D : ℕ} (hD : ∀ v, #{e : ι | s e = v ∨ t e = v} ≤ D + 1) {F : ℕ → ℝ}
    (hF : ∀ n, 0 ≤ F n) (u : V) :
    ∑ p ∈ trailsFrom s t u, F p.length ≤
      ∑ n ∈ range (Fintype.card ι), (D + 1) * D ^ n * F (n + 1) + F 0 := by
  refine (sum_biUnion_le_sum _ _ _ fun p => hF _).trans ?_
  rw [sum_range_succ']
  refine add_le_add (sum_le_sum fun n _ => ?_) (le_of_eq ?_)
  · rw [sum_congr rfl fun p hp => by rw [length_of_mem_walks (mem_filter.1 hp).1], sum_const,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_trails_le hD n u) (hF _)
  · rw [show {l ∈ walks s t 0 u | l.Nodup} = {[]} by ext l; simp [walks]; rintro rfl; simp]
    simp

/-- **The sum over all trails from a vertex**, an edge counting `r`, is at most
`1 + (D + 1) * r / (1 - D * r)` if there are at most `D + 1` edges at each vertex. -/
theorem sum_trails_le [Fintype V] {D : ℕ} (hD : ∀ v, #{e : ι | s e = v ∨ t e = v} ≤ D + 1) {r : ℝ}
    (hr : 0 ≤ r) (hDr : D * r < 1) (u : V) :
    ∑ v, ∑ p ∈ trails s t u v, r ^ p.length ≤ 1 + (D + 1) * r / (1 - D * r) := by
  classical
  have hdisj : ∀ v w, v ≠ w → Disjoint (trails s t u v) (trails s t u w) := fun v w hvw =>
    disjoint_left.2 fun p hv hw => hvw (isWalk_unique (mem_trails.1 hv).2 (mem_trails.1 hw).2)
  rw [← sum_biUnion fun v _ w _ => hdisj v w]
  refine (sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 fun v _ => trails_subset u v)
    fun p _ _ => pow_nonneg hr _).trans
      ((sum_trailsFrom_le hD (F := fun n => r ^ n) (fun n => pow_nonneg hr n) u).trans ?_)
  have h2 := geom_sum_Ico_le_of_lt_one (m := 0) (n := Fintype.card ι)
    (mul_nonneg (Nat.cast_nonneg D) hr) hDr
  rw [pow_zero, ← range_eq_Ico] at h2
  calc _ = (D + 1) * r * ∑ n ∈ range (Fintype.card ι), (D * r) ^ n + 1 := by
        rw [mul_sum, pow_zero]
        exact congrArg (· + 1) (sum_congr rfl fun n _ => by ring)
    _ ≤ (D + 1) * r * (1 / (1 - D * r)) + 1 :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) le_rfl
    _ = _ := by ring

end Trails

end FurtherNotions.ToricCode
