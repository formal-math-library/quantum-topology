/-
The four laws of two turnbacks from squares of births and saddles.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.Commutation
import Mathlib.Tactic.Abel

/-!
# Two turns

A turn gives, for every shift, a birth, a dot and a death that split it.  Two turns give four
objects with one turn beside the other absent or gone and one with both, with saddles between
them.  If the two orders of births, the squares of births and saddles and the saddles among
themselves commute up to units, as dots do with all of them, then cups and caps of the two turns
commute up to units: the squares with deaths follow from the splittings.

## Main definitions

* `FoamCat.SplitTurn`, `FoamCat.MarkSteps`: a turn, its saddles.
* `FoamCat.TwoTurns`: two turns.

## Main results

* `FoamCat.SplitTurn.past_death`: a square with a death from the square with the birth.
* `FoamCat.TwoTurns.cup_cup`, `FoamCat.TwoTurns.cup_cap`, `FoamCat.TwoTurns.cap_cup`,
  `FoamCat.TwoTurns.cap_cap`.
-/

open CategoryTheory

namespace FoamCat

variable (k : Type) [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C] {G : Type*}
  [AddCommGroup G]

/-- A turn over the shifts: births and deaths move the shift by `e`, a dot by twice as much, and
the birth, the dotted birth and the two deaths split. -/
structure SplitTurn (X K : G → C) (e : G) where
  /-- The birth. -/
  birth : ∀ {s t : G}, t = s + e → (X s ⟶ K t)
  /-- The death. -/
  death : ∀ {t s : G}, s = t + e → (K t ⟶ X s)
  /-- The dot. -/
  dot : ∀ {t t' : G}, t = t' + (e + e) → (K t ⟶ K t')
  /-- The splitting, the last death up to a unit. -/
  split : ∀ {t t₁ t₂ s s₀ : G} (h : t = s + e) (h₀ : s₀ = t + e) (h₁ : t₁ = s₀ + e)
    (hd : t₁ = t + (e + e)) (h₂ : t = t₂ + (e + e)) (h₂' : s = t₂ + e),
    ∃ (θ : k) (c : kˣ), IsSplitting θ (birth h) (birth h₁ ≫ dot hd) (dot h₂ ≫ death h₂')
      ((c : k) • death h₀)

/-- The saddles of a turn: they lower the shift by `e`. -/
structure MarkSteps (K Y : G → C) (e : G) where
  /-- The saddle after a birth. -/
  up : ∀ {t s : G}, t = s + e → (K t ⟶ Y s)
  /-- The saddle before a death. -/
  down : ∀ {t s : G}, t = s + e → (Y t ⟶ K s)

namespace SplitTurn

variable {k} {X K X' K' : G → C} {f d : G}

/-- **A square with a death** from the squares with the birth and with the dot. -/
theorem past_death (S : SplitTurn k X K f) (S' : SplitTurn k X' K' f)
    (g₀ : ∀ {t s : G}, t = s + d → (X t ⟶ X' s)) (g : ∀ {t s : G}, t = s + d → (K t ⟶ K' s))
    (hsq : ∀ {s t t' s' : G} (h₁ : t = s + f) (h₂ : t = t' + d) (h₃ : s = s' + d)
      (h₄ : t' = s' + f), EqUpToUnit k (S.birth h₁ ≫ g h₂) (g₀ h₃ ≫ S'.birth h₄))
    (hdot : ∀ {t₁ t t₁' t' : G} (h₁ : t₁ = t + (f + f)) (h₂ : t = t' + d) (h₃ : t₁ = t₁' + d)
      (h₄ : t₁' = t' + (f + f)),
      EqUpToUnit k (S.dot h₁ ≫ g h₂) (g h₃ ≫ S'.dot h₄))
    {t t' s s' : G} (h : t = t' + d) (h' : s' = t' + f) (h'' : s = t + f) (h''' : s = s' + d) :
    EqUpToUnit k (g h ≫ S'.death h') (S.death h'' ≫ g₀ h''') := by
  subst h' h
  obtain rfl : s = t' + d + f := h''
  obtain ⟨θ, c, hS⟩ := S.split (t := t' + d) (t₁ := t' + d + (f + f)) (t₂ := t' + d - (f + f))
    (s := t' + d - f) (s₀ := t' + d + f) (by abel) rfl (by abel) rfl (by abel) (by abel)
  obtain ⟨θ', c', hS'⟩ := S'.split (t := t' + (f + f)) (t₁ := t' + (f + f) + (f + f)) (t₂ := t')
    (s := t' + f) (s₀ := t' + (f + f) + f) (by abel) rfl (by abel) rfl rfl rfl
  obtain ⟨θ'', c'', hS''⟩ := S'.split (t := t') (t₁ := t' + (f + f)) (t₂ := t' - (f + f))
    (s := t' - f) (s₀ := t' + f) (by abel) rfl (by abel) rfl (by abel) (by abel)
  have h0 : S'.birth (s := t' - f) (t := t') (by abel) ≫ S'.death (s := t' + f) rfl = 0 := by
    have := hS''.birth_death
    rw [Linear.comp_smul] at this
    simpa using (IsUnit.smul_eq_zero c''.isUnit).1 this
  have key := hS.eqUpToUnit_past_death (P := g rfl) (Q := S'.death rfl)
    (P₁ := g (t := t' + d + (f + f)) (s := t' + (f + f)) (by abel))
    (d' := S'.dot rfl) (a' := g₀ (t := t' + d - f) (s := t' - f) (by abel))
    (P' := S'.birth (s := t' - f) (t := t') (by abel)) (g := g₀ (t := t' + d + f) (s := t' + f)
      (by abel)) (R := S'.birth (s := t' + f) (t := t' + (f + f)) (by abel)) (θ' := θ')
    (hdot _ _ _ _) (hsq _ _ _ _) h0 (hsq _ _ _ _) hS'.birth_dot hS'.ne_zero
  obtain ⟨x, hx⟩ := key
  exact ⟨x * c, by rw [hx, Linear.smul_comp, smul_smul, Units.val_mul]⟩

end SplitTurn

/-- **Two turns**, the first with shift `e`, the second with shift `f`: `X` with none, `Y` and
`Y'` with the parallels of the first and of the second, `V` with both, `K` and `L` with a turn,
`K'` and `L'` with a turn beside the parallels of the other, `W` with both turns. -/
structure TwoTurns (e f : G) (X Y Y' V K L K' L' W : G → C) where
  /-- The first turn alone. -/
  a : SplitTurn k X K e
  /-- The second turn alone. -/
  b : SplitTurn k X L f
  /-- The first turn beside parallels. -/
  a' : SplitTurn k Y' K' e
  /-- The second turn beside parallels. -/
  b' : SplitTurn k Y L' f
  /-- The first turn beside the second. -/
  aW : SplitTurn k L W e
  /-- The second turn beside the first. -/
  bW : SplitTurn k K W f
  /-- The saddles of the first turn alone. -/
  γa : MarkSteps K Y e
  /-- The saddles of the second turn alone. -/
  γb : MarkSteps L Y' f
  /-- The saddles of the first turn beside parallels. -/
  γa' : MarkSteps K' V e
  /-- The saddles of the second turn beside parallels. -/
  γb' : MarkSteps L' V f
  /-- The saddles of the first turn beside the second. -/
  σa : MarkSteps W L' e
  /-- The saddles of the second turn beside the first. -/
  σb : MarkSteps W K' f
  /-- The two births commute. -/
  births : ∀ {t p q w : G} (h₁ : p = t + e) (h₂ : w = p + f) (h₃ : q = t + f) (h₄ : w = q + e),
    EqUpToUnit k (a.birth h₁ ≫ bW.birth h₂) (b.birth h₃ ≫ aW.birth h₄)
  /-- The second birth passes the saddle up of the first. -/
  birth_up_a : ∀ {p w y l : G} (h₁ : w = p + f) (h₂ : w = l + e) (h₃ : p = y + e) (h₄ : l = y + f),
    EqUpToUnit k (bW.birth h₁ ≫ σa.up h₂) (γa.up h₃ ≫ b'.birth h₄)
  /-- The second birth passes the saddle down of the first. -/
  birth_down_a : ∀ {p w y l : G} (h₁ : w = p + f) (h₂ : w = l + e) (h₃ : p = y + e)
    (h₄ : l = y + f), EqUpToUnit k (b'.birth h₁ ≫ σa.down h₂) (γa.down h₃ ≫ bW.birth h₄)
  /-- The first birth passes the saddle up of the second. -/
  birth_up_b : ∀ {p w y l : G} (h₁ : w = p + e) (h₂ : w = l + f) (h₃ : p = y + f) (h₄ : l = y + e),
    EqUpToUnit k (aW.birth h₁ ≫ σb.up h₂) (γb.up h₃ ≫ a'.birth h₄)
  /-- The first birth passes the saddle down of the second. -/
  birth_down_b : ∀ {p w y l : G} (h₁ : w = p + e) (h₂ : w = l + f) (h₃ : p = y + f)
    (h₄ : l = y + e), EqUpToUnit k (a'.birth h₁ ≫ σb.down h₂) (γb.down h₃ ≫ aW.birth h₄)
  /-- The dot of the second turn passes the birth of the first. -/
  dot_birth_a : ∀ {p₁ p w₁ w : G} (h₁ : p₁ = p + (f + f)) (h₂ : w = p + e) (h₃ : w₁ = p₁ + e)
    (h₄ : w₁ = w + (f + f)), EqUpToUnit k (b.dot h₁ ≫ aW.birth h₂) (aW.birth h₃ ≫ bW.dot h₄)
  /-- The dot of the first turn passes the birth of the second. -/
  dot_birth_b : ∀ {p₁ p w₁ w : G} (h₁ : p₁ = p + (e + e)) (h₂ : w = p + f) (h₃ : w₁ = p₁ + f)
    (h₄ : w₁ = w + (e + e)), EqUpToUnit k (a.dot h₁ ≫ bW.birth h₂) (bW.birth h₃ ≫ aW.dot h₄)
  /-- The dot of the second turn passes the death of the first. -/
  dot_death_a : ∀ {w₁ w p₁ p : G} (h₁ : w₁ = w + (f + f)) (h₂ : p = w + e) (h₃ : p₁ = w₁ + e)
    (h₄ : p₁ = p + (f + f)), EqUpToUnit k (bW.dot h₁ ≫ aW.death h₂) (aW.death h₃ ≫ b.dot h₄)
  /-- The dot of the first turn passes the death of the second. -/
  dot_death_b : ∀ {w₁ w p₁ p : G} (h₁ : w₁ = w + (e + e)) (h₂ : p = w + f) (h₃ : p₁ = w₁ + f)
    (h₄ : p₁ = p + (e + e)), EqUpToUnit k (aW.dot h₁ ≫ bW.death h₂) (bW.death h₃ ≫ a.dot h₄)
  /-- The dot of the second turn passes the saddle up of the first. -/
  dot_up_a : ∀ {w₁ w l₁ l : G} (h₁ : w₁ = w + (f + f)) (h₂ : w = l + e) (h₃ : w₁ = l₁ + e)
    (h₄ : l₁ = l + (f + f)), EqUpToUnit k (bW.dot h₁ ≫ σa.up h₂) (σa.up h₃ ≫ b'.dot h₄)
  /-- The dot of the second turn passes the saddle down of the first. -/
  dot_down_a : ∀ {w₁ w l₁ l : G} (h₁ : w₁ = w + (f + f)) (h₂ : w = l + e) (h₃ : w₁ = l₁ + e)
    (h₄ : l₁ = l + (f + f)), EqUpToUnit k (b'.dot h₁ ≫ σa.down h₂) (σa.down h₃ ≫ bW.dot h₄)
  /-- The dot of the first turn passes the saddle up of the second. -/
  dot_up_b : ∀ {w₁ w l₁ l : G} (h₁ : w₁ = w + (e + e)) (h₂ : w = l + f) (h₃ : w₁ = l₁ + f)
    (h₄ : l₁ = l + (e + e)), EqUpToUnit k (aW.dot h₁ ≫ σb.up h₂) (σb.up h₃ ≫ a'.dot h₄)
  /-- The dot of the first turn passes the saddle down of the second. -/
  dot_down_b : ∀ {w₁ w l₁ l : G} (h₁ : w₁ = w + (e + e)) (h₂ : w = l + f) (h₃ : w₁ = l₁ + f)
    (h₄ : l₁ = l + (e + e)), EqUpToUnit k (a'.dot h₁ ≫ σb.down h₂) (σb.down h₃ ≫ aW.dot h₄)
  /-- The saddles up commute. -/
  up_up : ∀ {w l q v : G} (h₁ : w = l + e) (h₂ : l = v + f) (h₃ : w = q + f) (h₄ : q = v + e),
    EqUpToUnit k (σa.up h₁ ≫ γb'.up h₂) (σb.up h₃ ≫ γa'.up h₄)
  /-- The saddles down commute. -/
  down_down : ∀ {w l q v : G} (h₁ : v = l + f) (h₂ : l = w + e) (h₃ : v = q + e) (h₄ : q = w + f),
    EqUpToUnit k (γb'.down h₁ ≫ σa.down h₂) (γa'.down h₃ ≫ σb.down h₄)
  /-- Up by the first, down by the second. -/
  up_down_a : ∀ {w l q v : G} (h₁ : q = v + e) (h₂ : v = l + f) (h₃ : q = w + f) (h₄ : w = l + e),
    EqUpToUnit k (γa'.up h₁ ≫ γb'.down h₂) (σb.down h₃ ≫ σa.up h₄)
  /-- Up by the second, down by the first. -/
  up_down_b : ∀ {w l q v : G} (h₁ : q = v + f) (h₂ : v = l + e) (h₃ : q = w + e) (h₄ : w = l + f),
    EqUpToUnit k (γb'.up h₁ ≫ γa'.down h₂) (σa.down h₃ ≫ σb.up h₄)

namespace TwoTurns

variable {k} {e f : G} {X Y Y' V K L K' L' W : G → C}
  (D : TwoTurns k e f X Y Y' V K L K' L' W)

/-- The two turns the other way round. -/
def swap : TwoTurns k f e X Y' Y V L K L' K' W where
  a := D.b
  b := D.a
  a' := D.b'
  b' := D.a'
  aW := D.bW
  bW := D.aW
  γa := D.γb
  γb := D.γa
  γa' := D.γb'
  γb' := D.γa'
  σa := D.σb
  σb := D.σa
  births h₁ h₂ h₃ h₄ := (D.births h₃ h₄ h₁ h₂).symm
  birth_up_a := D.birth_up_b
  birth_down_a := D.birth_down_b
  birth_up_b := D.birth_up_a
  birth_down_b := D.birth_down_a
  dot_birth_a := D.dot_birth_b
  dot_birth_b := D.dot_birth_a
  dot_death_a := D.dot_death_b
  dot_death_b := D.dot_death_a
  dot_up_a := D.dot_up_b
  dot_down_a := D.dot_down_b
  dot_up_b := D.dot_up_a
  dot_down_b := D.dot_down_a
  up_up h₁ h₂ h₃ h₄ := (D.up_up h₃ h₄ h₁ h₂).symm
  down_down h₁ h₂ h₃ h₄ := (D.down_down h₃ h₄ h₁ h₂).symm
  up_down_a := D.up_down_b
  up_down_b := D.up_down_a

/-- A birth past the death of the other turn. -/
theorem birth_death {q w p t : G} (h₁ : w = q + e) (h₂ : p = w + f) (h₃ : t = q + f)
    (h₄ : p = t + e) : EqUpToUnit k (D.aW.birth h₁ ≫ D.bW.death h₂) (D.b.death h₃ ≫ D.a.birth h₄) :=
  D.b.past_death D.bW (d := -e) (fun h => D.a.birth (by rw [h]; abel))
    (fun h => D.aW.birth (by rw [h]; abel)) (fun _ _ _ _ => (D.births _ _ _ _).symm)
    (fun _ _ _ _ => D.dot_birth_a _ _ _ _) (by rw [h₁]; abel) h₂ h₃ (by rw [h₄]; abel)

/-- The two deaths. -/
theorem death_death {w p q t : G} (h₁ : p = w + f) (h₂ : t = p + e) (h₃ : q = w + e)
    (h₄ : t = q + f) :
    EqUpToUnit k (D.bW.death h₁ ≫ D.a.death h₂) (D.aW.death h₃ ≫ D.b.death h₄) :=
  (D.bW.past_death D.b (d := -e) (fun h => D.a.death (by rw [h]; abel))
    (fun h => D.aW.death (by rw [h]; abel))
    (fun _ _ _ _ => D.swap.birth_death _ _ _ _)
    (fun _ _ _ _ => D.dot_death_a _ _ _ _) (by rw [h₃]; abel) h₄ h₁ (by rw [h₂]; abel)).symm

/-- The death of the second turn past the saddle up of the first. -/
theorem up_death {w l p y : G} (h₁ : w = l + e) (h₂ : y = l + f) (h₃ : p = w + f)
    (h₄ : p = y + e) : EqUpToUnit k (D.σa.up h₁ ≫ D.b'.death h₂) (D.bW.death h₃ ≫ D.γa.up h₄) :=
  D.bW.past_death D.b' (d := e) (fun h => D.γa.up h) (fun h => D.σa.up h)
    (fun _ _ _ _ => D.birth_up_a _ _ _ _) (fun _ _ _ _ => D.dot_up_a _ _ _ _) h₁ h₂ h₃ h₄

/-- The death of the second turn past the saddle down of the first. -/
theorem down_death {l w y p : G} (h₁ : l = w + e) (h₂ : p = w + f) (h₃ : y = l + f)
    (h₄ : y = p + e) :
    EqUpToUnit k (D.σa.down h₁ ≫ D.bW.death h₂) (D.b'.death h₃ ≫ D.γa.down h₄) :=
  D.b'.past_death D.bW (d := e) (fun h => D.γa.down h) (fun h => D.σa.down h)
    (fun _ _ _ _ => D.birth_down_a _ _ _ _) (fun _ _ _ _ => D.dot_down_a _ _ _ _) h₁ h₂ h₃ h₄

/-- **Two cups.** -/
theorem cup_cup {t p q p' q' : G} (h₁ : p = t + e) (h₂ : q = t + f) (h₁' : p' = t + e)
    (h₂' : q' = t + f) :
    EqUpToUnit k ((D.a.birth h₁ ≫ D.γa.up h₁) ≫ D.b'.birth h₂' ≫ D.γb'.up h₂')
      ((D.b.birth h₂ ≫ D.γb.up h₂) ≫ D.a'.birth h₁' ≫ D.γa'.up h₁') := by
  subst h₁ h₂ h₁' h₂'
  exact eqUpToUnit_cup_cup
    (Q := D.bW.birth (t := t + e + f) rfl) (P := D.aW.birth (t := t + e + f) (by abel))
    (D.birth_up_a _ (by abel) _ _).symm (D.birth_up_b _ (by abel) _ _).symm
    (D.births _ _ _ _) (D.up_up _ _ _ _)

/-- **A cup past a cap.** -/
theorem cup_cap {t q' l l₀ p : G} (h₁ : q' = t + e) (h₂ : t = l + f) (h₃ : t = l₀ + f)
    (h₄ : p = t + e) :
    EqUpToUnit k ((D.a'.birth h₁ ≫ D.γa'.up h₁) ≫ D.γb'.down h₂ ≫ D.b'.death h₂)
      ((D.γb.down h₃ ≫ D.b.death h₃) ≫ D.a.birth h₄ ≫ D.γa.up h₄) := by
  subst h₁ h₄
  obtain rfl : l₀ = l := add_right_cancel (h₃.symm.trans h₂)
  subst h₂
  exact eqUpToUnit_cup_cap (P := D.aW.birth (t := l₀ + e) rfl)
    (Q := D.bW.death (s := l₀ + f + e) (by abel))
    (D.up_down_a _ _ (by abel) rfl) (D.birth_down_b _ _ _ _)
    (D.up_death _ _ _ _) (D.birth_death _ _ _ _)

/-- **A cap past a cup.** -/
theorem cap_cup {t p q p' q' : G} (h₁ : t = p + e) (h₂ : q = t + f) (h₁' : q' = t + f)
    (h₂' : t = p' + e) :
    EqUpToUnit k ((D.γa.down h₁ ≫ D.a.death h₁) ≫ D.b.birth h₂ ≫ D.γb.up h₂)
      ((D.b'.birth h₁' ≫ D.γb'.up h₁') ≫ D.γa'.down h₂' ≫ D.a'.death h₂') :=
  (D.swap.cup_cap h₁' h₂' h₁ h₂).symm

/-- **Two caps.** -/
theorem cap_cap {t p q p' q' : G} (h₁ : t = p' + e) (h₂ : t = q + f) (h₁' : t = q' + f)
    (h₂' : t = p + e) :
    EqUpToUnit k ((D.γa'.down h₁ ≫ D.a'.death h₁) ≫ D.γb.down h₂ ≫ D.b.death h₂)
      ((D.γb'.down h₁' ≫ D.b'.death h₁') ≫ D.γa.down h₂' ≫ D.a.death h₂') := by
  obtain rfl : q' = q := add_right_cancel (h₁'.symm.trans h₂)
  obtain rfl : p' = p := add_right_cancel (h₁.symm.trans h₂')
  subst h₂
  exact (eqUpToUnit_cap_cap
    (P := D.bW.death (t := q' - e) (s := p') (by rw [eq_sub_of_add_eq h₁.symm]; abel))
    (Q := D.aW.death (t := q' - e) (s := q') (by abel))
    (U := D.σa.down (s := q' - e) (by abel))
    (S := D.σb.down (s := q' - e) (by rw [eq_sub_of_add_eq h₁.symm]; abel))
    (D.down_death _ _ _ _).symm (D.swap.down_death _ _ _ _).symm
    (D.down_down _ _ _ _) (D.death_death _ _ _ _)).symm

end TwoTurns

end FoamCat
