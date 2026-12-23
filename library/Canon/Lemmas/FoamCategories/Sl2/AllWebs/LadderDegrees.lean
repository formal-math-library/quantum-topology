/-
The degrees of ladder foams among all sl2 foams.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.TranslationDegrees
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.LadderCells
import Canon.Lemmas.FoamCategories.Sl2.Webs.MembraneDegrees

/-!
# The degrees of ladder foams among all foams

An elementary foam between ladders is a composite of elementary foams between the webs of the
ladders. The composite has the degree of the elementary foam, which is that of its membranes: the
rest of it are dots and repeated levels.

* `FoamCat.Sl2.AllWebs.degree_membrane`: the degree of a membrane, from the heights round it.
* `FoamCat.Sl2.AllWebs.degree_stepMembrane`: foams that change the labels between two rows.
* `FoamCat.Sl2.AllWebs.degree_exchange`: exchanges.
* `FoamCat.Sl2.AllWebs.pieceCell_mem_homogeneousPart`: all elementary foams between ladders.
* `FoamCat.Sl2.AllWebs.ladderCell_mem_homogeneousPart`: **all combinations of foams.**
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {m : ℕ} {ℓ : Labels m} {a b : Step m}

/-- The degree of a membrane labelled `1`, from the heights round its brick. -/
theorem degree_membrane (r' r : Row) (i : ℤ) {c : ℤ} (hc : c.natAbs = 1) (h : Level) :
    (Piece.membrane r' r i c).degree h =
      ((h i + r i + r' i - (h (i - 1) + r (i - 1))) % 2 +
        (h (i + 1) + r (i + 1) + r' (i + 1) - (h i + r i + r' i)) % 2 + r' (i + 1) % 2 +
        (h (i + 1) + r (i + 1) - h i) % 2 + (h i - h (i - 1)) % 2 + r (i - 1) % 2) / 2 - 1 := by
  have e : ∀ z : ℤ, (if Odd z then 1 else 0 : ℕ) = z % 2 := fun z => by
    split_ifs with hz
    · rw [Int.odd_iff.1 hz]; rfl
    · rw [Int.even_iff.1 (Int.not_odd_iff_even.1 hz)]; rfl
  rw [Piece.degree, if_pos hc, Finset.card_filter, Int.natCast_div, Nat.cast_sum]
  simp only [e]
  rw [Fin.sum_univ_six]
  simp [ring]
  omega

/-- The membrane of a foam that changes the labels between two rows has the degree of the foam. -/
theorem degree_stepMembrane {lo hi : List (Rung m)} {P : Sl2.Piece m lo hi} {p q : Rows m}
    (h : IsTwoRow P p q) (hP : P.IsFoam ℓ) (ha : ∀ r ∈ lo ++ hi, r.step.2 = a.2) {r' r : Row}
    (hr : ∀ i : ℤ, i ≠ (a.2 : ℕ) + 1 → r i = 0 ∧ r' i = 0)
    (he : (r ((a.2 : ℕ) + 1) + r' ((a.2 : ℕ) + 1)) % 2 = 0) :
    (stepMembrane r' r a).degree (labelLevel ℓ) = P.degree ℓ := by
  have h₁ := labelLevel_succ ℓ a.left
  have h₂ := labelLevel_succ ℓ a.right
  have h₃ := hr ((a.2 : ℕ) + 1 - 1) (by omega)
  have h₄ := hr ((a.2 : ℕ) + 1 + 1) (by omega)
  rw [h.degree_eq hP ha]
  simp only [Step.left, Step.right, Nat.cast_add, Nat.cast_one] at h₁ h₂ ⊢
  rw [degree_membrane _ _ _ (Int.units_natAbs a.1), h₃.1, h₄.1, h₄.2, add_sub_cancel_right]
  omega

/-! ### Exchanges -/

/-- The row of a rung labelled `1`. -/
theorem rungRow_single (a : Step m) (i : ℤ) :
    rungRow (.single a) i = if i = (a.2 : ℕ) + 1 then (a.1 : ℤ) else 0 := by
  simp [rungRow_apply, Rung.step, Rung.label]

/-- The sign of a step. -/
theorem sign_cases (a : Step m) : (a.1 : ℤ) = 1 ∨ (a.1 : ℤ) = -1 :=
  (Int.units_eq_one_or a.1).imp (congrArg Units.val) (congrArg Units.val)

/-- The degree of the first membrane of an exchange. -/
theorem degree_exchange_left (hab : (a.2 : ℕ) ≠ b.2) (h : Level) :
    (stepMembrane (rungRow (.single a)) (rungRow (.single b)) b.reverse).degree h =
      if (a.2 : ℕ) = b.2 + 1 then (h ((b.2 : ℕ) + 1 + 1) - h ((b.2 : ℕ) + 1)) % 2 else 0 := by
  have ha := sign_cases a
  have hb := sign_cases b
  rw [degree_membrane _ _ _ (Int.units_natAbs _)]
  simp only [rungRow_single, Step.reverse]
  generalize h ((b.2 : ℕ) + 1 + 1) = x
  generalize h ((b.2 : ℕ) + 1) = y
  generalize h ((b.2 : ℕ) + 1 - 1) = z
  split_ifs <;> omega

/-- The degree of the second membrane of an exchange. -/
theorem degree_exchange_right (hab : (a.2 : ℕ) ≠ b.2) (h : Level) :
    (stepMembrane (rungRow (.single a) + rungRow (.single b)) 0 a).degree h =
      if (b.2 : ℕ) = a.2 + 1 then (h ((a.2 : ℕ) + 1 + 1) - h ((a.2 : ℕ) + 1)) % 2 else 0 := by
  have ha := sign_cases a
  have hb := sign_cases b
  rw [degree_membrane _ _ _ (Int.units_natAbs _)]
  simp only [rungRow_single, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]
  generalize h ((a.2 : ℕ) + 1 + 1) = x
  generalize h ((a.2 : ℕ) + 1) = y
  generalize h ((a.2 : ℕ) + 1 - 1) = z
  split_ifs <;> omega

/-- The two membranes of an exchange have its degree: it is `1` if the rungs take from and bring to
the upright between them, whose label is then `1`. -/
theorem degree_exchange (h : (Sl2.Piece.exchange a b).IsFoam ℓ) :
    (stepMembrane (rungRow (.single a)) (rungRow (.single b)) b.reverse).degree (labelLevel ℓ) +
      (stepMembrane (rungRow (.single a) + rungRow (.single b)) 0 a).degree (labelLevel ℓ) =
        (Sl2.Piece.exchange a b).degree ℓ := by
  obtain ⟨ℓ₁, ℓ₂, h₁, h₂⟩ := exists_act_of_pair h.1
  obtain ⟨ℓ₃, -, h₃, -⟩ := exists_act_of_pair (h.2.1 ▸ h.1)
  have hab : (a.2 : ℕ) ≠ b.2 := fun e => h.2.2 (Fin.ext e)
  have ha := sign_cases a
  have hb := sign_cases b
  have key (i : ℤ) := And.intro (And.intro (labelLevel_succ_le ℓ i) (labelLevel_succ_le ℓ₁ i))
    (And.intro (labelLevel_succ_le ℓ₂ i) (labelLevel_succ_le ℓ₃ i))
  simp only [labelLevel_act h₂, labelLevel_act h₁, labelLevel_act h₃, rungRow_single] at key
  rw [degree_exchange_left hab, degree_exchange_right hab, Sl2.Piece.degree]
  simp only [Units.ext_iff]
  by_cases h₄ : (a.2 : ℕ) = b.2 + 1
  · have := key ((b.2 : ℕ) + 1)
    generalize labelLevel ℓ ((b.2 : ℕ) + 1 + 1) = x at *
    generalize labelLevel ℓ ((b.2 : ℕ) + 1) = y at *
    simp (disch := omega) only [if_true, if_pos, if_neg] at this ⊢
    split_ifs <;> omega
  by_cases h₅ : (b.2 : ℕ) = a.2 + 1
  · have := key ((a.2 : ℕ) + 1)
    generalize labelLevel ℓ ((a.2 : ℕ) + 1 + 1) = x at *
    generalize labelLevel ℓ ((a.2 : ℕ) + 1) = y at *
    simp (disch := omega) only [if_true, if_pos, if_neg] at this ⊢
    split_ifs <;> omega
  simp [h₄, h₅]

/-! ### All foams -/

/-- The foam of an elementary foam between ladders has its degree. -/
theorem pieceCell_mem_homogeneousPart (g : Sl2.Gen m) (k : Type) [CommRing k] :
    pieceCell g k ∈ PreCell.homogeneousPart k Gen.degree g.degree := by
  obtain ⟨⟨ℓ, s, t, P⟩, hP⟩ := g
  have cell {u s t : List Row} {p : Piece s t} {d : ℤ} (h : p.degree (labelLevel ℓ) = d) :
      foamCell (some (labelLevel ℓ)) u p [] k ∈ PreCell.homogeneousPart k Gen.degree d :=
    foamCell_mem_homogeneousPart fun l hl => by rw [← Option.some.inj hl, h]
  have flat {u s t v : List Row} {p : Piece s t} (h : ∀ l, p.degree l = 0) :
      foamCell (some (labelLevel ℓ)) u p v k ∈ PreCell.homogeneousPart k Gen.degree 0 :=
    foamCell_mem_homogeneousPart fun l _ => h l
  change pieceFoam (some (labelLevel ℓ)) k P ∈ PreCell.homogeneousPart k Gen.degree (P.degree ℓ)
  cases P with
  | param => exact cell rfl
  | dot j => exact cell rfl
  | rungDot a => exact cell rfl
  | create a =>
    exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (flat fun _ => rfl) (flat fun _ => rfl)) (cell <| degree_stepMembrane (.create a) hP
        (by simp [Rung.step, Step.reverse]) (by simp) (by simp))) (by simp)
  | annihilate a =>
    exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (cell <| degree_stepMembrane (.annihilate a) hP (by simp [Rung.step, Step.reverse])
        (by simp +contextual [rungRow_single, Step.reverse])
        (by simp [rungRow_single, Step.reverse])) (flat fun _ => rfl)) (flat fun _ => rfl))
        (by simp)
  | split a =>
    exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (flat fun _ => rfl)
      (cell <| degree_stepMembrane (.split a) hP (by simp [Rung.step])
        (by simp +contextual [rungRow_apply, Rung.step])
        (by simp [rungRow_apply, Rung.step, Rung.label]))) (by simp)
  | merge a =>
    exact neg_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (cell <| degree_stepMembrane (.merge a) hP (by simp [Rung.step, Step.reverse])
        (by simp +contextual [rungRow_single, Step.reverse])
        (by simp [rungRow_single, Step.reverse, ← two_mul])) (flat fun _ => rfl)) (by simp))
  | exchange a b =>
    exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (cell rfl) (cell rfl))
      (degree_exchange hP)

/-- **Foams between ladders keep their degree** as foams between webs. -/
theorem ladderCell_mem_homogeneousPart {k : Type} [CommRing k] {c : Sl2.Cell m k} {n : ℤ}
    (hc : c ∈ PreCell.homogeneousPart k Sl2.Gen.degree n) :
    ladderCell k c ∈ PreCell.homogeneousPart k Gen.degree n :=
  cellTranslate_mem_homogeneousPart (fun g _ => pieceCell_mem_homogeneousPart g k) none hc

end FoamCat.Sl2.AllWebs
