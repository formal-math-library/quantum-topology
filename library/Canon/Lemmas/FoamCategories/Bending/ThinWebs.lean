/-
The thin webs of two neighbouring colours and the foams of their diagrams.
-/
import Canon.FoamCategories.Foamation
import Canon.KacMoody.Half
import Canon.Lemmas.Bicategory.PresentedSubst
import Canon.Lemmas.FoamCategories.FoamCalculus.Passing
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.AdjacentColours

/-!
# Thin webs of two colours

Fix sheets `L`, `R` and three uprights between them. A word in the colours `0` and `1` becomes
the ladder of rungs of label `1` between the first and second, or the second and third upright;
a diagram of Rouquier's category `B` becomes the foam of dots and seam crossings.

* `FoamCat.thinWord`: the ladder of a word; `FoamCat.wordAct_thinWord`: where it leads.
* `FoamCat.thinFoam`: the foam of a diagram; `FoamCat.thinFoam_whisk`: it commutes with writing
  words on both sides.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

/-- The change of the three uprights by a rung of colour `0` or `1`. -/
def colourShift : Fin 2 → ℤ × ℤ × ℤ
  | 0 => (1, -1, 0)
  | 1 => (0, 1, -1)

/-- The change of the three uprights by a word. -/
def wordShift (w : List (Fin 2)) : ℤ × ℤ × ℤ := (w.map colourShift).sum

/-- The empty word changes nothing. -/
@[simp]
theorem wordShift_nil : wordShift [] = 0 := rfl

/-- The change by a word with a letter in front. -/
@[simp]
theorem wordShift_cons (c : Fin 2) (w : List (Fin 2)) :
    wordShift (c :: w) = colourShift c + wordShift w := by
  simp [wordShift]

/-- The change by a concatenation. -/
theorem wordShift_append (u v : List (Fin 2)) :
    wordShift (u ++ v) = wordShift u + wordShift v := by
  simp [wordShift]

/-- A generator of `B` keeps the change. -/
theorem wordShift_cod (g : HalfGen (Fin 2)) : wordShift g.cod = wordShift g.dom := by
  rcases g with ⟨s, _ | t⟩
  · rfl
  · simp [HalfGen.cod, HalfGen.dom, add_comm]

variable (n : ℕ) (L R : List ℕ)

/-- A rung of colour `c` can stand on the uprights `s`. -/
def RungFits : Fin 2 → ℤ × ℤ × ℤ → Prop
  | 0, (p, q, _) => 0 ≤ p ∧ p + 1 ≤ n ∧ 1 ≤ q ∧ q ≤ n
  | 1, (_, q, r) => 0 ≤ q ∧ q + 1 ≤ n ∧ 1 ≤ r ∧ r ≤ n

/-- Every rung of the word can stand where the rungs below it lead. -/
def WordFits : List (Fin 2) → ℤ × ℤ × ℤ → Prop
  | [], _ => True
  | c :: w, s => WordFits w s ∧ RungFits n c (s + wordShift w)

/-- The empty word fits. -/
@[simp]
theorem wordFits_nil (s : ℤ × ℤ × ℤ) : WordFits n [] s :=
  trivial

/-- A concatenation fits when both parts fit. -/
theorem wordFits_append (v : List (Fin 2)) (s : ℤ × ℤ × ℤ) :
    ∀ u, WordFits n (u ++ v) s ↔ WordFits n v s ∧ WordFits n u (s + wordShift v)
  | [] => by simp
  | c :: u => by
    rw [List.cons_append, WordFits, WordFits, wordFits_append v s u, wordShift_append,
      add_comm (wordShift u), ← add_assoc, and_assoc]

/-- The rung of colour `c` on the uprights `s`; a web that fits nowhere if it cannot stand. -/
def thinRung : Fin 2 → ℤ × ℤ × ℤ → List WebStep
  | 0, (p, q, r) =>
    open Classical in
    if RungFits n 0 (p, q, r) then eRung L p.toNat (q.toNat - 1) 1 else [killStep]
  | 1, (p, q, r) =>
    open Classical in
    if RungFits n 1 (p, q, r) then eRung (L ++ [p.toNat]) q.toNat (r.toNat - 1) 1 else [killStep]

/-- The ladder of a word from the uprights `s`. -/
def thinWord : List (Fin 2) → ℤ × ℤ × ℤ → List WebStep
  | [], _ => []
  | c :: w, s => thinRung n L c (s + wordShift w) ++ thinWord w s

/-- The empty ladder. -/
@[simp]
theorem thinWord_nil (s : ℤ × ℤ × ℤ) : thinWord n L [] s = [] := rfl

/-- The ladder of a concatenation. -/
theorem thinWord_append (v : List (Fin 2)) (s : ℤ × ℤ × ℤ) :
    ∀ u, thinWord n L (u ++ v) s = thinWord n L u (s + wordShift v) ++ thinWord n L v s
  | [] => by simp
  | c :: u => by
    rw [List.cons_append, thinWord, thinWord, thinWord_append v s u, wordShift_append,
      add_comm (wordShift u), ← add_assoc, List.append_assoc]

/-- The labels of the uprights `s` between the sheets. -/
def thinLabels (s : ℤ × ℤ × ℤ) : Option (List ℕ) :=
  some (eraseZeros (L ++ [s.1.toNat, s.2.1.toNat, s.2.2.toNat] ++ R))

/-- The step that fits nowhere leads to the zero object. -/
theorem wordAct_killStep (o : Option (List ℕ)) : wordAct (webAct n) [killStep] o = none := by
  rcases o with _ | l
  · simp [killStep, wordAct, webAct]
  · cases l <;> simp [killStep, wordAct, webAct, WebStep.apply, WebStep.splitLabels]

variable {n L R}

/-- A rung of label `1` moves a strand of label `1` to the left. -/
theorem wordAct_rungOne (L : List ℕ) (a b : ℕ) (R : List ℕ) (ha : a + 1 ≤ n) :
    wordAct (webAct n) (eRung L a b 1) (some (eraseZeros (L ++ [a, b + 1] ++ R))) =
      some (eraseZeros (L ++ [a + 1, b] ++ R)) := by
  rw [eRung, wordAct_append, wordAct_splitWord' (L ++ [a]) 1 b R (by simp [Nat.add_comm 1 b]),
    List.append_assoc L, List.cons_append, List.nil_append,
    wordAct_mergeWord' L a 1 (b :: R) (by simp) ha]
  simp

/-- A rung that fits leads to the changed uprights. -/
theorem wordAct_thinRung {c : Fin 2} {s : ℤ × ℤ × ℤ} (h : RungFits n c s) :
    wordAct (webAct n) (thinRung n L c s) (thinLabels L R s) =
      thinLabels L R (s + colourShift c) := by
  obtain ⟨p, q, r⟩ := s
  match c, h with
  | 0, ⟨hp, hp', hq, hq'⟩ =>
    rw [thinRung, if_pos ⟨hp, hp', hq, hq'⟩]
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = b + 1 := ⟨(q - 1).toNat, by omega⟩
    have e := wordAct_rungOne (n := n) L a b (r.toNat :: R) (by omega)
    simpa [thinLabels, colourShift] using e
  | 1, ⟨hq, hq', hr, hr'⟩ =>
    rw [thinRung, if_pos ⟨hq, hq', hr, hr'⟩]
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    obtain ⟨c', rfl⟩ : ∃ c' : ℕ, r = c' + 1 := ⟨(r - 1).toNat, by omega⟩
    have e := wordAct_rungOne (n := n) (L ++ [p.toNat]) b c' R (by omega)
    simpa [thinLabels, colourShift] using e

/-- A ladder that fits leads to the changed uprights. -/
theorem wordAct_thinWord : ∀ {w : List (Fin 2)} {s : ℤ × ℤ × ℤ}, WordFits n w s →
    wordAct (webAct n) (thinWord n L w s) (thinLabels L R s) = thinLabels L R (s + wordShift w)
  | [], s, _ => by simp
  | c :: w, s, h => by
    rw [thinWord, wordAct_append, wordAct_thinWord h.1, wordAct_thinRung h.2, wordShift_cons,
      add_assoc, add_comm (wordShift w)]

/-- A ladder that does not fit leads to the zero object. -/
theorem wordAct_thinWord_of_not : ∀ {w : List (Fin 2)} {s : ℤ × ℤ × ℤ}, ¬ WordFits n w s →
    wordAct (webAct n) (thinWord n L w s) (thinLabels L R s) = none
  | [], s, h => absurd trivial h
  | c :: w, s, h => by
    rw [thinWord, wordAct_append]
    by_cases hw : WordFits n w s
    · rw [wordAct_thinWord hw]
      have hc' : ¬ RungFits n c (s + wordShift w) := fun hc => h ⟨hw, hc⟩
      generalize s + wordShift w = t at hc' ⊢
      obtain ⟨p, q, r⟩ := t
      match c, hc' with
      | 0, hc => rw [thinRung, if_neg hc]; exact wordAct_killStep n _
      | 1, hc => rw [thinRung, if_neg hc]; exact wordAct_killStep n _
    · rw [wordAct_thinWord_of_not hw, wordAct_webAct_none]

variable (k : Type u) [CommRing k] (L R)

/-- The foam of a generator of `B` on the uprights `s` below it. -/
def thinGenFoam : HalfGen (Fin 2) → ℤ × ℤ × ℤ → FoamCell k
  | (0, none), (p, q, r) => dotFoam k L p.toNat (q.toNat - 1) (r.toNat :: R)
  | (1, none), (p, q, r) => dotFoam k (L ++ [p.toNat]) q.toNat (r.toNat - 1) R
  | (0, some 0), (p, q, r) => crossSameFoam k L p.toNat (q.toNat - 2) (r.toNat :: R)
  | (1, some 1), (p, q, r) => crossSameFoam k (L ++ [p.toNat]) q.toNat (r.toNat - 2) R
  | (0, some 1), (p, q, r) => crossUpFoam k L p.toNat (q.toNat - 1) (r.toNat - 1) R
  | (1, some 0), (p, q, r) => crossDownFoam k L p.toNat (q.toNat - 1) (r.toNat - 1) R

variable (n)

/-- The foam of a diagram of `B` between ladders from the uprights `a` to the uprights `b`; a
layer is zero where the ladder below it does not fit. -/
def thinFoam (a b : ℤ × ℤ × ℤ) : PreCell k (Fin 2) (HalfGen (Fin 2)) →ₐ[k] FoamCell k :=
  FreeAlgebra.lift k fun l =>
    open Classical in
    if WordFits n (l.2.1.dom ++ l.2.2) a ∧ WordFits n (l.2.1.cod ++ l.2.2) a then
      whisk k (thinWord n L l.1 (b - wordShift l.1)) (thinWord n L l.2.2 a)
        (thinGenFoam L R k l.2.1 (a + wordShift l.2.2))
    else 0

open Classical in
/-- The foam of a layer. -/
theorem thinFoam_ι (a b : ℤ × ℤ × ℤ) (l : Layer (Fin 2) (HalfGen (Fin 2))) :
    thinFoam n L R k a b (FreeAlgebra.ι k l) =
      if WordFits n (l.2.1.dom ++ l.2.2) a ∧ WordFits n (l.2.1.cod ++ l.2.2) a then
        whisk k (thinWord n L l.1 (b - wordShift l.1)) (thinWord n L l.2.2 a)
          (thinGenFoam L R k l.2.1 (a + wordShift l.2.2))
      else 0 :=
  FreeAlgebra.lift_ι_apply _ l

/-- Writing words on both sides, of which the lower one fits, commutes with taking foams. -/
theorem thinFoam_whisk (a b : ℤ × ℤ × ℤ) (p q : List (Fin 2)) (hq : WordFits n q a)
    (m : PreCell k (Fin 2) (HalfGen (Fin 2))) :
    thinFoam n L R k a b (whisk k p q m) =
      whisk k (thinWord n L p (b - wordShift p)) (thinWord n L q a)
        (thinFoam n L R k (a + wordShift q) (b - wordShift p) m) := by
  classical
  have h : (thinFoam n L R k a b).comp (whisk k p q) =
      (whisk k (thinWord n L p (b - wordShift p)) (thinWord n L q a)).comp
        (thinFoam n L R k (a + wordShift q) (b - wordShift p)) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp only [Function.comp_apply, AlgHom.coe_comp, whisk_ι, thinFoam_ι, ← List.append_assoc,
      wordFits_append n q a, hq, true_and]
    split_ifs
    · rw [whisk_whisk, thinWord_append, thinWord_append, wordShift_append, wordShift_append]
      have e₁ : b - (wordShift p + wordShift l.1) + wordShift l.1 = b - wordShift p := by abel
      have e₂ : b - (wordShift p + wordShift l.1) = b - wordShift p - wordShift l.1 := by abel
      have e₃ : a + (wordShift l.2.2 + wordShift q) = a + wordShift q + wordShift l.2.2 := by
        abel
      rw [e₁, e₂, e₃]
    · exact (map_zero _).symm
  exact DFunLike.congr_fun h m

end FoamCat
