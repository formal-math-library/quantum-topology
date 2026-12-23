/-
Invariance of the sums at the top of a braid word under Markov moves.
-/
import Canon.Lemmas.Braid.LabelledMarkov
import Canon.Lemmas.Lescop.ArcSum
import Canon.Lemmas.Lescop.ClosureColouring
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The sums at the top under Markov moves

A row vector on the gaps passes a letter by a change of its entry at the gap of the letter, so
the gap matrices satisfy the relations of the braid group.  A new last strand with the colour of
the strand before it keeps the sum at the last strand, and moving the cut multiplies it by the
quotient of the two numbers `x - x⁻¹`.  So that quotient is an invariant of labelled Markov
equivalence.

## Main results

* `Lescop.topSum_congr`: the sum depends on the braid only.
* `Lescop.topSum_stabilisation`: a stabilisation keeps it.
* `Lescop.topRatio_eq_of_lMarkovEquiv`: the invariance of the quotient.
-/

noncomputable section

namespace Lescop

open Matrix Finset Braid

variable {n : ℕ} {K : Type*} [Field K]

/-- The new entry of a row vector at the gap of a letter. -/
def passGap (b : Bool) (l r : Kˣ) (x y z : K) : K :=
  bif b then (l : K)⁻¹ * x - (l : K)⁻¹ * (r : K)⁻¹ * y + (r : K)⁻¹ * z
  else (l : K) * x - (l : K) * r * y + r * z

/-- A row vector passes the matrix of a letter by a change at the gap of the letter. -/
theorem vecMul_gapLetter (v : Fin (n + 2) → K) (a : Fin (n + 1 - 1) × Bool)
    (T : Fin (n + 1) → Kˣ) :
    v ᵥ* gapLetter a T = Function.update v (midGap a.1)
      (passGap a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) (v (cornerGap a.1 3))
        (v (midGap a.1)) (v (cornerGap a.1 1))) := by
  ext c
  rcases eq_or_ne c (midGap a.1) with rfl | hc
  · rw [Function.update_self, vecMul, dotProduct]
    simp only [gapLetter, updateCol_self, gapColumn, mul_add, sum_add_distrib, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
    obtain ⟨i, b⟩ := a
    have := (T (Burau.lo i)).ne_zero
    have := (T (Burau.hi i)).ne_zero
    cases b <;> simp [passGap, aboveUnit, cornerWeight, Units.val_inv_eq_inv_val,
      show (3 : ZMod 4) ≠ 0 from by decide, show (3 : ZMod 4) ≠ 1 from by decide,
      show (3 : ZMod 4) ≠ 2 from by decide, show (1 : ZMod 4) ≠ 0 from by decide] <;>
      field_simp <;> ring
  · simp [Function.update_of_ne hc, vecMul, dotProduct, gapLetter, updateCol_ne hc, one_apply]

/-- A matrix is known by its action on row vectors. -/
theorem eq_of_forall_vecMul {m : ℕ} {M M' : Matrix (Fin m) (Fin m) K}
    (h : ∀ v, v ᵥ* M = v ᵥ* M') : M = M' :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single i 1)) j

/-- A word acts on the colours, the products above and the gap matrices at once. -/
def wordAct (w : List (Fin (n + 1 - 1) × Bool))
    (x : (Fin (n + 1) → Kˣ) × Kˣ × Matrix (Fin (n + 2)) (Fin (n + 2)) K) :
    (Fin (n + 1) → Kˣ) × Kˣ × Matrix (Fin (n + 2)) (Fin (n + 2)) K :=
  (coloursAfter w x.1, x.2.1 * aboveProd w x.1, gapMatrix w x.1 * x.2.2)

/-- The action of a concatenation. -/
theorem wordAct_append (u v : List (Fin (n + 1 - 1) × Bool))
    (x : (Fin (n + 1) → Kˣ) × Kˣ × Matrix (Fin (n + 2)) (Fin (n + 2)) K) :
    wordAct (u ++ v) x = wordAct v (wordAct u x) := by
  simp only [wordAct]
  rw [coloursAfter_append, aboveProd_append, gapMatrix_append]
  simp only [mul_assoc]

/-- Opposite letters cancel. -/
theorem wordAct_cancel (i : Fin (n + 1 - 1)) (b : Bool)
    (x : (Fin (n + 1) → Kˣ) × Kˣ × Matrix (Fin (n + 2)) (Fin (n + 2)) K) :
    wordAct [(i, b), (i, !b)] x = x := by
  obtain ⟨T, s, M⟩ := x
  have hl : Burau.hi i ≠ Burau.lo i := (Burau.lo_ne_hi i).symm
  have hT : coloursAfter [(i, b), (i, !b)] T = T := by
    funext q
    simp [coloursAfter, coloursBelow]
  have hA : aboveProd [(i, b), (i, !b)] T = 1 := by
    cases b <;> simp [aboveProd, aboveUnit, coloursBelow]
  have hG : gapMatrix [(i, b), (i, !b)] T = 1 := eq_of_forall_vecMul fun v => by
    obtain ⟨-, v3, v1⟩ := cornerGap_val i
    have h3 : cornerGap i 3 ≠ midGap i := by simp [Fin.ext_iff, midGap, v3]
    have h1 : cornerGap i 1 ≠ midGap i := by simp [Fin.ext_iff, midGap, v1]
    simp only [gapMatrix, Matrix.one_mul, ← vecMul_vecMul, vecMul_gapLetter, vecMul_one,
      Function.update_idem]
    funext c
    rcases eq_or_ne c (midGap i) with rfl | hc
    · have := (T (Burau.lo i)).ne_zero
      have := (T (Burau.hi i)).ne_zero
      cases b <;> simp [passGap, coloursBelow, Function.update_of_ne, h3, h1] <;>
        field_simp <;> ring
    · simp [Function.update_of_ne hc]
  simp [wordAct, hT, hA, hG]

/-- Distant letters commute. -/
theorem wordAct_comm {i j : Fin (n + 1 - 1)} (h : i.val + 2 ≤ j.val)
    (x : (Fin (n + 1) → Kˣ) × Kˣ × Matrix (Fin (n + 2)) (Fin (n + 2)) K) :
    wordAct [(i, true), (j, true)] x = wordAct [(j, true), (i, true)] x := by
  obtain ⟨T, s, M⟩ := x
  have e : ∀ p, (p = Burau.lo i ∨ p = Burau.hi i) →
      Equiv.swap (Burau.lo j) (Burau.hi j) p = p := fun p hp => by
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> rcases hp with rfl | rfl <;>
      simp [Fin.ext_iff, Burau.lo, Burau.hi] <;> omega
  have e' : ∀ p, (p = Burau.lo j ∨ p = Burau.hi j) →
      Equiv.swap (Burau.lo i) (Burau.hi i) p = p := fun p hp => by
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> rcases hp with rfl | rfl <;>
      simp [Fin.ext_iff, Burau.lo, Burau.hi] <;> omega
  have hT : coloursAfter [(i, true), (j, true)] T = coloursAfter [(j, true), (i, true)] T := by
    funext q
    simp only [coloursAfter, coloursBelow, Function.comp_apply]
    congr 1
    rcases eq_or_ne q (Burau.lo i) with rfl | h1
    · rw [e _ (Or.inl rfl), Equiv.swap_apply_left, e _ (Or.inr rfl)]
    rcases eq_or_ne q (Burau.hi i) with rfl | h2
    · rw [e _ (Or.inr rfl), Equiv.swap_apply_right, e _ (Or.inl rfl)]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rcases eq_or_ne q (Burau.lo j) with rfl | h3
    · rw [Equiv.swap_apply_left, e' _ (Or.inr rfl)]
    rcases eq_or_ne q (Burau.hi j) with rfl | h4
    · rw [Equiv.swap_apply_right, e' _ (Or.inl rfl)]
    rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hA : aboveProd [(i, true), (j, true)] T = aboveProd [(j, true), (i, true)] T := by
    simp [aboveProd, aboveUnit, coloursBelow, e, e', mul_comm]
  have hG : gapMatrix [(i, true), (j, true)] T = gapMatrix [(j, true), (i, true)] T :=
    eq_of_forall_vecMul fun v => by
      obtain ⟨-, i3, i1⟩ := cornerGap_val i
      obtain ⟨-, j3, j1⟩ := cornerGap_val j
      have hij : midGap i ≠ midGap j := by simp [Fin.ext_iff, midGap]; omega
      have a3 : cornerGap i 3 ≠ midGap j := by simp [Fin.ext_iff, midGap, i3]; omega
      have a1 : cornerGap i 1 ≠ midGap j := by simp [Fin.ext_iff, midGap, i1]; omega
      have b3 : cornerGap j 3 ≠ midGap i := by simp [Fin.ext_iff, midGap, j3]; omega
      have b1 : cornerGap j 1 ≠ midGap i := by simp [Fin.ext_iff, midGap, j1]; omega
      simp only [gapMatrix, Matrix.one_mul, ← vecMul_vecMul, vecMul_gapLetter, coloursBelow,
        Function.comp_apply, e _ (Or.inl rfl), e _ (Or.inr rfl), e' _ (Or.inl rfl),
        e' _ (Or.inr rfl), Function.update_of_ne a3, Function.update_of_ne a1,
        Function.update_of_ne b3, Function.update_of_ne b1, Function.update_of_ne hij,
        Function.update_of_ne hij.symm]
      exact Function.update_comm hij.symm _ _ _
  simp [wordAct, hT, hA, hG]

/-- The braid relation. -/
theorem wordAct_braid {i j : Fin (n + 1 - 1)} (h : i.val + 1 = j.val)
    (x : (Fin (n + 1) → Kˣ) × Kˣ × Matrix (Fin (n + 2)) (Fin (n + 2)) K) :
    wordAct [(i, true), (j, true), (i, true)] x =
      wordAct [(j, true), (i, true), (j, true)] x := by
  obtain ⟨T, s, M⟩ := x
  have hj : Burau.lo j = Burau.hi i := by simp [Fin.ext_iff, Burau.lo, Burau.hi]; omega
  have h1 : Burau.lo i ≠ Burau.hi i := Burau.lo_ne_hi i
  have h2 : Burau.hi i ≠ Burau.hi j := hj ▸ Burau.lo_ne_hi j
  have h3 : Burau.lo i ≠ Burau.hi j := by simp [Fin.ext_iff, Burau.lo, Burau.hi]; omega
  have hT : coloursAfter [(i, true), (j, true), (i, true)] T =
      coloursAfter [(j, true), (i, true), (j, true)] T := by
    funext q
    simp only [coloursAfter, coloursBelow, Function.comp_apply, hj]
    congr 1
    rcases eq_or_ne q (Burau.lo i) with rfl | ha
    · simp [Equiv.swap_apply_def, h1, h2.symm, h3, h3.symm]
    rcases eq_or_ne q (Burau.hi i) with rfl | hb
    · simp [Equiv.swap_apply_def, h1, h2.symm, h3, h3.symm]
    rcases eq_or_ne q (Burau.hi j) with rfl | hc
    · simp [Equiv.swap_apply_def, h1, h2.symm, h3, h3.symm]
    simp [Equiv.swap_apply_def, ha, hb, hc]
  have hA : aboveProd [(i, true), (j, true), (i, true)] T =
      aboveProd [(j, true), (i, true), (j, true)] T := by
    simp [aboveProd, aboveUnit, coloursBelow, hj, Equiv.swap_apply_def, h1, h2.symm,
      h3, h3.symm, mul_comm, mul_left_comm]
  have hG : gapMatrix [(i, true), (j, true), (i, true)] T =
      gapMatrix [(j, true), (i, true), (j, true)] T :=
    eq_of_forall_vecMul fun v => by
      obtain ⟨-, i3, i1⟩ := cornerGap_val i
      obtain ⟨-, j3, j1⟩ := cornerGap_val j
      have hij : midGap i ≠ midGap j := by simp [Fin.ext_iff, midGap]; omega
      have e1 : cornerGap i 1 = midGap j := by simp [Fin.ext_iff, midGap, i1]; omega
      have e3 : cornerGap j 3 = midGap i := by simp [Fin.ext_iff, midGap, j3]; omega
      have a3 : cornerGap i 3 ≠ midGap i := by simp [Fin.ext_iff, midGap, i3]
      have a3' : cornerGap i 3 ≠ midGap j := by simp [Fin.ext_iff, midGap, i3]; omega
      have b1 : cornerGap j 1 ≠ midGap j := by simp [Fin.ext_iff, midGap, j1]
      have b1' : cornerGap j 1 ≠ midGap i := by simp [Fin.ext_iff, midGap, j1]; omega
      simp only [gapMatrix, Matrix.one_mul, ← vecMul_vecMul, vecMul_gapLetter, coloursBelow,
        Function.comp_apply, hj, e1, e3]
      funext c
      have := (T (Burau.lo i)).ne_zero
      have := (T (Burau.hi i)).ne_zero
      have := (T (Burau.hi j)).ne_zero
      rcases eq_or_ne c (midGap i) with rfl | hci
      · simp [passGap, Equiv.swap_apply_def, h1, h2.symm, h3, h3.symm, hij,
          hij.symm, a3, a3', b1, b1']
        field_simp
        ring
      rcases eq_or_ne c (midGap j) with rfl | hcj
      · simp [passGap, Equiv.swap_apply_def, h1, h2.symm, h3, h3.symm, hij,
          hij.symm, a3, a3', b1, b1']
        field_simp
        ring
      simp [hci, hcj]
  simp [wordAct, hT, hA, hG]

/-- **Words of one braid act in the same way.** -/
theorem wordAct_congr {w w' : List (Fin (n + 1 - 1) × Bool)}
    (h : BraidGroup.mk (n + 1) (FreeGroup.mk w) = BraidGroup.mk (n + 1) (FreeGroup.mk w'))
    (x : (Fin (n + 1) → Kˣ) × Kˣ × Matrix (Fin (n + 2)) (Fin (n + 2)) K) :
    wordAct w x = wordAct w' x := by
  let act : Fin (n + 1 - 1) → (Equiv.Perm ((Fin (n + 1) → Kˣ) × Kˣ ×
      Matrix (Fin (n + 2)) (Fin (n + 2)) K))ᵐᵒᵖ := fun i => MulOpposite.op
    { toFun := wordAct [(i, true)]
      invFun := wordAct [(i, false)]
      left_inv := fun y => (wordAct_append _ _ y).symm.trans (wordAct_cancel i true y)
      right_inv := fun y => (wordAct_append _ _ y).symm.trans (wordAct_cancel i false y) }
  have hlift : ∀ (u : List (Fin (n + 1 - 1) × Bool)) (y), (FreeGroup.lift act
      (FreeGroup.mk u)).unop y = wordAct u y := by
    intro u
    induction u with
    | nil =>
      intro y
      rw [← FreeGroup.one_eq_mk, map_one]
      simp [wordAct, coloursAfter, aboveProd, gapMatrix]
    | cons a u ih =>
      intro y
      rw [show a :: u = [a] ++ u from rfl, ← FreeGroup.mul_mk, map_mul, MulOpposite.unop_mul,
        Equiv.Perm.mul_apply, ih, wordAct_append]
      congr 1
      obtain ⟨i, _ | _⟩ := a <;> simp [act]
  have hrel : ∀ r ∈ artinRelators (n + 1), FreeGroup.lift act r = 1 := by
    rintro r (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩) <;>
      rw [map_mul, map_inv, mul_inv_eq_one] <;>
      refine MulOpposite.unop_injective (Equiv.ext fun y => ?_)
    · simp only [FreeGroup.of, FreeGroup.mul_mk, hlift, List.cons_append, List.nil_append]
      exact wordAct_comm hij y
    · simp only [FreeGroup.of, FreeGroup.mul_mk, hlift, List.cons_append, List.nil_append]
      exact wordAct_braid hij y
  rw [← hlift w x, ← hlift w' x]
  exact congrArg (fun g : BraidGroup (n + 1) => ((PresentedGroup.toGroup hrel) g).unop x) h

/-- **The sums at the top depend on the braid only.** -/
theorem topSum_congr {w w' : List (Fin (n + 1 - 1) × Bool)}
    (h : BraidGroup.mk (n + 1) (FreeGroup.mk w) = BraidGroup.mk (n + 1) (FreeGroup.mk w'))
    (T : Fin (n + 1) → Kˣ) (p : Fin (n + 1)) : topSum w T p = topSum w' T p := by
  have h' := wordAct_congr h ((T, 1, 1) :
    (Fin (n + 1) → Kˣ) × Kˣ × Matrix (Fin (n + 2)) (Fin (n + 2)) K)
  simp only [wordAct, one_mul, Matrix.mul_one, Prod.mk.injEq] at h'
  rw [topSum_eq_det, topSum_eq_det, h'.2.1, h'.2.2]

/-- A word read on one more strand. -/
theorem vecMul_gapMatrix_include : ∀ (w : List (Fin (n + 1 - 1) × Bool))
    (T : Fin (n + 2) → Kˣ) (v : Fin (n + 3) → K),
    v ᵥ* gapMatrix (w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)), x.2)) T =
      Fin.snoc ((v ∘ Fin.castSucc) ᵥ* gapMatrix w (T ∘ Fin.castSucc)) (v (Fin.last (n + 2)))
  | [], T, v => by
    simp only [List.map_nil, gapMatrix, vecMul_one]
    exact (Fin.snoc_init_self v).symm
  | a :: w, T, v => by
    obtain ⟨i, b⟩ := a
    set i' : Fin (n + 1 + 1 - 1) := ⟨i.val, by omega⟩
    have hT : coloursBelow (i', b) T ∘ Fin.castSucc = coloursBelow (i, b) (T ∘ Fin.castSucc) := by
      funext q
      simp only [coloursBelow, Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all [Fin.ext_iff, Burau.lo, Burau.hi, i']
    rw [List.map_cons, gapMatrix, gapMatrix, ← vecMul_vecMul, vecMul_gapMatrix_include w,
      ← vecMul_vecMul, hT, vecMul_gapLetter, vecMul_gapLetter]
    obtain ⟨-, i3, i1⟩ := cornerGap_val i
    obtain ⟨-, j3, j1⟩ := cornerGap_val i'
    have hm : midGap i' = (midGap i).castSucc := Fin.ext rfl
    have h3 : cornerGap i' 3 = (cornerGap i 3).castSucc := Fin.ext (by simp [i3, j3, i'])
    have h1 : cornerGap i' 1 = (cornerGap i 1).castSucc := Fin.ext (by simp [i1, j1, i'])
    have hlo : Burau.lo i' = (Burau.lo i).castSucc := Fin.ext rfl
    have hhi : Burau.hi i' = (Burau.hi i).castSucc := Fin.ext rfl
    dsimp only
    rw [hm, h3, h1, hlo, hhi, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      Fin.snoc_update]
    rfl

/-- The products above a word read on one more strand. -/
theorem aboveProd_include : ∀ (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 2) → Kˣ),
    aboveProd (w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)), x.2)) T =
      aboveProd w (T ∘ Fin.castSucc)
  | [], _ => rfl
  | a :: w, T => by
    obtain ⟨i, b⟩ := a
    rw [List.map_cons, aboveProd, aboveProd, aboveProd_include w]
    congr 2
    funext q
    simp only [coloursBelow, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff, Burau.lo, Burau.hi]

/-- **A stabilisation keeps the sum at the last strand.** -/
theorem topSum_stabilisation (w : List (Fin (n + 1 - 1) × Bool)) (e : Bool)
    (T : Fin (n + 2) → Kˣ) (hT : T (Fin.last (n + 1)) = T (Fin.last n).castSucc) :
    topSum (((⟨n, by omega⟩ : Fin (n + 1 + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)), x.2)) T (Fin.last (n + 1)) =
      topSum w (T ∘ Fin.castSucc) (Fin.last n) := by
  set i₀ : Fin (n + 1 + 1 - 1) := ⟨n, by omega⟩
  set G := gapMatrix w (T ∘ Fin.castSucc) with hG
  set a := (Fin.last n).castSucc.castSucc with ha
  set u : Kˣ := aboveUnit e (T (Burau.lo i₀)) (T (Burau.hi i₀)) with hu
  have hlo : Burau.lo i₀ = (Fin.last n).castSucc := Fin.ext rfl
  have hhi : Burau.hi i₀ = Fin.last (n + 1) := Fin.ext rfl
  have hbelow : coloursBelow (i₀, e) T = T := by
    funext q
    simp only [coloursBelow, Function.comp_apply, Equiv.swap_apply_def, hlo, hhi]
    split_ifs with h1 h2
    · rw [h1, hT]
    · rw [h2, hT]
    · rfl
  obtain ⟨-, v3, v1⟩ := cornerGap_val i₀
  have hm : midGap i₀ = (Fin.last (n + 1)).castSucc := Fin.ext rfl
  have h3 : cornerGap i₀ 3 = a := Fin.ext (by simp [v3, i₀, ha])
  have h1 : cornerGap i₀ 1 = Fin.last (n + 2) := Fin.ext (by simp [v1, i₀])
  set N := gapMatrix (((i₀, e) :: w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)),
    x.2))) T with hN
  -- the matrix of the new word in terms of the old one
  have hrow : ∀ g c : Fin (n + 2), N g.castSucc c.castSucc =
      if c = Fin.last (n + 1) then
        -(u : K)⁻¹ ^ 2 * G g c + (u : K)⁻¹ * G g (Fin.last n).castSucc
      else G g c := fun g c => by
    have h := congrFun (congrArg (fun z => (z : Fin (n + 3) → K))
      (show Pi.single g.castSucc (1 : K) ᵥ* N = _ from by
        rw [hN, gapMatrix, ← vecMul_vecMul, hbelow, vecMul_gapMatrix_include,
          vecMul_gapLetter])) c.castSucc
    rw [single_one_vecMul] at h
    have hs : (Pi.single g.castSucc (1 : K) : Fin (n + 3) → K) ∘ Fin.castSucc = Pi.single g 1 := by
      funext q
      simp [Pi.single_apply]
    simp only [hs, single_one_vecMul, ← hG, hm, h3, h1] at h
    change N g.castSucc c.castSucc = _ at h
    rw [h, Function.update_apply]
    simp only [Fin.castSucc_inj]
    split_ifs with hc
    · subst hc
      have := (T (Fin.last (n + 1))).ne_zero
      simp [ha, hu, passGap, aboveUnit, hlo, hhi, ← hT, (Fin.castSucc_lt_last g).ne', Matrix.row]
      cases e <;> simp [pow_two] <;> field_simp <;> ring
    · rw [Fin.snoc_castSucc]
      rfl
  have hout : ∀ g c, c = 0 ∨ c = Fin.last (n + 1) → G g c = if g = c then 1 else 0 :=
    gapMatrix_outer w _
  set X := withColumns (G - 1) (Pi.single (Fin.last (n + 1)) 1) (0 : Fin (n + 2) → K) with hX
  -- the last column may be removed
  have hdet : (withColumns (N - 1) (Pi.single (Fin.last (n + 1)).castSucc 1)
      (Pi.single (Fin.last (n + 1)).succ 1)).det =
      (X.updateCol (Fin.last (n + 1)) ((-(u : K)⁻¹ ^ 2 - 1) • Pi.single (Fin.last (n + 1)) 1 +
        ((u : K)⁻¹ • (fun g => (G - 1) g (Fin.last n).castSucc) +
          (u : K)⁻¹ • Pi.single (Fin.last n).castSucc 1))).det := by
    rw [det_succ_column _ (Fin.last (n + 2)), Finset.sum_eq_single (Fin.last (n + 2))]
    · rw [withColumns_last, Fin.succ_last, Pi.single_eq_same, mul_one, Fin.succAbove_last,
        Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      congr 1
      ext g c
      rw [submatrix_apply]
      rcases eq_or_ne c 0 with rfl | hc0
      · rw [Fin.castSucc_zero, withColumns_zero, updateCol_ne last_ne_zero'.symm, hX,
          withColumns_zero]
        simp [Pi.single_apply]
      rw [withColumns_of_ne _ _ _ (by simpa using hc0) (Fin.castSucc_ne_last c),
        Matrix.sub_apply, hrow, one_apply]
      rcases eq_or_ne c (Fin.last (n + 1)) with rfl | hcl
      · rw [updateCol_self, if_pos rfl, hout g _ (Or.inr rfl)]
        simp [Pi.single_apply, one_apply, mul_sub]
        split_ifs <;> ring
      · rw [updateCol_ne hcl, if_neg hcl, hX, withColumns_of_ne _ _ _ hc0 hcl, Matrix.sub_apply,
          one_apply]
        simp
    · intro g _ hg
      rw [withColumns_last, Fin.succ_last, Pi.single_eq_of_ne hg, mul_zero, zero_mul]
    · simp
  -- the equal and the vanishing columns
  have hz1 : (X.updateCol (Fin.last (n + 1)) (Pi.single (Fin.last (n + 1)) 1)).det = 0 :=
    det_zero_of_column_eq last_ne_zero'.symm fun g => by
      rw [updateCol_ne last_ne_zero'.symm, updateCol_self, hX, withColumns_zero]
  have hz2 : (X.updateCol (Fin.last (n + 1))
      fun g => (G - 1) g (Fin.last n).castSucc).det = 0 := by
    by_cases h0 : ((Fin.last n).castSucc : Fin (n + 2)) = 0
    · refine det_eq_zero_of_column_eq_zero (Fin.last (n + 1)) fun g => ?_
      rw [updateCol_self, h0, Matrix.sub_apply, hout g 0 (Or.inl rfl), one_apply, sub_self]
    · have hne := Fin.castSucc_ne_last (Fin.last n)
      refine det_zero_of_column_eq hne fun g => ?_
      rw [updateCol_ne hne, updateCol_self, hX, withColumns_of_ne _ _ _ h0 hne]
  have hswap : (X.updateCol (Fin.last (n + 1)) (Pi.single (Fin.last n).castSucc 1)).det =
      -(withColumns (G - 1) (Pi.single (Fin.last n).castSucc 1)
        (Pi.single (Fin.last n).succ 1)).det := by
    have hperm := det_permute' (Equiv.swap (0 : Fin (n + 2)) (Fin.last (n + 1)))
      (withColumns (G - 1) (Pi.single (Fin.last n).castSucc 1) (Pi.single (Fin.last n).succ 1))
    rw [Equiv.Perm.sign_swap last_ne_zero'.symm] at hperm
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hperm
    rw [← hperm]
    congr 1
    ext g c
    rw [submatrix_apply, id]
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [Equiv.swap_apply_left, withColumns_last, updateCol_ne last_ne_zero'.symm, hX,
        withColumns_zero, Fin.succ_last]
    rcases eq_or_ne c (Fin.last (n + 1)) with rfl | hcl
    · rw [Equiv.swap_apply_right, withColumns_zero, updateCol_self]
    rw [Equiv.swap_apply_of_ne_of_ne hc0 hcl, updateCol_ne hcl, hX,
      withColumns_of_ne _ _ _ hc0 hcl, withColumns_of_ne _ _ _ hc0 hcl]
  rw [det_updateCol_add, det_updateCol_add, det_updateCol_smul, det_updateCol_smul,
    det_updateCol_smul, hz1, hz2, hswap] at hdet
  rw [topSum_eq_det, topSum_eq_det, ← hN, hdet, ← hG, aboveProd, hbelow, aboveProd_include,
    Units.val_mul, ← hu, pow_succ]
  have := u.ne_zero
  field_simp
  ring

variable {ι : Type*}

/-- The sum at the last strand over `x - x⁻¹` for its variable `x`, the variables of the strands
those of their labels. -/
def topRatio (φ : ι → Kˣ) : ((n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) → K
  | ⟨0, _, _⟩ => 0
  | ⟨n + 1, w, lab⟩ => topSum w (φ ∘ lab) (Fin.last n) /
      ((φ (lab (Fin.last n)) : K) - (φ (lab (Fin.last n)) : K)⁻¹)

/-- Labels that are constant along the strands colour them. -/
theorem coloursAfter_comp_of_forall {R : Type*} [CommRing R] (φ : ι → Rˣ)
    {w : List (Fin (n + 1 - 1) × Bool)} {lab : Fin (n + 1) → ι}
    (h : ∀ k, lab (strandPerm w k) = lab k) : coloursAfter w (φ ∘ lab) = φ ∘ lab := by
  funext q
  rw [coloursAfter_eq]
  exact congrArg φ (by simpa using (h ((strandPerm w)⁻¹ q)).symm)

/-- **The quotient is an invariant of labelled Markov equivalence.** -/
theorem topRatio_eq_of_lMarkovEquiv (φ : ι → Kˣ) (hφ : ∀ c, (φ c : K) - (φ c : K)⁻¹ ≠ 0)
    {m m' : ℕ} (w : List (Fin (m - 1) × Bool)) (w' : List (Fin (m' - 1) × Bool))
    (lab : Fin m → ι) (lab' : Fin m' → ι) (hlab : ∀ k, lab (strandPerm w k) = lab k)
    (h : LMarkovEquiv (⟨m, BraidGroup.mk m (FreeGroup.mk w), lab⟩ :
        (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨m', BraidGroup.mk m' (FreeGroup.mk w'), lab'⟩) :
    topRatio φ ⟨m, w, lab⟩ = topRatio φ ⟨m', w', lab'⟩ := by
  refine rel_of_lMarkovEquiv (R := fun x y => topRatio φ x = topRatio φ y)
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ ?_ ?_ ?_ w w' lab lab' hlab h
  · rintro (_ | n) u u' L hL hmk
    · rfl
    · simp only [topRatio]
      rw [topSum_congr hmk]
  · rintro (_ | n) u v L L' hL hL'
    · rfl
    · simp only [topRatio]
      have hT := coloursAfter_comp_of_forall φ hL
      have hu : coloursAfter u (φ ∘ L) = φ ∘ L' := by
        funext q
        rw [coloursAfter_eq]
        exact congrArg φ (by simpa using (hL' ((strandPerm u)⁻¹ q)).symm)
      have hcut := topSum_cut_mul u v hT (Fin.last n)
      rw [hu] at hcut
      simp only [Function.comp_apply, Units.val_inv_eq_inv_val] at hcut
      rw [div_eq_div_iff (hφ _) (hφ _)]
      exact hcut.symm
  · intro n hn u e L L' hL h1 h2
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h2' : L' (Fin.last (n + 1)) = L (Fin.last n) := h2
    simp only [topRatio]
    rw [h2']
    congr 1
    refine (topSum_stabilisation u e (φ ∘ L') ?_).trans ?_
    · simp [h1, h2']
    · congr 1
      funext q
      simp [h1]

end Lescop

end
