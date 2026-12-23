/-
The two sides of the braid relation as foams, and their permutations by distant crossings.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.FarNatural
import Canon.Lemmas.FoamCategories.Foamation.RelationsMixedTwo

/-!
# The braid relation in foams at a weight

* `FoamCat.crossLayer_eq`: a layer is the foam of its crossing between ladders.
* `FoamCat.crossLayer_mul_far_at`: crossings of distant colours are inverse between any words.
* `FoamCat.braidLeft`, `FoamCat.braidRight`, `FoamCat.BraidHolds`: the two sides and their
  equality.
* `FoamCat.BraidHolds.swap_left`, `FoamCat.BraidHolds.swap_right`: two neighbouring letters of
  distant colours may change places.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i j l : Fin (m - 1)}

/-- A crossing between words is the crossing alone between ladders. -/
theorem crossLayer_eq (u v : List (Letter (Fin (m - 1)))) :
    crossLayer n k u i j v lam =
      whisk k (rungWord n u (wordAct (act (glRoot m)) ((1, i) :: (1, j) :: v) lam))
        (rungWord n v lam) (crossLayer n k [] i j [] (wordAct (act (glRoot m)) v lam)) := by
  simp only [crossLayer, rungWord_nil, whisk_nil, wordAct_nil]

/-- Equal foams between two words stay equal with further words around them. -/
theorem FoamEq.between_words {x y : List (Letter (Fin (m - 1)))} {p p' : FoamCell k}
    (u v : List (Letter (Fin (m - 1)))) (hv : WordBounded n v lam)
    (hxy : wordAct (act (glRoot m)) x (wordAct (act (glRoot m)) v lam) =
      wordAct (act (glRoot m)) y (wordAct (act (glRoot m)) v lam))
    (h : FoamEq k n (weightLabels n (wordAct (act (glRoot m)) v lam))
      (rungWord n x (wordAct (act (glRoot m)) v lam))
      (rungWord n y (wordAct (act (glRoot m)) v lam)) p p') :
    FoamEq k n (weightLabels n lam) (rungWord n (u ++ x ++ v) lam) (rungWord n (u ++ y ++ v) lam)
      (PresentedBicategory.whisk k (rungWord n u (wordAct (act (glRoot m)) (x ++ v) lam))
        (rungWord n v lam) p)
      (PresentedBicategory.whisk k (rungWord n u (wordAct (act (glRoot m)) (x ++ v) lam))
        (rungWord n v lam) p') :=
  h.whisk _ _ (wordAct_rungWord_of_bounded hv)
    (by simp only [List.append_assoc, rungWord_append, wordAct_append])
    (by simp only [List.append_assoc, rungWord_append, wordAct_append, hxy])

/-- The crossings of two distant colours are inverse between any two words. -/
theorem crossLayer_mul_far_at (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i)
    (u v : List (Letter (Fin (m - 1)))) (h : WordBounded n ((1, i) :: (1, j) :: v) lam) :
    FoamEq k n (weightLabels n lam) (rungWord n (u ++ (1, i) :: (1, j) :: v) lam)
      (rungWord n (u ++ (1, i) :: (1, j) :: v) lam)
      (crossLayer n k u i j v lam * crossLayer n k u j i v lam) 1 := by
  obtain ⟨hv, h₂⟩ := (Translation.good_append (act := act (glRoot m)) v
    [((1 : ℤˣ), i), (1, j)]).1 (by simpa using h)
  have e := (crossLayer_mul_far (k := k) hij h₂).between_words u v hv rfl
  rw [crossLayer_eq u v, crossLayer_eq (i := j) (j := i) u v]
  simp only [map_mul, map_one, wordAct_cons, List.append_assoc,
    List.cons_append, List.nil_append, act_E_comm j i] at e ⊢
  exact e

variable (n k) in
/-- The side of the braid relation that crosses the two letters applied last first. -/
def braidLeft (i j l : Fin (m - 1)) (lam : Fin m → ℤ) : FoamCell k :=
  crossLayer n k [] i j [(1, l)] lam * crossLayer n k [(1, j)] i l [] lam *
    crossLayer n k [] j l [(1, i)] lam

variable (n k) in
/-- The side of the braid relation that crosses the two letters applied first first. -/
def braidRight (i j l : Fin (m - 1)) (lam : Fin m → ℤ) : FoamCell k :=
  crossLayer n k [(1, i)] j l [] lam * crossLayer n k [] i l [(1, j)] lam *
    crossLayer n k [(1, l)] i j [] lam

variable (n k) in
/-- The two ways of crossing three strands agree at the weight. -/
def BraidHolds (i j l : Fin (m - 1)) (lam : Fin m → ℤ) : Prop :=
  FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, j), (1, l)] lam)
    (rungWord n [((1 : ℤˣ), l), (1, j), (1, i)] lam) (braidLeft n k i j l lam)
    (braidRight n k i j l lam)

/-- The two first letters change places when their colours are distant. -/
theorem BraidHolds.swap_left (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) (hil : i ≠ l)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, j), (1, l)] lam)
    (hy : WordBounded n [((1 : ℤˣ), l), (1, j), (1, i)] lam) (h : BraidHolds n k i j l lam) :
    BraidHolds n k j i l lam := by
  obtain ⟨hilj, hjil, hjli, hlij⟩ := wordBounded_reversed hil hx hy
  have hA := crossLayer_mem (k := k) (u := [(1, i)]) (i := j) (j := l) (v := []) hx.1 hilj.1
  have hB := crossLayer_mem (k := k) (u := []) (i := i) (j := l) (v := [(1, j)]) hilj hlij
  have hS' := crossLayer_mem (k := k) (u := []) (i := j) (j := i) (v := [(1, l)]) hjil hx
  have hT := crossLayer_mem (k := k) (u := [(1, j)]) (i := i) (j := l) (v := []) hjil.1 hjli.1
  have hU := crossLayer_mem (k := k) (u := []) (i := j) (j := l) (v := [(1, i)]) hjli hy
  have hC' := crossLayer_mem (k := k) (u := [(1, l)]) (i := j) (j := i) (v := []) hy.1 hlij.1
  simp only [List.cons_append, List.nil_append] at hA hB hS' hT hU hC'
  have iS := crossLayer_mul_far_at (k := k) hij.symm [] [(1, l)] hjil
  have iC := crossLayer_mul_far_at (k := k) hij [(1, l)] [] hlij.1
  have e := FoamEq.turn_outer hA hS' hB hT hU hC' iS iC
    (by simpa only [BraidHolds, braidLeft, braidRight, mul_assoc] using h.symm)
  simpa only [BraidHolds, braidLeft, braidRight, mul_assoc] using e

/-- The two last letters change places when their colours are distant. -/
theorem BraidHolds.swap_right (hjl : (j : ℕ) + 1 < l ∨ (l : ℕ) + 1 < j) (hil : i ≠ l)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, j), (1, l)] lam)
    (hy : WordBounded n [((1 : ℤˣ), l), (1, j), (1, i)] lam) (h : BraidHolds n k i j l lam) :
    BraidHolds n k i l j lam := by
  obtain ⟨hilj, hjil, hjli, hlij⟩ := wordBounded_reversed hil hx hy
  have hA := crossLayer_mem (k := k) (u := []) (i := i) (j := j) (v := [(1, l)]) hx hjil
  have hB := crossLayer_mem (k := k) (u := [(1, j)]) (i := i) (j := l) (v := []) hjil.1 hjli.1
  have hS' := crossLayer_mem (k := k) (u := [(1, i)]) (i := l) (j := j) (v := []) hilj.1 hx.1
  have hT := crossLayer_mem (k := k) (u := []) (i := i) (j := l) (v := [(1, j)]) hilj hlij
  have hU := crossLayer_mem (k := k) (u := [(1, l)]) (i := i) (j := j) (v := []) hlij.1 hy.1
  have hC' := crossLayer_mem (k := k) (u := []) (i := l) (j := j) (v := [(1, i)]) hy hjli
  simp only [List.cons_append, List.nil_append] at hA hB hS' hT hU hC'
  have iS := crossLayer_mul_far_at (k := k) hjl.symm [(1, i)] [] hilj.1
  have iC := crossLayer_mul_far_at (k := k) hjl [] [(1, i)] hjli
  have e := FoamEq.turn_outer hA hS' hB hT hU hC' iS iC
    (by simpa only [BraidHolds, braidLeft, braidRight, mul_assoc] using h)
  simpa only [BraidHolds, braidLeft, braidRight, mul_assoc] using e.symm

end FoamCat
