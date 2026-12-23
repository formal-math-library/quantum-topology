/-
Slides of the webs of `E_{i+1} E_i E_{i+1}` past a split to their right.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.RungPastSplit
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.FarColour

/-!
# Slides of webs past a split to their right

* `FoamCat.FoamEq.inverse_congr`: equal isomorphisms have equal inverses.
* `FoamCat.slideBack_natural_left`: a foam between two webs passes their slides back.
* `FoamCat.slideWords_eRung_far`: a rung slides past a split with a sheet in between.
* `FoamCat.slideWords_squareI_split`: the slide of a merge above a square `I` past a split.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Equal isomorphisms have equal inverses. -/
theorem FoamEq.inverse_congr {o : Option (List ℕ)} {x y : List WebStep}
    {X Y X' Y' : FoamCell k} (hX' : X' ∈ foamCells k n o y x) (hY' : Y' ∈ foamCells k n o y x)
    (h : FoamEq k n o x y X Y) (hX : FoamEq k n o x x (X * X') 1)
    (hY : FoamEq k n o y y (Y' * Y) 1) : FoamEq k n o y x X' Y' := by
  have e₁ := (FoamEq.mul_left hY' h).mul_right hX'
  have e₂ := FoamEq.mul_left hY' hX
  have e₃ := hY.mul_right hX'
  simp only [mul_one, one_mul, mul_assoc] at e₁ e₂ e₃
  exact (e₂.symm.trans (e₁.trans e₃)).symm

section Back

variable {L p p' M R q q' : List ℕ} {w y z : List WebStep}

/-- Every foam between two webs on the left commutes with the slides back. -/
theorem slideBack_natural_left {σ : FoamCell k} (hw : wordAct (webAct n) w (some p) = some p')
    (hy : wordAct (webAct n) y (some p) = some p')
    (hz : wordAct (webAct n) z (some q) = some q') (hσ : σ ∈ foamCells k n (some p) w y) :
    FoamEq k n (some (L ++ p ++ M ++ q ++ R))
      (z.map (WebStep.shift (L.length + p'.length + M.length)) ++ w.map (WebStep.shift L.length))
      (y.map (WebStep.shift L.length) ++ z.map (WebStep.shift (L.length + p.length + M.length)))
      (whisk k (z.map (WebStep.shift (L.length + p'.length + M.length))) []
          (sheeted k L (M ++ q ++ R) σ) * slideBack k n L y p M R z q)
      (slideBack k n L w p M R z q *
        whisk k [] (z.map (WebStep.shift (L.length + p.length + M.length)))
          (sheeted k L (M ++ q' ++ R) σ)) := by
  have S := slideBack_mem (k := k) (M := M) (R := R) L hw hz
  have S' := slideBack_mem (k := k) (M := M) (R := R) L hy hz
  have A := whisk_mem (o := some (L ++ p ++ M ++ q ++ R))
    (z.map (WebStep.shift (L.length + p'.length + M.length))) []
    (sheeted_mem L (M ++ q ++ R) hw hσ) (by simp [List.append_assoc])
    (X := z.map (WebStep.shift (L.length + p'.length + M.length)) ++ w.map (WebStep.shift L.length))
    (by simp)
    (Y := z.map (WebStep.shift (L.length + p'.length + M.length)) ++ y.map (WebStep.shift L.length))
    (by simp)
  have B := whisk_mem (o := some (L ++ p ++ M ++ q ++ R)) []
    (z.map (WebStep.shift (L.length + p.length + M.length)))
    (sheeted_mem L (M ++ q' ++ R) hw hσ)
    ((wordAct_beside hz (L ++ p ++ M) R (by simp [Nat.add_assoc])).trans
      (by simp [List.append_assoc]))
    (X := w.map (WebStep.shift L.length) ++
      z.map (WebStep.shift (L.length + p.length + M.length))) (by simp)
    (Y := y.map (WebStep.shift L.length) ++
      z.map (WebStep.shift (L.length + p.length + M.length))) (by simp)
  exact FoamEq.turn_square S A B S' (slideWords_mul_slideBack (M := M) (R := R) L hw hz).2
    (slideWords_mul_slideBack (M := M) (R := R) L hy hz).1
    (slideWords_natural_left L (M := M) (R := R) hw hy hz hσ)

end Back

variable {L : List ℕ} {A f c : ℕ} {R : List ℕ}

/-- A rung slides past a split with a sheet `1` in between, from either side. -/
theorem slideWords_eRung_far (hA : A + 1 ≤ n) :
    slideWords k n (eraseZeros L) (eRung [] A f 1) (eraseZeros [A, f + 1, 1]) [] (eraseZeros R)
        (splitWord [] 1 c) (eraseZeros [c + 1]) =
      slideWords k n (eraseZeros L) (eRung [] A f 1) (eraseZeros [A, f + 1]) [] (eraseZeros R)
        (splitWord [1] 1 c) (eraseZeros [1, c + 1]) := by
  have au : wordAct (webAct n) (splitWord [A] 1 f) (some (eraseZeros [A, f + 1, 1])) =
      some (eraseZeros [A, 1, f, 1]) := by
    simpa using wordAct_splitWord' (n := n) [A] 1 f [1] (by simp [add_comm 1 f])
  have av : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1, f, 1])) =
      some (eraseZeros [A + 1, f, 1]) := by simpa using wordAct_mergeWord' [] A 1 [f, 1] rfl hA
  have au' : wordAct (webAct n) (splitWord [A] 1 f) (some (eraseZeros [A, f + 1])) =
      some (eraseZeros [A, 1, f]) := by
    simpa using wordAct_splitWord' (n := n) [A] 1 f [] (by simp [add_comm 1 f])
  have av' : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1, f])) =
      some (eraseZeros [A + 1, f]) := by simpa using wordAct_mergeWord' [] A 1 [f] rfl hA
  have h₁ := slideWords_word (k := k) (n := n) (u := .merge A 1) (v := .split 1 c) hA trivial L
    [] [f, 1] [] [] [] R (p := eraseZeros [A, 1, f, 1]) (q := eraseZeros [c + 1])
    (by simp [Vertex.input]) (by simp [Vertex.input, add_comm 1 c])
  have h₂ := slideWords_word (k := k) (n := n) (u := .split 1 f) (v := .split 1 c) trivial trivial L
    [A] [1] [] [] [] R (p := eraseZeros [A, f + 1, 1]) (q := eraseZeros [c + 1])
    (by simp [Vertex.input, add_comm 1 f]) (by simp [Vertex.input, add_comm 1 c])
  have g₁ := slideWords_word (k := k) (n := n) (u := .merge A 1) (v := .split 1 c) hA trivial L
    [] [f] [] [1] [] R (p := eraseZeros [A, 1, f]) (q := eraseZeros [1, c + 1])
    (by simp [Vertex.input]) (by simp [Vertex.input, add_comm 1 c])
  have g₂ := slideWords_word (k := k) (n := n) (u := .split 1 f) (v := .split 1 c) trivial trivial L
    [A] [] [] [1] [] R (p := eraseZeros [A, f + 1]) (q := eraseZeros [1, c + 1])
    (by simp [Vertex.input, add_comm 1 f]) (by simp [Vertex.input, add_comm 1 c])
  simp only [Vertex.word, List.append_nil, List.nil_append, eraseZeros_nil,
    List.cons_append] at h₁ h₂ g₁ g₂
  have e := slideWords_append_left (k := k) (M := []) (R := eraseZeros R) (L := eraseZeros L)
    (splitWord [] 1 c) (eraseZeros [c + 1]) au av
  have e' := slideWords_append_left (k := k) (M := []) (R := eraseZeros R) (L := eraseZeros L)
    (splitWord [1] 1 c) (eraseZeros [1, c + 1]) au' av'
  rw [h₁, h₂] at e
  rw [g₁, g₂] at e'
  simp only [eRung, List.nil_append] at e e' ⊢
  exact e.trans e'.symm

/-- The slide of a merge above a square `I` past a split: a rung and a merge slide. -/
theorem slideWords_squareI_split (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    slideWords k n (eraseZeros L) (eRung [] A (1 + f) 1 ++ mergeWord [A] (1 + f) 1)
        (eraseZeros [A, 1 + f, 1]) [] (eraseZeros R) (splitWord [] 1 c) (eraseZeros [c + 1]) =
      whisk k (eRung L A (1 + f) 1) []
          (pieceCell k (L ++ [A]) (.interchange (.merge (1 + f) 1) [] (.split 1 c)) R) *
        whisk k [] (mergeWord (L ++ [A]) (1 + f) 1) (rungPastSplit k L A (1 + f) c R) := by
  have au : wordAct (webAct n) (mergeWord [A] (1 + f) 1) (some (eraseZeros [A, 1 + f, 1])) =
      some (eraseZeros [A, 1 + f + 1]) := by
    simpa using wordAct_mergeWord' [A] (1 + f) 1 [] rfl (show 1 + f + 1 ≤ n by omega)
  have av := eRung_act (n := n) [] A (1 + f) [] hA
  simp only [List.nil_append, List.append_nil] at av
  have h := slideWords_word (k := k) (n := n) (u := .merge (1 + f) 1) (v := .split 1 c)
    (show 1 + f + 1 ≤ n by omega) trivial L [A] [] [] [] [] R (p := eraseZeros [A, 1 + f, 1])
    (q := eraseZeros [c + 1]) (by simp [Vertex.input]) (by simp [Vertex.input, add_comm 1 c])
  have h' := slideWords_eRung_split (k := k) (n := n) (L := L) (a := A) (b := 1 + f) (c := c)
    (R := R) hA
  have e := slideWords_append_left (k := k) (M := []) (R := eraseZeros R) (L := eraseZeros L)
    (w := eRung [] A (1 + f) 1) (splitWord [] 1 c) (eraseZeros [c + 1]) au av
  simp only [Vertex.word, List.append_nil, List.nil_append, eraseZeros_nil] at h
  rw [h, h'] at e
  simpa [eRung, map_shift_mergeWord, map_shift_splitWord] using e

end FoamCat
