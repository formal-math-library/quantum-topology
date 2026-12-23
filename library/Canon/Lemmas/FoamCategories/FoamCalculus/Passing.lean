/-
Webs through the zero object, and foams passing other foams.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.VertexPieces
import Canon.Lemmas.FoamCategories.FoamCalculus.Dots

/-!
# Webs through the zero object, and foams passing other foams

* `FoamCat.FoamEq.of_none`, `FoamCat.FoamEq.mul_of_none`: foams at the zero object vanish.
* `FoamCat.FoamEq.pass_mul`: what passes two foams passes their composite.
* `FoamCat.dot_past_vertexWord`, `FoamCat.dot_past_vertexWord_right`: a dot passes a vertex web.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {o : Option (List ℕ)} {x y z : List WebStep}

/-- A foam out of a web to the zero object is zero. -/
theorem FoamEq.of_none {m : FoamCell k} (hx : wordAct (webAct n) x o = none)
    (hm : m ∈ foamCells k n o x y) : FoamEq k n o x y m 0 := by
  have h : FoamEq k n o x x (1 : FoamCell k) 0 :=
    FoamEq.of_rel (by simp [foamRel, hx]) (one_mem_cells _ _)
  simpa using h.mul_right hm

/-- A composite through the zero object is zero. -/
theorem FoamEq.mul_of_none {m p : FoamCell k} (hy : wordAct (webAct n) y o = none)
    (hm : m ∈ foamCells k n o x y) (hp : p ∈ foamCells k n o y z) :
    FoamEq k n o x z (m * p) 0 := by
  simpa using FoamEq.mul_left hm (FoamEq.of_none hy hp)

/-- What passes two foams passes their composite. -/
theorem FoamEq.pass_mul {d d' d'' S T : FoamCell k} (hS : S ∈ foamCells k n o x y)
    (hT : T ∈ foamCells k n o y z) (h₁ : FoamEq k n o x y (d * S) (S * d'))
    (h₂ : FoamEq k n o y z (d' * T) (T * d'')) : FoamEq k n o x z (d * (S * T)) (S * T * d'') := by
  have e₁ := h₁.mul_right hT
  have e₂ := FoamEq.mul_left hS h₂
  simp only [mul_assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- A foam above a foam passes it. -/
theorem FoamEq.pass_above {o' o'' : Option (List ℕ)} {X Y : List WebStep} {I D : FoamCell k}
    (P S : List WebStep) (hI : I ∈ foamCells k n o' X Y) (hD : D ∈ foamCells k n o'' [] [])
    (hX : wordAct (webAct n) X o' = o'') (hS : wordAct (webAct n) S o = o') (hx : P ++ X ++ S = x)
    (hy : P ++ Y ++ S = y) :
    FoamEq k n o x y (PresentedBicategory.whisk k P (X ++ S) D * PresentedBicategory.whisk k P S I)
      (PresentedBicategory.whisk k P S I * PresentedBicategory.whisk k P (Y ++ S) D) := by
  simpa [whisk_whisk] using (FoamEq.exchange hI hX hD).whisk P S hS hx hy

/-- A foam below a foam passes it. -/
theorem FoamEq.pass_below {o' : Option (List ℕ)} {X Y : List WebStep} {I D : FoamCell k}
    (P S : List WebStep) (hI : I ∈ foamCells k n o' X Y) (hD : D ∈ foamCells k n o' [] [])
    (hS : wordAct (webAct n) S o = o') (hx : P ++ X ++ S = x) (hy : P ++ Y ++ S = y) :
    FoamEq k n o x y (PresentedBicategory.whisk k (P ++ X) S D * PresentedBicategory.whisk k P S I)
      (PresentedBicategory.whisk k P S I * PresentedBicategory.whisk k (P ++ Y) S D) := by
  simpa [whisk_whisk] using
    (FoamEq.exchange hD (wordAct_nil _) hI).symm.whisk P S hS (by simpa using hx)
      (by simpa using hy)

section Dots

variable (L : List ℕ) (v : Vertex) (M : List ℕ) (c : ℕ) (j : Fin c) (R : List ℕ)

/-- A dot passes a vertex web to its left. -/
theorem dot_past_vertexWord (h : v.WeakFits n) :
    FoamEq k n (some (eraseZeros (L ++ v.input ++ M ++ [c] ++ R))) (v.word L) (v.word L)
      (whisk k (v.word L) [] (pieceCell k (L ++ v.input ++ M) (.dot c j) R))
      (whisk k [] (v.word L) (pieceCell k (L ++ v.output ++ M) (.dot c j) R)) := by
  cases v with
  | merge a b => exact dot_past_mergeWord L a b M c j R h
  | split a b => exact dot_past_splitWord L a b M c j R

/-- A dot passes a vertex web to its right. -/
theorem dot_past_vertexWord_right (h : v.WeakFits n) :
    FoamEq k n (some (eraseZeros (L ++ [c] ++ M ++ v.input ++ R))) (v.word (L ++ [c] ++ M))
      (v.word (L ++ [c] ++ M))
      (whisk k (v.word (L ++ [c] ++ M)) [] (pieceCell k L (.dot c j) (M ++ v.input ++ R)))
      (whisk k [] (v.word (L ++ [c] ++ M))
        (pieceCell k L (.dot c j) (M ++ v.output ++ R))) := by
  have hc : c ≠ 0 := by have := j.isLt; omega
  rw [Vertex.word_eq]
  split_ifs with h₀
  · rw [whisk_nil, whisk_nil]
    exact FoamEq.of_eq (pieceCell_congr _ rfl (by simp [Vertex.eraseZeros_output h₀]))
  · obtain ⟨hi, ho⟩ := Vertex.eraseZeros_of_notMem h₀
    have key := dot_slide_right (k := k) (n := n) (eraseZeros L) c j (eraseZeros M) v (eraseZeros R)
      (v.fits_iff.1 (h.fits h₀))
    simpa [pieceCell, FoamPiece.labels, whisk_ι, hi, ho, eraseZeros_cons, hc, hc.symm,
      List.append_assoc] using key

end Dots

end FoamCat
