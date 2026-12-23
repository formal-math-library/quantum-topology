/-
A web of two parts slid past another one, as four slides.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.VertexPieces

/-!
# A web of two parts slid past another one

* `FoamCat.slideWords_word`: the slide of a vertex web past a vertex web is an exchange.
* `FoamCat.slideWords_two`: the slide of two webs, one above the other, past two is four slides.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A vertex web slid past another one, each between further labels, is an exchange. -/
theorem slideWords_word {p q : List ℕ} {u v : Vertex} (hu : u.WeakFits n) (hv : v.WeakFits n)
    (L A B M C D R : List ℕ) (hp : p = eraseZeros (A ++ u.input ++ B))
    (hq : q = eraseZeros (C ++ v.input ++ D)) :
    slideWords k n (eraseZeros L) (u.word A) p (eraseZeros M) (eraseZeros R) (v.word C) q =
      pieceCell k (L ++ A) (.interchange u (eraseZeros (B ++ M ++ C)) v) (D ++ R) := by
  have hsplit : ∀ (w : Vertex) (E : List ℕ),
      w.word E = (w.word []).map (WebStep.shift (eraseZeros E).length) := fun w E => by
    rw [w.map_shift_word (zero_notMem_eraseZeros E), List.append_nil, Vertex.word_eq,
      Vertex.word_eq, eraseZeros_eraseZeros]
  have au := hu.act [] []
  have av := hv.act [] []
  simp only [List.nil_append, List.append_nil] at au av
  subst hp hq
  rw [hsplit u A, hsplit v C, eraseZeros_append, eraseZeros_append A,
    slideWords_shift_left (eraseZeros L) au, eraseZeros_append, eraseZeros_append C,
    slideWords_shift_right (eraseZeros L ++ eraseZeros A) au av]
  simp only [← eraseZeros_append]
  exact slideWords_vertexWord (k := k) (n := n) (L ++ A) u (B ++ M ++ C) v (D ++ R)

variable {w₁ w₂ z₁ z₂ : List WebStep} {p p' p'' q q' q'' : List ℕ}

/-- A web of two parts slid past another one is four slides. -/
theorem slideWords_two (L M R : List ℕ) (hw₂ : wordAct (webAct n) w₂ (some p) = some p')
    (hw₁ : wordAct (webAct n) w₁ (some p') = some p'')
    (hz₂ : wordAct (webAct n) z₂ (some q) = some q')
    (hz₁ : wordAct (webAct n) z₁ (some q') = some q'') :
    FoamEq k n (some (L ++ p ++ M ++ q ++ R))
      ((w₁ ++ w₂).map (WebStep.shift L.length) ++
        (z₁ ++ z₂).map (WebStep.shift (L.length + p.length + M.length)))
      ((z₁ ++ z₂).map (WebStep.shift (L.length + p''.length + M.length)) ++
        (w₁ ++ w₂).map (WebStep.shift L.length))
      (slideWords k n L (w₁ ++ w₂) p M R (z₁ ++ z₂) q)
      (whisk k (w₁.map (WebStep.shift L.length))
          (z₂.map (WebStep.shift (L.length + p.length + M.length)))
          (slideWords k n L w₂ p M R z₁ q') *
        whisk k (w₁.map (WebStep.shift L.length) ++
            z₁.map (WebStep.shift (L.length + p'.length + M.length))) []
          (slideWords k n L w₂ p M R z₂ q) *
        whisk k [] (z₂.map (WebStep.shift (L.length + p'.length + M.length)) ++
            w₂.map (WebStep.shift L.length))
          (slideWords k n L w₁ p' M R z₁ q') *
        whisk k (z₁.map (WebStep.shift (L.length + p''.length + M.length)))
          (w₂.map (WebStep.shift L.length)) (slideWords k n L w₁ p' M R z₂ q)) := by
  have hz : wordAct (webAct n) (z₁ ++ z₂) (some q) = some q'' := wordAct_append_of_eq hz₂ hz₁
  have hst : wordAct (webAct n) (w₂.map (WebStep.shift L.length))
      (some (L ++ p ++ M ++ q ++ R)) = some (L ++ p' ++ M ++ q ++ R) := by
    simpa [List.append_assoc] using wordAct_beside hw₂ L (M ++ q ++ R) rfl
  have e₂ := (slideWords_append_right (k := k) (M := M) (R := R) L hw₂ hz₂ hz₁).whisk
    (w₁.map (WebStep.shift L.length)) [] (o := some (L ++ p ++ M ++ q ++ R))
    (X := (w₁ ++ w₂).map (WebStep.shift L.length) ++
      (z₁ ++ z₂).map (WebStep.shift (L.length + p.length + M.length)))
    (Y := w₁.map (WebStep.shift L.length) ++
      (z₁ ++ z₂).map (WebStep.shift (L.length + p'.length + M.length)) ++
        w₂.map (WebStep.shift L.length))
    rfl (by simp) (by simp)
  have e₁ := (slideWords_append_right (k := k) (M := M) (R := R) L hw₁ hz₂ hz₁).whisk
    [] (w₂.map (WebStep.shift L.length)) hst
    (X := w₁.map (WebStep.shift L.length) ++
      (z₁ ++ z₂).map (WebStep.shift (L.length + p'.length + M.length)) ++
        w₂.map (WebStep.shift L.length))
    (Y := (z₁ ++ z₂).map (WebStep.shift (L.length + p''.length + M.length)) ++
      (w₁ ++ w₂).map (WebStep.shift L.length))
    (by simp) (by simp)
  have m₁ := whisk_mem (o := some (L ++ p ++ M ++ q ++ R))
    [] (w₂.map (WebStep.shift L.length))
    (slideWords_mem (k := k) (M := M) (R := R) L hw₁ hz) hst
    (X := w₁.map (WebStep.shift L.length) ++
      (z₁ ++ z₂).map (WebStep.shift (L.length + p'.length + M.length)) ++
        w₂.map (WebStep.shift L.length))
    (Y := (z₁ ++ z₂).map (WebStep.shift (L.length + p''.length + M.length)) ++
      (w₁ ++ w₂).map (WebStep.shift L.length))
    (by simp) (by simp)
  rw [slideWords_append_left L _ q hw₂ hw₁]
  have mA := whisk_mem (o := some (L ++ p ++ M ++ q ++ R)) []
    (z₂.map (WebStep.shift (L.length + p.length + M.length)))
    (X := w₂.map (WebStep.shift L.length) ++
      (z₁ ++ z₂).map (WebStep.shift (L.length + p.length + M.length)))
    (Y := z₁.map (WebStep.shift (L.length + p'.length + M.length)) ++
      w₂.map (WebStep.shift L.length) ++
        z₂.map (WebStep.shift (L.length + p.length + M.length)))
    (slideWords_mem (k := k) (M := M) (R := R) L hw₂ hz₁)
    ((wordAct_beside hz₂ (L ++ p ++ M) R (by simp [Nat.add_assoc])).trans (by simp))
    (by simp) (by simp)
  have mB := whisk_mem (o := some (L ++ p ++ M ++ q ++ R))
    (z₁.map (WebStep.shift (L.length + p'.length + M.length))) []
    (X := z₁.map (WebStep.shift (L.length + p'.length + M.length)) ++
      w₂.map (WebStep.shift L.length) ++
        z₂.map (WebStep.shift (L.length + p.length + M.length)))
    (Y := (z₁ ++ z₂).map (WebStep.shift (L.length + p'.length + M.length)) ++
      w₂.map (WebStep.shift L.length))
    (slideWords_mem (k := k) (M := M) (R := R) L hw₂ hz₂) rfl (by simp) (by simp)
  have m₂ := whisk_mem (o := some (L ++ p ++ M ++ q ++ R)) (w₁.map (WebStep.shift L.length)) []
    (X := (w₁ ++ w₂).map (WebStep.shift L.length) ++
      (z₁ ++ z₂).map (WebStep.shift (L.length + p.length + M.length)))
    (Y := w₁.map (WebStep.shift L.length) ++
      (z₁ ++ z₂).map (WebStep.shift (L.length + p'.length + M.length)) ++
        w₂.map (WebStep.shift L.length))
    (mul_mem_cells mA mB) rfl (by simp) (by simp)
  have h := (e₂.mul_right m₁).trans (FoamEq.mul_left m₂ e₁)
  simpa [map_mul, whisk_whisk, mul_assoc] using h

end FoamCat
