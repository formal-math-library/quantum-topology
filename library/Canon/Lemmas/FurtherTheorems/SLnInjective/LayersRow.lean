/-
Rows of new vertices in a linear category with framed tangles and vertices.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceValue
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersRun

/-!
# Rows of vertices

## Main definitions

* `FurtherTheorems.SLnInjective.WebFunctor.row`: a row of new vertices to the right of a word.

## Main results

* `FurtherTheorems.SLnInjective.WebFunctor.append_row`: a row may be made in two steps.
* `FurtherTheorems.SLnInjective.WebFunctor.map_comp_row`: a framed tangle beside a new row.
-/

open CategoryTheory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {m s s' t t' : List Bool}

namespace WebFunctor

variable {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A] [Preadditive A] [Linear R A]
  (F : WebFunctor p A)

/-- A row of new vertices to the right of a word. -/
def row : (r : List Bool) → (s t : List Bool) → t = s ++ fans 3 r → (F.obj s ⟶ F.obj t)
  | [], _, _, h => F.map (eqToHom (congrArg FT.of (h.trans (List.append_nil _)).symm))
  | x :: r, s, t, h => F.create x (rfl : s ++ [x, x, x] = _) ≫ row r (s ++ [x, x, x]) t (by
      simp [h, fans])

/-- No vertices. -/
theorem nil_row (s : List Bool) (h : s = s ++ fans 3 []) : F.row [] s s h = 𝟙 (F.obj s) :=
  F.map_id s

/-- One vertex. -/
theorem singleton_row (x : Bool) (h : t = s ++ [x, x, x]) :
    F.row [x] s t h = F.create x h := by
  subst h
  exact (congrArg (F.create x rfl ≫ ·) (F.nil_row _ _)).trans (Category.comp_id _)

/-- A row of vertices may be made in two steps. -/
theorem append_row (r r' : List Bool) (h : t = s ++ fans 3 (r ++ r')) (h₁ : m = s ++ fans 3 r)
    (h₂ : t = m ++ fans 3 r') : F.row (r ++ r') s t h = F.row r s m h₁ ≫ F.row r' m t h₂ := by
  induction r generalizing s with
  | nil =>
    obtain rfl : m = s := h₁.trans (List.append_nil _)
    rw [nil_row, Category.id_comp]
    rfl
  | cons x r ih =>
    rw [row, Category.assoc, ← ih (s := s ++ [x, x, x]) (by simp [h, fans])]
    rfl

/-- A framed tangle beside a new row of vertices. -/
theorem map_comp_row (g : FT.of s ⟶ FT.of s') (r : List Bool) (h : t = s ++ fans 3 r)
    (h' : t' = s' ++ fans 3 r) :
    F.map g ≫ F.row r s' t' h' = F.row r s t h ≫ F.map (put g [] (fans 3 r) h h') := by
  induction r generalizing s s' with
  | nil =>
    obtain rfl : t = s := h.trans (List.append_nil _)
    obtain rfl : t' = s' := h'.trans (List.append_nil _)
    rw [nil_row, nil_row, Category.id_comp, Category.comp_id]
    exact congrArg F.map (put_nil_nil g h h').symm
  | cons x r ih =>
    rw [row, row, ← Category.assoc, F.create_natural x rfl rfl g, Category.assoc, Category.assoc,
      ih _ (by simp [h, fans]) (by simp [h', fans]), put_put]
    rfl

end WebFunctor

end FurtherTheorems.SLnInjective
