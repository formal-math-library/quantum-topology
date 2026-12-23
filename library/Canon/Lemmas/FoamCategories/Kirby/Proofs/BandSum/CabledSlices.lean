/-
Sliced diagrams whose strands are replaced by parallel strands.
-/
import Canon.Bridge.Proofs.SpinModular.LineTensor
import Canon.Lemmas.Links3.Proofs.Tangle.CloseFirst

/-!
# Cables of sliced diagrams

Every strand `a` of a sliced diagram is replaced by parallel strands `D a`.  Minima and maxima
become nested minima and maxima, and crossings become grids of crossings.

## Main definitions

* `Canon.SlicedTangle.Slice.cable`: the slices that replace a slice.

## Main results

* `Canon.SlicedTangle.flatMap_cable_rightClosure`: the cable of a closed word.
* `Canon.SlicedTangle.wordIsotopic_blockWord`: the cable of a word of crossings is the word in which
  the letters are replaced by grids.
-/

namespace Canon.SlicedTangle

variable {κ : Type} (D : TangleEnd κ → List (TangleEnd κ))

/-- The slices that replace an elementary tangle when every strand `a` becomes the strands `D a`. -/
def Generator.cable : Generator κ (NoCoupon κ) → List (Slice κ (NoCoupon κ))
  | .crossing a b o => braidWord o (D a) (D b)
  | .cup a => cupsWord (D a)
  | .cap a => capsWord (D a)
  | .coupon box => nomatch box

/-- The slices that replace a slice when every strand `a` becomes the strands `D a`. -/
def Slice.cable (x : Slice κ (NoCoupon κ)) : List (Slice κ (NoCoupon κ)) :=
  (x.gen.cable D).map (Slice.whisker · (x.left.flatMap D) (x.right.flatMap D))

theorem Slice.cable_whisker (x : Slice κ (NoCoupon κ)) (l r : List (TangleEnd κ)) :
    (x.whisker l r).cable D = (x.cable D).map (Slice.whisker · (l.flatMap D) (r.flatMap D)) := by
  simp [Slice.cable, Slice.whisker, Function.comp_def]

theorem flatMap_cable_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    (w.map (Slice.whisker · l r)).flatMap (Slice.cable D) =
      (w.flatMap (Slice.cable D)).map (Slice.whisker · (l.flatMap D) (r.flatMap D)) := by
  rw [List.flatMap_map, List.map_flatMap]
  exact congrArg (w.flatMap ·) (funext fun x => x.cable_whisker D l r)

variable {D} (hD : ∀ a, D a.flip = dualEnds (D a))
include hD

theorem dualEnds_flatMap (s : List (TangleEnd κ)) :
    (dualEnds s).flatMap D = dualEnds (s.flatMap D) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [ih, hD]

theorem flatMap_cable_cupsWord (s : List (TangleEnd κ)) :
    (cupsWord s).flatMap (Slice.cable D) = cupsWord (s.flatMap D) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.flatMap_cons (xs := s), cupsWord_append, cupsWord, List.flatMap_cons,
      flatMap_cable_whisker, ih]
    simp [Slice.cable, Generator.cable, hD]

theorem flatMap_cable_capsWord (s : List (TangleEnd κ)) :
    (capsWord s).flatMap (Slice.cable D) = capsWord (s.flatMap D) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.flatMap_cons (xs := s), capsWord_append, capsWord, List.flatMap_append,
      flatMap_cable_whisker, ih]
    simp [Slice.cable, Generator.cable, hD]

/-- The cable of a closed word is the closed cable. -/
theorem flatMap_cable_rightClosure (s : List (TangleEnd κ)) (w : List (Slice κ (NoCoupon κ))) :
    (rightClosure s w).flatMap (Slice.cable D) =
      rightClosure (s.flatMap D) (w.flatMap (Slice.cable D)) := by
  simp only [rightClosure, List.flatMap_append, flatMap_cable_cupsWord hD,
    flatMap_cable_capsWord hD, flatMap_cable_whisker, dualEnds_flatMap hD, List.flatMap_nil]

/-- The cable of a word between two lines joins the cables of the lines. -/
theorem IsPath.cable : ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))},
    IsPath s w t → IsPath (s.flatMap D) (w.flatMap (Slice.cable D)) (t.flatMap D)
  | _, _, [], h => congrArg (List.flatMap D) h
  | _, _, ⟨l, g, r⟩ :: w, ⟨h, h'⟩ => by
    subst h
    refine IsPath.append ?_ (IsPath.cable h')
    have key : IsPath (g.src.flatMap D) (g.cable D) (g.tgt.flatMap D) := by
      cases g with
      | crossing a b o =>
        simpa [Generator.src, Generator.tgt, Generator.cable] using isPath_braidWord o (D a) (D b)
      | cup a =>
        simpa [Generator.src, Generator.tgt, Generator.cable, hD] using isPath_cupsWord (D a)
      | cap a =>
        simpa [Generator.src, Generator.tgt, Generator.cable, hD] using isPath_capsWord (D a)
      | coupon box => exact nomatch box
    simpa [Slice.cable, Slice.src, Slice.tgt] using key.whisker (l.flatMap D) (r.flatMap D)

omit hD

open BraidLine

/-- The exchange of two neighbours on a line, read after the strands before them. -/
theorem swapAt_eq_take_append {α : Type*} : ∀ (i : ℕ) (L : List α), swapAt L i =
    match L.drop i with
    | a :: b :: r => L.take i ++ b :: a :: r
    | _ => L
  | 0, [] | 0, [_] | 0, _ :: _ :: _ | _ + 1, [] => rfl
  | i + 1, c :: L => by
    rw [swapAt, swapAt_eq_take_append i L, List.drop_succ_cons]
    split <;> rfl

/-- The line above a word of crossings is the line in which each letter exchanges two neighbours. -/
theorem natEnds_eq_top (v : List (ℕ × Bool)) : ∀ L : List (TangleEnd κ), natEnds L v = top L v := by
  induction v with
  | nil => exact fun _ => rfl
  | cons y v ih =>
    intro L
    rw [top, ← ih, swapAt_eq_take_append]
    rcases h : L.drop y.1 with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [natEnds, h]

/-- The cable of one crossing is a grid of crossings. -/
theorem wordIsotopic_grid (L : List (TangleEnd κ)) (i : ℕ) (o : Bool) (h : i + 1 < L.length) :
    WordIsotopic (L.flatMap D) ((natEnds L [(i, o)]).flatMap D)
        ((natSlices L [(i, o)]).flatMap (Slice.cable D))
        (natSlices (L.flatMap D) (blockWord D L [(i, o)])) ∧
      natEnds (L.flatMap D) (blockWord D L [(i, o)]) = (natEnds L [(i, o)]).flatMap D := by
  obtain ⟨l, a, b, r, rfl, rfl⟩ := exists_split L i h
  -- the grid stands in the window between the cables of `l` and of `r`
  set g := (revGrid (D b).length (D a).length).map (·, o) with hg
  have hword : blockWord D (l ++ a :: b :: r) [(l.length, o)] = shift (l.flatMap D).length g := by
    simp [blockWord, hg, List.getD_eq_getElem?_getD]
  have hslice : natSlices (Coupon := NoCoupon κ) (l ++ a :: b :: r) [(l.length, o)] =
      [⟨l, .crossing a b o, r⟩] := by simp [natSlices]
  have hend : natEnds (l ++ a :: b :: r) [(l.length, o)] = l ++ b :: a :: r := by simp [natEnds]
  have hline (x y : TangleEnd κ) : (l ++ x :: y :: r).flatMap D =
      l.flatMap D ++ (D x ++ D y ++ r.flatMap D) := by simp
  obtain ⟨hiso, hgrid⟩ := wordIsotopic_revGrid (Coupon := NoCoupon κ) o (D a) (D b)
  obtain ⟨hwindow, htop⟩ := natSlices_window (Coupon := NoCoupon κ) (l.flatMap D) (D a ++ D b)
    (r.flatMap D) g fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      exact (add_two_le_of_mem_revGrid hj).trans (by simp [add_comm])
  rw [hword, hslice, hend, hline, hline, shift, hwindow, htop, hgrid, List.flatMap_singleton]
  exact ⟨hiso.symm.whisker (l.flatMap D) (r.flatMap D), rfl⟩

/-- **The cable of a word of crossings** is the word with grids in the place of its letters. -/
theorem wordIsotopic_blockWord (L : List (TangleEnd κ)) (v : List (ℕ × Bool))
    (h : ∀ y ∈ v, y.1 + 1 < L.length) :
    WordIsotopic (L.flatMap D) ((natEnds L v).flatMap D)
        ((natSlices L v).flatMap (Slice.cable D)) (natSlices (L.flatMap D) (blockWord D L v)) ∧
      natEnds (L.flatMap D) (blockWord D L v) = (natEnds L v).flatMap D := by
  induction v generalizing L with
  | nil => exact ⟨.refl rfl, rfl⟩
  | cons y v ih =>
    obtain ⟨h₁, h₂⟩ := wordIsotopic_grid (D := D) L y.1 y.2 (h y List.mem_cons_self)
    obtain ⟨h₃, h₄⟩ := ih (natEnds L [y]) fun x hx => by
      rw [length_natEnds]
      exact h x (List.mem_cons_of_mem y hx)
    have hword : blockWord D L (y :: v) = blockWord D L [y] ++ blockWord D (natEnds L [y]) v := by
      simp [blockWord, natEnds_eq_top, top]
    rw [← List.singleton_append, natSlices_append, natEnds_append, List.singleton_append, hword,
      natSlices_append, natEnds_append, h₂, List.flatMap_append]
    exact ⟨h₁.append h₃, h₄⟩

end Canon.SlicedTangle
