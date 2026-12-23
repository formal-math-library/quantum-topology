/-
Framed tangles without directions, drawn by diagrams in rows.
-/
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Composition
import Canon.Lemmas.FurtherNotions.UndirectedTangle.RowMoves

/-!
# Framed tangles without directions and their diagrams in rows

A diagram in rows of elementary pieces draws a framed tangle without directions: that of the diagram
with any directions of its strands.  Stacked diagrams draw stacked tangles.

## Main definitions

* `FurtherNotions.UndirectedTangle.pictures`: the pieces of a diagram in rows, one after the other.
* `FurtherNotions.UndirectedTangle.ofRows`: the framed tangle that a diagram in rows draws.
-/

open Autonomous.WordCat (Slab Gen IsPath isPath_append_iff)
open Diagram Diagram.Sliced
open FurtherTheory.CylinderValues (slabPicture)
open TangleB (FramedHom)
open TangleB.FramedHom (stacking)
open TangleB.RibbonCat (sig genClass ofList ofWord ofWord_map)
open scoped CategoryTheory.MonoidalCategory

noncomputable section

namespace FurtherNotions.UndirectedTangle

variable {k m n : ℕ} {u v u' v' : List Bool} {W W' : List (Slab sig)}
  {w w' : List (List Elementary)}

/-! ### Pictures -/

/-- The picture of a slab with `l` more vertical strands on its left and `r` on its right. -/
def wider (l r : ℕ) (x : ℕ × (Bool ⊕ Bool) × ℕ) : ℕ × (Bool ⊕ Bool) × ℕ :=
  (l + x.1, x.2.1, x.2.2 + r)

/-- The pictures of the pieces of a row, from the right to the left, the next one always on top of
those before.  Vertical strands are left out. -/
def rowPictures : List Elementary → List (ℕ × (Bool ⊕ Bool) × ℕ)
  | [] => []
  | e :: s => (rowPictures s).map (wider (e.ends false) 0) ++ match e with
    | .id => []
    | .crossPos => [(0, .inl true, simpleEnds s true)]
    | .crossNeg => [(0, .inl false, simpleEnds s true)]
    | .max => [(0, .inr false, simpleEnds s true)]
    | .min => [(0, .inr true, simpleEnds s true)]

/-- The pictures of the pieces of a diagram in rows, from below. -/
def pictures (w : List (List Elementary)) : List (ℕ × (Bool ⊕ Bool) × ℕ) :=
  w.reverse.flatMap rowPictures

/-- The row of a picture: its piece between vertical strands. -/
def pictureRow (x : ℕ × (Bool ⊕ Bool) × ℕ) : List Elementary :=
  pad x.1 x.2.2 [match x.2.1 with
    | .inl p => cross p
    | .inr true => .min
    | .inr false => .max]

theorem wider_wider (l r l' r' : ℕ) (x : ℕ × (Bool ⊕ Bool) × ℕ) :
    wider l' r' (wider l r x) = wider (l' + l) (r + r') x := by
  simp [wider, Nat.add_assoc]

theorem wider_zero : wider 0 0 = id := by
  funext x
  simp [wider]

/-- The pictures of two rows side by side. -/
theorem rowPictures_append (s t : List Elementary) : rowPictures (s ++ t) =
    (rowPictures t).map (wider (simpleEnds s false) 0) ++
      (rowPictures s).map (wider 0 (simpleEnds t true)) := by
  induction s with
  | nil => simp [rowPictures, simpleEnds, wider_zero]
  | cons e s ih =>
    cases e <;> simp [rowPictures, ih, simpleEnds, Function.comp_def, wider_wider] <;> simp [wider]

/-- Vertical strands have no pictures. -/
theorem rowPictures_replicate (l : ℕ) : rowPictures (.replicate l .id) = [] := by
  induction l with
  | zero => rfl
  | succ l ih => simp [List.replicate_succ, rowPictures, ih]

/-- The pictures of a row between vertical strands. -/
theorem rowPictures_pad (l r : ℕ) (s : List Elementary) :
    rowPictures (pad l r s) = (rowPictures s).map (wider l r) := by
  simp [pad, rowPictures_append, rowPictures_replicate, simpleEnds_replicate_id, Function.comp_def,
    wider_wider]

/-- The row of a picture has this picture only. -/
theorem rowPictures_pictureRow (x : ℕ × (Bool ⊕ Bool) × ℕ) : rowPictures (pictureRow x) = [x] := by
  obtain ⟨l, (_ | _) | (_ | _), r⟩ := x <;>
    simp [pictureRow, rowPictures_pad, rowPictures, cross, wider, simpleEnds]

theorem pictures_append (w w' : List (List Elementary)) :
    pictures (w ++ w') = pictures w' ++ pictures w := by
  simp [pictures]

theorem pictures_map_pad (l r : ℕ) (w : List (List Elementary)) :
    pictures (w.map (pad l r)) = (pictures w).map (wider l r) := by
  simp [pictures, List.flatMap_map, List.map_flatMap, rowPictures_pad, ← List.map_reverse]

/-- The diagram in rows with given pictures, from below. -/
def pictureRows (P : List (ℕ × (Bool ⊕ Bool) × ℕ)) : List (List Elementary) :=
  (P.map pictureRow).reverse

theorem pictures_pictureRows (P : List (ℕ × (Bool ⊕ Bool) × ℕ)) : pictures (pictureRows P) = P := by
  simp [pictures, pictureRows, List.flatMap_map, rowPictures_pictureRow]

theorem pictureRows_append (P Q : List (ℕ × (Bool ⊕ Bool) × ℕ)) :
    pictureRows (P ++ Q) = pictureRows Q ++ pictureRows P := by
  simp [pictureRows]

theorem pictureRows_wider (l r : ℕ) (P : List (ℕ × (Bool ⊕ Bool) × ℕ)) :
    pictureRows (P.map (wider l r)) = (pictureRows P).map (pad l r) := by
  simp [pictureRows, pictureRow, pad_pad, wider]

/-- The pictures of slabs between vertical strands. -/
theorem map_slabPicture_map (L R : List Bool) (W : List (Slab sig)) :
    (W.map (Slab.addLeft L ∘ Slab.addRight R)).map slabPicture =
      (W.map slabPicture).map (wider L.length R.length) := by
  simp [slabPicture, wider, Slab.addLeft, Slab.addRight]

/-! ### Directions -/

/-- A slab can be put on top of a diagram with as many strands, whose directions may change. -/
theorem exists_slabs_append (h : IsPath u W v) (x : Slab sig) (hx : v.length = x.src.length) :
    ∃ (u' v' : List Bool) (W' : List (Slab sig)), IsPath u' W' v' ∧
      W'.map slabPicture = W.map slabPicture ++ [slabPicture x] ∧ u'.length = u.length ∧
        v'.length = x.tgt.length := by
  obtain ⟨u', W', x', hW', e, hx', hu⟩ := exists_src_eq h hx
  exact ⟨u', x'.tgt, W' ++ [x'], hW'.append ⟨rfl, rfl⟩, by simp [e, hx'], hu,
    FurtherTheory.CylinderValues.length_tgt_eq hx'⟩

/-- A row can be put on top of a diagram with as many strands. -/
theorem exists_slabs_row (s : List Elementary) {l r : ℕ} (h : IsPath u W v)
    (hv : v.length = l + simpleEnds s false + r) :
    ∃ (u' v' : List Bool) (W' : List (Slab sig)), IsPath u' W' v' ∧
      W'.map slabPicture = W.map slabPicture ++ (rowPictures s).map (wider l r) ∧
        u'.length = u.length ∧ v'.length = l + simpleEnds s true + r := by
  induction s generalizing l with
  | nil => exact ⟨u, v, W, h, by simp [rowPictures], rfl, hv⟩
  | cons e s ih =>
    obtain ⟨u₁, v₁, W₁, h₁, e₁, hu₁, hv₁⟩ := ih (l := l + e.ends false)
      (by simpa [simpleEnds, Nat.add_assoc] using hv)
    by_cases he : e = .id
    · subst he
      exact ⟨u₁, v₁, W₁, h₁, by simp [e₁, rowPictures, Function.comp_def, wider_wider], hu₁,
        by simpa [simpleEnds, Elementary.ends, Nat.add_assoc] using hv₁⟩
    · obtain ⟨g, hd, hc, he⟩ : ∃ g : Gen sig, e.ends false = g.dom.length ∧
          e.ends true = g.cod.length ∧ rowPictures (e :: s) =
            (rowPictures s).map (wider (e.ends false) 0) ++
              [slabPicture ⟨[], g, .replicate (simpleEnds s true) true⟩] := by
        cases e with
        | id => exact absurd rfl he
        | crossPos => exact ⟨.box (true, true, true), rfl, rfl, by simp [rowPictures, slabPicture]⟩
        | crossNeg => exact ⟨.box (false, true, true), rfl, rfl, by simp [rowPictures, slabPicture]⟩
        | max => exact ⟨.cap true, rfl, rfl, by simp [rowPictures, slabPicture]⟩
        | min => exact ⟨.cup true, rfl, rfl, by simp [rowPictures, slabPicture]⟩
      obtain ⟨u', v', W', h', e', hu', hv'⟩ := exists_slabs_append h₁
        ⟨.replicate l true, g, .replicate (simpleEnds s true + r) true⟩
        (by simp [hv₁, Slab.src, hd, Nat.add_assoc])
      refine ⟨u', v', W', h', ?_, hu'.trans hu₁, ?_⟩
      · simp [e', e₁, he, Function.comp_def, wider_wider]
        simp [slabPicture, wider]
      · simp [hv', Slab.tgt, simpleEnds, hc, Nat.add_assoc]

/-- Every diagram in rows can be directed. -/
theorem exists_slabs (h : IsSliced w m n) : ∃ (u v : List Bool) (W : List (Slab sig)),
    IsPath u W v ∧ W.map slabPicture = pictures w ∧ u.length = m ∧ v.length = n := by
  induction w generalizing n with
  | nil =>
    obtain rfl : m = n := h
    exact ⟨.replicate m true, .replicate m true, [], rfl, rfl, by simp, by simp⟩
  | cons s w ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨u, v, W, hW, e, rfl, hv⟩ := ih h
    obtain ⟨u', v', W', hW', e', hu', hv'⟩ := exists_slabs_row s (l := 0) (r := 0) hW (by simpa)
    exact ⟨u', v', W', hW', by simp [e', e, pictures, wider_zero], hu', by simpa using hv'⟩

/-- The row of a slab has as many ends as the slab. -/
theorem simpleEnds_pictureRow (x : Slab sig) :
    simpleEnds (pictureRow (slabPicture x)) false = x.src.length ∧
      simpleEnds (pictureRow (slabPicture x)) true = x.tgt.length := by
  rw [pictureRow, ends_pad, ends_pad]
  obtain ⟨l, ⟨_ | _, s, t⟩ | s | s, r⟩ := x <;>
    simp [slabPicture, simpleEnds, cross, Elementary.ends, Slab.src, Slab.tgt, Gen.dom, Gen.cod,
      Nat.add_assoc, Nat.add_comm 2]

/-- The rows of a word of slabs form a diagram. -/
theorem isSliced_pictureRows (h : IsPath u W v) :
    IsSliced (pictureRows (W.map slabPicture)) u.length v.length := by
  induction W generalizing u with
  | nil => exact congrArg List.length h
  | cons x W ih =>
    obtain ⟨rfl, h⟩ := h
    rw [List.map_cons, ← List.singleton_append, pictureRows_append]
    exact isSliced_stack (ih h)
      (isSliced_row (simpleEnds_pictureRow x).1 (simpleEnds_pictureRow x).2)

/-! ### Framed tangles of diagrams -/

/-- The framed tangle without directions that a diagram in rows draws: that of the diagram with some
directions of its strands. -/
def ofRows (w : List (List Elementary)) (h : IsSliced w m n) : UndirectedTangle m n :=
  have H := (exists_slabs h).choose_spec.choose_spec.choose_spec
  ofClass (stacking.wordClass _ H.1) H.2.2.1 H.2.2.2

/-- A diagram draws the framed tangle of the diagram with any directions of its strands. -/
theorem ofRows_eq (h : IsSliced w m n) (e : W.map slabPicture = pictures w) (hW : IsPath u W v)
    (hu : u.length = m) (hv : v.length = n) :
    ofRows w h = ofClass (stacking.wordClass W hW) hu hv :=
  have H := (exists_slabs h).choose_spec.choose_spec.choose_spec
  ofClass_wordClass_eq (H.2.1.trans e.symm) H.1 hW H.2.2.1 H.2.2.2 hu hv

/-- Every framed tangle without directions is drawn by a diagram in rows. -/
theorem exists_ofRows (x : UndirectedTangle m n) : ∃ w h, ofRows w h = x := by
  obtain ⟨v, w, f, rfl, rfl, rfl⟩ := exists_ofClass x
  obtain ⟨W, h, rfl⟩ := stacking.exists_wordClass_eq f
  exact ⟨_, isSliced_pictureRows h, ofRows_eq _ (pictures_pictureRows _).symm h rfl rfl⟩

/-- **Stacked diagrams draw stacked tangles.** -/
theorem comp_ofRows (h : IsSliced w k m) (h' : IsSliced w' m n) :
    comp (ofRows w h) (ofRows w' h') = ofRows (w' ++ w) (isSliced_stack h' h) := by
  obtain ⟨u, z, W, hW, e, hu, hz⟩ := exists_slabs (isSliced_stack h' h)
  obtain ⟨W₁, W₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.1 (e.trans (pictures_append w' w))
  obtain ⟨v, p₁, p₂⟩ := isPath_append_iff.1 hW
  obtain ⟨u', v', W', hW', e', hu', hv'⟩ := exists_slabs h
  have hv := (length_eq_of_map_eq p₁ hW' (hu.trans hu'.symm) (e₁.trans e'.symm)).trans hv'
  rw [ofRows_eq h e₁ p₁ hu hv, ofRows_eq h' e₂ p₂ hv hz, ofRows_eq _ e (p₁.append p₂) hu hz,
    comp_ofClass, stacking.wordClass_append p₁ p₂]
  rfl

/-- A diagram without pieces draws vertical strands. -/
theorem ofRows_eq_strands (h : IsSliced w n n) (e : pictures w = []) : ofRows w h = strands n :=
  (ofRows_eq (u := .replicate n true) (v := .replicate n true) (W := []) h e.symm rfl (by simp)
    (by simp)).trans (ofClass_strands _)

/-- No rows draw vertical strands. -/
theorem ofRows_nil (n : ℕ) : ofRows [] (rfl : n = n) = strands n :=
  ofRows_eq_strands _ rfl

/-- A row of vertical strands draws vertical strands. -/
theorem ofRows_replicate_id (h : IsSliced [List.replicate n Elementary.id] n n) :
    ofRows [List.replicate n Elementary.id] h = strands n :=
  ofRows_eq_strands h (by simp [pictures, rowPictures_replicate])

/-- **Vertical strands beside a diagram** draw vertical strands beside its tangle. -/
theorem tensor_ofRows (h : IsSliced w m n) (l r : ℕ)
    (h' : IsSliced (w.map (pad l r)) (l + (m + r)) (l + (n + r))) :
    tensor (strands l) (tensor (ofRows w h) (strands r)) = ofRows (w.map (pad l r)) h' := by
  obtain ⟨u, v, W, hW, e, rfl, rfl⟩ := exists_slabs h
  let L : List Bool := .replicate l true
  let R : List Bool := .replicate r true
  have hL : L.length = l := List.length_replicate
  have hR : R.length = r := List.length_replicate
  have hp : IsPath (L ++ (u ++ R)) (W.map (Slab.addLeft L ∘ Slab.addRight R)) (L ++ (v ++ R)) := by
    rw [← List.map_map]
    exact (hW.addRight R).addLeft L
  have hs : (W.map (Slab.addLeft L ∘ Slab.addRight R)).map slabPicture =
      pictures (w.map (pad l r)) := by
    rw [map_slabPicture_map, pictures_map_pad, e, hL, hR]
  have hc : stacking.wordClass _ hp = FramedHom.tensor (FramedHom.strands L)
      (FramedHom.tensor (stacking.wordClass W hW) (FramedHom.strands R)) :=
    (stacking.real_ofWord _ hp).symm.trans <|
      (congrArg stacking.real (ofWord_map L R hW hp)).trans <|
        (stacking.real_whiskerLeft (ofList L) (ofWord W hW ▷ ofList R)).trans <|
          congrArg (FramedHom.tensor _) <|
            (stacking.real_whiskerRight (ofWord W hW) (ofList R)).trans <|
              congrArg (FramedHom.tensor · _) (stacking.real_ofWord W hW)
  rw [ofRows_eq h e hW rfl rfl, ofRows_eq h' hs hp (by simp [hL, hR]) (by simp [hL, hR]),
    ← ofClass_strands hL, ← ofClass_strands hR, tensor_ofClass, tensor_ofClass, hc]

/-! ### Pieces -/

/-- The tangle of a diagram with one piece and no strands beside it. -/
theorem ofRows_singleton (g : Gen sig) (h : IsSliced w m n)
    (hw : pictures w = [slabPicture ⟨[], g, []⟩]) (hm : g.dom.length = m) (hn : g.cod.length = n) :
    ofRows w h = ofClass (genClass g) hm hn := by
  have hW : IsPath g.dom [⟨[], g, []⟩] g.cod := by
    rcases g with ⟨p, s, t⟩ | s | s <;> exact ⟨rfl, rfl⟩
  have e : stacking.wordClass _ hW = genClass g := (stacking.real_ofWord _ hW).symm.trans <| by
    rcases g with ⟨p, s, t⟩ | s | s
    exacts [stacking.eval_cross p s t, stacking.eval_cup s, stacking.eval_cap s]
  exact (ofRows_eq (W := [⟨[], g, []⟩]) h hw.symm hW hm hn).trans (congrArg (ofClass · hm hn) e)

/-- The row with a crossing draws a crossing, whatever its directions are. -/
theorem ofRows_cross (p s t : Bool) (h) :
    ofRows (m := 2) (n := 2) [[cross p]] (by cases p <;> decide) =
      mk (FramedTangleB.crossing p s t) h := by
  obtain ⟨s, rfl⟩ := Bool.not_bijective.surjective s
  obtain ⟨t, rfl⟩ := Bool.not_bijective.surjective t
  exact (ofRows_singleton (.box (p, s, t)) _ (by cases p <;> rfl) rfl rfl).trans
    (ofClass_eq_mk (FramedHom.isClassOf_mk _ _) _ _ _)

/-- The row with the crossing `crossPos` is the crossing with the strand from the bottom left in
front. -/
theorem ofRows_crossPos (s t : Bool) (h) :
    ofRows (m := 2) (n := 2) [[.crossPos]] (by decide) =
      mk (FramedTangleB.crossing true s t) h :=
  ofRows_cross true s t h

/-- The row with the crossing `crossNeg` is the opposite crossing. -/
theorem ofRows_crossNeg (s t : Bool) (h) :
    ofRows (m := 2) (n := 2) [[.crossNeg]] (by decide) =
      mk (FramedTangleB.crossing false s t) h :=
  ofRows_cross false s t h

/-- The row with a minimum is a cup. -/
theorem ofRows_min (s : Bool) (h) :
    ofRows (m := 0) (n := 2) [[.min]] (by decide) = mk (FramedTangleB.cup s) h :=
  (ofRows_singleton (.cup s) _ rfl rfl rfl).trans
    (ofClass_eq_mk (FramedHom.isClassOf_mk _ _) _ _ _)

/-- The row with a maximum is a cap. -/
theorem ofRows_max (s : Bool) (h) :
    ofRows (m := 2) (n := 0) [[.max]] (by decide) = mk (FramedTangleB.cap s) h :=
  (ofRows_singleton (.cap s) _ rfl rfl rfl).trans
    (ofClass_eq_mk (FramedHom.isClassOf_mk _ _) _ _ _)

end FurtherNotions.UndirectedTangle
