import Canon.Lemmas.HigherCat.IteratedSpans.Slice

/-!
# Shapes of iterated spans on the two sides of a place

A direction with `a + b` steps is cut at the place `a` into the first `a` and the last `b` steps.
The shapes that begin at the latest at `a` have a part in the first steps, and those that end at the
earliest at `a` have one in the last steps.

## Main definitions

* `HigherCat.stepsBefore a b`, `HigherCat.stepsAfter a b`: the first `a` and the last `b` steps.
* `HigherCat.toBefore a b`, `HigherCat.toAfter a b`: the nearest places in these steps.

## Main results

* `HigherCat.SpanShape.isCut_steps`: a shape that contains the place is cut into its two parts.
-/

open CategoryTheory Simplicial

namespace HigherCat

variable (a b : ℕ)

/-- The first `a` of `a + b` steps. -/
abbrev stepsBefore : ⦋a⦌ ⟶ ⦋a + b⦌ := SimplexCategory.subinterval 0 a (by omega)

/-- The last `b` of `a + b` steps. -/
abbrev stepsAfter : ⦋b⦌ ⟶ ⦋a + b⦌ := SimplexCategory.subinterval a b le_rfl

/-- The nearest place in the first `a` of `a + b` steps. -/
def toBefore : ⦋a + b⦌ ⟶ ⦋a⦌ :=
  SimplexCategory.mkHom ⟨fun u => ⟨min u a, by omega⟩, fun _ _ h =>
    Fin.mk_le_mk.2 (min_le_min_right a h)⟩

/-- The nearest place in the last `b` of `a + b` steps. -/
def toAfter : ⦋a + b⦌ ⟶ ⦋b⦌ :=
  SimplexCategory.mkHom ⟨fun u => ⟨u - a, by omega⟩, fun _ _ h =>
    Fin.mk_le_mk.2 (Nat.sub_le_sub_right h a)⟩

/-- The last place of `a` steps. -/
abbrev lastPlace : ⦋0⦌ ⟶ ⦋a⦌ := SimplexCategory.const _ _ (Fin.last a)

theorem stepsBefore_toBefore : stepsBefore a b ≫ toBefore a b = 𝟙 _ := by
  ext u
  exact min_eq_left (Nat.le_of_lt_succ u.isLt)

theorem stepsAfter_toAfter : stepsAfter a b ≫ toAfter a b = 𝟙 _ := by
  ext u
  exact Nat.add_sub_cancel ..

theorem const_stepsAfter :
    SimplexCategory.const ⦋0⦌ ⦋b⦌ 0 ≫ stepsAfter a b = lastPlace a ≫ stepsBefore a b := by
  ext u
  exact Nat.zero_add a

variable {n : ℕ} (m : SegalGamma) (i : Fin n) (k : Fin n → SimplexCategory)

/-- The shapes of a grid with `l` steps in direction `i`. -/
abbrev SliceShape (l : ℕ) : Type := SpanShape m ((sliceFunctor i k).obj ⦋l⦌)

variable {m i k a b} {c d : ℕ}

namespace SpanShape

/-- The ends of the interval of a shape in the direction that varies. -/
theorem val_slice {f : ⦋c⦌ ⟶ ⦋d⦌} {φ : ℕ → ℕ} (hf : ∀ u, (f.toOrderHom u : ℕ) = φ u)
    (x : SliceShape m i k c) : (((slice i k f x).box i).fst : ℕ) = φ (x.box i).fst ∧
      (((slice i k f x).box i).snd : ℕ) = φ (x.box i).snd := by
  have h : ∀ (G : SimplexCategory ⥤ SimplexCategory) (_ : G = 𝟭 _)
      (u : Fin ((G.obj ⦋c⦌).len + 1)), ((G.map f).toOrderHom u : ℕ) = φ u := by
    rintro _ rfl u
    exact hf u
  exact ⟨h _ (sliceFunctor_comp_eval i k) _, h _ (sliceFunctor_comp_eval i k) _⟩

/-- The interval of a shape ends at the latest at the last place. -/
theorem snd_le (x : SliceShape m i k c) : ((x.box i).snd : ℕ) ≤ c := by
  have h : ∀ G : SimplexCategory ⥤ SimplexCategory, G = 𝟭 _ →
      ∀ u : Fin ((G.obj ⦋c⦌).len + 1), (u : ℕ) ≤ c := by
    rintro _ rfl u
    exact Nat.le_of_lt_succ u.isLt
  exact h _ (sliceFunctor_comp_eval i k) _

/-- Images of shapes that differ in one direction only are compared in this direction. -/
theorem slice_le_slice {f g : ⦋c⦌ ⟶ ⦋d⦌} {φ ψ : ℕ → ℕ} (hf : ∀ u, (f.toOrderHom u : ℕ) = φ u)
    (hg : ∀ u, (g.toOrderHom u : ℕ) = ψ u) {x y : SliceShape m i k c}
    (h : ∀ j ≠ i, x.box j = y.box j) (hl : x.labels = y.labels) :
    slice i k f x ≤ slice i k g y ↔
      ψ (y.box i).fst ≤ φ (x.box i).fst ∧ φ (x.box i).snd ≤ ψ (y.box i).snd := by
  rw [← (val_slice hf x).1, ← (val_slice hf x).2, ← (val_slice hg y).1, ← (val_slice hg y).2]
  refine ⟨fun h => h.1 i, fun h' => ⟨fun j => ?_, hl.le⟩⟩
  obtain rfl | hj := eq_or_ne j i
  · exact h'
  · exact (slice_box_of_ne hj f g x).le.trans_eq
      (congrArg (NonemptyInterval.map ((sliceFunctor i k).map g j).toOrderHom) (h j hj))

theorem slice_toBefore (x : SliceShape m i k a) :
    slice i k (toBefore a b) (slice i k (stepsBefore a b) x) = x := by
  rw [← slice_comp, stepsBefore_toBefore, slice_id]

theorem slice_toAfter (x : SliceShape m i k b) :
    slice i k (toAfter a b) (slice i k (stepsAfter a b) x) = x := by
  rw [← slice_comp, stepsAfter_toAfter, slice_id]

theorem slice_toPlace (x : SliceShape m i k 0) : slice i k (SimplexCategory.const _ _ 0)
    (slice i k (stepsBefore a b) (slice i k (lastPlace a) x)) = x := by
  rw [← slice_comp, ← slice_comp, Subsingleton.elim (_ ≫ _) (𝟙 _), slice_id]

variable {x : SliceShape m i k (a + b)}

/-- A shape has a part in the first steps if it begins at the latest at their last place. -/
theorem slice_before_le_iff :
    slice i k (stepsBefore a b) (slice i k (toBefore a b) x) ≤ x ↔ ((x.box i).fst : ℕ) ≤ a := by
  have h := slice_le_slice (f := toBefore a b ≫ stepsBefore a b) (g := 𝟙 _)
    (φ := fun u => min u a) (ψ := id) (fun _ => rfl) (fun _ => rfl) (x := x) (fun _ _ => rfl) rfl
  rw [slice_comp, slice_id] at h
  exact h.trans (by simp)

/-- A shape has a part in the last steps if it ends at the earliest at their first place. -/
theorem slice_after_le_iff :
    slice i k (stepsAfter a b) (slice i k (toAfter a b) x) ≤ x ↔ a ≤ ((x.box i).snd : ℕ) := by
  have h := slice_le_slice (f := toAfter a b ≫ stepsAfter a b) (g := 𝟙 _)
    (φ := fun u => u - a + a) (ψ := id) (fun _ => rfl) (fun _ => rfl) (x := x) (fun _ _ => rfl) rfl
  rw [slice_comp, slice_id] at h
  exact h.trans (by dsimp; omega)

/-- A shape contains the common place of the first and the last steps if it has a part in both. -/
theorem slice_place_le_iff : slice i k (stepsBefore a b) (slice i k (lastPlace a)
    (slice i k (SimplexCategory.const _ _ 0) x)) ≤ x ↔
      ((x.box i).fst : ℕ) ≤ a ∧ a ≤ ((x.box i).snd : ℕ) := by
  have h := slice_le_slice (f := SimplexCategory.const _ _ 0 ≫ lastPlace a ≫ stepsBefore a b)
    (g := 𝟙 _) (φ := fun _ => a) (ψ := id) (fun _ => rfl) (fun _ => rfl) (x := x) (fun _ _ => rfl)
    rfl
  rw [slice_comp, slice_comp, slice_id] at h
  exact h

theorem le_slice_before (h : ((x.box i).snd : ℕ) ≤ a) :
    x ≤ slice i k (stepsBefore a b) (slice i k (toBefore a b) x) := by
  have h := (slice_le_slice (f := 𝟙 _) (g := toBefore a b ≫ stepsBefore a b) (φ := id)
    (ψ := fun u => min u a) (fun _ => rfl) (fun _ => rfl) (x := x) (fun _ _ => rfl) rfl).2
      ⟨min_le_left _ _, le_min le_rfl h⟩
  rwa [slice_comp, slice_id] at h

theorem le_slice_after (h : a ≤ ((x.box i).fst : ℕ)) :
    x ≤ slice i k (stepsAfter a b) (slice i k (toAfter a b) x) := by
  have h := (slice_le_slice (f := 𝟙 _) (g := toAfter a b ≫ stepsAfter a b) (φ := id)
    (ψ := fun u => u - a + a) (fun _ => rfl) (fun _ => rfl) (x := x) (fun _ _ => rfl) rfl).2
      ⟨(Nat.sub_add_cancel h).le, le_tsub_add⟩
  rwa [slice_comp, slice_id] at h

/-- The common place is the last one of the part in the first steps. -/
theorem slice_lastPlace_le (h : a ≤ ((x.box i).snd : ℕ)) :
    slice i k (lastPlace a) (slice i k (SimplexCategory.const _ _ 0) x) ≤
      slice i k (toBefore a b) x := by
  have h := (slice_le_slice (f := SimplexCategory.const _ _ 0 ≫ lastPlace a) (g := toBefore a b)
    (φ := fun _ => a) (ψ := fun u => min u a) (fun _ => rfl) (fun _ => rfl) (x := x)
    (fun _ _ => rfl) rfl).2 ⟨min_le_right _ _, le_min h le_rfl⟩
  rwa [slice_comp] at h

/-- The common place is the first one of the part in the last steps. -/
theorem slice_firstPlace_le (h : ((x.box i).fst : ℕ) ≤ a) :
    slice i k (SimplexCategory.const _ _ 0) (slice i k (SimplexCategory.const _ ⦋0⦌ 0) x) ≤
      slice i k (toAfter a b) x := by
  have h := (slice_le_slice (f := SimplexCategory.const _ ⦋0⦌ 0 ≫ SimplexCategory.const _ _ 0)
    (g := toAfter a b) (φ := fun _ => 0) (ψ := fun u => u - a) (fun _ => rfl) (fun _ => rfl)
    (x := x) (fun _ _ => rfl) rfl).2 ⟨(Nat.sub_eq_zero_of_le h).le, Nat.zero_le _⟩
  rwa [slice_comp] at h

theorem slice_before_le (y : SliceShape m i k a) (x : SliceShape m i k (a + b))
    (h : slice i k (stepsBefore a b) y ≤ x) :
    slice i k (stepsBefore a b) (slice i k (toBefore a b) x) ≤ x :=
  slice_before_le_iff.2 ((Fin.le_def.1 (h.1 i).1).trans
    (((val_slice (φ := id) (fun _ => rfl) y).1.trans_le
      (Fin.le_def.1 (y.box i).fst_le_snd)).trans y.snd_le))

theorem slice_after_le (y : SliceShape m i k b) (x : SliceShape m i k (a + b))
    (h : slice i k (stepsAfter a b) y ≤ x) :
    slice i k (stepsAfter a b) (slice i k (toAfter a b) x) ≤ x :=
  slice_after_le_iff.2 (((Nat.le_add_left _ _).trans_eq
    (val_slice (φ := (· + a)) (fun _ => rfl) y).2.symm).trans (Fin.le_def.1 (h.1 i).2))

theorem slice_place_le (y : SliceShape m i k 0) (x : SliceShape m i k (a + b))
    (h : slice i k (stepsBefore a b) (slice i k (lastPlace a) y) ≤ x) :
    slice i k (stepsBefore a b) (slice i k (lastPlace a)
      (slice i k (SimplexCategory.const _ _ 0) x)) ≤ x := by
  have e := val_slice (f := lastPlace a ≫ stepsBefore a b) (φ := fun _ => a) (fun _ => rfl) y
  rw [slice_comp] at e
  exact slice_place_le_iff.2 ⟨(Fin.le_def.1 (h.1 i).1).trans_eq e.1,
    e.2.symm.trans_le (Fin.le_def.1 (h.1 i).2)⟩

/-- The first steps meet the last ones in their first place only. -/
theorem slice_before_toAfter_le (x : SliceShape m i k a) :
    slice i k (toAfter a b) (slice i k (stepsBefore a b) x) ≤ slice i k
      (SimplexCategory.const _ _ 0) (slice i k (SimplexCategory.const _ ⦋0⦌ 0)
        (slice i k (stepsBefore a b) x)) := by
  simp only [← slice_comp]
  exact (slice_le_slice (φ := fun u => u - a) (ψ := fun _ => 0) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) rfl).2 ⟨Nat.zero_le _, (Nat.sub_eq_zero_of_le x.snd_le).le⟩

/-- The last steps meet the first ones in their last place only. -/
theorem slice_after_toBefore_le (x : SliceShape m i k b) :
    slice i k (toBefore a b) (slice i k (stepsAfter a b) x) ≤ slice i k (lastPlace a)
      (slice i k (SimplexCategory.const _ _ 0) (slice i k (stepsAfter a b) x)) := by
  simp only [← slice_comp]
  exact (slice_le_slice (φ := fun u => min (u + a) a) (ψ := fun _ => a) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) rfl).2 ⟨le_min (Nat.le_add_left _ _) le_rfl, min_le_right _ _⟩

/-- A shape that contains the common place of the first and the last steps is cut there. -/
theorem isCut_steps (h₁ : ((x.box i).fst : ℕ) ≤ a) (h₂ : a ≤ ((x.box i).snd : ℕ)) :
    IsCut i x (slice i k (stepsBefore a b) (slice i k (toBefore a b) x))
      (slice i k (stepsAfter a b) (slice i k (toAfter a b) x))
      (slice i k (stepsBefore a b) (slice i k (lastPlace a)
        (slice i k (SimplexCategory.const _ _ 0) x))) := by
  obtain ⟨hy, hy'⟩ := val_slice (f := toBefore a b ≫ stepsBefore a b) (φ := fun u => min u a)
    (fun _ => rfl) x
  obtain ⟨hz, hz'⟩ := val_slice (f := toAfter a b ≫ stepsAfter a b) (φ := fun u => u - a + a)
    (fun _ => rfl) x
  obtain ⟨hw, hw'⟩ := val_slice (f := SimplexCategory.const _ _ 0 ≫ lastPlace a ≫ stepsBefore a b)
    (φ := fun _ => a) (fun _ => rfl) x
  have ho {j : Fin n} (hj : j ≠ i) (f : ⦋a + b⦌ ⟶ ⦋a + b⦌) : (slice i k f x).box j = x.box j := by
    rw [slice_box_of_ne hj f (𝟙 _), slice_id]
  simp only [← slice_comp]
  exact
    { left_fst := Fin.ext (hy.trans (min_eq_left h₁))
      left_snd := Fin.ext (hy'.trans ((min_eq_right h₂).trans hw.symm))
      right_fst := Fin.ext (hz.trans ((congrArg (· + a) (Nat.sub_eq_zero_of_le h₁)).trans
        ((Nat.zero_add a).trans hw'.symm)))
      right_snd := Fin.ext (hz'.trans (Nat.sub_add_cancel h₂))
      place := Fin.ext (hw.trans hw'.symm)
      others := fun _ hj => ⟨ho hj _, ho hj _, ho hj _⟩
      labels := ⟨rfl, rfl, rfl⟩ }

end SpanShape

end HigherCat
