/-
Free abelian groups of finite rank with a degree label taken from a given set of integers: a model
of a graded additive category that admits exactly the translations the set allows.
-/
import Canon.Lemmas.GradedCategory.Gradings

/-!
# Free abelian groups with a degree label in a window

`LabelWindow S` is the full subcategory of `ShiftedLattice False` on the objects whose label lies
in the set `S` of integers: an object stands for a free abelian group of finite rank placed in a
degree that belongs to `S`, a morphism is an integer matrix, and every morphism has degree the
difference of the labels.

* `LabelWindow.hasZeroObject`, `LabelWindow.exists_bicone`: if `S` is not empty, there are a zero
  object and a direct sum of any two objects.
* `LabelWindow.exists_translate`, `LabelWindow.not_exists_translate`: an object with an index has
  a translate by `m` exactly when its label raised by `m` lies in `S`.
-/

open CategoryTheory Limits

/-- An object of `ShiftedLattice False` whose label lies in the set `S`: a free abelian group of
finite rank placed in a degree that belongs to `S`. -/
structure LabelWindow (S : Set ℤ) : Type 1 where
  /-- The group with its label. -/
  obj : ShiftedLattice False
  /-- The label lies in `S`. -/
  mem : obj.n ∈ S

namespace LabelWindow

variable {S : Set ℤ}

/-- A morphism is an integer matrix, as in `ShiftedLattice False`. -/
instance : Category.{0} (LabelWindow S) where
  Hom X Y := Matrix Y.obj.ι X.obj.ι ℤ
  id _ := 1
  comp f g := g * f
  id_comp f := Matrix.mul_one f
  comp_id f := Matrix.one_mul f
  assoc f g h := (Matrix.mul_assoc h g f).symm

/-- Morphisms are added entrywise. -/
instance : Preadditive (LabelWindow S) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Matrix Y.obj.ι X.obj.ι ℤ))
  add_comp _ _ _ f f' g := Matrix.mul_add g f f'
  comp_add _ _ _ f g g' := Matrix.add_mul g g' f

/-- Every morphism from `X` to `Y` has degree the difference of the labels, as in
`ShiftedLattice False`. -/
instance gradedPreadditive : GradedPreadditive (LabelWindow S) where
  homDeg X Y := ShiftedLattice.deg X.obj Y.obj
  isInternal X Y := ShiftedLattice.isInternal_deg X.obj Y.obj
  id_mem X := ShiftedLattice.id_mem_deg X.obj
  comp_mem hf hg := ShiftedLattice.comp_mem_deg hf hg

open GradedPreadditive

/-- A morphism has degree `s` exactly when `s` is the difference of the labels or it is zero. -/
theorem mem_homDeg_iff {X Y : LabelWindow S} {s : ℤ} {f : X ⟶ Y} :
    f ∈ homDeg X Y s ↔ s = Y.obj.n - X.obj.n ∨ f = 0 :=
  ShiftedLattice.mem_deg_iff (X := X.obj) (Y := Y.obj)

/-- If `S` has an element, the empty family with that label is a zero object. -/
theorem hasZeroObject {n : ℤ} (hn : n ∈ S) : HasZeroObject (LabelWindow S) := by
  refine ⟨⟨⟨⟨PEmpty, n, fun h => h.elim⟩, hn⟩, ?_⟩⟩
  rw [IsZero.iff_id_eq_zero]
  exact Matrix.ext fun i => i.elim

/-- Any two objects have a direct sum with any label `p` in `S`; its injections and projections
are homogeneous, as every morphism is. -/
theorem exists_bicone (X Y : LabelWindow S) {p : ℤ} (hp : p ∈ S) :
    ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit ∧ b.pt.obj.n = p := by
  obtain ⟨b, ⟨hb⟩, hn⟩ := ShiftedLattice.exists_bicone X.obj Y.obj p
  let b' : BinaryBicone X Y :=
    { pt := ⟨b.pt, hn ▸ hp⟩
      fst := b.fst
      snd := b.snd
      inl := b.inl
      inr := b.inr
      inl_fst := b.inl_fst
      inl_snd := b.inl_snd
      inr_fst := b.inr_fst
      inr_snd := b.inr_snd }
  have total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := IsBilimit.binary_total hb
  exact ⟨b', ⟨isBinaryBilimitOfTotal b' total⟩, hn⟩

/-- An object has a translate by `m` as soon as its label raised by `m` lies in `S`. -/
theorem exists_translate (X : LabelWindow S) {m : ℤ} (hm : X.obj.n + m ∈ S) :
    ∃ (Y : LabelWindow S) (e : X ≅ Y), e.hom ∈ homDeg X Y m := by
  let Y : LabelWindow S := ⟨{ ι := X.obj.ι, n := X.obj.n + m, nonempty := X.obj.nonempty }, hm⟩
  refine ⟨Y, ⟨(1 : Matrix X.obj.ι X.obj.ι ℤ), (1 : Matrix X.obj.ι X.obj.ι ℤ), Matrix.one_mul _,
    Matrix.one_mul _⟩, mem_homDeg_iff.2 (Or.inl ?_)⟩
  change m = X.obj.n + m - X.obj.n
  ring

/-- An object with an index has no translate by `m` if its label raised by `m` is not in `S`. -/
theorem not_exists_translate (X : LabelWindow S) (i : X.obj.ι) {m : ℤ} (hm : X.obj.n + m ∉ S) :
    ¬ ∃ (Y : LabelWindow S) (e : X ≅ Y), e.hom ∈ homDeg X Y m := by
  rintro ⟨Y, e, he⟩
  rcases mem_homDeg_iff.1 he with h | h
  · exact hm (by rw [h]; simpa using Y.mem)
  · have h1 : (𝟙 X : X ⟶ X) = 0 := by rw [← e.hom_inv_id, h, zero_comp]
    exact ShiftedLattice.id_ne_zero X.obj i h1

/-- The free abelian group of rank one with label `n`. -/
def line {n : ℤ} (hn : n ∈ S) : LabelWindow S := ⟨ShiftedLattice.line False n, hn⟩

end LabelWindow
