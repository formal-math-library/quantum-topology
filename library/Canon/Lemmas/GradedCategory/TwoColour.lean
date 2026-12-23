/-
A preadditive category with degrees on its morphisms, a zero object and direct sums of all pairs
of objects, in which one pair has no direct sum with homogeneous injections and projections.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A graded category whose direct sums are not homogeneous

The objects of `TwoColour` are the finite types `ι`, which stand for the pairs `(ℤ^ι, ℤ^ι)` of
free abelian groups; a morphism `ι → κ` is a pair of integer matrices, and composition is the
product of matrices in each entry. The first entry of a morphism has degree `0`; the second has
degree `shift κ - shift ι`, where `shift ι` is `1` for `ι` with at least two elements and `0`
otherwise.

* `TwoColour.isInternal_deg`, `TwoColour.id_mem_deg`, `TwoColour.comp_mem_deg`: the degrees form a
  grading of the hom groups, compatible with identities and composition.
* `TwoColour.hasZeroObject`, `TwoColour.exists_bicone`: there is a zero object, and any two
  objects have a direct sum.
* `TwoColour.not_exists_homogeneous_bicone`: the one-point object has no direct sum with itself
  whose injections and projections are homogeneous.
-/

open CategoryTheory Limits

/-- A finite type `ι`, standing for the pair `(ℤ^ι, ℤ^ι)` of free abelian groups. -/
structure TwoColour : Type 1 where
  /-- The index type. -/
  ι : Type
  /-- The index type is finite. -/
  [fintype : Fintype ι]
  /-- Equality of indices is decidable. -/
  [decidableEq : DecidableEq ι]

namespace TwoColour

/-- The index type of an object is finite. -/
instance (X : TwoColour) : Fintype X.ι := X.fintype

/-- Equality of the indices of an object is decidable. -/
instance (X : TwoColour) : DecidableEq X.ι := X.decidableEq

/-- A morphism is a pair of integer matrices; composition is the product in each entry. -/
instance : Category.{0} TwoColour where
  Hom X Y := Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ
  id _ := (1, 1)
  comp f g := (g.1 * f.1, g.2 * f.2)
  id_comp f := Prod.ext (Matrix.mul_one f.1) (Matrix.mul_one f.2)
  comp_id f := Prod.ext (Matrix.one_mul f.1) (Matrix.one_mul f.2)
  assoc f g h := Prod.ext (Matrix.mul_assoc h.1 g.1 f.1).symm (Matrix.mul_assoc h.2 g.2 f.2).symm

/-- The first matrix of a composite. -/
theorem comp_fst {X Y Z : TwoColour} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : Matrix Z.ι X.ι ℤ × Matrix Z.ι X.ι ℤ).1 =
      (g : Matrix Z.ι Y.ι ℤ × Matrix Z.ι Y.ι ℤ).1 * (f : Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ).1 :=
  rfl

/-- The second matrix of a composite. -/
theorem comp_snd {X Y Z : TwoColour} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : Matrix Z.ι X.ι ℤ × Matrix Z.ι X.ι ℤ).2 =
      (g : Matrix Z.ι Y.ι ℤ × Matrix Z.ι Y.ι ℤ).2 * (f : Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ).2 :=
  rfl

/-- Morphisms are added entrywise. -/
instance : Preadditive TwoColour where
  homGroup X Y := inferInstanceAs (AddCommGroup (Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ))
  add_comp _ _ _ f f' g := Prod.ext (Matrix.mul_add g.1 f.1 f'.1) (Matrix.mul_add g.2 f.2 f'.2)
  comp_add _ _ _ f g g' := Prod.ext (Matrix.add_mul g.1 g'.1 f.1) (Matrix.add_mul g.2 g'.2 f.2)

/-- The shift of an object: `1` if it has at least two indices, `0` otherwise. -/
def shift (X : TwoColour) : ℤ := if 2 ≤ Fintype.card X.ι then 1 else 0

/-- The morphisms of degree `s`: the first matrix vanishes unless `s = 0`, the second unless
`s = shift Y - shift X`. -/
def deg (X Y : TwoColour) (s : ℤ) : AddSubgroup (X ⟶ Y) where
  carrier := {f | (s ≠ 0 → (f : Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ).1 = 0) ∧
    (s ≠ Y.shift - X.shift → (f : Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ).2 = 0)}
  add_mem' := fun hf hg =>
    ⟨fun h => (congrArg₂ (· + ·) (hf.1 h) (hg.1 h)).trans (add_zero 0),
      fun h => (congrArg₂ (· + ·) (hf.2 h) (hg.2 h)).trans (add_zero 0)⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  neg_mem' := fun hf =>
    ⟨fun h => (congrArg Neg.neg (hf.1 h)).trans neg_zero,
      fun h => (congrArg Neg.neg (hf.2 h)).trans neg_zero⟩

/-- Membership in the morphisms of degree `s`. -/
theorem mem_deg {X Y : TwoColour} {s : ℤ} {f : X ⟶ Y} :
    f ∈ deg X Y s ↔ (s ≠ 0 → (f : Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ).1 = 0) ∧
      (s ≠ Y.shift - X.shift → (f : Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ).2 = 0) :=
  Iff.rfl

/-- The identity has degree `0`. -/
theorem id_mem_deg (X : TwoColour) : 𝟙 X ∈ deg X X 0 :=
  ⟨fun h => absurd rfl h, fun h => absurd (sub_self _).symm h⟩

/-- Degrees add under composition. -/
theorem comp_mem_deg {X Y Z : TwoColour} {s t : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ∈ deg X Y s)
    (hg : g ∈ deg Y Z t) : f ≫ g ∈ deg X Z (s + t) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [comp_fst]
    by_cases hs : s = 0
    · rw [hg.1 (fun ht => h (by rw [hs, ht, add_zero])), Matrix.zero_mul]
    · rw [hf.1 hs, Matrix.mul_zero]
  · rw [comp_snd]
    by_cases hs : s = Y.shift - X.shift
    · rw [hg.2 (fun ht => h (by rw [hs, ht]; ring)), Matrix.zero_mul]
    · rw [hf.2 hs, Matrix.mul_zero]

/-- The degrees are independent. -/
theorem iSupIndep_deg (X Y : TwoColour) : iSupIndep (deg X Y) := by
  intro s
  rw [AddSubgroup.disjoint_def]
  intro f hf hf'
  let K : AddSubgroup (X ⟶ Y) :=
    { carrier := {g | (s = 0 → (g : Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ).1 = 0) ∧
        (s = Y.shift - X.shift → (g : Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ).2 = 0)}
      add_mem' := fun hf hg =>
        ⟨fun h => (congrArg₂ (· + ·) (hf.1 h) (hg.1 h)).trans (add_zero 0),
          fun h => (congrArg₂ (· + ·) (hf.2 h) (hg.2 h)).trans (add_zero 0)⟩
      zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
      neg_mem' := fun hf =>
        ⟨fun h => (congrArg Neg.neg (hf.1 h)).trans neg_zero,
          fun h => (congrArg Neg.neg (hf.2 h)).trans neg_zero⟩ }
  have hK : ⨆ (t : ℤ) (_ : t ≠ s), deg X Y t ≤ K :=
    iSup₂_le fun t ht g hg =>
      ⟨fun h => hg.1 (fun h' => ht (h'.trans h.symm)), fun h => hg.2 (fun h' => ht (h'.trans h.symm))⟩
  have hfK := hK hf'
  have h1 : (f : Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ).1 = 0 := by
    by_cases hs : s = 0
    · exact hfK.1 hs
    · exact hf.1 hs
  have h2 : (f : Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ).2 = 0 := by
    by_cases hs : s = Y.shift - X.shift
    · exact hfK.2 hs
    · exact hf.2 hs
  exact Prod.ext h1 h2

/-- Every hom group is the internal direct sum of its degrees. -/
theorem isInternal_deg (X Y : TwoColour) : DirectSum.IsInternal (deg X Y) := by
  refine ⟨(iSupIndep_deg X Y).dfinsuppSumAddHom_injective, fun f => ?_⟩
  have h1 : (((f : Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ).1, 0) : X ⟶ Y) ∈ deg X Y 0 :=
    ⟨fun h => absurd rfl h, fun _ => rfl⟩
  have h2 : ((0, (f : Matrix Y.ι X.ι ℤ × Matrix Y.ι X.ι ℤ).2) : X ⟶ Y) ∈
      deg X Y (Y.shift - X.shift) :=
    ⟨fun _ => rfl, fun h => absurd rfl h⟩
  refine ⟨DirectSum.of (fun s => deg X Y s) 0 ⟨_, h1⟩ +
    DirectSum.of (fun s => deg X Y s) (Y.shift - X.shift) ⟨_, h2⟩, ?_⟩
  rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
  exact Prod.ext (add_zero _) (zero_add _)

/-- The empty type is a zero object. -/
theorem hasZeroObject : HasZeroObject TwoColour := by
  refine ⟨⟨⟨PEmpty⟩, ?_⟩⟩
  rw [IsZero.iff_id_eq_zero]
  exact Prod.ext (Matrix.ext fun i => i.elim) (Matrix.ext fun i => i.elim)

/-- Any two objects have a direct sum: the disjoint union of the index types. -/
theorem exists_bicone (X Y : TwoColour) : ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit := by
  let b : BinaryBicone X Y :=
    { pt := ⟨X.ι ⊕ Y.ι⟩
      fst := (Matrix.fromCols 1 0, Matrix.fromCols 1 0)
      snd := (Matrix.fromCols 0 1, Matrix.fromCols 0 1)
      inl := (Matrix.fromRows 1 0, Matrix.fromRows 1 0)
      inr := (Matrix.fromRows 0 1, Matrix.fromRows 0 1)
      inl_fst := Prod.ext
        (show Matrix.fromCols 1 0 * Matrix.fromRows 1 0 = (1 : Matrix X.ι X.ι ℤ) by
          simp [Matrix.fromCols_mul_fromRows])
        (show Matrix.fromCols 1 0 * Matrix.fromRows 1 0 = (1 : Matrix X.ι X.ι ℤ) by
          simp [Matrix.fromCols_mul_fromRows])
      inl_snd := Prod.ext
        (show Matrix.fromCols 0 1 * Matrix.fromRows 1 0 = (0 : Matrix Y.ι X.ι ℤ) by
          simp [Matrix.fromCols_mul_fromRows])
        (show Matrix.fromCols 0 1 * Matrix.fromRows 1 0 = (0 : Matrix Y.ι X.ι ℤ) by
          simp [Matrix.fromCols_mul_fromRows])
      inr_fst := Prod.ext
        (show Matrix.fromCols 1 0 * Matrix.fromRows 0 1 = (0 : Matrix X.ι Y.ι ℤ) by
          simp [Matrix.fromCols_mul_fromRows])
        (show Matrix.fromCols 1 0 * Matrix.fromRows 0 1 = (0 : Matrix X.ι Y.ι ℤ) by
          simp [Matrix.fromCols_mul_fromRows])
      inr_snd := Prod.ext
        (show Matrix.fromCols 0 1 * Matrix.fromRows 0 1 = (1 : Matrix Y.ι Y.ι ℤ) by
          simp [Matrix.fromCols_mul_fromRows])
        (show Matrix.fromCols 0 1 * Matrix.fromRows 0 1 = (1 : Matrix Y.ι Y.ι ℤ) by
          simp [Matrix.fromCols_mul_fromRows]) }
  refine ⟨b, ⟨isBinaryBilimitOfTotal b (Prod.ext ?_ ?_)⟩⟩
  · change Matrix.fromRows 1 0 * Matrix.fromCols 1 0 + Matrix.fromRows 0 1 * Matrix.fromCols 0 1 =
      (1 : Matrix (X.ι ⊕ Y.ι) (X.ι ⊕ Y.ι) ℤ)
    rw [Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
    simp [Matrix.fromBlocks_one]
  · change Matrix.fromRows 1 0 * Matrix.fromCols 1 0 + Matrix.fromRows 0 1 * Matrix.fromCols 0 1 =
      (1 : Matrix (X.ι ⊕ Y.ι) (X.ι ⊕ Y.ι) ℤ)
    rw [Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
    simp [Matrix.fromBlocks_one]

/-- The object with one index. -/
def point : TwoColour := ⟨PUnit⟩

/-- The one-point object has no direct sum with itself whose injections and projections are
homogeneous: a direct sum has two indices, so that the first matrix of an injection has degree
`0` and the second has degree `1`, and neither matrix vanishes. -/
theorem not_exists_homogeneous_bicone :
    ¬ ∃ b : BinaryBicone point point, Nonempty b.IsBilimit ∧ (∃ s, b.fst ∈ deg b.pt point s) ∧
      (∃ s, b.snd ∈ deg b.pt point s) ∧ (∃ s, b.inl ∈ deg point b.pt s) ∧
        ∃ s, b.inr ∈ deg point b.pt s := by
  rintro ⟨b, ⟨hb⟩, -, -, ⟨s, hs⟩, -⟩
  have hcard : Fintype.card b.pt.ι = 2 := by
    have ht := congrArg (fun f : b.pt ⟶ b.pt =>
      Matrix.trace (f : Matrix b.pt.ι b.pt.ι ℤ × Matrix b.pt.ι b.pt.ι ℤ).1) (IsBilimit.binary_total hb)
    have h1 := congrArg (fun f : point ⟶ point =>
      Matrix.trace (f : Matrix point.ι point.ι ℤ × Matrix point.ι point.ι ℤ).1) b.inl_fst
    have h2 := congrArg (fun f : point ⟶ point =>
      Matrix.trace (f : Matrix point.ι point.ι ℤ × Matrix point.ι point.ι ℤ).1) b.inr_snd
    change Matrix.trace ((b.inl : Matrix _ _ ℤ × Matrix _ _ ℤ).1 *
      (b.fst : Matrix _ _ ℤ × Matrix _ _ ℤ).1 + (b.inr : Matrix _ _ ℤ × Matrix _ _ ℤ).1 *
        (b.snd : Matrix _ _ ℤ × Matrix _ _ ℤ).1) = Matrix.trace (1 : Matrix b.pt.ι b.pt.ι ℤ) at ht
    change Matrix.trace ((b.fst : Matrix _ _ ℤ × Matrix _ _ ℤ).1 *
      (b.inl : Matrix _ _ ℤ × Matrix _ _ ℤ).1) = Matrix.trace (1 : Matrix PUnit PUnit ℤ) at h1
    change Matrix.trace ((b.snd : Matrix _ _ ℤ × Matrix _ _ ℤ).1 *
      (b.inr : Matrix _ _ ℤ × Matrix _ _ ℤ).1) = Matrix.trace (1 : Matrix PUnit PUnit ℤ) at h2
    rw [Matrix.trace_add, Matrix.trace_mul_comm, h1, Matrix.trace_mul_comm
      (b.inr : Matrix _ _ ℤ × Matrix _ _ ℤ).1, h2, Matrix.trace_one, Matrix.trace_one] at ht
    simp only [Fintype.card_punit, Nat.cast_one] at ht
    exact_mod_cast ht.symm
  have hpoint : point.shift = 0 := by decide
  have hshift : b.pt.shift - point.shift = 1 := by
    rw [hpoint, sub_zero, shift, if_pos hcard.ge]
  have hne1 : (b.inl : Matrix b.pt.ι point.ι ℤ × Matrix b.pt.ι point.ι ℤ).1 ≠ 0 := by
    intro h0
    have h := congrArg (fun f : point ⟶ point =>
      (f : Matrix point.ι point.ι ℤ × Matrix point.ι point.ι ℤ).1) b.inl_fst
    change (b.fst : Matrix _ _ ℤ × Matrix _ _ ℤ).1 * (b.inl : Matrix _ _ ℤ × Matrix _ _ ℤ).1 =
      (1 : Matrix PUnit PUnit ℤ) at h
    rw [h0, Matrix.mul_zero] at h
    exact absurd (congrFun (congrFun h PUnit.unit) PUnit.unit : (0 : ℤ) = 1) (by decide)
  have hne2 : (b.inl : Matrix b.pt.ι point.ι ℤ × Matrix b.pt.ι point.ι ℤ).2 ≠ 0 := by
    intro h0
    have h := congrArg (fun f : point ⟶ point =>
      (f : Matrix point.ι point.ι ℤ × Matrix point.ι point.ι ℤ).2) b.inl_fst
    change (b.fst : Matrix _ _ ℤ × Matrix _ _ ℤ).2 * (b.inl : Matrix _ _ ℤ × Matrix _ _ ℤ).2 =
      (1 : Matrix PUnit PUnit ℤ) at h
    rw [h0, Matrix.mul_zero] at h
    exact absurd (congrFun (congrFun h PUnit.unit) PUnit.unit : (0 : ℤ) = 1) (by decide)
  have hs0 : s = 0 := by
    by_contra h
    exact hne1 (hs.1 h)
  have hs1 : s = 1 := by
    by_contra h
    exact hne2 (hs.2 (by rw [hshift]; exact h))
  omega

end TwoColour
