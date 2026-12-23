import Canon.Lemmas.KazhdanWenzl.FullColumns
import Canon.Lemmas.KazhdanWenzl.PieriTransfer
import Mathlib.Data.Nat.ModEq

/-!
# The simple objects of a Pieri system of `SL_n` and the diagrams with fewer than `n` rows

Let `P` be a Pieri system for an object `X` of a linear monoidal category whose labels of level
`m` are the Young diagrams with `m` cells and at most `n` rows, `n` positive, and suppose that

* the object of a diagram with a column of length `n` added is isomorphic to the object of the
  diagram (`hcol`), and
* there is no nonzero morphism between objects of levels that are not congruent modulo `n`
  (`hfar`).

Then the objects of the system, taken up to isomorphism, are labelled without repetition by the
Young diagrams with fewer than `n` rows (`KazhdanWenzl.ReducedDiagram`):

* `KazhdanWenzl.PieriSystem.reducedT`: the object `P.reducedT l` of a diagram with fewer than
  `n` rows.
* `KazhdanWenzl.PieriSystem.nonempty_iso_reducedT`: the object of a label is isomorphic to the
  object of its reduced diagram.
* `KazhdanWenzl.PieriSystem.red_eq_of_iso`, `KazhdanWenzl.PieriSystem.nonempty_iso_iff_red_eq`:
  two objects of the system are isomorphic exactly when their labels have the same reduced
  diagram.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat TensorCat.GrothendieckRing

universe w v u

namespace PieriSystem

section Iso

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {X : C} {n : ℕ} (P : PieriSystem k X (YDn n) (YDn.edge n))

/-- Labels with the same diagram have isomorphic objects. -/
theorem nonempty_iso_of_val_eq {m m' : ℕ} {l : YDn n m} {l' : YDn n m'} (h : l.1 = l'.1) :
    Nonempty (P.T m l ≅ P.T m' l') := by
  have hm : m = m' := by rw [← l.2.1, ← l'.2.1, h]
  subst hm
  obtain rfl : l = l' := Subtype.ext h
  exact ⟨Iso.refl _⟩

/-- Isomorphic objects of one level of a Pieri system have the same label. -/
theorem eq_of_iso {I : ℕ → Type} [∀ m, Fintype (I m)]
    {edge : ∀ m, I m → I (m + 1) → Prop} (P : PieriSystem k X I edge) {m : ℕ} {i j : I m}
    (e : P.T m i ≅ P.T m j) : i = j := by
  by_contra hij
  refine P.ne_zero m i ?_
  rw [← e.hom_inv_id, (P.orth m).eq_zero hij e.hom, Limits.zero_comp]

/-- The object of a Pieri system of `SL_n` labelled by a Young diagram with fewer than `n`
rows, at the level of the number of cells of the diagram. -/
def reducedT (l : ReducedDiagram n) : C :=
  P.T l.1.card l.toYDn

/-- The levels of isomorphic objects of a Pieri system are congruent modulo `n`, if there is no
nonzero morphism between objects of levels that are not congruent. -/
theorem modEq_of_iso
    (hfar : ∀ {m m' : ℕ} (l : YDn n m) (l' : YDn n m') (f : P.T m l ⟶ P.T m' l'),
      ¬ m ≡ m' [MOD n] → f = 0)
    {m m' : ℕ} {l : YDn n m} {l' : YDn n m'} (e : P.T m l ≅ P.T m' l') : m ≡ m' [MOD n] := by
  by_contra h
  refine P.ne_zero m l ?_
  rw [← e.hom_inv_id, hfar l l' e.hom h, Limits.zero_comp]

variable [NeZero n]

/-- If adding a column of length `n` to a label does not change the object up to isomorphism,
the object of every label is isomorphic to the object of its reduced diagram. -/
theorem nonempty_iso_reducedT
    (hcol : ∀ (m : ℕ) (l : YDn n m), Nonempty (P.T (m + n) l.addColumn ≅ P.T m l))
    {m : ℕ} (l : YDn n m) : Nonempty (P.T m l ≅ P.reducedT l.red) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have key : ∀ (c m : ℕ) (l : YDn n m), l.1.rowLen (n - 1) = c →
      Nonempty (P.T m l ≅ P.reducedT l.red) := by
    intro c
    induction c with
    | zero =>
      intro m l hc
      refine P.nonempty_iso_of_val_eq ?_
      rw [ReducedDiagram.val_toYDn, YDn.val_red, YoungDiagram.reduce, hc,
        YoungDiagram.dropColumns_zero]
    | succ c ih =>
      intro m l hc
      obtain ⟨m', l', -, hval, hrow⟩ := l.exists_addColumn_eq (by omega)
      obtain ⟨e₁⟩ := P.nonempty_iso_of_val_eq hval
      obtain ⟨e₂⟩ := hcol m' l'
      obtain ⟨e₃⟩ := ih m' l' (by omega)
      have hred : l'.red = l.red := by
        rw [← YDn.red_addColumn l']
        exact YDn.red_eq_of_val_eq hval
      exact ⟨e₁.symm ≪≫ e₂ ≪≫ e₃ ≪≫ eqToIso (by rw [hred])⟩
  exact key _ m l rfl

/-- Objects of a Pieri system of `SL_n` whose labels have the same reduced diagram are
isomorphic, if adding a column of length `n` to a label does not change the object up to
isomorphism. -/
theorem nonempty_iso_of_red_eq
    (hcol : ∀ (m : ℕ) (l : YDn n m), Nonempty (P.T (m + n) l.addColumn ≅ P.T m l))
    {m m' : ℕ} {l : YDn n m} {l' : YDn n m'} (h : l.red = l'.red) :
    Nonempty (P.T m l ≅ P.T m' l') := by
  obtain ⟨e⟩ := P.nonempty_iso_reducedT hcol l
  obtain ⟨e'⟩ := P.nonempty_iso_reducedT hcol l'
  exact ⟨e ≪≫ eqToIso (by rw [h]) ≪≫ e'.symm⟩

/-- Isomorphic objects of a Pieri system of `SL_n` whose levels differ by a multiple of `n`
have labels with the same reduced diagram. -/
private theorem red_eq_of_iso_of_eq_add
    (hcol : ∀ (m : ℕ) (l : YDn n m), Nonempty (P.T (m + n) l.addColumn ≅ P.T m l)) (d : ℕ) :
    ∀ {m m' : ℕ} (l : YDn n m) (l' : YDn n m'), m' = m + d * n →
      Nonempty (P.T m l ≅ P.T m' l') → l.red = l'.red := by
  induction d with
  | zero =>
    intro m m' l l' hm e
    obtain rfl : m' = m := by omega
    obtain ⟨e⟩ := e
    rw [P.eq_of_iso e]
  | succ d ih =>
    intro m m' l l' hm e
    obtain ⟨e⟩ := e
    obtain ⟨e'⟩ := hcol m l
    rw [← YDn.red_addColumn l]
    exact ih l.addColumn l' (by rw [hm, Nat.succ_mul]; omega) ⟨e' ≪≫ e⟩

/-- Isomorphic objects of a Pieri system of `SL_n` have labels with the same reduced diagram,
if adding a column of length `n` to a label does not change the object up to isomorphism and
there is no nonzero morphism between objects of levels that are not congruent modulo `n`. -/
theorem red_eq_of_iso
    (hcol : ∀ (m : ℕ) (l : YDn n m), Nonempty (P.T (m + n) l.addColumn ≅ P.T m l))
    (hfar : ∀ {m m' : ℕ} (l : YDn n m) (l' : YDn n m') (f : P.T m l ⟶ P.T m' l'),
      ¬ m ≡ m' [MOD n] → f = 0)
    {m m' : ℕ} {l : YDn n m} {l' : YDn n m'} (e : P.T m l ≅ P.T m' l') : l.red = l'.red := by
  have hmod := P.modEq_of_iso hfar e
  rcases le_total m m' with hle | hle
  · obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
    exact P.red_eq_of_iso_of_eq_add hcol d l l' (by rw [Nat.mul_comm] at hd; omega) ⟨e⟩
  · obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).1 hmod.symm
    exact (P.red_eq_of_iso_of_eq_add hcol d l' l (by rw [Nat.mul_comm] at hd; omega)
      ⟨e.symm⟩).symm

/-- Two objects of a Pieri system of `SL_n` are isomorphic exactly when their labels have the
same reduced diagram. -/
theorem nonempty_iso_iff_red_eq
    (hcol : ∀ (m : ℕ) (l : YDn n m), Nonempty (P.T (m + n) l.addColumn ≅ P.T m l))
    (hfar : ∀ {m m' : ℕ} (l : YDn n m) (l' : YDn n m') (f : P.T m l ⟶ P.T m' l'),
      ¬ m ≡ m' [MOD n] → f = 0)
    {m m' : ℕ} {l : YDn n m} {l' : YDn n m'} :
    Nonempty (P.T m l ≅ P.T m' l') ↔ l.red = l'.red :=
  ⟨fun ⟨e⟩ => P.red_eq_of_iso hcol hfar e, P.nonempty_iso_of_red_eq hcol⟩

end Iso

end PieriSystem

end KazhdanWenzl
