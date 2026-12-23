import Canon.Lemmas.BoxRule.YoungDiagram
import Canon.Lemmas.Hecke.Seminormal.JucysMurphy
import Mathlib.Order.UpperLower.Basic

/-!
# Standard Young tableaux

The standard fillings of the cells of a Young diagram are its standard tableaux. This file
records what is special to Young diagrams among convex sets of cells: every standard tableau
starts at the cell `(0, 0)`, so the Jucys–Murphy elements act on the seminormal module through
the contents (`rep_jm_single_young`), and a standard tableau, together with its shape, is
determined by the sequence of the contents of its cells (`val_eq_of_content_eq`,
`eq_of_content_eq`). The Young diagrams with `m` cells form a finite type `YD m`, and so do the
standard fillings of a finite set.
-/

namespace HeckeAlgebraB

namespace Seminormal

open TensorRep

/-- The cells of a Young diagram form a convex set. -/
theorem ordConnected_cells (μ : YoungDiagram) :
    ((μ.cells : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).OrdConnected :=
  μ.isLowerSet.ordConnected

/-- The standard fillings of a finite set of cells are finitely many. -/
instance finite_std (D : Finset (ℕ × ℕ)) (m : ℕ) : Finite (Std D m) :=
  Finite.of_injective (fun t : Std D m => fun i : Fin m => (⟨t.1 i, t.2.mem i⟩ : D))
    fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

/-- The Young diagrams with `m` cells. -/
abbrev YD (m : ℕ) : Type := {μ : YoungDiagram // μ.card = m}

/-- There are finitely many Young diagrams with `m` cells. -/
instance finite_yd (m : ℕ) : Finite (YD m) := by
  have h : {μ : YoungDiagram | μ.card = m} ⊆
      {μ : YoungDiagram | μ.cells ⊆ Finset.range m ×ˢ Finset.range m} := by
    rintro μ (hμ : μ.card = m) ⟨i, j⟩ hij
    have hi := YoungDiagram.fst_lt_card_of_mem ((YoungDiagram.mem_cells _).mp hij)
    have hj := YoungDiagram.snd_lt_card_of_mem ((YoungDiagram.mem_cells _).mp hij)
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  exact ((YoungDiagram.finite_setOf_cells_subset _).subset h).to_subtype

variable {m : ℕ}

/-- A standard tableau starts at the cell `(0, 0)`. -/
theorem apply_zero_eq {μ : YoungDiagram} (t : Std μ.cells m) (i : Fin m) (hi : i.val = 0) :
    t.1 i = (0, 0) := by
  have hle : ((0, 0) : ℕ × ℕ) ≤ t.1 i := Prod.mk_le_mk.2 ⟨Nat.zero_le _, Nat.zero_le _⟩
  have h00 : ((0, 0) : ℕ × ℕ) ∈ μ.cells := μ.isLowerSet hle (t.2.mem i)
  obtain ⟨l, hl⟩ := (t.2.mem_iff _).1 h00
  have hli := t.2.mono l i (by rw [hl]; exact hle)
  have : l = i := by
    rw [Fin.le_def] at hli
    rw [Fin.ext_iff]
    omega
  rw [← this, hl]

/-- The first cell of a standard tableau has content zero. -/
theorem content_apply_zero {μ : YoungDiagram} (t : Std μ.cells m) (i : Fin m) (hi : i.val = 0) :
    content (t.1 i) = 0 := by
  rw [apply_zero_eq t i hi]
  rfl

variable {k : Type*} [Field k] {q : k}

/-- On the seminormal module of a Young diagram, the `j`-th Jucys–Murphy element multiplies a
standard tableau by the weight of its `j`-th cell. -/
theorem rep_jm_single_young (hq : IsGeneric q) (μ : YoungDiagram) (j : ℕ) (hj : j < m)
    (t : Std μ.cells m) :
    rep hq (ordConnected_cells μ) m (jm q m j) (Finsupp.single t 1) =
      wt q (t.1 ⟨j, hj⟩) • Finsupp.single t 1 :=
  rep_jm_single hq (ordConnected_cells μ) content_apply_zero j hj t

/-- Two standard tableaux, of any two shapes, whose cells have the same contents at every
position consist of the same cells. -/
theorem val_eq_of_content_eq {μ ν : YoungDiagram} (s : Std μ.cells m) (t : Std ν.cells m)
    (h : ∀ i, content (s.1 i) = content (t.1 i)) : s.1 = t.1 := by
  have key : ∀ n : ℕ, ∀ i : Fin m, i.val = n → s.1 i = t.1 i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      by_contra hne
      rcases le_total_of_content_eq (h i) with hle | hle
      · have hmem : s.1 i ∈ ν.cells := ν.isLowerSet hle (t.2.mem i)
        obtain ⟨l, hl⟩ := (t.2.mem_iff _).1 hmem
        have hli := t.2.mono l i (by rw [hl]; exact hle)
        have hne' : l ≠ i := fun e => hne (by rw [← hl, e])
        have hlt : l.val < n := by
          rw [Fin.le_def] at hli
          rw [Ne, Fin.ext_iff] at hne'
          omega
        have h1 := ih l.val hlt l rfl
        exact hne' (s.2.injective (by rw [h1, hl]))
      · have hmem : t.1 i ∈ μ.cells := μ.isLowerSet hle (s.2.mem i)
        obtain ⟨l, hl⟩ := (s.2.mem_iff _).1 hmem
        have hli := s.2.mono l i (by rw [hl]; exact hle)
        have hne' : l ≠ i := fun e => hne (by rw [← hl, e])
        have hlt : l.val < n := by
          rw [Fin.le_def] at hli
          rw [Ne, Fin.ext_iff] at hne'
          omega
        have h1 := ih l.val hlt l rfl
        exact hne' (t.2.injective (by rw [← h1, hl]))
  exact funext fun i => key i.val i rfl

/-- Two Young diagrams that carry standard tableaux with the same cells are equal. -/
theorem shape_eq_of_val_eq {μ ν : YoungDiagram} (s : Std μ.cells m) (t : Std ν.cells m)
    (h : s.1 = t.1) : μ = ν := by
  apply YoungDiagram.ext
  ext c
  rw [s.2.mem_iff, t.2.mem_iff, h]

/-- For a generic parameter, two standard tableaux whose cells have the same weights at every
position have the same shape. -/
theorem shape_eq_of_wt_eq (hq : IsGeneric q) {μ ν : YoungDiagram} (s : Std μ.cells m)
    (t : Std ν.cells m) (h : ∀ i, wt q (s.1 i) = wt q (t.1 i)) : μ = ν :=
  shape_eq_of_val_eq s t (val_eq_of_content_eq s t fun i => hq.qInt_injective (h i))

/-- For a generic parameter, two standard tableaux of the same shape whose cells have the same
weights at every position are equal. -/
theorem eq_of_wt_eq (hq : IsGeneric q) {μ : YoungDiagram} (s t : Std μ.cells m)
    (h : ∀ i, wt q (s.1 i) = wt q (t.1 i)) : s = t :=
  Subtype.ext (val_eq_of_content_eq s t fun i => hq.qInt_injective (h i))

end Seminormal

end HeckeAlgebraB
