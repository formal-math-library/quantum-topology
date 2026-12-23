/-
Lemmas only: the slice of the axis bounds the top for the other direction of the axis.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Engine.Reversed
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisOrientation
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.SliceTheorem
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.TopSlice

/-!
# The top with the axis reversed

For the direction `false` of the axis the slice is the greatest axis grading; for `true` it is the
least.  With all decorations exchanged it is again the greatest, and the exchange keeps the top
and reflects the total gradings.  So if the slice of `false` has its top at `s + n` and `l` is the
number of components with the axis, the top for `true` is at least `l - 1 - s`; it is that number
as soon as it exceeds the top for `false` by at least `n - 1`.

## Main results

* `Grid.Diagram.IsTopTotalGrading.exchange`: the exchange keeps the top.
* `Grid.BraidGrid.IsSliceTop.le_top_true`, `Grid.BraidGrid.IsSliceTop.top_true_eq`
-/

open Finset Function FloerLinks.Detection

namespace Grid.Diagram

variable {N : ℕ} {G E : Diagram N}

/-- The exchange of the decorations keeps the marked cells. -/
theorem markCells_of_exchange (hO : E.O = G.X) (hX : E.X = G.O) :
    E.markCells = G.markCells := by
  ext z
  simp only [markCells, hO, hX, Set.mem_ofPred_eq, or_comm]

/-- The exchange of the decorations keeps the number of components. -/
theorem card_component_of_exchange (hO : E.O = G.X) (hX : E.X = G.O) :
    Fintype.card E.Component = Fintype.card G.Component :=
  Fintype.card_congr (Quotient.congr (Equiv.refl _) fun a b => by
    show E.next.SameCycle a b ↔ G.next.SameCycle a b
    rw [next_exchange hO hX, Equiv.Perm.sameCycle_inv])

/-- **The total grading after the exchange.** -/
theorem totalAlexander_of_exchange (hO : E.O = G.X) (hX : E.X = G.O) (x : Equiv.Perm (Fin N)) :
    E.totalAlexander x = -G.totalAlexander x - ((N : ℤ) - Fintype.card G.Component) := by
  have h₁ := maslov_sub_maslov_of_exchange G E hO x
  have h₂ := maslov_sub_maslov_of_exchange E G hX.symm x
  rw [← totalAlexander_cast] at h₁ h₂
  rw [card_component_of_exchange hO hX] at h₂
  refine Int.cast_injective (α := ℚ) ?_
  push_cast at h₁ h₂ ⊢
  linarith

/-- **The exchange of all decorations keeps the top**: it reverses every component. -/
theorem IsTopTotalGrading.exchange {k : Type*} [CommRing k] {S : SignAssignment N} {g : ℤ}
    (h : G.IsTopTotalGrading k S.sign univ g) (hO : E.O = G.X) (hX : E.X = G.O)
    (S' : SignAssignment N) : E.IsTopTotalGrading k S'.sign univ g := by
  obtain ⟨L, hL⟩ := exists_link_presents G
  obtain ⟨u, hu⟩ := presents_iff_exists_presentsAt.1 hL
  exact h.of_presents_reverse hL
    (presents_iff_exists_presentsAt.2 ⟨u, hu.exchange hO hX⟩) S'

end Grid.Diagram

namespace Grid.BraidGrid

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {n : ℕ} {hnm : n ≤ m}
  {E : Diagram (size w + 2)} {s g : ℤ}

/-- The axis runs through two columns. -/
theorem card_columns_axisComponent (w : List (Fin (m - 1) × Bool)) (hnm : n ≤ m)
    (r : Fin w.length → Bool) (e : Bool) :
    ((axisDiagram w hnm r e).columns (axisComponent w hnm r e)).card = 2 := by
  rw [columns_axisComponent, card_pair]
  simp [axisSideCol, Fin.ext_iff]

/-- With all decorations exchanged the axis of the direction `true` has the grading of the
direction `false`. -/
theorem alexander_axis_exchanged (hO : E.O = (axisDiagram w hnm (crossings w) true).X)
    (hX : E.X = (axisDiagram w hnm (crossings w) true).O) (x : Equiv.Perm (Fin (size w + 2))) :
    E.alexander x (E.comp (axisSideCol w hnm false)) = (axisCount w n x : ℚ) - n / 2 - 1 := by
  rw [Diagram.alexander_of_exchange _ E hO hX,
    show (axisDiagram w hnm (crossings w) true).comp (axisSideCol w hnm false) =
      axisComponent w hnm (crossings w) true from rfl,
    FloerLinks.GrigsbyNi.alexander_axisComponent, if_pos rfl, Diagram.numO,
    card_columns_axisComponent]
  push_cast
  ring

/-- On the slice the total gradings of the two directions differ by `n + 1`. -/
theorem totalAlexander_true_of_inAxisSlice {x : Equiv.Perm (Fin (size w + 2))}
    (hx : InAxisSlice w n x) :
    (axisDiagram w hnm (crossings w) true).totalAlexander x =
      (axisDiagram w hnm (crossings w) false).totalAlexander x - (n + 1) := by
  rw [FloerLinks.GrigsbyNi.totalAlexander_axisDiagram_false w hnm,
    (inAxisSlice_iff w hnm x).1 hx]
  push_cast
  ring

/-- **The slice with the direction of the axis reversed.** -/
theorem IsSliceTop.exact_iff_true (hs : IsSliceTop w n hnm false s)
    (S : SignAssignment (size w + 2)) (a : ℤ) :
    IsExactOn (weightedMatrix S (forbidWeight (axisDiagram w hnm (crossings w) true).markCells
          (1 : Fin _ × Fin _ → ℚ)))
        {x | InAxisSlice w n x ∧ (axisDiagram w hnm (crossings w) true).totalAlexander x = a} ↔
      a < s - (size w - n : ℕ) - (n + 1) ∨ s - 1 < a := by
  have hset : {x | InAxisSlice w n x ∧
        (axisDiagram w hnm (crossings w) true).totalAlexander x = a} =
      {x | InAxisSlice w n x ∧
        (axisDiagram w hnm (crossings w) false).totalAlexander x = a + (n + 1)} := by
    ext x
    refine and_congr_right fun hx => ?_
    rw [totalAlexander_true_of_inAxisSlice hx]
    omega
  rw [hset, FloerLinks.GrigsbyNi.markCells_axisDiagram w hnm (crossings w) false true,
    hs.exact_iff S]
  omega

/-- **The lower bound**: the top for the direction `true` is at least `l - 1 - s`. -/
theorem IsSliceTop.le_top_true (hs : IsSliceTop w n hnm false s)
    (ht : ∀ S : SignAssignment (size w + 2),
      (axisDiagram w hnm (crossings w) true).IsTopTotalGrading ℚ S.sign univ g) :
    (Fintype.card (axisDiagram w hnm (crossings w) true).Component : ℤ) - 1 - s ≤ g := by
  obtain ⟨S⟩ := nonempty_signAssignment (size w + 2)
  let E : Diagram (size w + 2) :=
    ⟨(axisDiagram w hnm (crossings w) true).X, (axisDiagram w hnm (crossings w) true).O,
      fun i => ((axisDiagram w hnm (crossings w) true).O_ne_X i).symm⟩
  have hE := (ht S).exchange (E := E) rfl rfl S
  have hn := cut_le_size w hnm
  by_contra! hlt
  suffices h : IsExactOn (FloerLinks.GrigsbyNi.tildeMatrix S E ℚ)
      {x | InAxisSlice w n x ∧ (axisDiagram w hnm (crossings w) true).totalAlexander x =
        s - (size w - n : ℕ) - (n + 1)} by
    rw [FloerLinks.GrigsbyNi.tildeMatrix,
      Diagram.markCells_of_exchange (G := axisDiagram w hnm (crossings w) true)
          (E := E) rfl rfl] at h
    have := (hs.exact_iff_true S _).1 h
    omega
  refine FloerLinks.GrigsbyNi.isExactOn_of_top_lt hE (fun x y hxy hx => ⟨?_, ?_⟩) fun x hx => ?_
  · have hA := congrFun hxy (E.comp (axisSideCol w hnm false))
    rw [alexander_axis_exchanged (hnm := hnm) rfl rfl,
      alexander_axis_exchanged (hnm := hnm) rfl rfl, sub_left_inj, sub_left_inj,
      Nat.cast_inj] at hA
    rw [inAxisSlice_iff w hnm, ← hA, ← inAxisSlice_iff w hnm]
    exact hx.1
  · have htot : E.totalAlexander x = E.totalAlexander y := by
      simp only [Diagram.totalAlexander, hxy]
    rw [Diagram.totalAlexander_of_exchange (G := axisDiagram w hnm (crossings w) true)
        (E := E) rfl rfl,
      Diagram.totalAlexander_of_exchange (G := axisDiagram w hnm (crossings w) true)
          (E := E) rfl rfl]
      at htot
    have := hx.2
    omega
  · rw [Diagram.totalAlexander_of_exchange (G := axisDiagram w hnm (crossings w) true)
      (E := E) rfl rfl,
      hx.2]
    omega

/-- **The top for the direction `true`**, if it exceeds that for `false` by `n - 1` or more. -/
theorem IsSliceTop.top_true_eq {g' : ℤ} (hs : IsSliceTop w n hnm false s)
    (hf : ∀ S : SignAssignment (size w + 2),
      (axisDiagram w hnm (crossings w) false).IsTopTotalGrading ℚ S.sign univ g')
    (ht : ∀ S : SignAssignment (size w + 2),
      (axisDiagram w hnm (crossings w) true).IsTopTotalGrading ℚ S.sign univ g)
    (hgap : g' + ((n : ℤ) - 1) ≤ g) :
    g = (Fintype.card (axisDiagram w hnm (crossings w) true).Component : ℤ) - 1 - s := by
  classical
  refine le_antisymm ?_ (hs.le_top_true ht)
  obtain ⟨S⟩ := nonempty_signAssignment (size w + 2)
  let E : Diagram (size w + 2) :=
    ⟨(axisDiagram w hnm (crossings w) true).X, (axisDiagram w hnm (crossings w) true).O,
      fun i => ((axisDiagram w hnm (crossings w) true).O_ne_X i).symm⟩
  let E' : Diagram (size w + 2) :=
    ⟨(axisDiagram w hnm (crossings w) false).X, (axisDiagram w hnm (crossings w) false).O,
      fun i => ((axisDiagram w hnm (crossings w) false).O_ne_X i).symm⟩
  have hE := (ht S).exchange (E := E) rfl rfl S
  have hE' := (hf S).exchange (E := E') rfl rfl S
  -- marked columns, the first column of the axis on its component
  let u : E.Component → Fin (size w + 2) :=
    Function.update (Function.surjInv E.comp_surjective)
      (E.comp (axisSideCol w hnm false)) (axisSideCol w hnm false)
  have hu : ∀ c, E.comp (u c) = c := fun c => by
    by_cases hc : c = E.comp (axisSideCol w hnm false)
    · subst hc; simp [u]
    · simp only [u, Function.update_of_ne hc]; exact Function.surjInv_eq _ c
  have hU : E.comp (axisSideCol w hnm true) = E.comp (axisSideCol w hnm false) := by
    refine (Diagram.comp_eq_comp_iff_of_exchange (G := axisDiagram w hnm (crossings w) true) rfl rfl _ _).2
      ((axisDiagram w hnm (crossings w) true).mem_columns.1 ?_)
    show _ ∈ (axisDiagram w hnm (crossings w) true).columns (axisComponent w hnm (crossings w) true)
    rw [columns_axisComponent]
    simp
  have hj : axisSideCol w hnm true ∉ univ.image u := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro c hc
    obtain rfl : c = E.comp (axisSideCol w hnm false) := by rw [← hu c, hc, hU]
    simp [u, axisSideCol, Fin.ext_iff] at hc
  have hδ : ∀ x, E.alexander x (E.comp (axisSideCol w hnm true)) =
      (n : ℚ) / 2 - ((n + 1 - axisCount w n x : ℕ) : ℚ) := fun x => by
    rw [hU, alexander_axis_exchanged (hnm := hnm) rfl rfl, Nat.cast_sub (axisCount_le w hnm x)]
    push_cast
    ring
  have hcard : Fintype.card (axisDiagram w hnm (crossings w) false).Component =
      Fintype.card (axisDiagram w hnm (crossings w) true).Component :=
    Fintype.card_congr (FloerLinks.GrigsbyNi.componentEquiv
      (FloerLinks.GrigsbyNi.next_axisDiagram w hnm (crossings w) false true))
  have hw : ∀ x, E'.totalAlexander x =
      E.totalAlexander x + 2 * ((n + 1 - axisCount w n x : ℕ) : ℤ) - (n + 1) := fun x => by
    rw [Diagram.totalAlexander_of_exchange (G := axisDiagram w hnm (crossings w) false)
        (E := E') rfl rfl,
      Diagram.totalAlexander_of_exchange (G := axisDiagram w hnm (crossings w) true)
          (E := E) rfl rfl,
      FloerLinks.GrigsbyNi.totalAlexander_axisDiagram_false, hcard,
      Nat.cast_sub (axisCount_le w hnm x)]
    push_cast
    ring
  have hQ : E'.markCells = E.markCells := by
    rw [Diagram.markCells_of_exchange (G := axisDiagram w hnm (crossings w) false)
        (E := E') rfl rfl,
      Diagram.markCells_of_exchange (G := axisDiagram w hnm (crossings w) true) (E := E) rfl rfl,
      FloerLinks.GrigsbyNi.markCells_axisDiagram w hnm (crossings w) false true]
  have hne := FloerLinks.GrigsbyNi.not_isExactOn_topSlice hQ u hu hj hδ hw hE hE' (by linarith)
  by_contra! hlt
  refine hne ?_
  have hset : {x | n + 1 - axisCount w n x = 0 ∧ E.totalAlexander x = g} =
      {x | InAxisSlice w n x ∧ (axisDiagram w hnm (crossings w) true).totalAlexander x =
        -g - (((size w + 2 : ℕ) : ℤ) -
          Fintype.card (axisDiagram w hnm (crossings w) true).Component)} := by
    ext x
    simp only [Set.mem_ofPred_eq, inAxisSlice_iff w hnm,
      Diagram.totalAlexander_of_exchange (G := axisDiagram w hnm (crossings w) true) (E := E)
        rfl rfl]
    have := axisCount_le w hnm x
    omega
  rw [hset, FloerLinks.GrigsbyNi.tildeMatrix,
    Diagram.markCells_of_exchange (G := axisDiagram w hnm (crossings w) true) (E := E) rfl rfl,
    hs.exact_iff_true S]
  have := cut_le_size w hnm
  omega

end Grid.BraidGrid
