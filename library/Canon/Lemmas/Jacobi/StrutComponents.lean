import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.RemoveChord
import Canon.Lemmas.Jacobi.StackRestrict
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Coloured diagrams without strut components

Removing a strut component of colours `a ≤ b` and putting it back, summed over the colours,
multiplies a coloured open diagram by the number of its strut components. Over a field of
characteristic zero an element killed by all these removals is therefore a combination of
diagrams without strut components.

## Main definitions and results

* `Jacobi.TangleDiagram.numStruts`: the number of strut components.
* `Jacobi.colouredOpenAlgebra.sum_strut_mul_removeChord`: the Euler operator of the struts.
* `Jacobi.colouredOpenAlgebra.mem_span_legsOnVertices_of_removeChord_eq_zero`: an element killed
  by all removals has no strut component.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram SmallDiagram

namespace TangleDiagram

variable {S : Type} {κ : S → SiteKind}

/-- The colour `0` of a colouring cuts off one edge between two legs. -/
def CutsStrut (D : TangleDiagram S) (c : D.V ⊕ D.L → Fin 2) : Prop :=
  D.IsNodeColoring c ∧ (∀ v, c (Sum.inl v) = 1) ∧
    Fintype.card {l : D.L // c (Sum.inr l) = 0} = 2

instance (D : TangleDiagram S) (c : D.V ⊕ D.L → Fin 2) : Decidable (D.CutsStrut c) := by
  unfold CutsStrut
  infer_instance

/-- The number of components that are an edge between two legs. -/
def numStruts (D : TangleDiagram S) : ℕ :=
  Fintype.card {c : D.V ⊕ D.L → Fin 2 // D.CutsStrut c}

/-- Isomorphic diagrams have as many struts. -/
theorem numStruts_iso {D E : TangleDiagram S} (h : Iso κ D E) : E.numStruts = D.numStruts := by
  obtain ⟨f, e, hg, -⟩ := h
  refine Fintype.card_congr
    (((Equiv.sumCongr f e).arrowCongr (Equiv.refl (Fin 2))).symm.subtypeEquiv fun c => ?_)
  refine and_congr (isNodeColoring_comp_iff hg c).symm (and_congr ?_ ?_)
  · exact ⟨fun h v => h (f v), fun h v => by
      obtain ⟨v, rfl⟩ := f.surjective v
      exact h v⟩
  · rw [← Fintype.card_congr (e.subtypeEquiv (p := fun l => c (Sum.inr (e l)) = 0)
      (q := fun l => c (Sum.inr l) = 0) fun l => Iff.rfl)]
    rfl

/-- Swapping slots keeps the number of struts. -/
theorem numStruts_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) :
    (D.swapSlots v i j).numStruts = D.numStruts :=
  Fintype.card_congr ((Equiv.refl _).subtypeEquiv fun c =>
    and_congr (isNodeColoring_swapSlots_iff D v i j c) Iff.rfl)

/-- An IHX swap keeps the number of struts. -/
theorem numStruts_ihxSwap (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) :
    (D.ihxSwap v w j hD hj).numStruts = D.numStruts :=
  Fintype.card_congr ((Equiv.refl _).subtypeEquiv fun c =>
    and_congr (isNodeColoring_ihxSwap_iff D v w j hD hj c) Iff.rfl)

/-- A diagram without strut components has no edge between two legs. -/
theorem legsOnVertices_of_numStruts_eq_zero {D : TangleDiagram S} (h : D.numStruts = 0) :
    D.graph.LegsOnVertices := by
  classical
  intro l
  rcases hp : D.graph.pair (Sum.inr l) with p | l'
  · exact ⟨p, rfl⟩
  exfalso
  have hl' : D.graph.pair (Sum.inr l') = Sum.inr l := by
    rw [← hp, D.graph.pair_pair]
  have hne : l ≠ l' := fun e => D.graph.pair_ne (Sum.inr l) (by rw [hp, e])
  let c : D.V ⊕ D.L → Fin 2 := fun a => if a = Sum.inr l ∨ a = Sum.inr l' then 0 else 1
  have hc : D.IsNodeColoring c := by
    have key : ∀ x, (Diagram.vertexOf (D.graph.pair x) = Sum.inr l ∨
        Diagram.vertexOf (D.graph.pair x) = Sum.inr l') ↔
        (Diagram.vertexOf x = Sum.inr l ∨ Diagram.vertexOf x = Sum.inr l') := by
      have hv : ∀ (x : HalfEdge D.V D.L) (m : D.L),
          Diagram.vertexOf x = Sum.inr m ↔ x = Sum.inr m := by
        rintro (⟨v, i⟩ | a) m <;> simp [Diagram.vertexOf]
      intro x
      simp only [hv]
      constructor
      · rintro (e | e)
        · exact Or.inr (by rw [← D.graph.pair_pair x, e, hp])
        · exact Or.inl (by rw [← D.graph.pair_pair x, e, hl'])
      · rintro (e | e)
        · exact Or.inr (by rw [e, hp])
        · exact Or.inl (by rw [e, hl'])
    intro x
    simp only [c, key x]
  have h2 : Fintype.card {a : D.L // c (Sum.inr a) = 0} = 2 := by
    rw [Fintype.card_subtype]
    have e : (Finset.univ.filter fun a => c (Sum.inr a) = 0) = {l, l'} := by
      ext a
      simp only [c, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq, Finset.mem_insert,
        Finset.mem_singleton]
      split_ifs with ha <;> simp [ha]
    rw [e, Finset.card_pair hne]
  exact (Fintype.card_eq_zero_iff.mp h).false ⟨c, hc, fun v => by simp [c], h2⟩

end TangleDiagram

namespace colouredOpenAlgebra

variable {k : Type*} [CommRing k] {p : ℕ}

/-- No colour has a circled site. -/
theorem colourKinds_ne_circledAsterisk (p : ℕ) :
    ∀ s, colourKinds p s ≠ SiteKind.circledAsterisk := fun _ => by
  unfold colourKinds; decide

/-- A strut has the feet of a chord. -/
theorem numLegs_strandChord_eq (a b : Colour p) :
    (strandChord a b).numLegs = chordFeet a b :=
  funext fun s => numLegs_strandChord a b s

/-- Two chords with the same feet have the same colours, listed in increasing order. -/
theorem chordFeet_injective {a b x y : Colour p} (hab : a ≤ b) (hxy : x ≤ y)
    (h : chordFeet x y = chordFeet a b) : a = x ∧ b = y := by
  have hpos : ∀ u v s : Colour p, 0 < chordFeet u v s ↔ s = u ∨ s = v := fun u v s => by
    unfold chordFeet
    split_ifs with h1 h2 h2 <;> simp [*]
  have h1 : a = x ∨ a = y := (hpos x y a).mp (h ▸ (hpos a b a).mpr (Or.inl rfl))
  have h2 : b = x ∨ b = y := (hpos x y b).mp (h ▸ (hpos a b b).mpr (Or.inr rfl))
  have h3 : x = a ∨ x = b := (hpos a b x).mp (h ▸ (hpos x y x).mpr (Or.inl rfl))
  have h4 : y = a ∨ y = b := (hpos a b y).mp (h ▸ (hpos x y y).mpr (Or.inr rfl))
  simp only [Fin.ext_iff, Fin.le_def] at *
  omega

/-- A diagram of one edge between two legs is a strut with colours in increasing order. -/
theorem exists_le_iso_strandChord (D : TangleDiagram (Colour p)) (hV : Fintype.card D.V = 0)
    (hL : Fintype.card D.L = 2) :
    ∃ a b : Colour p, a ≤ b ∧ Iso (colourKinds p) D (strandChord a b) := by
  obtain ⟨a, b, hiso⟩ :=
    TangleDiagram.exists_iso_strandChord (κ := colourKinds p) (fun _ => rfl) D hV hL
  rcases le_total a b with h | h
  · exact ⟨a, b, h, hiso.symm⟩
  · exact ⟨b, a, h, hiso.symm.trans (iso_strandChord_comm a b)⟩

/-- Summed over colours the count recovers a single strut. -/
theorem sum_chordCount_smul_strandChord (D : TangleDiagram (Colour p)) :
    (∑ a, ∑ b, if a ≤ b then chordCount k (colourKinds p) a b (of k _ D) •
        of k (colourKinds p) (strandChord a b) else 0) =
      if Fintype.card D.V = 0 ∧ Fintype.card D.L = 2 then of k _ D else 0 := by
  classical
  by_cases h : Fintype.card D.V = 0 ∧ Fintype.card D.L = 2
  · obtain ⟨x, y, hxy, hiso⟩ := exists_le_iso_strandChord D h.1 h.2
    rw [if_pos h, Finset.sum_eq_single x, Finset.sum_eq_single y]
    · rw [if_pos hxy, ← of_iso hiso, chordCount_of, numLegs_strandChord_eq,
        if_pos ⟨rfl, rfl⟩, one_smul]
    · intro b _ hb
      split_ifs with hle
      · rw [← of_iso hiso, chordCount_of, numLegs_strandChord_eq,
          if_neg fun e => hb (chordFeet_injective hle hxy e.2).2, zero_smul]
      · rfl
    · exact fun e => absurd (Finset.mem_univ _) e
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hle
      · rw [← of_iso hiso, chordCount_of, numLegs_strandChord_eq,
          if_neg fun e => ha (chordFeet_injective hle hxy e.2).1, zero_smul]
      · rfl
    · exact fun e => absurd (Finset.mem_univ _) e
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs
    swap
    · rfl
    rw [chordCount_of, if_neg, zero_smul]
    rintro ⟨hV, hn⟩
    have hs := sum_numLegs_eq_card D
    rw [hn, sum_chordFeet] at hs
    exact h ⟨hV, hs.symm⟩

/-- **Putting the removed struts back multiplies by the number of struts.** -/
theorem sum_strut_mul_removeChord (D : TangleDiagram (Colour p)) :
    (∑ a, ∑ b, if a ≤ b then of k (colourKinds p) (strandChord a b) *
        removeChord (colourKinds_ne_circledAsterisk p) a b (of k _ D) else 0) =
      (D.numStruts : k) • of k (colourKinds p) D := by
  classical
  have key : ∀ c : D.V ⊕ D.L → Fin 2,
      (if h : D.IsNodeColoring c then
        (∑ a, ∑ b, if a ≤ b then chordCount k (colourKinds p) a b (of k _ (D.part c h 0)) •
          of k (colourKinds p) (strandChord a b) else 0) * of k _ (D.part c h 1) else 0) =
      if D.CutsStrut c then of k (colourKinds p) D else 0 := by
    intro c
    by_cases h : D.IsNodeColoring c
    · rw [dif_pos h, sum_chordCount_smul_strandChord]
      have hiff : (Fintype.card (D.part c h 0).V = 0 ∧ Fintype.card (D.part c h 0).L = 2) ↔
          D.CutsStrut c := by
        refine ⟨fun e => ⟨h, fun v => ?_, e.2⟩, fun e => ⟨?_, e.2.2⟩⟩
        · rcases Fin.exists_fin_two.mp ⟨c (Sum.inl v), rfl⟩ with e0 | e1
          · exact ((Fintype.card_eq_zero_iff.mp e.1).false ⟨v, e0⟩).elim
          · exact e1
        · exact Fintype.card_eq_zero_iff.mpr ⟨fun v => absurd ((e.2.1 v.1).symm.trans v.2)
            (by decide)⟩
      rw [if_congr hiff rfl rfl]
      split_ifs with hc
      · exact (of_mul_of k p _ _).trans (of_iso (iso_stack_restrict_restrict (κ := colourKinds p)
          (fun _ => rfl) D _ _ (h.isPart 0) (h.isPart 1) fun a => by
            rcases Fin.exists_fin_two.mp ⟨c a, rfl⟩ with e | e <;> simp [e])).symm
      · rw [zero_mul]
    · rw [dif_neg h, if_neg fun e => h e.1]
  have hR : (D.numStruts : k) • of k (colourKinds p) D =
      ∑ c : D.V ⊕ D.L → Fin 2, if D.CutsStrut c then of k (colourKinds p) D else 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype]
    rfl
  rw [hR, ← Finset.sum_congr rfl fun c _ => key c]
  have hdite : ∀ c : D.V ⊕ D.L → Fin 2,
      (if h : D.IsNodeColoring c then
        (∑ a, ∑ b, if a ≤ b then chordCount k (colourKinds p) a b (of k _ (D.part c h 0)) •
          of k (colourKinds p) (strandChord a b) else 0) * of k _ (D.part c h 1) else 0) =
      ∑ a, ∑ b, if a ≤ b then (if h : D.IsNodeColoring c then
        of k (colourKinds p) (strandChord a b) *
          (chordCount k (colourKinds p) a b (of k _ (D.part c h 0)) • of k _ (D.part c h 1))
        else 0) else 0 := fun c => by
    split_ifs with hc
    · simp only [Finset.sum_mul, ite_mul, zero_mul, smul_mul_assoc, mul_smul_comm]
    · simp
  rw [Finset.sum_congr rfl fun c _ => hdite c]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hle : a ≤ b
  · simp only [if_pos hle]
    rw [removeChord_of, splitSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_dite, mul_zero]
    rfl
  · simp only [if_neg hle, Finset.sum_const_zero]

/-- The components of an element for the number of strut components of the diagrams. -/
def byStruts : TangleSpace k (colourKinds p) →ₗ[k] ℕ →₀ TangleSpace k (colourKinds p) :=
  lift (fun D => Finsupp.single D.numStruts (of k _ D))
    (fun D E h => by rw [numStruts_iso h, of_iso h])
    (fun D v i j hij => by
      rw [numStruts_swapSlots, of_swapSlots D v hij, Finsupp.single_neg])
    (fun D v w hD hvw => by
      rw [numStruts_ihxSwap, numStruts_ihxSwap, ← Finsupp.single_add, ← of_ihx D hD hvw])
    (fun _ _ _ _ _ _ _ hs _ => absurd hs (by unfold colourKinds; decide))
    (fun _ _ _ hs _ => absurd hs (by unfold colourKinds; decide))

/-- A diagram is graded by its number of struts. -/
theorem byStruts_of (D : TangleDiagram (Colour p)) :
    byStruts (of k _ D) = Finsupp.single D.numStruts (of k (colourKinds p) D) :=
  lift_of _ _ _ _ _ _ D

/-- **An element killed by the removal of every strut has no strut component**, over a field of
characteristic zero. -/
theorem mem_span_legsOnVertices_of_removeChord_eq_zero {K : Type*} [Field K] [CharZero K]
    {x : TangleSpace K (colourKinds p)}
    (hx : ∀ a b, removeChord (colourKinds_ne_circledAsterisk p) a b x = 0) :
    x ∈ Submodule.span K {z | ∃ D : TangleDiagram (Colour p),
      D.graph.LegsOnVertices ∧ z = of K (colourKinds p) D} := by
  classical
  have hsum : ∀ y : TangleSpace K (colourKinds p), (byStruts y).sum (fun _ z => z) = y := by
    intro y
    induction y using induction_on with
    | h0 => simp
    | hof D => rw [byStruts_of, Finsupp.sum_single_index rfl]
    | hadd y y' hy hy' =>
      rw [map_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hy, hy']
    | hsmul r y hy => rw [map_smul, Finsupp.sum_smul_index' fun _ => rfl, ← Finsupp.smul_sum, hy]
  have hmem : ∀ y : TangleSpace K (colourKinds p), byStruts y 0 ∈
      Submodule.span K {z | ∃ D : TangleDiagram (Colour p),
        D.graph.LegsOnVertices ∧ z = of K (colourKinds p) D} := by
    intro y
    induction y using induction_on with
    | h0 => simp
    | hof D =>
      rw [byStruts_of, Finsupp.single_apply]
      split_ifs with h
      · exact Submodule.subset_span ⟨D, legsOnVertices_of_numStruts_eq_zero h, rfl⟩
      · exact Submodule.zero_mem _
    | hadd y y' hy hy' => rw [map_add, Finsupp.add_apply]; exact add_mem hy hy'
    | hsmul r y hy => rw [map_smul, Finsupp.smul_apply]; exact Submodule.smul_mem _ r hy
  have hE : ∀ (y : TangleSpace K (colourKinds p)) (q : ℕ),
      byStruts (∑ a, ∑ b, if a ≤ b then of K (colourKinds p) (strandChord a b) *
        removeChord (colourKinds_ne_circledAsterisk p) a b y else 0) q =
      (q : K) • byStruts y q := by
    intro y q
    induction y using induction_on with
    | h0 => simp
    | hof D =>
      rw [sum_strut_mul_removeChord, map_smul, Finsupp.smul_apply, byStruts_of,
        Finsupp.single_apply]
      split_ifs with h
      · rw [h]
      · rw [smul_zero, smul_zero]
    | hadd y y' hy hy' =>
      rw [map_add, Finsupp.add_apply, smul_add, ← hy, ← hy', ← Finsupp.add_apply, ← map_add]
      simp only [map_add, mul_add, ← Finset.sum_add_distrib, ite_add_zero]
    | hsmul r y hy =>
      rw [map_smul byStruts r y, Finsupp.smul_apply, smul_comm, ← hy, ← Finsupp.smul_apply,
        ← map_smul]
      simp only [map_smul, mul_smul_comm, Finset.smul_sum, smul_ite, smul_zero]
  have h0 : ∀ q, q ≠ 0 → byStruts x q = 0 := fun q hq => by
    have h1 := hE x q
    simp only [hx, mul_zero, ite_self, Finset.sum_const_zero, map_zero, Finsupp.zero_apply] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hq)
  have h2 : byStruts x = Finsupp.single 0 (byStruts x 0) := by
    ext q
    rw [Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · exact h0 q fun e => h e.symm
  rw [← hsum x, h2, Finsupp.sum_single_index rfl]
  exact hmem x

end colouredOpenAlgebra

end Jacobi
