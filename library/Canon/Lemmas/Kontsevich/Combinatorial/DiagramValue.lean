/-
The chords of a parenthesised diagram drawn on the edges of its plat.
-/
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramEdges
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# The chords of a diagram on its edges

The chords that a level of a decomposed parenthesised diagram carries on short strands at its cut
are those of its events on the edges at this cut.  Gluing the short strands of every edge, with
the upper one first, turns the product of the levels into the chords of the steps.

* `Kontsevich.Level.Shape.val_chordsEl`: the chords of a level on a block of places.
* `Kontsevich.ParenthesizedDiagram.edgePiece`, `glue_edgePiece_levels`.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open CompletedChordAlgebra

namespace Kontsevich

namespace Level.Shape

/-- The `w` places from `a` on, numbered from `0`. -/
def block (N a w : ℕ) (c : Fin N) : Option (Fin w) :=
  if h : a ≤ c.val ∧ c.val < a + w then some ⟨c.val - a, by omega⟩ else none

/-- A place is the point `i` of a block when it is `i` places from its start. -/
theorem block_eq_some_iff {N a w : ℕ} {c : Fin N} {i : Fin w} :
    block N a w c = some i ↔ c.val = a + i.val := by
  unfold block
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [false_iff]
    omega

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ)

/-- **The chords of a level are its value on the live places.** -/
theorem val_chordsEl {l : Level.Shape} {N d : ℕ}
    (hfit : 2 * d + l.above.length ≤ N) :
    (l.chordsEl h N d).val = pull R (block N (2 * d) l.width) (Level.Shape.value Φ l) := by
  cases l with
  | @crossing pos t i hp =>
    obtain ⟨e1, -⟩ := width_crossing pos t i hp
    have hp' : i < t.length := hp
    have hi : i + 1 < (crossing pos t i (hi := hp)).width := by
      show i + 1 < (crossing pos t i (hi := hp)).above.length
      omega
    have hr : pullU R (BraidRep.pair (crossing pos t i (hi := hp)).width i) (rMatrix R (0 :
        Fin 2) 1) =
        rMatrix R (⟨i, by omega⟩ : Fin _) ⟨i + 1, hi⟩ := by
      refine pullU_rMatrix_of_filter R _ (by decide) ?_ ?_ <;>
        refine Finset.ext fun c => ?_ <;>
        rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] <;>
        simp only [Finset.mem_univ, true_and, BraidRep.pair] <;>
        split_ifs <;> simp <;> omega
    have hP : rPair (R := R) N (2 * d + i) =
        pullU R (block N (2 * d) (crossing pos t i (hi := hp)).width)
          (rMatrix R (⟨i, by omega⟩ : Fin _) ⟨i + 1, hi⟩) := by
      rw [← hr]
      refine (pullU_pullU_eq _ _ _ _ (fun c => ?_) _).symm
      change i + 1 < (crossing pos t i (hi := hp)).above.length at hi
      unfold block BraidRep.pair width
      split_ifs <;> simp only [Option.bind_some, Option.bind_none] <;>
        (try split_ifs) <;> first | rfl | omega
    simp only [chordsEl, value, dif_pos hi]
    cases pos <;> simp only [if_true, Bool.false_eq_true, if_false, hP, ← map_inv, val_pullU]
  | @cap t i hp => exact (map_one _).symm
  | @cup t i hp => exact (map_one _).symm
  | @move rev t i A B C hp =>
    obtain ⟨e1, -⟩ := width_move rev t i A B C hp
    have hp' : i < t.length := hp
    have hA : assocAt h N (2 * d + i) A.length B.length C.length =
        pullU R (block N (2 * d) (move rev t i A B C (hi := hp)).width)
          (pullU R (cabling i A.length B.length C.length) h.unit) := by
      refine (pullU_pullU_eq _ _ _ _ (fun c => ?_) _).symm
      unfold block cable cabling width
      split_ifs <;> simp only [Option.bind_some, Option.bind_none] <;>
        (try split_ifs) <;> first | rfl | omega
    cases rev
    · simp only [chordsEl, value, Bool.false_eq_true, if_false, hA, val_pullU, h.val_unit]
    · have hv : Ring.inverse Φ = (h.unit⁻¹).val := by
        rw [← Ring.inverse_unit h.unit, h.val_unit]
      simp only [chordsEl, value, if_true, hA, ← map_inv, val_pullU, hv]

end Level.Shape

namespace ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)
  {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The piece of a short strand on its edge, the higher cut first. -/
noncomputable def edgePiece (s : D.Strand) : Fin (2 * D.maxima) × ℕ :=
  (D.edge s, D.levels.length - s.1.1)

/-- Different short strands are different pieces of the edges. -/
theorem edgePiece_injective : Function.Injective D.edgePiece := fun a b h => by
  have ha := (D.mem_cutPoints_iff.1 a.2).1
  have hb := (D.mem_cutPoints_iff.1 b.2).1
  have h' : D.levels.length - a.1.1 = D.levels.length - b.1.1 := congrArg Prod.snd h
  exact D.edge_injective_level (by omega) (congrArg Prod.fst h)

/-- The short strand through a point of the cut above a level. -/
def strandAt (j : Fin D.levels.length) (i : Fin D.levels[j].width) : D.Strand :=
  ⟨((j : ℕ), i.val), D.mem_cutPoints_iff.2 ⟨j.isLt,
    (Level.Shape.cutWidth_eq j.isLt).symm ▸ i.isLt⟩⟩

/-- A short strand is at a point of a level when it has its cut and place. -/
theorem levelPoint_eq_some_iff (j : Fin D.levels.length) (s : D.Strand)
    (i : Fin D.levels[j].width) :
    ((if h : s.1.1 = (j : ℕ) ∧ s.1.2 < D.levels[j].width then some (⟨s.1.2, h.2⟩ : Fin _)
        else none) = some i) ↔ D.strandAt j i = s := by
  have hi := i.isLt
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff, Subtype.ext_iff, Prod.ext_iff, strandAt]
    omega
  · simp only [false_iff, Subtype.ext_iff, Prod.ext_iff, strandAt]
    rintro ⟨h1, h2⟩
    exact h ⟨h1.symm, h2 ▸ hi⟩

/-- **A level glued onto the edges is its chords moved to the top.** -/
theorem glue_edgePiece_levelValue (h : IsAssociator R Φ) (j : Fin D.levels.length) :
    glue R D.edgePiece (fun _ => false) (D.levelValue Φ j) =
      (permAut R (Fin (2 * D.maxima)) (D.toTop j)
        (D.levels[j].chordsEl h (2 * D.maxima) (D.dead j))).val := by
  have hj := j.isLt
  have hw : Level.Shape.cutWidth D.levels j = D.levels[j].width := Level.Shape.cutWidth_eq hj
  have hf := D.chained.fits (j := j) hj.le
  change 2 * D.dead j + _ ≤ 2 * D.maxima at hf
  unfold levelValue
  rw [glue_pull_of_injective (fun s i => D.levelPoint_eq_some_iff j s i)
    D.edgePiece_injective, permAut_apply, val_pullU, Level.Shape.val_chordsEl h (by
      rw [hw] at hf
      exact hf), pull_pull]
  refine Eq.trans ?_ (congrArg (pull R _)
    (glue_self R (fun _ => D.levels.length - (j : ℕ)) (Level.Shape.value Φ D.levels[j])))
  refine (pull_glue_of_injective (e := fun i => D.edge (D.strandAt j i)) (fun c i => ?_)
    (fun a b hab => (Prod.mk.inj hab).1) _ _).symm.trans rfl
  simp only [Option.bind_some, Level.Shape.block_eq_some_iff]
  constructor
  · intro hc
    refine ((Equiv.symm_apply_eq _).1 ?_).symm
    exact Fin.ext hc
  · rintro rfl
    simp [edge, strandAt, edgePlace]

/-- The value of a level is supported on the short strands at its cut. -/
theorem supportedOn_levelValue (Φ : CompletedChordAlgebra R (Fin 3)) (j : Fin D.levels.length) :
    SupportedOn R {s : D.Strand | s.1.1 = (j : ℕ)} (D.levelValue Φ j) :=
  (supportedOn_pull _ _).mono fun s hs => by
    by_contra hne
    exact hs (dif_neg fun h => hne h.1)

/-- Gluing onto the edges is multiplicative on levels from the top down. -/
theorem glue_edgePiece_prod (Φ : CompletedChordAlgebra R (Fin 3))
    (l : List (Fin D.levels.length)) (hl : l.Pairwise (· < ·)) :
    glue R D.edgePiece (fun _ => false) (l.map (D.levelValue Φ)).prod =
        (l.map fun j => glue R D.edgePiece (fun _ => false) (D.levelValue Φ j)).prod ∧
      SupportedOn R {s : D.Strand | ∃ j ∈ l, s.1.1 = ((j : Fin D.levels.length) : ℕ)}
        (l.map (D.levelValue Φ)).prod := by
  induction l with
  | nil =>
    refine ⟨glue_one D.edgePiece_injective _, ?_⟩
    have h1 := supportedOn_pull (R := R) (fun _ : D.Strand => (none : Option (Fin 1))) 1
    rw [map_one] at h1
    exact h1.mono fun s hs => absurd rfl hs
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    obtain ⟨h1, h2⟩ := ih hl.2
    simp only [List.map_cons, List.prod_cons]
    refine ⟨?_, ((D.supportedOn_levelValue Φ a).mono ?_).mul (h2.mono ?_)⟩
    · rw [glue_mul_of_supportedOn D.edgePiece_injective ?_ (D.supportedOn_levelValue Φ a) h2, h1]
      rintro s hs t ⟨j, hj, ht⟩ -
      have := hl.1 j hj
      have := j.isLt
      simp only [Set.mem_ofPred_eq] at hs
      refine Or.inl ?_
      show D.levels.length - t.1.1 < D.levels.length - s.1.1
      omega
    · exact fun s hs => ⟨a, List.mem_cons_self, hs⟩
    · exact fun s ⟨j, hj, ht⟩ => ⟨j, List.mem_cons_of_mem _ hj, ht⟩

/-- **The levels glued onto the edges are the chords of the steps.** -/
theorem glue_edgePiece_levels (h : IsAssociator R Φ) :
    glue R D.edgePiece (fun _ => false) (List.ofFn (D.levelValue Φ)).prod =
      (Level.Shape.steps h (2 * D.maxima) D.levels D.dirs 0).left.val := by
  rw [List.ofFn_eq_map, (D.glue_edgePiece_prod Φ _ (List.pairwise_lt_finRange _)).1,
    Level.Shape.left_steps, ← Units.coeHom_apply, map_list_prod, List.map_ofFn, List.ofFn_eq_map]
  exact congrArg List.prod (List.map_congr_left fun j _ => D.glue_edgePiece_levelValue h j)

end ParenthesizedDiagram

end Kontsevich
