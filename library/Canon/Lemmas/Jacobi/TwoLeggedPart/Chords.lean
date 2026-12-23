/-
A series that can take the place of a chord is the insertion of a two-legged series.
-/
import Canon.Lemmas.FiniteTypeFoundations.Join.Cabling
import Canon.Lemmas.Jacobi.TwoLeggedPart.TwoStrands

/-!
# Series that can take the place of a chord are two-legged

In Jacobi diagrams the operation `ψ²` at a strand is the doubling of the strand followed by the
joining of the two copies end to end.  An element that can take the place of a chord turns under
the doubling into its two copies, so `ψ²` multiplies it by two at both strands, and it is the
insertion of a two-legged series.

## Main results

* `Jacobi.sheetMap_chordsToJacobi`: `ψ²` of a chord diagram.
* `StrandChord.IsChordValue.exists_isTwoLegged_isInsertion`: the two-legged series.
-/

noncomputable section

namespace Jacobi

open StrandChord TangleSpace TangleDiagram FiniteTypeFoundations

namespace TwoLeggedPart

variable {S : Type} [DecidableEq S] (s : S)

/-- The strand under a copy: `none` is the second copy of `s`. -/
def overSheets : Option S → Option S := fun y => some (y.getD s)

/-- The place of a copy after joining. -/
def sheetPieces : Option S → S × ℕ := fun y => (y.getD s, if y = none then 1 else 0)

/-- The copies of a strand in their order. -/
def sheetJoin : S → List (Option S) := fun x => if x = s then [some s, none] else [some x]

theorem mem_sheetJoin {y : Option S} {x : S} : y ∈ sheetJoin s x ↔ y.getD s = x := by
  unfold sheetJoin
  split_ifs with h
  · subst h; cases y <;> simp
  · cases y <;> simp [Ne.symm h]

omit [DecidableEq S] in
theorem sheetPieces_injective : Function.Injective (sheetPieces s) := by
  rintro (_ | a) (_ | b) h <;> simp [sheetPieces] at h ⊢
  exact h

theorem isJoining_sheetJoin :
    IsJoining (skeletonKinds fun _ : Option S => false) (skeletonKinds fun _ : S => false)
      (sheetJoin s) := by
  refine ⟨⟨fun x => ?_, fun x x' hx y hy hy' => hx ?_,
    fun y => ⟨y.getD s, (mem_sheetJoin s).mpr rfl⟩⟩,
    fun x => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩
  · unfold sheetJoin
    split_ifs <;> simp
  · exact ((mem_sheetJoin s).mp hy).symm.trans ((mem_sheetJoin s).mp hy')

end TwoLeggedPart

open TwoLeggedPart

variable {R : Type*} [CommRing R] {X X' : Type} [DecidableEq X] [DecidableEq X'] [Fintype X']

/-- A cabled chord diagram in Jacobi diagrams: the sum over the copies for its end points. -/
theorem chordsToJacobi_pull_of (f : X' → Option X) (D : StrandChord.Diagram X) :
    chordsToJacobi R (fun _ : X' => false) (ChordAlgebra.pull R f (ChordAlgebra.of R X D)) =
      ∑ g : {g : {z // z ∈ StrandChord.Raw.points D.chords} → X' // ∀ z, f (g z) = some z.1.1},
        TangleSpace.of R (skeletonKinds fun _ : X' => false)
          (cableTangle f (FiniteTypeFoundations.chordTangle D) g.1 fun z =>
            (g.2 z).trans (congrArg some (site_chordTangle D z).symm)) := by
  rw [ChordAlgebra.pull_of, map_multiset_sum, Multiset.map_map, StrandChord.Diagram.sum_map_lifts]
  simp only [Function.comp_apply]
  rw [sum_rawLifts f D.isValid_chords _]
  refine (Finset.sum_subtype _ (fun g => by simp) _).trans (Finset.sum_congr rfl fun g _ => ?_)
  exact (chordsToJacobi_of ..).trans (TangleSpace.of_iso (cableTangle_chordTangle_iso f D g.1 g.2))

variable {S : Type} [DecidableEq S] [Fintype S] (s : S)

omit [Fintype S] in
/-- Doubling a strand and joining the copies, on a diagram: the legs on the second copy come
after those on the first. -/
theorem join_cableTangle_overSheets (D : TangleDiagram S) (T : Finset D.L)
    (hT : ∀ l ∈ T, D.site l = s)
    (hg : ∀ l, overSheets s (if l ∈ T then none else some (D.site l)) = some (D.site l)) :
    (cableTangle (overSheets s) D (fun l => if l ∈ T then none else some (D.site l)) hg).join
      (sheetJoin s) (isJoining_sheetJoin s).toIsCutting = D.sheets s T := by
  refine mk_legs_congr _ (funext fun x => ?_) ..
  change ((sheetJoin s x).flatMap fun y => ((overSheets s y).elim [] D.legs).filter
    fun l => decide ((if l ∈ T then none else some (D.site l)) = y)) = (D.sheets s T).legs x
  by_cases hx : x = s
  · subst hx
    rw [sheets_legs_self, sheetJoin, if_pos rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, overSheets,
      Option.getD_some, Option.getD_none, Option.elim_some, List.sheetSort]
    refine congrArg₂ (· ++ ·) (List.filter_congr fun l hl => ?_) (List.filter_congr fun l _ => ?_)
    · by_cases h : l ∈ T <;> simp [h, D.site_eq_of_mem hl]
    · by_cases h : l ∈ T <;> simp [h]
  · rw [sheets_legs_of_ne _ _ hx, sheetJoin, if_neg hx]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, overSheets,
      Option.getD_some, Option.elim_some]
    refine List.filter_eq_self.mpr fun l hl => ?_
    have h : l ∉ T := fun h => hx ((D.site_eq_of_mem hl).symm.trans (hT l h))
    simp [h, D.site_eq_of_mem hl]

/-- The sum over the sheets is the sum over the copies for the legs. -/
theorem sum_sheets_eq (D : TangleDiagram S) :
    ∑ T ∈ (D.legs s).toFinset.powerset,
        of R (skeletonKinds fun _ : S => false) (D.sheets s T) =
      ∑ g : {g : D.L → Option S // ∀ l, overSheets s (g l) = some (D.site l)},
        of R (skeletonKinds fun _ : S => false) ((cableTangle (overSheets s) D g.1 g.2).join
          (sheetJoin s) (isJoining_sheetJoin s).toIsCutting) := by
  have hs : ∀ T ∈ (D.legs s).toFinset.powerset, ∀ l ∈ T, D.site l = s := fun T hT l hl =>
    D.site_eq_of_mem (List.mem_toFinset.mp (Finset.mem_powerset.mp hT hl))
  refine Finset.sum_bij'
    (fun T hT => ⟨fun l => if l ∈ T then none else some (D.site l), fun l => ?_⟩)
    (fun g _ => Finset.univ.filter fun l => g.1 l = none)
    (fun T _ => Finset.mem_univ _) (fun g _ => ?_) (fun T hT => ?_) (fun g _ => ?_)
    fun T hT => ?_
  · by_cases h : l ∈ T
    · simp only [if_pos h]
      rw [hs T hT l h]
      rfl
    · simp only [if_neg h]
      rfl
  · rw [Finset.mem_powerset]
    intro l hl
    have h := g.2 l
    have hn : g.1 l = none := (Finset.mem_filter.mp hl).2
    rw [hn, overSheets, Option.getD_none] at h
    have hls : D.site l = s := (Option.some_injective _ h).symm
    exact List.mem_toFinset.mpr (hls ▸ D.mem_legs_site l)
  · ext l
    simp
  · refine Subtype.ext (funext fun l => ?_)
    have h := g.2 l
    rcases hl : g.1 l with _ | x <;> simp [hl, overSheets] at h ⊢
    exact h.symm
  · exact congrArg (of R _) (join_cableTangle_overSheets s D T (hs T hT) _).symm

/-- **`ψ²` of a chord diagram.** -/
theorem sheetMap_chordsToJacobi
    (hno : ∀ t : S, skeletonKinds (fun _ : S => false) t ≠ SiteKind.circledAsterisk)
    (a : ChordAlgebra R S) :
    sheetMap R (skeletonKinds fun _ : S => false) s rfl hno
        (chordsToJacobi R (fun _ : S => false) a) =
      chordsToJacobi R (fun _ : S => false)
        (ChordAlgebra.glue R (sheetPieces s) (fun _ => false)
          (ChordAlgebra.pull R (overSheets s) a)) := by
  rw [chordsToJacobi_glue (sheetPieces_injective s) (isJoining_sheetJoin s)
    (fun x y hy => (mem_sheetJoin s).mp hy) (fun x => ⟨_, SiteKind.SameLegs.refl _ _, by
      unfold sheetJoin
      split_ifs <;> simp [sheetPieces]⟩) R]
  induction a using ChordAlgebra.induction_smul_of with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of r D =>
    simp only [map_smul]
    refine congrArg (r • ·) ?_
    rw [chordsToJacobi_of, chordsToJacobi_pull_of, map_sum]
    refine (sheetMap_of rfl hno _).trans ((sum_sheets_eq s _).trans ?_)
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun g => forall_congr' fun z => ?_) _ _
      fun g => ?_
    · rw [site_chordTangle D z]
    · rw [joinSpace_of]
      rfl

end Jacobi

namespace StrandChord

open Jacobi Jacobi.TwoLeggedPart FiniteTypeFoundations

variable {k : Type*} [Field k] [CharZero k] {a : CompletedChordAlgebra k (Fin 2)}

/-- Doubling a strand of an element that can take the place of a chord and joining the copies
doubles the element. -/
theorem IsChordValue.glue_pull_overSheets {R : Type*} [CommRing R]
    {a : CompletedChordAlgebra R (Fin 2)} (h : IsChordValue a) (s : Fin 2) :
    CompletedChordAlgebra.glue R (sheetPieces s) (fun _ => false)
      (CompletedChordAlgebra.pull R (overSheets s) a) = (2 : R) • a := by
  have key : ∀ x y : Option (Fin 2), x.getD s = 0 → y.getD s = 1 →
      CompletedChordAlgebra.glue R (sheetPieces s) (fun _ => false)
        (CompletedChordAlgebra.pull R (pairOn x y) a) = a := by
    intro x y hx hy
    have hxy : x ≠ y := fun e => absurd (hx.symm.trans (e ▸ hy)) (by decide)
    rw [CompletedChordAlgebra.glue_pull_of_injective (pairOn_eq_some_iff hxy)
      (sheetPieces_injective s)]
    refine GradedCompletion.ext fun d => ?_
    rw [CompletedChordAlgebra.component_glue]
    refine ChordAlgebra.glue_eq_self_of_mem_supportedOn (fun i j e => ?_) (fun i _ => ?_)
      (ChordAlgebra.mem_supportedOn_univ _)
    · have := congrArg Prod.fst e
      fin_cases i <;> fin_cases j <;> simp_all [sheetPieces]
    · fin_cases i <;> simp [sheetPieces, hx, hy]
  rw [h.pull_eq_sum, map_sum]
  refine (Finset.sum_congr rfl fun x hx => (map_sum _ _ _).trans (Finset.sum_congr rfl fun y hy =>
    key x y (Option.some_injective _ (Finset.mem_filter.mp hx).2)
      (Option.some_injective _ (Finset.mem_filter.mp hy).2))).trans ?_
  rw [Finset.sum_const, Finset.sum_const, smul_smul, ← Nat.cast_smul_eq_nsmul R]
  fin_cases s <;>
    exact congrArg (· • a) (Nat.cast_two (R := R))

/-- In Jacobi diagrams an element that can take the place of a chord has, in every degree, one
leg on each strand and is connected. -/
theorem IsChordValue.mem_oneLegEachPart (h : IsChordValue a) (d : ℕ) :
    chordsToJacobi k (fun _ : Fin 2 => false)
        (GradedCompletion.component (ChordAlgebra.degreePart k (Fin 2)) d a) ∈
      oneLegEachPart k d := by
  refine TwoStrands.mem_oneLegEachPart
    (chordsToJacobi_mem_degreePart k _ d (GradedCompletion.component_mem d a)) fun s => ?_
  refine (sheetMap_chordsToJacobi s _ _).trans ?_
  rw [← CompletedChordAlgebra.component_pull, ← CompletedChordAlgebra.component_glue,
    h.glue_pull_overSheets s, map_smul, map_smul]

/-- **An element that can take the place of a chord is the insertion of a two-legged series.** -/
theorem IsChordValue.exists_isTwoLegged_isInsertion (h : IsChordValue a)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart k (Fin 2)) 1 a =
      ChordAlgebra.of k (Fin 2) (Diagram.chord 0 1)) :
    ∃ β : GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)),
      IsTwoLegged k β ∧
        GradedCompletion.component _ 1 β = TangleSpace.of k _ SmallDiagram.strut ∧
        IsInsertion k β a :=
  Jacobi.exists_isTwoLegged_isInsertion h.component_zero h1 h.symm fun d _ => h.mem_oneLegEachPart d

end StrandChord

end
