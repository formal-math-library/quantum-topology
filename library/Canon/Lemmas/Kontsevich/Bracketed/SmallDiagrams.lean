import Canon.Lemmas.Associator.DegreeTwo
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Kontsevich.Bracketed.Associator
import Canon.Lemmas.Kontsevich.Bracketed.FallingPictures
import Canon.Lemmas.Kontsevich.Bracketed.StrandIntegral

/-!
# Diagrams of strands with at most one level

Vertical strands have the diagram without a level, with the same brackets above and below.  Three of
them have two more diagrams, which move the brackets and have the associator and its inverse as
integrals, so that the integral depends on the brackets.  A half twist of two strands has a diagram
with one crossing, and its integral has half a chord in degree one.

## Main definitions

* `FurtherNotions.BracketedIntegral.straight`: falling strands without a crossing.
* `FurtherNotions.BracketedIntegral.moveBrackets`: the two diagrams that move brackets.
* `FurtherNotions.BracketedIntegral.rebracket`: the first one.
* `FurtherNotions.BracketedIntegral.halfTwist`: one crossing.

## Main results

* `FurtherNotions.BracketedIntegral.diagramIntegral_straight`,
  `component_diagramIntegral_rebracket`, `component_two_log_diagramIntegral_moveBrackets_true`,
  `component_one_diagramIntegral_halfTwist`: the integrals.
* `FurtherNotions.BracketedIntegral.diagramIntegral_moveBrackets_true_ne`: the brackets matter.
* `FurtherNotions.BracketedIntegral.exists_presents_vertical`, `exists_presents_halfTwist`: they present
  vertical strands and half twists.
-/

open FiniteTypeFoundations Kontsevich StrandChord Jacobi Set TangleB
open StrandChord.CompletedChordAlgebra (pull glue rMatrix halfChord)
open scoped Real

noncomputable section

namespace FurtherNotions.BracketedIntegral

/-- The word with the brackets `b` at whose points all strands fall. -/
def fallingWord (b : NonAssocWord Unit) : NonAssocWord Bool :=
  WithOne.map (FreeMagma.map fun _ => false) b

/-- It has the brackets `b`. -/
theorem unsigned_fallingWord (b : NonAssocWord Unit) : Level.unsigned (fallingWord b) = b := by
  induction b using WithOne.recOneCoe with
  | one => rfl
  | coe t =>
    have h : FreeMagma.map (fun _ : Bool => ()) (FreeMagma.map (fun _ : Unit => false) t) = t := by
      induction t using FreeMagma.recOnMul with
      | ih1 x => rfl
      | ih2 u v hu hv => rw [map_mul, map_mul, hu, hv]
    exact congrArg (fun t : FreeMagma Unit => (t : WithOne (FreeMagma Unit))) h

/-- Its points are those of `b`. -/
theorem signList_fallingWord (b : NonAssocWord Unit) :
    Level.signList (fallingWord b) = List.replicate b.length false := by
  induction b using WithOne.recOneCoe with
  | one => rfl
  | coe t =>
    induction t using FreeMagma.recOnMul with
    | ih1 x => rfl
    | ih2 u v hu hv =>
      refine (congrArg₂ (· ++ ·) hu hv).trans ?_
      rw [List.replicate_append_replicate]
      rfl

/-- The points of a diagram without levels. -/
theorem mem_points_fallingWord {b : NonAssocWord Unit} {s : ℕ × ℕ} :
    s ∈ QTangle.points (fallingWord b) [] ↔ s.1 = 0 ∧ s.2 < b.length := by
  obtain ⟨j, i⟩ := s
  simp [QTangle.points, QTangle.dirs, Level.cutPoints, signList_fallingWord, and_comm, eq_comm]

variable {m : ℕ}

/-- Falling strands with the brackets `b`, without a crossing. -/
def straight (b : NonAssocWord Unit) (hb : b.length = m) : QTangleDecomposition (Fin m) where
  levels := []
  top := fallingWord b
  bottom := fallingWord b
  joins := rfl
  closed := fun _ => false
  walk := fun i => [(0, i)]
  walk_nodup := fun i => ⟨List.nodup_singleton _, fun s hs => by
    rw [List.mem_singleton.1 hs, mem_points_fallingWord, hb]
    exact ⟨rfl, i.2⟩⟩
  covers := fun s hs => by
    obtain ⟨j, i⟩ := s
    obtain ⟨rfl, h⟩ := mem_points_fallingWord.1 hs
    exact ⟨⟨i, hb ▸ h⟩, List.mem_singleton_self _, fun x hx =>
      Fin.ext (congrArg Prod.snd (List.mem_singleton.1 hx)).symm⟩
  walk_ne_nil := fun _ => List.cons_ne_nil _ _
  walk_arc := fun i _ => by
    have h : QTangle.isUp (fallingWord b) [] (0, (i : ℕ)) = false := by
      simp [QTangle.isUp, QTangle.dirs, signList_fallingWord]
    constructor
    · simp [QTangle.enters, h]
    · simp [QTangle.next?, h]
  walk_circle := fun _ h => absurd h Bool.false_ne_true
  walk_start := fun _ h => absurd h Bool.false_ne_true

/-- Three falling strands without a crossing, with the brackets `x (x x)` at the top and `(x x) x`
at the bottom, or conversely. -/
def moveBrackets (back : Bool) : QTangleDecomposition (Fin 3) where
  levels := [⟨.move back (.of ()) 0 (.of ()) (.of ()) (.of ()) (hi := by decide),
    bif back then .of false * .of false * .of false else .of false * (.of false * .of false),
    bif back then .of false * (.of false * .of false) else .of false * .of false * .of false,
    by cases back <;> rfl, by cases back <;> rfl, by cases back <;> decide⟩]
  top := bif back then .of false * .of false * .of false else .of false * (.of false * .of false)
  bottom := bif back then .of false * (.of false * .of false) else .of false * .of false * .of false
  joins := rfl
  closed := fun _ => false
  walk := fun i => [(0, i), (1, i)]
  walk_nodup := by cases back <;> decide
  covers := by cases back <;> unfold ExistsUnique <;> decide
  walk_ne_nil := by decide
  walk_arc := by cases back <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- Three falling strands without a crossing, with the brackets `x (x x)` at the top and `(x x) x`
at the bottom. -/
abbrev rebracket : QTangleDecomposition (Fin 3) := moveBrackets false

/-- A half twist of two falling strands: one crossing, which is positive for `p = true`. -/
def halfTwist (p : Bool) : QTangleDecomposition (Fin 2) where
  levels := [⟨.crossing p (.of ()) 0 (hi := by decide), .of false * .of false,
    .of false * .of false, rfl, rfl, by cases p <;> decide⟩]
  top := .of false * .of false
  bottom := .of false * .of false
  joins := rfl
  closed := fun _ => false
  walk := ![[(0, 0), (1, 1)], [(0, 1), (1, 0)]]
  walk_nodup := by cases p <;> decide
  covers := by cases p <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by decide
  walk_arc := by cases p <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

section Integrals

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- **Falling strands without a crossing** have the integral `1`, with all brackets. -/
theorem diagramIntegral_straight (Φ : CompletedChordAlgebra K (Fin 3))
    {b : NonAssocWord Unit} (hb : b.length = m) : diagramIntegral Φ (straight b hb) = 1 := by
  obtain ⟨c, -, hpow, h⟩ := exists_component_diagramIntegral Φ (straight b hb) fun _ => rfl
  refine GradedCompletion.ext fun d => ?_
  rw [h, compositeValue_of_levels_eq_nil rfl, GradedCompletion.component_one,
    GradedCompletion.component_one]
  split_ifs
  · simpa using hpow 1 0
  · exact map_zero c

/-- The value of a diagram that moves brackets is the associator or its inverse. -/
theorem compositeValue_moveBrackets (Φ : CompletedChordAlgebra K (Fin 3)) (back : Bool) :
    (moveBrackets back).compositeValue Φ =
      glue K (fun a => (a, 0)) (fun _ => true) (if back then Ring.inverse Φ else Φ) := by
  have hc : ∀ c : Fin 3, Level.Shape.cabling 0 1 1 1 c = some c := by decide
  have key : ∀ Ψ : CompletedChordAlgebra K (Fin 3),
      pull K (Level.Shape.cabling (n := 3) 0 1 1 1) Ψ = Ψ := fun Ψ => by
    rw [funext hc, CompletedChordAlgebra.pull_some]
  have h : ∀ i : Fin 3, (0, (i : ℕ)) ∈ QTangle.points (moveBrackets back).top
      (moveBrackets back).levels := by cases back <;> decide
  have hu : ∀ i : Fin 3, (!(moveBrackets back).isUp (0, i)) = true := by cases back <;> decide
  cases back
  · exact (compositeValue_of_length_eq_one (D := moveBrackets false) rfl ⟨0, Nat.one_pos⟩ h
      Φ).trans ((congrArg₂ (glue K · · _) (funext fun i : Fin 3 => piece_eq (x := i) rfl)
        (funext hu)).trans (congrArg _ (key _)))
  · exact (compositeValue_of_length_eq_one (D := moveBrackets true) rfl ⟨0, Nat.one_pos⟩ h
      Φ).trans ((congrArg₂ (glue K · · _) (funext fun i : Fin 3 => piece_eq (x := i) rfl)
        (funext hu)).trans (congrArg _ (key _)))

/-- **The integral of three falling strands with other brackets below** is the associator or its
inverse, whose chord diagrams are read as Jacobi diagrams. -/
theorem exists_component_diagramIntegral_moveBrackets (Φ : CompletedChordAlgebra K (Fin 3)) :
    ∃ s : ChordAlgebra K (Fin 3) →ₐ[K] TangleSpace K (fun _ : Fin 3 => SiteKind.interval),
      (∀ i j, i ≠ j → s (.of K _ (StrandChord.Diagram.chord i j)) =
        .of K _ (SmallDiagram.strandChord i j)) ∧
      ∀ back d, GradedCompletion.component _ d (diagramIntegral Φ (moveBrackets back)) =
        s (GradedCompletion.component _ d (if back then Ring.inverse Φ else Φ)) := by
  obtain ⟨s, hs, hc⟩ := exists_fallingHom K 3
  refine ⟨s, hc, fun back d => ?_⟩
  obtain ⟨c, hof, -, h⟩ := exists_component_diagramIntegral Φ (moveBrackets back) fun _ => rfl
  rw [h, compositeValue_moveBrackets, CompletedChordAlgebra.component_glue, hs c hof]

/-- The integrals for the two moves of brackets are inverse to each other. -/
theorem diagramIntegral_moveBrackets_mul (back : Bool) {Φ : CompletedChordAlgebra K (Fin 3)}
    (hΦ : IsUnit Φ) : diagramIntegral Φ (moveBrackets back) *
      diagramIntegral Φ (moveBrackets !back) = 1 := by
  obtain ⟨s, -, h⟩ := exists_component_diagramIntegral_moveBrackets Φ
  refine GradedCompletion.ext fun d => ?_
  have e : (if back then Ring.inverse Φ else Φ) * (if !back then Ring.inverse Φ else Φ) = 1 := by
    cases back
    exacts [Ring.mul_inverse_cancel Φ hΦ, Ring.inverse_mul_cancel Φ hΦ]
  rw [GradedCompletion.component_mul, Finset.sum_congr rfl fun q _ => by rw [h, h, ← map_mul],
    ← map_sum, ← GradedCompletion.component_mul, e, GradedCompletion.component_one,
    GradedCompletion.component_one, apply_ite s, map_one, map_zero]

/-- The value of a half twist: half a chord is exponentiated, with the sign of the crossing. -/
theorem compositeValue_halfTwist (Φ : CompletedChordAlgebra K (Fin 3)) (p : Bool) :
    (halfTwist p).compositeValue Φ = glue K (fun a => (a, 0)) (fun _ => true)
      (if p then rMatrix K (0 : Fin 2) 1 else (rMatrix K (0 : Fin 2) 1)⁻¹).val := by
  have h : ∀ i : Fin 2, (0, (i : ℕ)) ∈ QTangle.points (halfTwist p).top (halfTwist p).levels := by
    cases p <;> decide
  have hu : ∀ i : Fin 2, (!(halfTwist p).isUp (0, i)) = true := by cases p <;> decide
  cases p
  · exact (compositeValue_of_length_eq_one (D := halfTwist false) rfl ⟨0, Nat.one_pos⟩ h
      Φ).trans ((congrArg₂ (glue K · · _) (funext fun i : Fin 2 => by
        fin_cases i
        exacts [piece_eq (x := 0) rfl, piece_eq (x := 1) rfl]) (funext hu)).trans (congrArg _ rfl))
  · exact (compositeValue_of_length_eq_one (D := halfTwist true) rfl ⟨0, Nat.one_pos⟩ h
      Φ).trans ((congrArg₂ (glue K · · _) (funext fun i : Fin 2 => by
        fin_cases i
        exacts [piece_eq (x := 0) rfl, piece_eq (x := 1) rfl]) (funext hu)).trans (congrArg _ rfl))

/-- **The integral of a half twist** begins with half a chord, with the sign of the crossing. -/
theorem component_one_diagramIntegral_halfTwist (Φ : CompletedChordAlgebra K (Fin 3)) (p : Bool) :
    GradedCompletion.component _ 1 (diagramIntegral Φ (halfTwist p)) =
      algebraMap ℚ K (if p then 2⁻¹ else -2⁻¹) •
        .of K _ (SmallDiagram.strandChord (0 : Fin 2) 1) := by
  obtain ⟨s, hs, hc⟩ := exists_fallingHom K 2
  obtain ⟨c, hof, -, h⟩ :=
    exists_component_diagramIntegral Φ (halfTwist p) (by cases p <;> decide)
  rw [h, compositeValue_halfTwist, CompletedChordAlgebra.component_glue, ← hs c hof,
    ← hc 0 1 (by decide), ← map_smul]
  refine congrArg s ?_
  cases p
  · refine (GradedCompletion.component_one_exp _).trans ?_
    rw [map_neg, CompletedChordAlgebra.component_halfChord, if_pos rfl, if_neg Bool.false_ne_true,
      map_neg, neg_smul]
  · refine (GradedCompletion.component_one_exp _).trans ?_
    rw [CompletedChordAlgebra.component_halfChord, if_pos rfl, if_pos rfl]

end Integrals

section Associator

variable {K : Type*} [Field K] [Algebra ℚ K]
  {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
  (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)

open GradedCompletion SmallDiagram

include hφ

/-- For a Drinfeld associator with the parameter `1`, the integral of three falling strands with
`x (x x)` above and `(x x) x` below begins with `1` and a tripod in degree two. -/
theorem component_diagramIntegral_rebracket :
    component _ 0 (diagramIntegral (associatorOfSeries K φ) rebracket) = 1 ∧
    component _ 1 (diagramIntegral (associatorOfSeries K φ) rebracket) = 0 ∧
    component _ 2 (diagramIntegral (associatorOfSeries K φ) rebracket) =
      (24⁻¹ : K) • .of K _ (strandTripod (1 : Fin 3) 2 0) := by
  have := algebraRat.charZero K
  obtain ⟨s, hs, h⟩ := exists_component_diagramIntegral_moveBrackets (associatorOfSeries K φ)
  have hc : ∀ d, component _ d (diagramIntegral (associatorOfSeries K φ) rebracket) =
      FreeAlgebra.lift K ![.of K _ (strandChord (0 : Fin 3) 1), .of K _ (strandChord (1 : Fin 3) 2)]
        (component (FreeAlgebra.gradedPart K (Fin 2)) d φ) := fun d => by
    rw [h false, if_neg Bool.false_ne_true, associatorOfSeries, CompletedChordAlgebra.evalChords,
      component_map, ← AlgHom.comp_apply]
    refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun x => ?_)) _
    fin_cases x <;> simp [hs]
  refine ⟨(hc 0).trans (by rw [hφ.groupLike.component_zero, map_one]),
    (hc 1).trans (by rw [hφ.component_one, map_zero]), (hc 2).trans ?_⟩
  have hm : ∀ D E : TangleDiagram (Fin 3), TangleSpace.of K (fun _ => SiteKind.interval)
      (D.stack E) = .of K _ D * .of K _ E := fun D E => (TangleSpace.stack_of_of K _ _ D E).symm
  rw [hφ.component_two, ← of_stack_chord_sub_of_stack_chord, hm, hm]
  simp

/-- **Brackets matter.**  The logarithm of this integral begins with the tripod. -/
theorem component_two_log_diagramIntegral_rebracket :
    component _ 2 (log (diagramIntegral (associatorOfSeries K φ) rebracket)) =
      (24⁻¹ : K) • .of K _ (strandTripod (1 : Fin 3) 2 0) := by
  obtain ⟨h0, h1, h2⟩ := component_diagramIntegral_rebracket hφ
  rw [component_two_log h0, h1, h2, mul_zero, smul_zero, sub_zero]

omit hφ in
/-- The tripod is not `0`. -/
theorem smul_strandTripod_ne_zero (K : Type*) [Field K] [Algebra ℚ K] :
    (24⁻¹ : K) • .of K _ (SmallDiagram.strandTripod (1 : Fin 3) 2 0) ≠
      (0 : TangleSpace K fun _ : Fin 3 => SiteKind.interval) := by
  have := algebraRat.charZero K
  rw [← SmallDiagram.of_stack_chord_sub_of_stack_chord K]
  exact smul_ne_zero (by norm_num) (sub_ne_zero.2 (SmallDiagram.of_stack_chord01_chord12_ne K))

/-- This logarithm is not `0`, which it is with the same brackets above and below. -/
theorem log_diagramIntegral_rebracket_ne_zero :
    log (diagramIntegral (associatorOfSeries K φ) rebracket) ≠ 0 := fun h =>
  smul_strandTripod_ne_zero K
    ((component_two_log_diagramIntegral_rebracket hφ).symm.trans (by rw [h, map_zero]))

omit hφ in
/-- The logarithms of the integrals for the two moves of brackets are opposite. -/
theorem log_diagramIntegral_moveBrackets_true {Φ : CompletedChordAlgebra K (Fin 3)}
    (hΦ : component _ 0 Φ = 1) :
    log (diagramIntegral Φ (moveBrackets true)) = -log (diagramIntegral Φ rebracket) := by
  have hu := isUnit_of_component_zero_eq_one _ hΦ
  have h : diagramIntegral Φ (moveBrackets true) * diagramIntegral Φ rebracket = 1 :=
    diagramIntegral_moveBrackets_mul true hu
  obtain ⟨s, -, hs⟩ := exists_component_diagramIntegral_moveBrackets Φ
  have h0 : component _ 0 (diagramIntegral Φ rebracket) = 1 := by
    rw [hs, if_neg Bool.false_ne_true, hΦ, map_one]
  have h1 := congrArg (component _ 0) h
  rw [component_zero_mul, h0, mul_one, component_one, if_pos rfl] at h1
  rw [eq_neg_iff_add_eq_zero, ← log_mul h1 h0
    (h.trans (diagramIntegral_moveBrackets_mul false hu).symm), h, log_one]

/-- With `(x x) x` above and `x (x x)` below the logarithm begins with the opposite tripod. -/
theorem component_two_log_diagramIntegral_moveBrackets_true :
    component _ 2 (log (diagramIntegral (associatorOfSeries K φ) (moveBrackets true))) =
      -((24⁻¹ : K) • .of K _ (strandTripod (1 : Fin 3) 2 0)) := by
  rw [log_diagramIntegral_moveBrackets_true (isGroupLike_associatorOfSeries hφ.groupLike).1,
    map_neg, component_two_log_diagramIntegral_rebracket hφ]

/-- The two integrals differ. -/
theorem diagramIntegral_moveBrackets_true_ne :
    diagramIntegral (associatorOfSeries K φ) (moveBrackets true) ≠
      diagramIntegral (associatorOfSeries K φ) rebracket := fun h => by
  have h1 := component_two_log_diagramIntegral_moveBrackets_true hφ
  rw [h, component_two_log_diagramIntegral_rebracket hφ, eq_neg_iff_add_eq_zero, ← two_nsmul] at h1
  have := algebraRat.charZero K
  refine smul_strandTripod_ne_zero K ?_
  rw [← Nat.cast_smul_eq_nsmul K] at h1
  exact (smul_eq_zero.1 h1).resolve_left (by norm_num)

end Associator

/-- **Vertical strands** have the diagram without a crossing as their picture, with all brackets. -/
theorem draws_straight {b : NonAssocWord Unit} (hb : b.length = m) {w h : ℝ} (hw : 0 < w)
    (hh : 0 < h) {p : Fin m → ℝ} (hp : StrictMono p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) :
    (straight b hb).Draws (Equiv.sumEmpty (Fin m) (Fin 0)).symm
      (verticalStrands w h hw hh p hp.injective hpw) := by
  obtain ⟨T, hT⟩ : ∃ T, T = verticalStrands w h hw hh p hp.injective hpw := ⟨_, rfl⟩
  have harc : ∀ i t, T.arc i t = (p i, 0, T.height * (1 - t)) := by
    subst hT
    exact verticalStrands_arc w h hw hh p hp.injective hpw
  have ho : ∀ t, InOrder T (List.finRange m) t := fun t => ⟨List.mem_finRange,
    (List.pairwise_lt_finRange m).imp fun hij => by rw [harc, harc]; exact hp hij⟩
  rw [← hT]
  refine Falls.draws (fun i t => congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (harc i t))
    (fun _ => rfl) (τ := fun j => 1 / 2 + j) (fun i j hij => by simpa using hij) (by norm_num)
    (by simp [straight]; norm_num) (fun t _ => ⟨_, ho t⟩) (fun t _ => ⟨_, ho t⟩)
    (fun j => j.elim0) (l := fun _ => List.finRange m) (fun j _ => ho _) (fun j hj => ?_)
    fun x q hq => ?_
  · obtain rfl := Nat.le_zero.1 hj
    simp [straight, QTangle.dirs, signList_fallingWord, hb]
  · obtain rfl := List.mem_singleton.1 hq
    simp

/-- They have the diagrams that move brackets as well. -/
theorem draws_moveBrackets (back : Bool) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {p : Fin 3 → ℝ}
    (hp : StrictMono p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) :
    (moveBrackets back).Draws (Equiv.sumEmpty (Fin 3) (Fin 0)).symm
      (verticalStrands w h hw hh p hp.injective hpw) := by
  obtain ⟨T, hT⟩ : ∃ T, T = verticalStrands w h hw hh p hp.injective hpw := ⟨_, rfl⟩
  have harc : ∀ i t, T.arc i t = (p i, 0, T.height * (1 - t)) := by
    subst hT
    exact verticalStrands_arc w h hw hh p hp.injective hpw
  have ho : ∀ t, InOrder T [0, 1, 2] t := fun t => ⟨by decide, by
    simp only [List.pairwise_cons, harc]
    simpa using ⟨⟨hp (by decide), hp (by decide)⟩, hp (by decide)⟩⟩
  have hfall : Falls T := fun i t => congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (harc i t)
  rw [← hT]
  refine hfall.draws (fun _ => rfl) (τ := fun j => (j + 1) / 3) (fun i j hij => ?_) (by norm_num)
    (by norm_num [moveBrackets]) (fun t _ => ⟨_, ho t⟩) (fun t _ => ⟨_, ho t⟩) (fun j => ?_)
    (l := fun _ => [0, 1, 2]) (fun j _ => ho _) (by cases back <;> decide)
    (by cases back <;> decide)
  · have h : (i : ℝ) < j := Nat.cast_lt.2 hij
    linarith
  · match j with
    | ⟨0, _⟩ => exact hfall.isWordIn_nil (by norm_num) (by norm_num) fun t _ => ⟨_, ho t⟩

/-- **Three vertical strands** with the blackboard framing are presented by the diagrams with the
same brackets above and below and by those that move the brackets. -/
theorem exists_presents_vertical : ∃ L : FramedTangleB 3 0,
    (∀ (b : NonAssocWord Unit) (hb : b.length = 3),
      (straight b hb).Presents (Equiv.sumEmpty (Fin 3) (Fin 0)).symm L) ∧
    ∀ back, (moveBrackets back).Presents (Equiv.sumEmpty (Fin 3) (Fin 0)).symm L := by
  have hp : StrictMono fun i : Fin 3 => ((i : ℝ) + 1) / 4 := fun i j h => by
    have h : (i : ℝ) < j := by exact_mod_cast h
    show ((i : ℝ) + 1) / 4 < ((j : ℝ) + 1) / 4
    linarith
  have hpw : ∀ i : Fin 3, ((i : ℝ) + 1) / 4 ∈ Ioo (0 : ℝ) 1 := fun i => by
    fin_cases i <;> norm_num
  obtain ⟨L, hL, hbb⟩ := Falls.exists_isBlackboard
    (T := verticalStrands 1 1 one_pos one_pos _ hp.injective hpw)
    fun i t => by rw [verticalStrands_arc]; rfl
  exact ⟨L, fun b hb => presents_of_isBlackboard hbb (hL ▸ draws_straight hb _ _ hp hpw),
    fun back => presents_of_isBlackboard hbb (hL ▸ draws_moveBrackets back _ _ hp hpw)⟩

/-- **A half twist** of two strands with the blackboard framing is presented by the diagram with one
crossing. -/
theorem exists_presents_halfTwist (p : Bool) : ∃ L : FramedTangleB 2 0,
    (halfTwist p).Presents (Equiv.sumEmpty (Fin 2) (Fin 0)).symm L := by
  have hb : Real.sin (if p then -π else π) = 0 := by cases p <;> simp
  obtain ⟨T, hturn⟩ : ∃ T, Turns p π T := ⟨_, turns_twoHelix one_pos hb rfl⟩
  obtain ⟨L, rfl, hL⟩ := hturn.falls.exists_isBlackboard
  refine ⟨L, presents_of_isBlackboard hL ?_⟩
  have hpi := Real.pi_pos
  have hl0 : ∀ t ∈ Icc (0 : ℝ) (1 / 4), InOrder L.toTangleB [0, 1] t := fun t ht =>
    hturn.inOrder (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
  have hl1 : ∀ t ∈ Icc (3 / 4 : ℝ) 1, InOrder L.toTangleB [1, 0] t := fun t ht =>
    hturn.inOrder' (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [ht.1]) (by nlinarith [ht.2]))
  have hc : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), Real.cos (π * t) = 0 ↔ t = 1 / 2 := fun t ht => by
    rw [← Real.cos_pi_div_two, Real.injOn_cos.eq_iff ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      ⟨by linarith, by linarith⟩, ← mul_right_inj' hpi.ne' (b := t)]
    ring_nf
  have hw := hturn.isWordIn_crossing hpi (s := 1 / 4) (t₀ := 1 / 2) (s' := 3 / 4) (u := 1) (v := 0)
    (by norm_num) (by norm_num) (by norm_num) (by decide) hc
    (by norm_num [twoHelixRadius, show π * (1 / 2) = π / 2 by ring])
  refine hturn.falls.draws (fun _ => rfl) (τ := fun j => (1 + 2 * j) / 4) (fun i j hij => ?_)
    (by norm_num) (by norm_num [halfTwist]) (fun t ht => ⟨_, hl0 t (by simpa using ht)⟩)
    (fun t ht => ⟨_, hl1 t (by norm_num [halfTwist] at ht ⊢; exact ht)⟩) (fun j => ?_)
    (l := fun j => if j = 0 then [0, 1] else [1, 0]) (fun j hj => ?_) (by cases p <;> decide)
    (by cases p <;> decide)
  · have h : (i : ℝ) < j := Nat.cast_lt.2 hij
    linarith
  · have hslab : ∀ j : Fin 1, levelSlab (halfTwist p).levels[j] =
        some ⟨[], .box (p, true, true), []⟩ := fun j => by fin_cases j; cases p <;> rfl
    rw [show levelSlab (halfTwist p).levels[j] = _ from hslab j, Option.toList_some]
    match j with
    | ⟨0, _⟩ => norm_num at hw ⊢; exact hw
  · match j with
    | 0 => exact hl0 _ (by norm_num)
    | 1 => exact hl1 _ (by norm_num)
    | j + 2 => exact absurd (show j + 2 ≤ 1 from hj) (by omega)

end FurtherNotions.BracketedIntegral

end
