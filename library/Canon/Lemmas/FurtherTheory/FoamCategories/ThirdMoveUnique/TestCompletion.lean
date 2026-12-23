/-
A link that has the lower side of a third move in the disc, with two coloured resolutions.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.ThirdMoveUnique.Strands
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveSides
import Canon.Lemmas.FloerLinks.Sweep.DotSlide

/-!
# A closure of the lower side of a third move

The lower side of the standard third move is closed outside the disc with one further crossing:
there the middle and the right strand cross on their way back.  Three pigments colour two
resolutions of this link.  In the oriented one each runs along one strand.  In the other one two
crossings have their thick webs, the second in the disc and that outside, and the middle and the
right pigment change strands at both.

* `FurtherTheory.ThirdMoveUnique.completion`: the diagram.
* `FurtherTheory.ThirdMoveUnique.exists_pigments_completion`: the two coloured resolutions.
* `FurtherTheory.ThirdMoveUnique.exists_testCompletion`: their pigments on the strands in the disc.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram FoamCat
open FloerLinks FloerLinks.ThirdMove FloerLinks.Sweep

namespace FurtherTheory.ThirdMoveUnique

/-- The places of the crossings: one outside the disc, then the three of the lower side. -/
def completedPlaces : List (ℤ × ℤ) := (16, 30) :: places true

/-- The segments that are no diagonals: those of the lower side in the disc, then five arcs
outside. -/
def completedOthers : List ((ℤ × ℤ) × ℤ × ℤ) :=
  (others true).filter (fun s => decide (Inside s)) ++
    [((9, 24), (20, 24)), ((20, 24), (20, 30)),
      ((4, 25), (4, 28)), ((4, 28), (16, 28)), ((16, 28), (16, 30)),
      ((20, 34), (24, 34)), ((24, 34), (24, 0)), ((24, 0), (9, 0)),
      ((16, 34), (16, 36)), ((16, 36), (28, 36)), ((28, 36), (28, -5)), ((28, -5), (4, -5)),
      ((4, -5), (4, -1)),
      ((-1, 24), (-1, 40)), ((-1, 40), (32, 40)), ((32, 40), (32, -9)), ((32, -9), (-1, -9)),
      ((-1, -9), (-1, 0))]

/-- The picture is one. -/
theorem isPicture_completion : Lattice.IsPicture completedPlaces completedOthers := by
  constructor <;> decide +kernel

/-- The closure of the lower side: four positive crossings. -/
noncomputable abbrev completion : DrawnDiagram :=
  Lattice.diagram completedPlaces completedOthers (fun _ => true) isPicture_completion

/-- It fits the disc with one crossing outside. -/
theorem fitsDisc_completion : FitsDisc completion disc 1 := by
  have key : (∀ e, Inside (Lattice.seg completedPlaces completedOthers e) ∨
        Beyond (Lattice.seg completedPlaces completedOthers e)) ∧
      (∀ c : Fin completedPlaces.length, (c : ℕ) < 1 →
        ∀ z ∈ Lattice.square (completedPlaces.get c), 30 ≤ z.2) ∧
      ∀ x : Fin completedPlaces.length × Bool, 1 ≤ (x.1 : ℕ) →
        Inside (Lattice.seg _ completedOthers (Lattice.strandIndex _ _ x)) := by
    refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨hseg, hout, hin⟩ := key
  refine ⟨by decide, fun e => (hseg e).imp (inDisc_iff e).2 segment_beyond, fun c hc => ?_,
    fun c hc => ⟨(inDisc_iff _).2 (hin _ hc), (inDisc_iff _).2 (hin _ hc)⟩⟩
  refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx, hi⟩ => ?_
  have hq := interior_subset hi
  have hy : (30 : ℝ) ≤ x.2 := by
    refine convexHull_min (t := {z : ℝ × ℝ | 30 ≤ z.2}) ?_
      (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 30) hx
    refine (Lattice.ends_eq isPicture_completion c true).trans_subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (Int.cast_le (R := ℝ)).2 (hout c hc z hz)
  simp only [disc, roundDisc, Set.mem_ofPred_eq] at hq
  nlinarith [sq_nonneg (x.1 - 4)]

/-- It is the lower side in the disc. -/
theorem sameInside_completion : SameInside (side true) completion disc 0 1 := by
  have key : (∀ e, Inside (Lattice.seg (places true) (others true) e) →
        ∃ f, Inside (Lattice.seg completedPlaces completedOthers f) ∧
          Lattice.seg completedPlaces completedOthers f =
            Lattice.seg (places true) (others true) e) ∧
      (∀ e, Inside (Lattice.seg completedPlaces completedOthers e) →
        ∃ f, Inside (Lattice.seg (places true) (others true) f) ∧
          Lattice.seg (places true) (others true) f =
            Lattice.seg completedPlaces completedOthers e) ∧
      ∀ (c : Fin (places true).length) (c' : Fin completedPlaces.length) (b : Bool),
        (c : ℕ) + 1 = c' →
          Lattice.seg (places true) (others true) (Lattice.strandIndex _ _ (c, b)) =
            Lattice.seg completedPlaces completedOthers (Lattice.strandIndex _ _ (c', b)) := by
    refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨h₁, h₂, h₃⟩ := key
  refine ⟨?_, rfl, fun c c' _ hc => ?_⟩
  · ext x
    constructor <;> rintro ⟨e, he, rfl⟩
    · obtain ⟨f, hf, hfe⟩ := h₁ e ((inDisc_iff e).1 he)
      exact ⟨f, (inDisc_iff f).2 hf,
        (congrArg (fun s => (intPoint s.1, intPoint s.2)) hfe).symm⟩
    · obtain ⟨f, hf, hfe⟩ := h₂ e ((inDisc_iff e).1 he)
      exact ⟨f, (inDisc_iff f).2 hf,
        (congrArg (fun s => (intPoint s.1, intPoint s.2)) hfe).symm⟩
  · have e := fun b => h₃ c c' b hc
    exact ⟨congrArg (fun s => intPoint s.1) (e true), congrArg (fun s => intPoint s.2) (e true),
      congrArg (fun s => intPoint s.1) (e false), congrArg (fun s => intPoint s.2) (e false)⟩

/-- The strand at an end of a crossing: outside, the leaving middle and right strands come in and
the entering ones leave. -/
def completedStrandAt : Fin 4 → Fin 8 → Fin 9 :=
  Fin.cons ![8, 6, 0, 0, 0, 0, 2, 1] strandAt

/-- The strands of the segments that are no diagonals. -/
def otherStrands : List (Fin 9) :=
  [8, 8, 8, 6, 6, 6, 8, 8, 8, 6, 6, 6, 0, 1, 2, 3, 6, 8, 6, 7, 8, 6, 4, 5, 8, 6, 6, 8, 8, 8, 2, 2,
    2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]

/-- The choices of the two resolutions: the oriented one, and the other if `b`. -/
def thickAt (b : Bool) : Fin 4 → Fin 2 :=
  bif b then ![1, 0, 1, 0] else 0

/-- The pigment of a strand. -/
def strandPigment (b : Bool) : Fin 9 → Fin 3 :=
  bif b then ![0, 1, 2, 0, 1, 2, 1, 0, 2] else ![0, 1, 2, 0, 1, 1, 2, 0, 1]

/-- The pieces of the picture: its segments, then eight for each crossing. -/
abbrev CompletedPiece : Type :=
  Fin (Lattice.segments completedPlaces completedOthers).length ⊕
    Fin completedPlaces.length × Fin 8

/-- The pigments on a piece. -/
def piecePigments (b : Bool) : CompletedPiece → Finset (Fin 3)
  | .inl e => if (e : ℕ) < 8 then ∅ else {strandPigment b (otherStrands.getD (e - 8) 0)}
  | .inr (c, k) =>
    let s := fun k => strandPigment b (completedStrandAt c k)
    (if thickAt b c = 0 then ![{s 0}, {s 1}, {s 0}, {s 1}, ∅, ∅, {s 6}, {s 7}]
      else ![{s 0}, {s 1}, {s 0, s 1}, ∅, {s 1}, {s 6}, {s 6}, {s 7}]) k

/-- Where a piece starts and ends. -/
def pieceEnds : CompletedPiece → (ℤ × ℤ) × ℤ × ℤ
  | .inl e => Lattice.seg _ _ e
  | .inr (c, k) => (Lattice.innerNode (completedPlaces.get c) (ladderSource k),
      Lattice.innerNode (completedPlaces.get c) (ladderTarget k))

/-- The pieces of the diagram start and end there. -/
theorem pieceEnds_eq (x : completion.Piece) :
    completion.pieceTail x = intPoint (pieceEnds x).1 ∧
      completion.pieceHead x = intPoint (pieceEnds x).2 := by
  rcases x with e | ⟨c, k⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨Lattice.node_diagram _ _ _, Lattice.node_diagram _ _ _⟩

/-- There are as many pigments as a piece is thick. -/
theorem card_piecePigments (b : Bool) {r : completion.State} (hr : ∀ c, (r c : ℕ) = thickAt b c)
    (x : completion.Piece) : (piecePigments b x).card = completion.pieceThickness r x := by
  have key : (∀ b e, (piecePigments b (.inl e)).card =
        if ∀ c : Fin completedPlaces.length, Lattice.strandIndex _ _ (c, true) ≠ e ∧
          Lattice.strandIndex _ _ (c, false) ≠ e then 1 else 0) ∧
      ∀ b c k, (piecePigments b (.inr (c, k))).card = ladderLabel 1 1 (thickAt b c) k := by
    constructor <;> decide +kernel
  rcases x with e | ⟨c, k⟩
  · rw [key.1 b e]
    simp only [pieceThickness, Sum.elim_inl, IsPlain]
    congr 1
  · rw [key.2 b c k, pieceThickness_ladder (fun _ => rfl), hr]

/-- **The coloured resolutions.**  For the oriented one the pigments may coincide. -/
theorem exists_pigments_completion {N : ℕ} (b : Bool) {r : completion.State}
    (hr : ∀ c, (r c : ℕ) = thickAt b c) (w : Fin 3 → Fin N) (hw : b = true → w 1 ≠ w 2) :
    ∃ x : Coloured N completion, x.1 = r ∧
      ∀ p, pigments x p = (piecePigments b p).image w := by
  classical
  have key : (∀ b x, (piecePigments b x).card ≤ 1 ∨ b = true ∧ piecePigments b x = {1, 2}) ∧
      ∀ (b : Bool) (j : Fin 3),
        (Finset.univ.filter (j ∈ piecePigments b ·)).val.map (fun x => (pieceEnds x).1) =
          (Finset.univ.filter (j ∈ piecePigments b ·)).val.map fun x => (pieceEnds x).2 := by
    constructor <;> decide +kernel
  have hinj : ∀ p, Set.InjOn w (piecePigments b p) := fun p => by
    obtain h | ⟨hb, h⟩ := key.1 b p
    · exact fun i hi j hj _ => Finset.card_le_one.1 h i hi j hj
    · have := hw hb
      rw [h]
      intro i hi j hj hij
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all
  have hκ : completion.IsPieceColouring (completion.pieceThickness r)
      fun p => (piecePigments b p).image w := by
    refine ⟨fun p => (Finset.card_image_of_injOn (hinj p)).trans (card_piecePigments b hr p),
      fun q i => ?_⟩
    have hflow : ∀ j, ∑ p : completion.Piece, (if j ∈ piecePigments b p then (1 : ℤ) else 0) *
        ((if completion.pieceHead p = q then 1 else 0) -
          if completion.pieceTail p = q then 1 else 0) = 0 := fun j => by
      have h := congrArg (fun m => (m.map fun z => if intPoint z = q then (1 : ℤ) else 0).sum)
        (key.2 b j)
      simp only [Multiset.map_map] at h
      simp only [pieceEnds_eq, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h.symm
    have hone : ∀ p, (if i ∈ (piecePigments b p).image w then (1 : ℤ) else 0) =
        ∑ j, (if w j = i then 1 else 0) * if j ∈ piecePigments b p then 1 else 0 := fun p => by
      rw [← Finset.sum_ite_eq' ((piecePigments b p).image w) i fun _ => (1 : ℤ),
        Finset.sum_image (hinj p)]
      simp
    simp only [hone, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hflow, mul_zero, Finset.sum_const_zero]
  obtain ⟨γ, hγ⟩ := exists_pigments_eq hκ
  exact ⟨⟨r, γ⟩, rfl, congrFun hγ⟩

/-- **A link with the lower side in the disc and two coloured resolutions.**  The oriented one
takes any three pigments; the other one needs different ones on the middle and the right strand,
which change places at its two thick webs. -/
theorem exists_testCompletion :
    ∃ (E : DrawnDiagram) (hu : E.IsUncoloured) (hs : SameInside (side true) E disc 0 1),
      FitsDisc E disc 1 ∧
      (∀ (N : ℕ) (w : Fin 3 → Fin N), ∃ x : Coloured N E, (∀ c, (x.1 c : ℕ) = 0) ∧
        ∀ i k, IsEnd k → pigments x (.inr (splitSide hs (.inr i), k)) =
          {w (![0, 1, 2, 0, 1, 1, 2, 0, 1] (strandAt i k))}) ∧
      ∀ (N : ℕ) (w : Fin 3 → Fin N), w 1 ≠ w 2 → ∃ x : Coloured N E,
        x.1 = splitState hu (splitSide hs) (fun _ => 1, ![0, 1, 0]) ∧
        ∀ i k, IsEnd k → pigments x (.inr (splitSide hs (.inr i), k)) =
          {w (![0, 1, 2, 0, 1, 2, 1, 0, 2] (strandAt i k))} := by
  have hend : ∀ (b : Bool) (i : Fin 3) (k : Fin 8), IsEnd k →
      piecePigments b (.inr (i.succ, k)) = {strandPigment b (strandAt i k)} := by
    decide +kernel
  have hu : completion.IsUncoloured := fun _ => rfl
  have hs := sameInside_completion
  have hc : ∀ i, splitSide hs (.inr i) = i.succ := fun i => Fin.ext (Nat.add_comm _ _)
  let state (b : Bool) : completion.State :=
    splitState hu (splitSide hs) (fun _ => thickAt b 0, fun i => thickAt b i.succ)
  have hr : ∀ b c, (state b c : ℕ) = thickAt b c := fun b c => by
    obtain ⟨a, rfl⟩ := (splitSide hs).surjective c
    refine (val_splitState hu (splitSide hs) _ a).trans ?_
    rcases a with a | i
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      rfl
    · exact congrArg (fun c => (thickAt b c : ℕ)) (hc i).symm
  refine ⟨completion, hu, hs, fitsDisc_completion, fun N w => ?_, fun N w hw => ?_⟩
  · obtain ⟨x, hx, hp⟩ := exists_pigments_completion false (hr false) w (by simp)
    refine ⟨x, fun c => by rw [hx, hr]; rfl, fun i k hk => ?_⟩
    rw [hp, hc, hend false i k hk]
    rfl
  · obtain ⟨x, hx, hp⟩ := exists_pigments_completion true (hr true) w fun _ => hw
    have hv : (fun i : Fin 3 => thickAt true i.succ) = ![0, 1, 0] := by decide
    refine ⟨x, hx.trans (congrArg (fun v => splitState hu (splitSide hs) (fun _ => 1, v)) hv),
      fun i k hk => ?_⟩
    rw [hp, hc, hend true i k hk]
    rfl

end FurtherTheory.ThirdMoveUnique
