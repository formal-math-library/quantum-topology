/-
Invariance under doubling in the proofs and the official invariance under handle slides.
-/
import Canon.Bridge.Proofs.ChordDiagram.Series
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideBand
import Canon.Lemmas.Links2.Proofs.StrandChord.GlueCircles
import Canon.Lemmas.StrandChord.ClosedPlat.Blocks
import Canon.Lemmas.StrandChord.GluePull
import Canon.Published2.ChordSlide

/-!
# Invariance under handle slides

The proofs say that a map on series of chord diagrams on circles does not change when the strands of
the first circle are doubled and one of the parallels is run through before the second circle, for
all ways to close strands to circles.  The official handle slide is told for strands that are closed
to one circle each.  The strands of a circle may first be glued into one strand, so that both mean
the same.

## Main statements

* `Published2.Links.HandleSlide.slide_glue_place`: the official slide of closed strands.
* `Published2.Links.HandleSlide.isDoublingInvariant_iff`: the two notions of invariance agree.
-/

open StrandChord ChordDiagram
open Canon.FiniteType (Skeleton FramedChordSpace ChordSeries)
open Canon.FiniteType.Gluing (IsGluing)
open Published2.Links.StrandWords

namespace Published2.Links.HandleSlide

section Closure

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι] {k : ℕ}

/-- The closing map by turning over the strands that are run through upwards. -/
theorem closure_eq (P : ClosingPattern ι k) {comp : ι → Fin k} {up : ι → Bool}
    (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i)
    (hn : ∀ i, ((P.walk i).map Prod.fst).Nodup) (hu : ∀ i, ∀ x ∈ P.walk i, up x.1 = x.2)
    (x : ChordAlgebra R ι) : P.closure R x =
      ChordAlgebra.closures R comp (fun i => (P.walk i).map Prod.fst)
        (ChordAlgebra.glue R (fun s => (s, 0)) up x) := by
  refine LinearMap.congr_fun (f := P.closure R)
    (g := ChordAlgebra.closures R comp (fun i => (P.walk i).map Prod.fst) ∘ₗ
      ChordAlgebra.glue R (fun s => (s, 0)) up)
    (LinearMap.ext_on (ChordAlgebra.span_range_of R) ?_) x
  rintro _ ⟨D, rfl⟩
  exact (ClosingPattern.closure_of P R D).trans
    (ChordClosure.closures_glue_of R P.sum_count D comp up hc hn hu).symm

/-- The number of a strand among the pieces of its circle, the last one being `0`. -/
def number (P : ClosingPattern ι k) (comp : ι → Fin k) (s : ι) : ℕ :=
  (P.walk (comp s)).length - 1 - ((P.walk (comp s)).map Prod.fst).idxOf s

theorem pairwise_number (P : ClosingPattern ι k) {comp : ι → Fin k}
    (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i)
    (hn : ∀ i, ((P.walk i).map Prod.fst).Nodup) (i : Fin k) :
    ((P.walk i).map Prod.fst).Pairwise fun a b => number P comp b < number P comp a := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  have h : ∀ j (hj : j < ((P.walk i).map Prod.fst).length),
      number P comp ((P.walk i).map Prod.fst)[j] = (P.walk i).length - 1 - j := fun j hj => by
    rw [number, (hc _ i).1 (List.getElem_mem hj), (hn i).idxOf_getElem]
  rw [h a ha, h b hb]
  rw [List.length_map] at hb
  omega

theorem place_injective (P : ClosingPattern ι k) {comp : ι → Fin k}
    (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i) :
    Function.Injective fun s => (comp s, number P comp s) := fun a b hab => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
  have ha := List.idxOf_lt_length_of_mem ((hc a _).2 h₁)
  have hb := List.idxOf_lt_length_of_mem ((hc b _).2 rfl)
  rw [List.length_map] at ha hb
  rw [number, number, h₁] at h₂
  exact (List.idxOf_inj ((hc a _).2 h₁)).1 (by omega)

/-- Closing up the strands into which the pieces of the circles are glued. -/
theorem closures_glue_place (P : ClosingPattern ι k) {comp : ι → Fin k} {up : ι → Bool}
    (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i)
    (hn : ∀ i, ((P.walk i).map Prod.fst).Nodup) (hu : ∀ i, ∀ x ∈ P.walk i, up x.1 = x.2)
    (x : ChordAlgebra R ι) :
    ChordAlgebra.closures R id (fun i => [i])
        (ChordAlgebra.glue R (fun s => (comp s, number P comp s)) up x) = P.closure R x := by
  rw [closure_eq R P hc hn hu, ChordAlgebra.closures_glue_flatMap R (comp' := id)
    (l := fun i => [i]) (fun s i => List.mem_singleton) (fun i => List.nodup_singleton i)
    (place_injective P hc) up (fun i => (P.walk i).map Prod.fst) hc (pairwise_number P hc hn)]
  simp only [List.flatMap_singleton]
  rfl

end Closure

section Double

variable {ι ι' : Type*} {k : ℕ} {comp : ι → Fin (k + 2)} {f : ι' → ι} {κ μ : ι → ι'}

/-- The strands `s` of the circle `0` have the two copies `κ s` and `μ s`, and the other strands
the one copy `κ s`. -/
structure IsDoubling (comp : ι → Fin (k + 2)) (f : ι' → ι) (κ μ : ι → ι') : Prop where
  ne : ∀ s, comp s = 0 → κ s ≠ μ s
  double : ∀ s, comp s = 0 → ∀ a, f a = s ↔ a = κ s ∨ a = μ s
  single : ∀ s, comp s ≠ 0 → ∀ a, f a = s ↔ a = κ s

namespace IsDoubling

variable (h : IsDoubling comp f κ μ)

include h

theorem apply_left (s : ι) : f (κ s) = s := by
  by_cases hs : comp s = 0
  · exact (h.double s hs _).2 (.inl rfl)
  · exact (h.single s hs _).2 rfl

theorem apply_right {s : ι} (hs : comp s = 0) : f (μ s) = s := (h.double s hs _).2 (.inr rfl)

theorem eq_right {a : ι'} (ha : a ≠ κ (f a)) : comp (f a) = 0 ∧ a = μ (f a) := by
  by_cases hs : comp (f a) = 0
  · exact ⟨hs, ((h.double _ hs a).1 rfl).resolve_left ha⟩
  · exact absurd ((h.single _ hs a).1 rfl) ha

end IsDoubling

variable [DecidableEq ι']

/-- The circle of a first copy, and none for a second copy. -/
def side (comp : ι → Fin (k + 2)) (f : ι' → ι) (κ : ι → ι') (a : ι') : Option (Fin (k + 2)) :=
  if a = κ (f a) then some (comp (f a)) else none

theorem side_left (h : IsDoubling comp f κ μ) (s : ι) : side comp f κ (κ s) = some (comp s) := by
  rw [side, h.apply_left, if_pos rfl]

theorem side_right (h : IsDoubling comp f κ μ) {s : ι} (hs : comp s = 0) :
    side comp f κ (μ s) = none :=
  if_neg (by rw [h.apply_right hs]; exact (h.ne s hs).symm)

theorem getD_side (h : IsDoubling comp f κ μ) (a : ι') : (side comp f κ a).getD 0 = comp (f a) := by
  unfold side
  split_ifs with ha
  · rfl
  · exact (h.eq_right ha).1.symm

variable [DecidableEq ι] {P : ClosingPattern ι (k + 2)} {P' : ClosingPattern ι' (k + 2)}

theorem place_double_injective (h : IsDoubling comp f κ μ)
    (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i) :
    Function.Injective fun a => (side comp f κ a, number P comp (f a)) := fun a b hab => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
  have hf : f a = f b := place_injective P hc (Prod.ext
    ((getD_side h a).symm.trans ((congrArg (Option.getD · 0) h₁).trans (getD_side h b))) h₂)
  unfold side at h₁
  split_ifs at h₁ with ha hb hb
  · rw [ha, hb, hf]
  · rw [(h.eq_right ha).2, (h.eq_right hb).2, hf]

/-- Doubling the strand of the circle `0` doubles its pieces. -/
theorem pull_glue_place (R : Type*) [CommRing R] [Fintype ι'] (h : IsDoubling comp f κ μ)
    (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i) (up : ι → Bool)
    (x : ChordAlgebra R ι) :
    ChordAlgebra.pull R (fun s : Option (Fin (k + 2)) => some (s.getD 0))
        (ChordAlgebra.glue R (fun s => (comp s, number P comp s)) up x) =
      ChordAlgebra.glue R (fun a => (side comp f κ a, number P comp (f a))) (fun a => up (f a))
        (ChordAlgebra.pull R (fun a => some (f a)) x) := by
  refine ChordAlgebra.pull_glue R (place_injective P hc) (place_double_injective h hc) ?_ ?_ x
  · rintro a s ⟨rfl⟩
    exact ⟨congrArg some (getD_side h a), rfl, rfl⟩
  · rintro s (_ | i) hi
    · have hs : comp s = 0 := (Option.some_injective _ hi).symm
      exact ⟨μ s, congrArg some (h.apply_right hs), side_right h hs⟩
    · exact ⟨κ s, congrArg some (h.apply_left s), (side_left h s).trans hi.symm⟩

/-- The copies of the strands of a circle, and the second copies. -/
def pieces (P : ClosingPattern ι (k + 2)) (κ μ : ι → ι') : Option (Fin (k + 2)) → List ι'
  | some i => ((P.walk i).map Prod.fst).map κ
  | none => ((P.walk 0).map Prod.fst).map μ

theorem mem_pieces (h : IsDoubling comp f κ μ)
    (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i) (a : ι') (i : Option (Fin (k + 2))) :
    a ∈ pieces P κ μ i ↔ side comp f κ a = i := by
  constructor
  · obtain _ | i := i <;> intro ha <;> obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
    · exact side_right h ((hc s 0).1 hs)
    · exact (side_left h s).trans (congrArg some ((hc s i).1 hs))
  · rintro rfl
    by_cases ha : a = κ (f a)
    · rw [side, if_pos ha]
      exact List.mem_map.2 ⟨f a, (hc _ _).2 rfl, ha.symm⟩
    · rw [side, if_neg ha]
      exact List.mem_map.2 ⟨f a, (hc _ _).2 (h.eq_right ha).1, (h.eq_right ha).2.symm⟩

omit [DecidableEq ι'] in
theorem pairwise_pieces (h : IsDoubling comp f κ μ)
    (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i)
    (hn : ∀ i, ((P.walk i).map Prod.fst).Nodup) (i : Option (Fin (k + 2))) :
    (pieces P κ μ i).Pairwise fun a b => number P comp (f b) < number P comp (f a) := by
  obtain _ | i := i
  · refine List.pairwise_map.2 ((pairwise_number P hc hn 0).imp_of_mem fun ha hb hab => ?_)
    rwa [h.apply_right ((hc _ _).1 ha), h.apply_right ((hc _ _).1 hb)]
  · refine List.pairwise_map.2 ((pairwise_number P hc hn i).imp fun hab => ?_)
    rwa [h.apply_left, h.apply_left]

/-- The order in which the official slide runs through the strands. -/
def order (i : Fin (k + 2)) : List (Option (Fin (k + 2))) :=
  if i = 1 then [some 1, none] else [some i]

theorem mem_order (s : Option (Fin (k + 2))) (i : Fin (k + 2)) : s ∈ order i ↔ s.getD 1 = i := by
  unfold order
  obtain _ | j := s <;> split_ifs with hi <;> simp [hi, eq_comm]

theorem nodup_order (i : Fin (k + 2)) : (order i).Nodup := by
  unfold order
  split_ifs <;> simp

/-- The walks of the circles after a slide of the circle `1` over the circle `0`. -/
structure IsSlid (P : ClosingPattern ι (k + 2)) (P' : ClosingPattern ι' (k + 2))
    (κ μ : ι → ι') : Prop where
  walk_zero : P'.walk 0 = (P.walk 0).map (Prod.map κ id)
  walk_one : P'.walk 1 = (P.walk 0).map (Prod.map μ id) ++ (P.walk 1).map (Prod.map κ id)
  walk_succ : ∀ i : Fin k, P'.walk i.succ.succ = (P.walk i.succ.succ).map (Prod.map κ id)

theorem IsSlid.isRotated (hs : IsSlid P P' κ μ) (i : Fin (k + 2)) :
    (order i).flatMap (pieces P κ μ) ~r (P'.walk i).map Prod.fst := by
  have hm : ∀ (g : ι → ι') (l : List (ι × Bool)),
      (l.map (Prod.map g id)).map Prod.fst = (l.map Prod.fst).map g := fun g l => by
    rw [List.map_map, List.map_map]
    rfl
  induction i using Fin.cases with
  | zero =>
    rw [hs.walk_zero, hm, order, if_neg (by simp), List.flatMap_singleton]
    rfl
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      rw [show (Fin.succ 0 : Fin (k + 2)) = 1 from rfl, hs.walk_one, List.map_append, hm, hm,
        order, if_pos rfl, List.flatMap_cons, List.flatMap_singleton]
      exact List.isRotated_append
    | succ i =>
      rw [hs.walk_succ, hm, order, if_neg (by simp [Fin.ext_iff]), List.flatMap_singleton]
      rfl

theorem IsSlid.up_eq (h : IsDoubling comp f κ μ) (hs : IsSlid P P' κ μ)
    (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i) {up : ι → Bool}
    (hu : ∀ i, ∀ x ∈ P.walk i, up x.1 = x.2) (i : Fin (k + 2)) (x : ι' × Bool)
    (hx : x ∈ P'.walk i) : up (f x.1) = x.2 := by
  have hκ : ∀ i, x ∈ (P.walk i).map (Prod.map κ id) → up (f x.1) = x.2 := fun i hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (congrArg up (h.apply_left _)).trans (hu i y hy)
  induction i using Fin.cases with
  | zero => exact hκ 0 (hs.walk_zero ▸ hx)
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      rw [show (Fin.succ 0 : Fin (k + 2)) = 1 from rfl, hs.walk_one, List.mem_append] at hx
      obtain hx | hx := hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (congrArg up (h.apply_right ((hc _ 0).1 (List.mem_map_of_mem hy)))).trans (hu 0 y hy)
      · exact hκ 1 hx
    | succ i => exact hκ _ (hs.walk_succ i ▸ hx)

/-- Closing up the doubled strands in the order of the official slide. -/
theorem closures_glue_side (R : Type*) [CommRing R] (h : IsDoubling comp f κ μ)
    (hs : IsSlid P P' κ μ) (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i)
    (hn : ∀ i, ((P.walk i).map Prod.fst).Nodup) {up : ι → Bool}
    (hu : ∀ i, ∀ x ∈ P.walk i, up x.1 = x.2) (x : ChordAlgebra R ι') :
    ChordAlgebra.closures R (fun s : Option (Fin (k + 2)) => s.getD 1) order
        (ChordAlgebra.glue R (fun a => (side comp f κ a, number P comp (f a)))
          (fun a => up (f a)) x) = P'.closure R x := by
  have hl := ChordAlgebra.flatMap_lists (p := fun a => (side comp f κ a, number P comp (f a)))
    mem_order nodup_order (pieces P κ μ) (mem_pieces h hc) (pairwise_pieces h hc hn)
  rw [ChordAlgebra.closures_glue_flatMap R mem_order nodup_order (place_double_injective h hc) _
    (pieces P κ μ) (mem_pieces h hc) (pairwise_pieces h hc hn),
    closure_eq R P' (comp := fun a => (side comp f κ a).getD 1) (up := fun a => up (f a))
      (fun a i => (hs.isRotated i).mem_iff.symm.trans (hl.1 a i))
      (fun i => (hs.isRotated i).nodup_iff.1 (hl.2 i)) (hs.up_eq h hc hu),
    ChordAlgebra.closures_of_isRotated R hl.1 hl.2 hs.isRotated]

/-- The official slide of strands into which the pieces of the circles are glued. -/
theorem slide_glue_place (R : Type*) [CommRing R] [Fintype ι'] (h : IsDoubling comp f κ μ)
    (hs : IsSlid P P' κ μ) (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i)
    (hn : ∀ i, ((P.walk i).map Prod.fst).Nodup) {up : ι → Bool}
    (hu : ∀ i, ∀ x ∈ P.walk i, up x.1 = x.2) (x : CompletedChordAlgebra R ι) :
    ChordSlide.slide R 1 0
        (CompletedChordAlgebra.glue R (fun s => (comp s, number P comp s)) up x) =
      P'.closureSeries R (CompletedChordAlgebra.pull R (fun a => some (f a)) x) := by
  funext d
  refine Subtype.ext ?_
  show ChordAlgebra.closures R (fun s : Option (Fin (k + 2)) => s.getD 1) order
    (GradedCompletion.component _ d (CompletedChordAlgebra.pull R _ _)) =
      P'.closure R (GradedCompletion.component _ d (CompletedChordAlgebra.pull R _ _))
  rw [CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull,
    CompletedChordAlgebra.component_glue, pull_glue_place R h hc,
    closures_glue_side R h hs hc hn hu]

end Double

section Invariance

variable {k m : ℕ}

/-- Every strand closed up to its own circle, downwards. -/
def cut (k : ℕ) : ClosingPattern (Fin k) k where
  walk i := [(i, false)]
  sum_count s := by simp [List.count_singleton]

/-- Nothing happens when every strand stays in its place. -/
theorem glue_zero (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ChordAlgebra R ι) :
    ChordAlgebra.glue R (fun s : ι => (s, 0)) (fun _ => false) x = x :=
  (ChordAlgebra.pull_eq_glue_of_injective (e := id) (f := some)
    (fun s i => by rw [Option.some_inj]; exact eq_comm) x).symm.trans
    (AlgHom.congr_fun (ChordAlgebra.pull_some R) x)

/-- The series of the glued terms of the proofs. -/
theorem ofFramedTerms_glue (R : Type*) [CommRing R] (P : ClosingPattern (Fin m) k)
    (hP : IsGluing P.walk) (X : ChordSeries R m) :
    Space.Completed.ofFramedTerms
        (fun d => FramedChordSpace.glue hP (ChordSeries.component R m d X)) =
      P.closureSeries R (chordSeriesEquiv R m X) := by
  funext d
  refine Subtype.ext ?_
  show Space.ofFramed k d R (FramedChordSpace.glue hP _) =
    P.closure R (GradedCompletion.component _ d _)
  rw [CircleGluing.ofFramed_glue, component_chordSeriesEquiv]

theorem closure_cut (R : Type*) [CommRing R] (x : ChordAlgebra R (Fin k)) :
    (cut k).closure R x = ChordAlgebra.closures R id (fun i => [i]) x := by
  rw [closure_eq R (cut k) (comp := id) (up := fun _ => false) (fun s i => List.mem_singleton)
    (fun i => List.nodup_singleton i) (fun i x hx => by rw [List.mem_singleton.1 hx]), glue_zero]
  rfl

/-- Closing up the strands into which the pieces of the circles are glued. -/
theorem closureSeries_cut (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]
    (P : ClosingPattern ι k) {comp : ι → Fin k} {up : ι → Bool}
    (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i)
    (hn : ∀ i, ((P.walk i).map Prod.fst).Nodup) (hu : ∀ i, ∀ x ∈ P.walk i, up x.1 = x.2)
    (x : CompletedChordAlgebra R ι) :
    (cut k).closureSeries R
        (CompletedChordAlgebra.glue R (fun s => (comp s, number P comp s)) up x) =
      P.closureSeries R x := by
  funext d
  refine Subtype.ext ?_
  show (cut k).closure R (GradedCompletion.component _ d (CompletedChordAlgebra.glue R _ _ _)) =
    P.closure R (GradedCompletion.component _ d x)
  rw [CompletedChordAlgebra.component_glue, closure_cut, closures_glue_place R P hc hn hu]

variable {R : Type*} [CommRing R]

/-- The official invariance, with the closing map of the strands. -/
theorem isInvariant_iff {M : Type*} (b c : Fin k) (F : Space.Completed R k → M) :
    ChordSlide.IsInvariant b c F ↔
      ∀ x, F (ChordSlide.slide R b c x) = F ((cut k).closureSeries R x) := by
  refine forall_congr' fun x => ?_
  refine Eq.congr_right (congrArg F (funext fun d => Subtype.ext ?_))
  exact (closure_cut R _).symm

/-- The walks after the slide of circles that consist of one strand each; the strand `0` is the
second copy of the first circle. -/
def slidWalk (i : Fin (k + 2)) : List (Fin (k + 3) × Bool) :=
  if i = 1 then [(0, false), (Fin.succ 1, false)] else [(i.succ, false)]

theorem mem_slidWalk (s : Fin (k + 3)) (i : Fin (k + 2)) :
    s ∈ (slidWalk i).map Prod.fst ↔ (Fin.cases 1 id s : Fin (k + 2)) = i := by
  unfold slidWalk
  induction s using Fin.cases with
  | zero =>
    split_ifs with hi
    · exact iff_of_true List.mem_cons_self hi.symm
    · refine iff_of_false (fun h => ?_) fun h => hi h.symm
      exact Fin.succ_ne_zero i (List.mem_singleton.1 h).symm
  | succ s =>
    split_ifs with hi
    · rw [hi]
      simp only [List.map_cons, List.map_nil, List.mem_cons, Fin.succ_ne_zero, false_or,
        Fin.succ_inj, List.not_mem_nil, or_false]
      rfl
    · exact List.mem_singleton.trans Fin.succ_inj

theorem nodup_slidWalk (i : Fin (k + 2)) : ((slidWalk i).map Prod.fst).Nodup := by
  unfold slidWalk
  split_ifs
  · exact List.nodup_cons.2 ⟨fun h => Fin.succ_ne_zero (1 : Fin (k + 2))
      (List.mem_singleton.1 h).symm, List.nodup_singleton _⟩
  · exact List.nodup_singleton _

/-- The circles after the slide of circles that consist of one strand each. -/
def slid (k : ℕ) : ClosingPattern (Fin (k + 3)) (k + 2) where
  walk := slidWalk
  sum_count s := by simp [(nodup_slidWalk _).count, mem_slidWalk]

theorem slidWalk_of_ne {i : Fin (k + 2)} (hi : i ≠ 1) : slidWalk i = [(i.succ, false)] :=
  if_neg hi

theorem isSlid_slid (k : ℕ) : IsSlid (cut (k + 2)) (slid k) Fin.succ fun _ => 0 where
  walk_zero := slidWalk_of_ne Fin.zero_ne_one
  walk_one := (if_pos rfl : slidWalk (1 : Fin (k + 2)) = [(0, false), (Fin.succ 1, false)])
  walk_succ i := slidWalk_of_ne fun h : i.succ.succ = Fin.succ 0 =>
    Fin.succ_ne_zero i (Fin.succ_inj.1 h)

theorem isDoubling_succ (k : ℕ) :
    IsDoubling (k := k) id (Fin.cases 0 id : Fin (k + 3) → Fin (k + 2)) Fin.succ fun _ => 0 where
  ne s _ := Fin.succ_ne_zero s
  double s hs a := by
    obtain rfl : s = 0 := hs
    induction a using Fin.cases with
    | zero => exact iff_of_true rfl (.inr rfl)
    | succ a => exact Fin.succ_inj.symm.trans (or_iff_left (Fin.succ_ne_zero a)).symm
  single s hs a := by
    induction a using Fin.cases with
    | zero => exact iff_of_false (Ne.symm hs) (Fin.succ_ne_zero s).symm
    | succ a => exact Fin.succ_inj.symm

/-- The two notions of invariance for a map on official series. -/
theorem isDoublingInvariant_ofFramedTerms_iff {R : Type} [CommRing R] {α : Type*}
    (F : Space.Completed R (k + 2) → α) :
    SkeinStructure.NullType.IsDoublingInvariant
        (fun Y : ∀ d, FramedChordSpace R (Skeleton.circles (k + 2)) d =>
          F (Space.Completed.ofFramedTerms Y)) ↔ ChordSlide.IsInvariant 1 0 F := by
  rw [isInvariant_iff]
  constructor
  · intro h x
    have hp : IsGluing (cut (k + 2)).walk := (cut (k + 2)).sum_count
    have hp' : IsGluing (slid k).walk := (slid k).sum_count
    have hx := slide_glue_place R (isDoubling_succ k) (isSlid_slid k) (up := fun _ => false)
      (fun s i => List.mem_singleton) (fun i => List.nodup_singleton i)
      (fun i x hx => by rw [List.mem_singleton.1 hx]) x
    have hg : CompletedChordAlgebra.glue R (fun s => (id s, number (cut (k + 2)) id s))
        (fun _ => false) x = x := by
      refine GradedCompletion.ext fun d => ?_
      rw [CompletedChordAlgebra.component_glue,
        show (fun s => (id s, number (cut (k + 2)) id s)) = fun s => (s, 0) from
          funext fun s => Prod.ext rfl (Nat.zero_sub _), glue_zero]
    rw [hg] at hx
    have h₁ := h hp hp' (f := Fin.cases 0 id) (κ := Fin.succ) (μ := fun _ => 0) ?_ ?_
      (isSlid_slid k).walk_zero (isSlid_slid k).walk_one (isSlid_slid k).walk_succ
      ((chordSeriesEquiv R _).symm x)
    · have h₂ := ofFramedTerms_glue R (cut (k + 2)) hp ((chordSeriesEquiv R _).symm x)
      have h₃ := ofFramedTerms_glue R (slid k) hp' (ChordSeries.pullStrands (Fin.cases 0 id)
        ((chordSeriesEquiv R _).symm x))
      rw [chordSeriesEquiv_pullStrands, AlgEquiv.apply_symm_apply] at h₃
      rw [AlgEquiv.apply_symm_apply] at h₂
      rw [hx, ← h₂, ← h₃]
      exact h₁
    · intro z hz
      obtain rfl := List.mem_singleton.1 hz
      exact ⟨(isDoubling_succ k).ne 0 rfl, (isDoubling_succ k).double 0 rfl⟩
    · exact fun s hs => (isDoubling_succ k).single s fun h => hs (List.mem_singleton.2 h)
  · intro h m m' p p' hp hp' f κ μ hdouble hsingle h0 h1 h2 X
    obtain ⟨comp, up, hc, hn, hu⟩ := ChordClosure.exists_comp_up hp
    let P : ClosingPattern (Fin m) (k + 2) := ⟨p, hp⟩
    let P' : ClosingPattern (Fin m') (k + 2) := ⟨p', hp'⟩
    have hs : IsSlid P P' κ μ := ⟨h0, h1, h2⟩
    have hd : IsDoubling comp f κ μ := by
      have hz : ∀ s, comp s = 0 → ∃ z ∈ p 0, z.1 = s := fun s hs => List.mem_map.1 ((hc s 0).2 hs)
      refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => hsingle s fun h => hs ((hc s 0).1 h)⟩
      · obtain ⟨z, hz, rfl⟩ := hz s hs
        exact (hdouble z hz).1
      · obtain ⟨z, hz, rfl⟩ := hz s hs
        exact (hdouble z hz).2
    have h₁ := h (CompletedChordAlgebra.glue R (fun s => (comp s, number P comp s)) up
      (chordSeriesEquiv R m X))
    rw [slide_glue_place R hd hs hc hn hu, closureSeries_cut R P hc hn hu,
      ← chordSeriesEquiv_pullStrands, ← ofFramedTerms_glue R P hp,
      ← ofFramedTerms_glue R P' hp'] at h₁
    exact h₁

/-- **Invariance under handle slides**: a map on series of chord diagrams on circles is invariant
under doubling the first circle in the sense of the proofs exactly when it is invariant under the
official slide of the second circle over the first. -/
theorem isDoublingInvariant_iff {R : Type} [CommRing R] {α : Type*}
    (F : (∀ d, FramedChordSpace R (Skeleton.circles (k + 2)) d) → α) :
    SkeinStructure.NullType.IsDoublingInvariant F ↔
      ChordSlide.IsInvariant 1 0 fun Y : Space.Completed R (k + 2) =>
        F fun d => Space.degreeEquiv (k + 2) d R (Y d) := by
  rw [← isDoublingInvariant_ofFramedTerms_iff]
  exact Eq.to_iff (congrArg _ (funext fun Y => congrArg F (funext fun d =>
    ((Space.degreeEquiv (k + 2) d R).apply_symm_apply (Y d)).symm)))

end Invariance

end Published2.Links.HandleSlide
