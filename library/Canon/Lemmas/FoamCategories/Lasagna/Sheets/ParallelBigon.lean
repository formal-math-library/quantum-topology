/-
The pieces of a standard parallel second move are made of two sheets.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.Trails
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveDiscs
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveMaps

/-!
# The sheets of a parallel second move

The chain maps between two strands and a bigon of two strands running the same way have components
that are, up to sign, stacks of membranes: at a crossing the right strand moves onto the left one or
off it, and in the pinch it moves onto the left one between the crossings and back.  A stack has two
sheets, one for each strand, and they run together in a connected set.

Each web on the way is given by the paths of the two strands (`strandPaths`, `collapsedPaths`), and
what the sheets need of them is read off the lists of corners.

* `FoamCat.IsPolygonShaped.hasRun_of_second`: a membrane across which only the second strand moves.
* `FoamCat.StandardBigon.forth_eq_nil_or`, `FoamCat.StandardBigon.back_eq_nil_or`: each component of
  the two chain maps is zero or, up to sign, one piece made of two sheets.
* `FoamCat.StandardBigon.isIdentity_unstraightTerms`: between the crossingless webs the map back is
  the identity foam.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram FloerLinks

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **A membrane across which the second of two strands moves.**  What the strands have in common
are walls alone, and each sheet is connected. -/
theorem IsPolygonShaped.hasRun_of_second {k : ℕ} [NeZero k] {U : Set (ℝ × ℝ)} {Γ Γ' : PlaneWeb}
    {W : FoamBetween Γ Γ'} {P : Fin k → ℝ × ℝ} {C : ℝ × ℝ} (hW : IsPolygonShaped W P C 1)
    (hU : Convex ℝ U) (hP : ∀ j, P j ∈ U) (hC : C ∈ U) (hΓ : IsClearOutside U Γ)
    (hΓ' : IsClearOutside U Γ') {t t' : Fin 2 → Set ((ℝ × ℝ) × (ℝ × ℝ))} (ht : IsRouted U Γ t)
    (ht' : IsRouted U Γ' t') (h0 : t 0 = t' 0) (hCt : ∀ i, C ∉ road (t i) ∪ road (t' i))
    (hP1 : ∃ j, P j ∈ road (t 1)) (hmeet : (road (t 1) ∩ road (t' 1)).Nonempty)
    (hfan : polygonFan P C ∩ road (t 0) ⊆ road (t 0 ∩ t 1) ∪ road (t' 0 ∩ t' 1))
    {q : Set Space → Prop}
    (hqc : ∀ C, IsPreconnected C → (∃ x, (x, 0) ∈ C) → (∃ x, (x, 1) ∈ C) → q C)
    (hq : q (wallSheet (t 0 ∩ t 1) (t' 0 ∩ t' 1) ∅)) : HasRun (localPieces U W) t t' q := by
  have e₀ : {x ∈ polygonFan P C | (0 : Fin 2) ∈ ({1} : Set (Fin 2))} = ∅ := by simp
  have e₁ : {x ∈ polygonFan P C | (1 : Fin 2) ∈ ({1} : Set (Fin 2))} = polygonFan P C := by simp
  have hmid : ∀ i, IsConnected
      (road (t i) ∪ road (t' i) ∪ {x ∈ polygonFan P C | i ∈ ({1} : Set (Fin 2))}) := by
    intro i
    fin_cases i
    · show IsConnected (road (t 0) ∪ road (t' 0) ∪ {x ∈ polygonFan P C | (0 : Fin 2) ∈ _})
      rw [e₀, ← h0, Set.union_self, Set.union_empty]
      exact ht.connected 0
    · show IsConnected (road (t 1) ∪ road (t' 1) ∪ {x ∈ polygonFan P C | (1 : Fin 2) ∈ _})
      rw [e₁]
      obtain ⟨x, hx, hx'⟩ := hmeet
      obtain ⟨j, hj⟩ := hP1
      obtain ⟨cF, hF⟩ := isPreconnected_polygonFan P C
      exact ⟨⟨x, .inl (.inl hx)⟩, ((ht.connected 1).isPreconnected.union x hx hx'
        (ht'.connected 1).isPreconnected).union (P j) (.inl hj) (hF j) cF⟩
  have self : ∀ i, q (wallSheet (t i ∩ t i) (t' i ∩ t' i)
      {x ∈ polygonFan P C | i ∈ ({1} : Set (Fin 2)) ∧ i ∈ ({1} : Set (Fin 2))}) := fun i => by
    simp only [and_self, Set.inter_self]
    exact hqc _ (isPreconnected_wallSheet (hmid i).isPreconnected)
      ((ht.connected i).nonempty.imp fun x => mem_wallSheet_zero.2)
      ((ht'.connected i).nonempty.imp fun x => mem_wallSheet_one.2)
  have cross : (road (t 0) ∪ road (t' 0)) ∩ (road (t 1) ∪ road (t' 1) ∪ polygonFan P C) ⊆
      road (t 0 ∩ t 1) ∪ road (t' 0 ∩ t' 1) := by
    rw [← h0, Set.union_self]
    rintro x ⟨hx, (hx' | hx') | hx'⟩
    exacts [.inl (ht.meet 0 1 ⟨hx, hx'⟩), .inr (h0 ▸ ht'.meet 0 1 ⟨h0 ▸ hx, hx'⟩),
      h0 ▸ hfan ⟨hx', hx⟩]
  refine hW.hasRun hU hP hC hΓ hΓ' ht ht' (A := {1}) (Set.ncard_singleton _) hCt hmid
    (fun i j => ?_) fun i j => ?_
  · fin_cases i <;> fin_cases j
    · simp
    · simpa using cross
    · rw [Set.inter_comm]
      simpa [Set.inter_comm] using cross
    · simp
  fin_cases i <;> fin_cases j
  · exact self 0
  · simpa using hq
  · simpa [Set.inter_comm] using hq
  · exact self 1

/-- The list is one piece with coefficient one, without dots and made of sheets from the roads `t`
to the roads `t'` that have in common what `q` allows. -/
def IsSheetList {N n : ℕ} (L : List (LocalTerm N)) (t t' : Fin n → Set ((ℝ × ℝ) × (ℝ × ℝ)))
    (q : Set Space → Prop) : Prop :=
  ∃ T : LocalTerm N, L = [T] ∧ T.coeff = 1 ∧ T.dots = [] ∧ HasRun T.pieces t t' q

namespace IsSheetList

variable {N n : ℕ} {L L' : List (LocalTerm N)} {t t' t'' : Fin n → Set ((ℝ × ℝ) × (ℝ × ℝ))}

/-- Stacks of single pieces made of sheets. -/
theorem stack {q q' q'' : Set Space → Prop} (h : IsSheetList L t t' q)
    (h' : IsSheetList L' t' t'' q')
    (hq : ∀ C D, q C → q' D → (∀ x, (x, 1) ∈ C ↔ (x, 0) ∈ D) → q'' (stackSet C D)) :
    IsSheetList (stackTerms L L') t t'' q'' := by
  obtain ⟨T, rfl, c, d, h⟩ := h
  obtain ⟨T', rfl, c', d', h'⟩ := h'
  refine ⟨stackTerm T T', rfl, ?_, ?_, h.stack h' hq⟩
  · rw [stackTerm_coeff, c, c', one_mul]
  · show T.dots.map _ ++ T'.dots.map _ = []
    rw [d, d']
    rfl

/-- Up and up is up. -/
theorem up_up (h : IsSheetList L t t' (Reaches 1)) (h' : IsSheetList L' t' t'' (Reaches 1)) :
    IsSheetList (stackTerms L L') t t'' (Reaches 1) :=
  h.stack h' fun _ _ hC hD hj => hC.stack_up hD fun x => (hj x).1

/-- Down and down is down. -/
theorem down_down (h : IsSheetList L t t' (Reaches 0)) (h' : IsSheetList L' t' t'' (Reaches 0)) :
    IsSheetList (stackTerms L L') t t'' (Reaches 0) :=
  h.stack h' fun _ _ hC hD hj => hC.stack_down hD fun x => (hj x).2

/-- Up and connected is connected. -/
theorem up_connected (h : IsSheetList L t t' (Reaches 1))
    (h' : IsSheetList L' t' t'' IsPreconnected) :
    IsSheetList (stackTerms L L') t t'' IsPreconnected :=
  h.stack h' fun _ _ hC hD hj => hC.isPreconnected_stack_up hD fun x => (hj x).1

/-- Connected and down is connected. -/
theorem connected_down (h : IsSheetList L t t' IsPreconnected)
    (h' : IsSheetList L' t' t'' (Reaches 0)) :
    IsSheetList (stackTerms L L') t t'' IsPreconnected :=
  h.stack h' fun _ _ hC hD hj => Reaches.isPreconnected_stack_down hC hD fun x => (hj x).2

/-- Connected common parts with points at the top reach up. -/
theorem up (h : IsSheetList L t t' IsPreconnected) (hne : ∀ i j, (road (t' i ∩ t' j)).Nonempty) :
    IsSheetList L t t' (Reaches 1) := by
  obtain ⟨T, e, c, d, h⟩ := h
  exact ⟨T, e, c, d, h.up hne⟩

/-- Connected common parts with points at the bottom reach down. -/
theorem down (h : IsSheetList L t t' IsPreconnected) (hne : ∀ i j, (road (t i ∩ t j)).Nonempty) :
    IsSheetList L t t' (Reaches 0) := by
  obtain ⟨T, e, c, d, h⟩ := h
  exact ⟨T, e, c, d, h.down hne⟩

end IsSheetList

/-- A fan lies between the heights of its points. -/
theorem polygonFan_subset {k : ℕ} [NeZero k] {P : Fin k → ℝ × ℝ} {C : ℝ × ℝ} {a b : ℝ}
    (hP : ∀ j, P j ∈ {x : ℝ × ℝ | x.2 ∈ Set.Icc a b}) (hC : C ∈ {x : ℝ × ℝ | x.2 ∈ Set.Icc a b}) :
    polygonFan P C ⊆ {x : ℝ × ℝ | x.2 ∈ Set.Icc a b} := by
  refine Set.iUnion_subset fun j => convexHull_min ?_
    ((convex_Icc a b).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hP j, hP (j + 1), hC]

/-- Two paths meet in steps if each point of both is an end of a common step. -/
theorem meetInSteps_two {l : Fin 2 → List (ℤ × ℤ)}
    (h : ∀ p ∈ l 0, p ∈ l 1 → ∃ z ∈ steps (l 0), z ∈ steps (l 1) ∧ (p = z.1 ∨ p = z.2)) :
    MeetInSteps l := by
  have mem {i} {x} (hx : x ∈ steps (l i)) {p} (hp : p ∈ [x.1, x.2]) : p ∈ l i := by
    obtain ⟨h₁, h₂⟩ := List.of_mem_zip (a := x.1) (b := x.2) hx
    rcases List.mem_pair.1 hp with rfl | rfl
    exacts [h₁, List.mem_of_mem_tail h₂]
  intro i j x hx y hy p hp hp'
  have h₁ := mem hx hp
  have h₂ := mem hy hp'
  obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = j ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  · exact ⟨x, hx, hx, List.mem_pair.1 hp⟩
  · exact h p h₁ h₂
  · exact (h p h₂ h₁).imp fun z hz => ⟨hz.2.1, hz.1, hz.2.2⟩

namespace StandardBigon

/-- The paths of the two strands in the web with the choices `a`: where a crossing is thick the
right strand runs along the left one. -/
def strandPaths (a : Fin 2 → Fin 2) : Fin 2 → List (ℤ × ℤ) :=
  ![[(0, 0), (6, 3), (6, 9), (0, 12), (0, 20), (6, 23), (6, 29), (0, 32)],
    [(24, 0), (18, 3)] ++ (if a 0 = 0 then [] else [(6, 3), (6, 9)]) ++
      [(18, 9), (24, 12), (24, 20), (18, 23)] ++ (if a 1 = 0 then [] else [(6, 23), (6, 29)]) ++
      [(18, 29), (24, 32)]]

/-- The paths of the two strands in the collapsed web. -/
def collapsedPaths : Fin 2 → List (ℤ × ℤ) :=
  ![[(0, 0), (6, 3), (6, 9), (0, 12), (0, 20), (6, 23), (6, 29), (0, 32)],
    [(24, 0), (18, 3), (6, 3), (6, 9), (0, 12), (0, 20), (6, 23), (6, 29), (18, 29), (24, 32)]]

/-- The paths have steps in the table of segments, each segment as many as its thickness. -/
theorem strandPaths_table : ∀ a : Fin 2 → Fin 2, (∀ i, 2 ≤ (strandPaths a i).length) ∧
    (∀ i, ∀ x ∈ steps (strandPaths a i), ∃ s ∈ insidePieces a, s.1 = x.1 ∧ s.2.1 = x.2) ∧
    (∀ s ∈ insidePieces a, s.2.2 =
      (Finset.univ.filter fun i => (s.1, s.2.1) ∈ steps (strandPaths a i)).card) ∧
    MeetInSteps (strandPaths a) := by
  have covered : ∀ a : Fin 2 → Fin 2, ∀ i, 2 ≤ (strandPaths a i).length ∧
      ∀ x ∈ steps (strandPaths a i), ∃ y, pieceEnds y = x ∧ pieceWeight a y ≠ 0 ∧
        InRound x.1 ∧ InRound x.2 := by
    decide +kernel
  have thickness : ∀ (a : Fin 2 → Fin 2) y, pieceWeight a y ≠ 0 → InRound (pieceEnds y).1 →
      InRound (pieceEnds y).2 → pieceWeight a y =
        (Finset.univ.filter fun i => pieceEnds y ∈ steps (strandPaths a i)).card := by
    decide +kernel
  have common : ∀ a : Fin 2 → Fin 2, ∀ p ∈ strandPaths a 0, p ∈ strandPaths a 1 →
      ∃ z ∈ steps (strandPaths a 0), z ∈ steps (strandPaths a 1) ∧ (p = z.1 ∨ p = z.2) := by
    decide +kernel
  refine fun a => ⟨fun i => (covered a i).1, fun i x hx => ?_,
    Finset.forall_mem_image.2 fun y hy => ?_, meetInSteps_two (common a)⟩
  · obtain ⟨y, rfl, hy⟩ := (covered a i).2 x hx
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩), rfl, rfl⟩
  · obtain ⟨-, hy, hy₁, hy₂⟩ := Finset.mem_filter.1 hy
    exact thickness a y hy hy₁ hy₂

/-- **The webs of the standard bigon run along the paths.** -/
theorem isRouted_standard (pos : Bool) (a : Fin 2 → Fin 2) :
    IsRouted disc ((bigon pos).resolution (standardState pos a)) fun i => trail (strandPaths a i) :=
  isRouted_of_table (innerSegments_standard pos a) (strandPaths_table a).1 (strandPaths_table a).2.1
    (strandPaths_table a).2.2.1 (strandPaths_table a).2.2.2

/-- **The collapsed web runs along its paths.** -/
theorem isRouted_collapsed (pos : Bool) :
    IsRouted disc (collapsedWeb (sameInside_refl (bigon pos) disc 0) (fitsDisc_bigon pos)
      (fun _ => rfl) (r := standardState pos fun _ => 1) rfl rfl)
      fun i => trail (collapsedPaths i) := by
  have inside : ∀ i, ∀ x ∈ steps (collapsedPaths i), InRound x.1 ∧ InRound x.2 := by decide
  exact (isRouted_standard pos fun _ => 1).polygonStep (m := 1) (Q := octagon) (fun _ => rfl)
    (isPolygonStep_standard pos).step (by decide)
    (fun i x hx => ⟨(intPoint_mem_disc _).2 (inside i x hx).1,
      (intPoint_mem_disc _).2 (inside i x hx).2⟩) (by decide +kernel)
    (meetInSteps_two (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The centre of the membrane at a crossing. -/
def squareCentre : Fin 2 → ℤ × ℤ := ![(12, 6), (12, 26)]

/-- The paths avoid the centres of the membranes at the crossings, those of the right strand have
its corners there, and where the crossing is thick the left one runs along the right one. -/
theorem strandPaths_centre : ∀ (a : Fin 2 → Fin 2) (c : Fin 2),
    (∀ i, IsOff (squareCentre c) (strandPaths a i)) ∧
    (∃ x ∈ steps (strandPaths a 1), x.1 = bigonNodes c 5) ∧
    (∃ x ∈ steps (strandPaths a 1), x.1 = bigonNodes c 6) ∧
    (a c = 1 → RunsAlong (strandPaths a) ((squareCentre c).2 - 3) ((squareCentre c).2 + 3)) := by
  decide +kernel

/-- Going up at a crossing keeps the common steps of the strands. -/
theorem strandPaths_common : ∀ (a a' : Fin 2 → Fin 2) (c : Fin 2), (∀ d, d ≠ c → a' d = a d) →
    (a' c : ℕ) = a c + 1 → ∀ x ∈ steps (strandPaths a 0), x ∈ steps (strandPaths a 1) →
      x ∈ steps (strandPaths a' 0) ∧ x ∈ steps (strandPaths a' 1) := by
  decide +kernel

variable {N : ℕ} (pos : Bool)

/-- The roads of the two strands in the web with the choices `a`. -/
abbrev roads (a : Fin 2 → Fin 2) (i : Fin 2) : Set ((ℝ × ℝ) × (ℝ × ℝ)) := trail (strandPaths a i)

/-- The centre of the corners at a crossing. -/
theorem squareCorners_centre (c : Fin 2) (down : Bool) :
    (1 / 4 : ℝ) • (squareCorners c down 0 + squareCorners c down 1 + squareCorners c down 2 +
      squareCorners c down 3) = intPoint (squareCentre c) := by
  cases down <;> fin_cases c <;>
    simp [squareCorners, bigonNodes, squareCentre, intPoint] <;> norm_num

/-- The membrane at a crossing meets the left strand where it runs along the right one. -/
theorem squareFan_inter {a : Fin 2 → Fin 2} {c : Fin 2} (hc : a c = 1) (down : Bool) :
    polygonFan (squareCorners c down) (intPoint (squareCentre c)) ∩ road (roads a 0) ⊆
      road (roads a 0 ∩ roads a 1) := by
  have real : ∀ {z : ℤ × ℤ}, (squareCentre c).2 - 3 ≤ z.2 ∧ z.2 ≤ (squareCentre c).2 + 3 →
      intPoint z ∈ {x : ℝ × ℝ | x.2 ∈
        Set.Icc (((squareCentre c).2 - 3 : ℤ) : ℝ) ((squareCentre c).2 + 3 : ℤ)} := fun h =>
    ⟨(Int.cast_le (R := ℝ)).2 h.1, (Int.cast_le (R := ℝ)).2 h.2⟩
  have nodes : ∀ (c : Fin 2) (k : Fin 8), 4 ≤ k →
      (squareCentre c).2 - 3 ≤ (bigonNodes c k).2 ∧
        (bigonNodes c k).2 ≤ (squareCentre c).2 + 3 := by
    decide
  have key := polygonFan_subset (P := squareCorners c down) (fun j => by
    cases down <;> fin_cases j <;> exact real (nodes c _ (by decide)))
    (real (z := squareCentre c) (by omega))
  exact fun x hx => ((strandPaths_centre a c).2.2.2 hc).mem hx.2 (key hx.1).1 (key hx.1).2

/-- The right strand has the corners of the membrane at a crossing and begins at the lower right. -/
theorem mem_roads (a : Fin 2 → Fin 2) (c : Fin 2) : intPoint (bigonNodes c 5) ∈ road (roads a 1) ∧
    intPoint (bigonNodes c 6) ∈ road (roads a 1) ∧ intPoint (24, 0) ∈ road (roads a 1) := by
  obtain ⟨-, ⟨x, hx, ex⟩, ⟨y, hy, ey⟩, -⟩ := strandPaths_centre a c
  exact ⟨mem_road_trail.2 ⟨x, hx, ex ▸ left_mem_segment ℝ _ _⟩,
    mem_road_trail.2 ⟨y, hy, ey ▸ left_mem_segment ℝ _ _⟩,
    (isConnected_road_trail (24, 0) (18, 3) _).2⟩

/-- Common steps of the strands kept by other paths. -/
theorem inter_subset_of_steps {l l' : Fin 2 → List (ℤ × ℤ)}
    (h : ∀ x ∈ steps (l 0), x ∈ steps (l 1) → x ∈ steps (l' 0) ∧ x ∈ steps (l' 1)) :
    road (trail (l 0) ∩ trail (l 1)) ⊆ road (trail (l' 0) ∩ trail (l' 1)) := by
  refine Set.biUnion_subset_biUnion_left ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
  obtain ⟨h₀, h₁⟩ := h x hx (mem_trail.1 hx')
  exact ⟨⟨x, h₀, rfl⟩, x, h₁, rfl⟩

/-- After a step up the crossing is thick. -/
theorem eq_one_of_step {a a' : Fin 2 → Fin 2} {c : Fin 2} (hc : (a' c : ℕ) = a c + 1) :
    a' c = 1 := by
  have := (a' c).2
  omega

/-- **The membrane up at a crossing is made of two sheets**, whose common part reaches up. -/
theorem hasRun_riseTerm {a a' : Fin 2 → Fin 2} {c : Fin 2} (hne : ∀ d, d ≠ c → a' d = a d)
    (hc : (a' c : ℕ) = a c + 1) :
    HasRun (riseTerm N pos hne hc).pieces (roads a) (roads a') (Reaches 1) := by
  have corners := (squareCorners_standard pos c).1
  refine (isPolygonShaped_membrane _).hasRun_of_second convex_disc
    (fun j => corners ▸ squareCorners_mem c false j)
    (quadCentre_mem convex_disc fun j => corners ▸ squareCorners_mem c false j)
    (isClearOutside_bigon (fitsDisc_bigon pos) _) (isClearOutside_bigon (fitsDisc_bigon pos) _)
    (isRouted_standard pos a) (isRouted_standard pos a') rfl (fun i => ?_) ⟨0, ?_⟩
    ⟨_, (mem_roads a c).2.2, (mem_roads a' c).2.2⟩ ?_
    (fun C hC _ ⟨x, hx⟩ y hy => ⟨C, subset_rfl, hC, hy, (x, 1), hx, rfl⟩)
    (reaches_up_wallSheet fun x hx => ?_)
  · rw [← corners, squareCorners_centre]
    exact fun h => h.elim ((strandPaths_centre a c).1 i).notMem
      ((strandPaths_centre a' c).1 i).notMem
  · rw [← corners]
    exact (mem_roads a c).1
  · rw [← corners, squareCorners_centre]
    exact (squareFan_inter (eq_one_of_step hc) false).trans Set.subset_union_right
  · have hsub := inter_subset_of_steps (strandPaths_common a a' c hne hc)
    rw [Set.union_empty, Set.union_eq_self_of_subset_left hsub] at hx ⊢
    exact ⟨{x}, Set.singleton_subset_iff.2 hx, isPreconnected_singleton, rfl, x, rfl, hx⟩

/-- **The membrane down at a crossing is made of two sheets**, whose common part reaches down. -/
theorem hasRun_fallTerm {a a' : Fin 2 → Fin 2} {c : Fin 2} (hne : ∀ d, d ≠ c → a' d = a d)
    (hc : (a' c : ℕ) = a c + 1) :
    HasRun (fallTerm N pos hne hc).pieces (roads a') (roads a) (Reaches 0) := by
  have corners := (squareCorners_standard pos c).2
  refine (isPolygonShaped_membrane _).hasRun_of_second convex_disc
    (fun j => corners ▸ squareCorners_mem c true j)
    (quadCentre_mem convex_disc fun j => corners ▸ squareCorners_mem c true j)
    (isClearOutside_bigon (fitsDisc_bigon pos) _) (isClearOutside_bigon (fitsDisc_bigon pos) _)
    (isRouted_standard pos a') (isRouted_standard pos a) rfl (fun i => ?_) ⟨0, ?_⟩
    ⟨_, (mem_roads a' c).2.2, (mem_roads a c).2.2⟩ ?_
    (fun C hC ⟨x, hx⟩ _ y hy => ⟨C, subset_rfl, hC, hy, (x, 0), hx, rfl⟩)
    (reaches_down_wallSheet fun x hx => ?_)
  · rw [← corners, squareCorners_centre]
    exact fun h => h.elim ((strandPaths_centre a' c).1 i).notMem
      ((strandPaths_centre a c).1 i).notMem
  · rw [← corners]
    exact (mem_roads a' c).2.1
  · rw [← corners, squareCorners_centre]
    exact (squareFan_inter (eq_one_of_step hc) true).trans Set.subset_union_left
  · have hsub := inter_subset_of_steps (strandPaths_common a a' c hne hc)
    rw [Set.union_empty, Set.union_eq_self_of_subset_right hsub] at hx ⊢
    exact ⟨{x}, Set.singleton_subset_iff.2 hx, isPreconnected_singleton, rfl, x, rfl, hx⟩

/-- The common path of the strands in the collapsed web. -/
def commonPath : List (ℤ × ℤ) := [(6, 3), (6, 9), (0, 12), (0, 20), (6, 23), (6, 29)]

/-- In the collapsed web the strands run together between the crossings, also where they did before;
the centre of the octagon is off the paths. -/
theorem collapsedPaths_table :
    (∀ x ∈ steps (strandPaths (fun _ => 1) 0), x ∈ steps (strandPaths (fun _ => 1) 1) →
      x ∈ steps (collapsedPaths 0) ∧ x ∈ steps (collapsedPaths 1)) ∧
    (∀ x ∈ steps (collapsedPaths 0), x ∈ steps (collapsedPaths 1) → x ∈ steps commonPath) ∧
    (∀ x ∈ steps commonPath, x ∈ steps (collapsedPaths 0) ∧ x ∈ steps (collapsedPaths 1)) ∧
    (∀ i, IsOff (12, 16) (strandPaths (fun _ => 1) i) ∧ IsOff (12, 16) (collapsedPaths i)) ∧
    RunsAlong collapsedPaths 9 23 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- In the collapsed web the strands have a connected road in common. -/
theorem isConnected_common :
    IsConnected (road (trail (collapsedPaths 0) ∩ trail (collapsedPaths 1))) := by
  have e : trail (collapsedPaths 0) ∩ trail (collapsedPaths 1) = trail commonPath := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
      exact ⟨x, collapsedPaths_table.2.1 x hx (mem_trail.1 hx'), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h₀, h₁⟩ := collapsedPaths_table.2.2.1 x hx
      exact ⟨⟨x, h₀, rfl⟩, x, h₁, rfl⟩
  rw [e]
  exact isConnected_trail (by decide)

/-- The octagon, numbered either way, meets the left strand where it runs along the right one in the
collapsed web. -/
theorem octagonFan_inter (f : Fin 8 → Fin 8) :
    polygonFan (octagonPoints ∘ f) octagonCentre ∩ road (trail (collapsedPaths 0)) ⊆
      road (trail (collapsedPaths 0) ∩ trail (collapsedPaths 1)) := by
  have nodes : ∀ j, 9 ≤ (octagon j).2 ∧ (octagon j).2 ≤ 23 := by decide
  have key := polygonFan_subset (P := octagonPoints ∘ f) (C := octagonCentre) (a := (9 : ℤ))
    (b := (23 : ℤ)) (fun j => ⟨(Int.cast_le (R := ℝ)).2 (nodes (f j)).1,
      (Int.cast_le (R := ℝ)).2 (nodes (f j)).2⟩)
    ⟨(Int.cast_le (R := ℝ)).2 (by norm_num : (9 : ℤ) ≤ 16),
      (Int.cast_le (R := ℝ)).2 (by norm_num : (16 : ℤ) ≤ 23)⟩
  exact fun x hx => collapsedPaths_table.2.2.2.2.mem hx.2 (key hx.1).1 (key hx.1).2

/-- **The pinch is made of two sheets** with a connected common part. -/
theorem isSheetList_pinchTerms :
    IsSheetList (pinchTerms N pos) (roads fun _ => 1) (roads fun _ => 1) IsPreconnected := by
  refine ⟨_, rfl, mul_one _, rfl, ?_⟩
  have clear := isClearOutside_bigon (fitsDisc_bigon pos) (standardState pos fun _ => 1)
  have clear' := isClearOutside_collapsed (sameInside_refl (bigon pos) disc 0) (fitsDisc_bigon pos)
    (fun _ => rfl) (r := standardState pos fun _ => 1) rfl rfl
  have hP : ∀ j, octagonPoints j ∈ disc := fun j => interior_subset (octagon_mem_interior j)
  have hC : octagonCentre ∈ disc := interior_subset (intPoint_mem_interior (by norm_num))
  have start : intPoint (24, 0) ∈ road (trail (collapsedPaths 1)) :=
    (isConnected_road_trail (24, 0) (18, 3) _).2
  have off := fun i => (collapsedPaths_table.2.2.2.1 i)
  have hsub := inter_subset_of_steps (l := strandPaths fun _ => 1) (l' := collapsedPaths)
    collapsedPaths_table.1
  refine HasRun.stack (q := Reaches 1) (q' := IsPreconnected)
    (t' := fun i => trail (collapsedPaths i)) ?_ ?_
    fun C D hC hD hj => hC.isPreconnected_stack_up hD fun x => (hj x).1
  · refine (isPolygonShaped_polygonStep _ _).hasRun_of_second convex_disc hP hC clear clear'
      (isRouted_standard pos _) (isRouted_collapsed pos) rfl
      (fun i h => h.elim (off i).1.notMem (off i).2.notMem) ⟨7, ?_⟩
      ⟨_, (mem_roads _ 0).2.2, start⟩ ((octagonFan_inter id).trans Set.subset_union_right)
      (fun C hC _ ⟨x, hx⟩ y hy => ⟨C, subset_rfl, hC, hy, (x, 1), hx, rfl⟩)
      (reaches_up_wallSheet fun x hx => ?_)
    · exact (mem_roads _ 0).2.1
    · rw [Set.union_empty, Set.union_eq_self_of_subset_left hsub] at hx ⊢
      exact ⟨{x}, Set.singleton_subset_iff.2 hx, isPreconnected_singleton, rfl, x, rfl, hx⟩
  · refine (isPolygonShaped_polygonStep _ _).hasRun_of_second convex_disc (fun j => hP _) hC clear'
      clear (isRouted_collapsed pos) (isRouted_standard pos _) rfl
      (fun i h => h.elim (off i).2.notMem (off i).1.notMem) ⟨7, ?_⟩
      ⟨_, start, (mem_roads _ 0).2.2⟩ ((octagonFan_inter Fin.rev).trans Set.subset_union_left)
      (fun C hC _ _ => hC) (isPreconnected_wallSheet ?_)
    · exact mem_road_trail.2 ⟨((6, 9), (0, 12)), by decide, left_mem_segment ℝ _ _⟩
    · rw [Set.union_empty, Set.union_eq_self_of_subset_right hsub]
      exact isConnected_common.isPreconnected

/-- Straight pieces are made of two sheets without a common part. -/
theorem isSheetList_straight {q : Set Space → Prop}
    (hqc : ∀ C, IsPreconnected C → (∃ x, (x, 0) ∈ C) → (∃ x, (x, 1) ∈ C) → q C) (hq : q ∅) :
    IsSheetList [straightTerm N pos] (roads fun _ => 0) (roads fun _ => 0) q ∧
      IsSheetList [straightBackTerm N pos] (roads fun _ => 0) (roads fun _ => 0) q := by
  have apart : ∀ x ∈ steps (strandPaths (fun _ => 0) 0),
      x ∉ steps (strandPaths (fun _ => 0) 1) := by
    decide +kernel
  have walls : ∀ i j,
      q (road (roads (fun _ => 0) i ∩ roads (fun _ => 0) j) ×ˢ Set.Icc (0 : ℝ) 1) := by
    have none : roads (fun _ => 0) 0 ∩ roads (fun _ => 0) 1 = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
      exact apart x hx (mem_trail.1 hx')
    have self : ∀ i, q (road (roads (fun _ => 0) i ∩ roads (fun _ => 0) i) ×ˢ
        Set.Icc (0 : ℝ) 1) := fun i => by
      rw [Set.inter_self]
      obtain ⟨⟨x, hx⟩, c⟩ := (isRouted_standard true fun _ => 0).connected i
      exact hqc _ (c.prod isPreconnected_Icc) ⟨x, hx, by norm_num⟩ ⟨x, hx, by norm_num⟩
    have empty : q (road ∅ ×ˢ Set.Icc (0 : ℝ) 1) := by simpa [road] using hq
    intro i j
    fin_cases i <;> fin_cases j
    exacts [self 0, none ▸ empty, Set.inter_comm _ _ ▸ none ▸ empty, self 1]
  have lower : IsRouted disc (strands.resolution fun c => c.elim0) (roads fun _ => 0) :=
    isRouted_of_table (innerSegments_strands (sameInside_refl strands disc 0) fitsDisc_strands
      (fun _ => rfl) _) (strandPaths_table _).1 (strandPaths_table _).2.1
      (strandPaths_table _).2.2.1 (strandPaths_table _).2.2.2
  have clear : IsClearOutside disc (strands.resolution fun c => c.elim0) :=
    isClearOutside_resolution convex_disc interior_disc_nonempty fitsDisc_strands
      (hasClearSegments_of_strictConvex strictConvex_disc fitsDisc_strands) _
  exact ⟨⟨_, rfl, rfl, rfl, hasRun_downFoam _ (exists_standard_straight pos).1.choose_spec.2
      convex_disc clear lower walls⟩,
    _, rfl, rfl, rfl, hasRun_downFoam _ (exists_standard_straight pos).2.choose_spec.2 convex_disc
      (isClearOutside_bigon (fitsDisc_bigon pos) _) (isRouted_standard pos _) walls⟩

/-- With one crossing thick any two sheets have a common segment. -/
theorem nonempty_common (c i j : Fin 2) :
    (road (roads (oneSmooth c) i ∩ roads (oneSmooth c) j)).Nonempty := by
  have table : ∀ c i j : Fin 2, ∃ x ∈ steps (strandPaths (oneSmooth c) i),
      x ∈ steps (strandPaths (oneSmooth c) j) := by
    decide +kernel
  obtain ⟨x, hx, hx'⟩ := table c i j
  exact ⟨intPoint x.1, Set.mem_iUnion₂.2 ⟨_, ⟨⟨x, hx, rfl⟩, x, hx', rfl⟩, left_mem_segment ℝ _ _⟩⟩

/-- Up at a crossing, through the pinch and down again: two sheets with a connected common part. -/
theorem isSheetList_roundTerms (i : Fin 2) :
    IsSheetList (roundTerms N pos i) (roads (oneSmooth i)) (roads (oneSmooth i)) IsPreconnected :=
  .up_connected ⟨_, rfl, rfl, rfl, hasRun_riseTerm pos _ _⟩
    ((isSheetList_pinchTerms pos).connected_down ⟨_, rfl, rfl, rfl, hasRun_fallTerm pos _ _⟩)

/-- The pieces from the strands into both crossings thick, up to sign. -/
theorem isSheetList_into : IsSheetList
    (stackTerms (stackTerms [straightTerm N pos] [smoothRise N pos (posIndex_ne pos)])
      (stackTerms (roundTerms N pos (posIndex pos))
        (stackTerms [thickRise N pos (posIndex pos)] (pinchTerms N pos))))
    (roads fun _ => 0) (roads fun _ => 1) IsPreconnected := by
  have straight := (isSheetList_straight (N := N) pos (q := Reaches 1)
    (fun C hC _ ⟨x, hx⟩ y hy => ⟨C, subset_rfl, hC, hy, (x, 1), hx, rfl⟩)
    fun x hx => absurd hx (Set.notMem_empty x)).1
  exact (straight.up_up ⟨_, rfl, rfl, rfl, hasRun_riseTerm pos _ _⟩).up_connected
    (((isSheetList_roundTerms pos _).up (nonempty_common _)).up_connected
      (.up_connected ⟨_, rfl, rfl, rfl, hasRun_riseTerm pos _ _⟩ (isSheetList_pinchTerms pos)))

/-- The pieces from both crossings thick to the strands, up to sign. -/
theorem isSheetList_from : IsSheetList
    (stackTerms
      (stackTerms (stackTerms (pinchTerms N pos) [thickFall N pos (negIndex pos)])
        (roundTerms N pos (negIndex pos)))
      (stackTerms [smoothFall N pos (posIndex_ne pos).symm] (unstraightTerms N pos)))
    (roads fun _ => 1) (roads fun _ => 0) IsPreconnected := by
  obtain ⟨straight, back⟩ := isSheetList_straight (N := N) pos (q := Reaches 0)
    (fun C hC ⟨x, hx⟩ _ y hy => ⟨C, subset_rfl, hC, hy, (x, 0), hx, rfl⟩)
    fun x hx => absurd hx (Set.notMem_empty x)
  exact (((isSheetList_pinchTerms pos).connected_down
      ⟨_, rfl, rfl, rfl, hasRun_fallTerm pos _ _⟩).connected_down
        ((isSheetList_roundTerms pos _).down (nonempty_common _))).connected_down
    (.down_down ⟨_, rfl, rfl, rfl, hasRun_fallTerm pos _ _⟩
      ((back.down_down straight).down_down back))

/-- The points of a stack of pieces. -/
theorem support_stackTerm (T S : LocalTerm N) :
    (stackTerm T S).support = stackSet T.support S.support := by
  rw [stackSet_eq]
  simp only [LocalTerm.support, Set.image_iUnion₂, ← (hull_halves _).1, ← (hull_halves _).2]
  show ⋃ p ∈ _ '' T.pieces ∪ _ '' S.pieces, _ = _
  rw [Set.biUnion_union, Set.biUnion_image, Set.biUnion_image]

/-- The stack of two products with the interval is the product. -/
theorem stackSet_prod (A : Set (ℝ × ℝ)) :
    stackSet (A ×ˢ Set.Icc (0 : ℝ) 1) (A ×ˢ Set.Icc (0 : ℝ) 1) = A ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext ⟨x, z⟩
  simp only [stackSet, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, ← and_or_left]
  refine and_congr_right fun _ => ⟨?_, fun ⟨h₀, h₁⟩ => ?_⟩
  · rintro (⟨h₀, h₁⟩ | ⟨h₀, h₁⟩) <;> constructor <;> linarith
  · rcases le_total z (1 / 2) with h | h
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩

/-- **The inverse of the straight foam is the identity foam.** -/
theorem isIdentity_unstraightTerms : IsIdentity (unstraightTerms N pos) := by
  obtain ⟨A, hA⟩ : ∃ A, (straightTerm N pos).support = A ×ˢ Set.Icc (0 : ℝ) 1 ∧
      (straightBackTerm N pos).support = A ×ˢ Set.Icc (0 : ℝ) 1 := by
    have clear : IsClearOutside disc (strands.resolution fun c => c.elim0) :=
      isClearOutside_resolution convex_disc interior_disc_nonempty fitsDisc_strands
        (hasClearSegments_of_strictConvex strictConvex_disc fitsDisc_strands) _
    refine ⟨_, iUnion_hull_localPieces_downFoam _ (exists_standard_straight pos).1.choose_spec.2
      convex_disc clear, (iUnion_hull_localPieces_downFoam _
        (exists_standard_straight pos).2.choose_spec.2 convex_disc
        (isClearOutside_bigon (fitsDisc_bigon pos) _)).trans ?_⟩
    rw [innerSupport, innerSupport, innerSegments_standard,
      innerSegments_strands (sameInside_refl strands disc 0) fitsDisc_strands fun _ => rfl]
  obtain ⟨-, -, discs⟩ := isDiscs_straightTerm (N := N) pos
  refine ⟨_, ⟨?_, rfl, ?_⟩, rfl⟩
  · show (1 * 1 * 1 : SymPoly N ℤ) = 1
    rw [mul_one, mul_one]
  · rwa [support_stackTerm, support_stackTerm, hA.1, hA.2, stackSet_prod, stackSet_prod, ← hA.1]

/-- A single piece made of sheets, up to sign. -/
theorem exists_scaled {L : List (LocalTerm N)} {t t' : Fin 2 → Set ((ℝ × ℝ) × (ℝ × ℝ))}
    (h : IsSheetList L t t' IsPreconnected) {c : ℤ} (hc : c = 1 ∨ c = -1) :
    ∃ T : LocalTerm N, L.map (scaleTerm (c : SymPoly N ℤ)) = [T] ∧
      (T.coeff = 1 ∨ T.coeff = -1) ∧ T.dots = [] ∧ ∃ t t' : Fin 2 → Set ((ℝ × ℝ) × (ℝ × ℝ)),
        HasRun T.pieces t t' IsPreconnected := by
  obtain ⟨T, rfl, h₁, h₂, h₃⟩ := h
  refine ⟨_, rfl, ?_, h₂, t, t', h₃⟩
  show (c : SymPoly N ℤ) * T.coeff = 1 ∨ (c : SymPoly N ℤ) * T.coeff = -1
  rw [h₁, mul_one]
  rcases hc with rfl | rfl <;> simp

/-- **Every component of the map from the strands to the bigon is, up to sign, one piece made of two
sheets**, or zero. -/
theorem forth_eq_nil_or (s s' : ℕ → ℕ) : forth N pos s s' = [] ∨
    ∃ T : LocalTerm N, forth N pos s s' = [T] ∧ (T.coeff = 1 ∨ T.coeff = -1) ∧ T.dots = [] ∧
      ∃ t t' : Fin 2 → Set ((ℝ × ℝ) × (ℝ × ℝ)), HasRun T.pieces t t' IsPreconnected := by
  have sign : ∀ pos : Bool, -(outerSign (posIndex pos) (fun _ : Fin 2 => (1 : Fin 2)) *
      outerSign (negIndex pos) (fun _ : Fin 2 => (0 : Fin 2))) = 1 ∨
      -(outerSign (posIndex pos) (fun _ : Fin 2 => (1 : Fin 2)) *
        outerSign (negIndex pos) (fun _ : Fin 2 => (0 : Fin 2))) = -1 := by
    decide +kernel
  unfold forth
  split_ifs
  · obtain ⟨T, h, h₁, h₂, h₃⟩ := (isSheetList_straight (N := N) pos (q := IsPreconnected)
      (fun C hC _ _ => hC) isPreconnected_empty).1
    exact .inr ⟨T, h, .inl h₁, h₂, _, _, h₃⟩
  · exact .inr (exists_scaled (isSheetList_into pos) (sign pos))
  · exact .inl rfl

/-- **Every component of the map from the bigon to the strands is, up to sign, one piece made of two
sheets**, or zero. -/
theorem back_eq_nil_or (s s' : ℕ → ℕ) : back N pos s s' = [] ∨
    ∃ T : LocalTerm N, back N pos s s' = [T] ∧ (T.coeff = 1 ∨ T.coeff = -1) ∧ T.dots = [] ∧
      ∃ t t' : Fin 2 → Set ((ℝ × ℝ) × (ℝ × ℝ)), HasRun T.pieces t t' IsPreconnected := by
  have sign : ∀ pos : Bool, -(outerSign (negIndex pos) (oneSmooth (negIndex pos)) *
      outerSign (posIndex pos) (oneSmooth (negIndex pos))) = 1 ∨
      -(outerSign (negIndex pos) (oneSmooth (negIndex pos)) *
        outerSign (posIndex pos) (oneSmooth (negIndex pos))) = -1 := by
    decide +kernel
  unfold back
  split_ifs
  · obtain ⟨straight, back⟩ := isSheetList_straight (N := N) pos (q := Reaches 0)
      (fun C hC ⟨x, hx⟩ _ y hy => ⟨C, subset_rfl, hC, hy, (x, 0), hx, rfl⟩)
      fun x hx => absurd hx (Set.notMem_empty x)
    obtain ⟨-, first⟩ := isSheetList_straight (N := N) pos (q := IsPreconnected)
      (fun C hC _ _ => hC) isPreconnected_empty
    obtain ⟨T, h, h₁, h₂, h₃⟩ := (first.connected_down straight).connected_down back
    exact .inr ⟨T, h, .inl h₁, h₂, _, _, h₃⟩
  · exact .inr (exists_scaled (isSheetList_from pos) (sign pos))
  · exact .inl rfl

end StandardBigon

end FoamCat
