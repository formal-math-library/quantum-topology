/-
The membranes of an antiparallel second move are made of two sheets.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.AntiparallelPieces
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.Trails

/-!
# The sheets of an antiparallel second move

Across the membranes between two straight strands and both crossings thick both strands move.  Each
strand sweeps out a sheet, and the two have the whole fan in common.

* `FoamCat.IsPolygonShaped.hasRun_of_both`: a membrane across which both strands move.
* `FloerLinks.StandardAntiBigon.hasRun_upTerm`,
  `FloerLinks.StandardAntiBigon.hasRun_downTerm`: the two membranes.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The steps of the two paths are sides of the polygon, or those of the first path are to the left
of `a` and those of the second to the right of `b`. -/
def FlanksPolygon {k : ℕ} [NeZero k] (Q : Fin k → ℤ × ℤ) (a b : ℤ) (l : Fin 2 → List (ℤ × ℤ)) :
    Prop :=
  ∀ i, ∀ x ∈ steps (l i), (∃ j, x = (Q j, Q (j + 1)) ∨ x = (Q (j + 1), Q j)) ∨
    if i = 0 then x.1.1 ≤ a ∧ x.2.1 ≤ a else b ≤ x.1.1 ∧ b ≤ x.2.1

instance {k : ℕ} [NeZero k] (Q : Fin k → ℤ × ℤ) (a b : ℤ) (l : Fin 2 → List (ℤ × ℤ)) :
    Decidable (FlanksPolygon Q a b l) := by
  unfold FlanksPolygon
  infer_instance

section Parted

variable {k : ℕ} [NeZero k] {Q : Fin k → ℤ × ℤ} {a b : ℤ} {l : Fin 2 → List (ℤ × ℤ)}
  (h : FlanksPolygon Q a b l) {c : ℝ × ℝ} {x : ℝ × ℝ}
include h

/-- A point of a path is in the fan or to its side. -/
theorem FlanksPolygon.mem (i : Fin 2) (hx : x ∈ road (trail (l i))) :
    x ∈ polygonFan (fun j => intPoint (Q j)) c ∨ if i = 0 then x.1 ≤ a else (b : ℝ) ≤ x.1 := by
  obtain ⟨s, hs, hx⟩ := mem_road_trail.1 hx
  have side : ∀ j, segment ℝ (intPoint (Q j)) (intPoint (Q (j + 1))) ⊆
      polygonFan (fun j => intPoint (Q j)) c := fun j =>
    (segment_subset_convexHull (s := Set.range ![intPoint (Q j), intPoint (Q (j + 1)), c])
      ⟨0, rfl⟩ ⟨1, rfl⟩).trans (Set.subset_iUnion (fun j =>
        convexHull ℝ (Set.range ![intPoint (Q j), intPoint (Q (j + 1)), c])) j)
  rcases h i s hs with ⟨j, rfl | rfl⟩ | hside
  · exact .inl (side j hx)
  · exact .inl (side j (by rwa [segment_symm]))
  · refine .inr ?_
    split_ifs at hside ⊢
    · exact (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear (a : ℝ)).segment_subset
        ((Int.cast_le (R := ℝ)).2 hside.1) ((Int.cast_le (R := ℝ)).2 hside.2) hx
    · exact (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear (b : ℝ)).segment_subset
        ((Int.cast_le (R := ℝ)).2 hside.1) ((Int.cast_le (R := ℝ)).2 hside.2) hx

/-- Common steps are in the fan. -/
theorem FlanksPolygon.common (hab : a < b) :
    road (trail (l 0) ∩ trail (l 1)) ⊆ polygonFan (fun j => intPoint (Q j)) c := by
  intro x hx
  obtain ⟨s, ⟨h₀, h₁⟩, hx⟩ := Set.mem_iUnion₂.1 hx
  have hl := h.mem (c := c) 0 (Set.mem_iUnion₂.2 ⟨s, h₀, hx⟩)
  have hr := h.mem (c := c) 1 (Set.mem_iUnion₂.2 ⟨s, h₁, hx⟩)
  rcases hl with hl | hl
  · exact hl
  rcases hr with hr | hr
  · exact hr
  simp only [if_true, one_ne_zero, if_false] at hl hr
  exact absurd ((Int.cast_lt (R := ℝ)).2 hab) (not_lt.2 (hr.trans hl))

end Parted

/-- **A membrane across which both of two strands move.**  Each sheet has the whole fan, and the two
have it in common. -/
theorem IsPolygonShaped.hasRun_of_both {k : ℕ} [NeZero k] {U : Set (ℝ × ℝ)} {Γ Γ' : PlaneWeb}
    {W : FoamBetween Γ Γ'} {Q : Fin k → ℤ × ℤ} {c : ℤ × ℤ}
    (hW : IsPolygonShaped W (fun j => intPoint (Q j)) (intPoint c) 2) (hU : Convex ℝ U)
    (hQ : ∀ j, intPoint (Q j) ∈ U) (hc : intPoint c ∈ U) (hΓ : IsClearOutside U Γ)
    (hΓ' : IsClearOutside U Γ') {l l' : Fin 2 → List (ℤ × ℤ)}
    (ht : IsRouted U Γ fun i => trail (l i)) (ht' : IsRouted U Γ' fun i => trail (l' i))
    (hoff : ∀ i, IsOff c (l i) ∧ IsOff c (l' i))
    (hcorner : ∀ i, (∃ x ∈ steps (l i), ∃ j, x.1 = Q j) ∧ ∃ x ∈ steps (l' i), ∃ j, x.1 = Q j)
    {a b : ℤ} (hab : a < b) (hl : FlanksPolygon Q a b l) (hl' : FlanksPolygon Q a b l') :
    HasRun (localPieces U W) (fun i => trail (l i)) (fun i => trail (l' i)) IsPreconnected := by
  set F := polygonFan (fun j => intPoint (Q j)) (intPoint c) with hF
  obtain ⟨cF, mF⟩ := isPreconnected_polygonFan (fun j => intPoint (Q j)) (intPoint c)
  have touch : ∀ {l : List (ℤ × ℤ)}, (∃ x ∈ steps l, ∃ j, x.1 = Q j) →
      ∃ j, intPoint (Q j) ∈ road (trail l) := fun ⟨x, hx, j, e⟩ =>
    ⟨j, mem_road_trail.2 ⟨x, hx, e ▸ left_mem_segment ℝ _ _⟩⟩
  have hmid : ∀ i, IsConnected (road (trail (l i)) ∪ road (trail (l' i)) ∪ F) := fun i => by
    obtain ⟨⟨j, hj⟩, j', hj'⟩ := (hcorner i).imp touch touch
    rw [Set.union_assoc]
    refine (ht.connected i).union ⟨_, hj, .inr (mF j)⟩ ?_
    exact ⟨⟨_, .inr (mF j')⟩, (ht'.connected i).isPreconnected.union _ hj' (mF j') cF⟩
  have sides : ∀ i j, i ≠ j → (road (trail (l i)) ∪ road (trail (l' i)) ∪ F) ∩
      (road (trail (l j)) ∪ road (trail (l' j)) ∪ F) ⊆ F := by
    have key : ∀ x ∈ road (trail (l 0)) ∪ road (trail (l' 0)) ∪ F,
        x ∈ road (trail (l 1)) ∪ road (trail (l' 1)) ∪ F → x ∈ F := by
      intro x h₀ h₁
      have h₀' : x ∈ F ∨ x.1 ≤ a := by
        rcases h₀ with (h₀ | h₀) | h₀
        exacts [hl.mem 0 h₀, hl'.mem 0 h₀, .inl h₀]
      have h₁' : x ∈ F ∨ (b : ℝ) ≤ x.1 := by
        rcases h₁ with (h₁ | h₁) | h₁
        exacts [hl.mem 1 h₁, hl'.mem 1 h₁, .inl h₁]
      refine h₀'.elim id fun h₀ => h₁'.elim id fun h₁ => ?_
      exact absurd ((Int.cast_lt (R := ℝ)).2 hab) (not_lt.2 (h₁.trans h₀))
    intro i j hij x hx
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, key x hx.1 hx.2, key x hx.2 hx.1, absurd rfl hij]
  have common : ∀ i j, i ≠ j → road (trail (l i) ∩ trail (l j)) ∪
      road (trail (l' i) ∩ trail (l' j)) ∪ F = F := by
    have key := Set.union_subset (hl.common (c := intPoint c) hab) (hl'.common hab)
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.union_eq_self_of_subset_left key
    · rw [Set.inter_comm (trail (l _)), Set.inter_comm (trail (l' _))]
      exact Set.union_eq_self_of_subset_left key
    · exact absurd rfl hij
  have self : ∀ i j : Fin 2, {x ∈ F | i ∈ (Set.univ : Set (Fin 2)) ∧ j ∈ (Set.univ : Set (Fin 2))} =
      F := fun i j => by simp
  have self' : ∀ i : Fin 2, {x ∈ F | i ∈ (Set.univ : Set (Fin 2))} = F := fun i => by simp
  refine hW.hasRun hU hQ hc hΓ hΓ' ht ht' (A := Set.univ) (by simp [Set.ncard_univ])
    (fun i h => h.elim (hoff i).1.notMem (hoff i).2.notMem) (fun i => ?_) (fun i j => ?_)
    fun i j => ?_
  · rw [self']
    exact hmid i
  · rw [self', self', self]
    rcases eq_or_ne i j with rfl | hij
    · rw [Set.inter_self, Set.inter_self, Set.inter_self]
    · exact (sides i j hij).trans Set.subset_union_right
  · rw [self]
    refine isPreconnected_wallSheet ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [Set.inter_self, Set.inter_self]
      exact (hmid i).isPreconnected
    · rw [common i j hij]
      exact cF

end FoamCat

namespace FloerLinks

open FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc convex_disc InRound intPoint_mem_disc strandNext)

variable {N : ℕ} {l : Bool}

/-- The paths of the two straight strands. -/
def straightPaths (l : Bool) : Fin 2 → List (ℤ × ℤ) := fun i =>
  let path : List (ℤ × ℤ) :=
    ![[(0, 0), (6, 3), (6, 9), (0, 12), (0, 20), (6, 23), (6, 29), (0, 32)],
      [(24, 32), (18, 29), (18, 23), (24, 20), (24, 12), (18, 9), (18, 3), (24, 0)]] i
  bif l then path else path.reverse

/-- The paths of the two strands where both crossings are thick. -/
def thickPaths (l : Bool) : Fin 2 → List (ℤ × ℤ) :=
  bif l then
    ![[(0, 0), (6, 3), (6, 9), (18, 9), (24, 12), (24, 20), (18, 23), (6, 23), (6, 29), (0, 32)],
      [(24, 32), (18, 29), (18, 23), (6, 23), (0, 20), (0, 12), (6, 9), (18, 9), (18, 3), (24, 0)]]
  else
    ![[(0, 32), (6, 29), (18, 29), (18, 23), (24, 20), (24, 12), (18, 9), (18, 3), (6, 3), (0, 0)],
      [(24, 0), (18, 3), (6, 3), (6, 9), (0, 12), (0, 20), (6, 23), (6, 29), (18, 29), (24, 32)]]

/-- The segments of the straight strands in the disc. -/
def straightTable (l : Bool) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
  (Finset.univ.filter fun e : Fin 18 =>
    InRound (strandPoints l e) ∧ InRound (strandPoints l (strandNext e))).image fun e =>
      (strandPoints l e, strandPoints l (strandNext e), 1)

/-- The segments of the bigon with both crossings thick in the disc. -/
def thickTable (l : Bool) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
  (insidePieces l ![1, 1]).image fun x =>
    ((pieceEnds l false x).1, (pieceEnds l false x).2, pieceWeight ![1, 1] x)

/-- The straight paths have steps in the table, each segment as many as its thickness. -/
theorem straightPaths_table : ∀ l : Bool, (∀ i, 2 ≤ (straightPaths l i).length) ∧
    (∀ i, ∀ x ∈ steps (straightPaths l i), ∃ s ∈ straightTable l, s.1 = x.1 ∧ s.2.1 = x.2) ∧
    (∀ s ∈ straightTable l, s.2.2 =
      (Finset.univ.filter fun i => (s.1, s.2.1) ∈ steps (straightPaths l i)).card) ∧
    MeetInSteps (straightPaths l) := by
  decide +kernel

/-- So do the paths with both crossings thick. -/
theorem thickPaths_table : ∀ l : Bool, (∀ i, 2 ≤ (thickPaths l i).length) ∧
    (∀ i, ∀ x ∈ steps (thickPaths l i), ∃ s ∈ thickTable l, s.1 = x.1 ∧ s.2.1 = x.2) ∧
    (∀ s ∈ thickTable l, s.2.2 =
      (Finset.univ.filter fun i => (s.1, s.2.1) ∈ steps (thickPaths l i)).card) ∧
    MeetInSteps (thickPaths l) := by
  decide +kernel

/-- The centre is off the paths, and the paths have corners of the polygon and go beside it. -/
theorem paths_table : ∀ l : Bool,
    (∀ i, IsOff centre (straightPaths l i) ∧ IsOff centre (thickPaths l i)) ∧
    ((∀ i, (∃ x ∈ steps (straightPaths l i), ∃ j, x.1 = (loopPoints l true).get j) ∧
        ∃ x ∈ steps (thickPaths l i), ∃ j, x.1 = (loopPoints l true).get j) ∧
      FlanksPolygon (loopPoints l true).get 6 18 (straightPaths l) ∧
      FlanksPolygon (loopPoints l true).get 6 18 (thickPaths l)) ∧
    (∀ i, (∃ x ∈ steps (thickPaths l i), ∃ j, x.1 = ((loopPoints l true).get ∘ Fin.rev) j) ∧
        ∃ x ∈ steps (straightPaths l i), ∃ j, x.1 = ((loopPoints l true).get ∘ Fin.rev) j) ∧
      FlanksPolygon ((loopPoints l true).get ∘ Fin.rev) 6 18 (thickPaths l) ∧
      FlanksPolygon ((loopPoints l true).get ∘ Fin.rev) 6 18 (straightPaths l) := by
  decide +kernel

/-- **The straight strands run along their paths.** -/
theorem isRouted_straight (l : Bool) :
    IsRouted disc (standard l).straight fun i => trail (straightPaths l i) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := straightPaths_table l
  refine isRouted_of_table ?_ h₁ h₂ h₃ h₄
  rw [innerSegments_strands (standard l).inside (fitsDisc_strands l) (fun _ => rfl) _
    fun c => c.elim0]
  ext s
  rw [mem_innerSegments_resolution]
  constructor
  · rintro ⟨x, -, ht, hh, rfl⟩
    rcases x with e | ⟨c, -⟩
    · exact ⟨_, Finset.mem_coe.2 (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (intPoint_mem_disc _).1 ht, (intPoint_mem_disc _).1 hh⟩, rfl⟩), by
        rw [(strand_piece l _ (.inl e)).2.2]; rfl⟩
    · exact c.elim0
  · rintro ⟨_, hs, rfl⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
    obtain ⟨-, ht, hh⟩ := Finset.mem_filter.1 he
    refine ⟨.inl e, ?_, (intPoint_mem_disc _).2 ht, (intPoint_mem_disc _).2 hh, ?_⟩
    · rw [(strand_piece l _ (.inl e)).2.2]; exact one_ne_zero
    · rw [(strand_piece l _ (.inl e)).2.2]; rfl

/-- **The bigon with both crossings thick runs along its paths.** -/
theorem isRouted_thick (l : Bool) :
    IsRouted disc ((standard l).web ![1, 1]) fun i => trail (thickPaths l i) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := thickPaths_table l
  refine isRouted_of_table ?_ h₁ h₂ h₃ h₄
  rw [innerSegments_bigon (standard l).inside' (standard l).fits (standard l).uncoloured _ _
    (val_choice_crossingAt (standard l).agree (standard l).inside (standard l).inside'
      (standard l).choices _)]
  ext s
  rw [mem_innerSegments_resolution]
  simp only [piece_weight, (piece_ends l false _).1, (piece_ends l false _).2, intPoint_mem_disc,
    thickTable, insidePieces, Finset.coe_image, Set.mem_image, Finset.coe_filter, Finset.mem_univ,
    true_and, Set.mem_ofPred_eq, and_assoc, eq_comm]
  exact ⟨fun ⟨x, h₁, h₂, h₃, e⟩ => ⟨_, ⟨x, h₁, h₂, h₃, rfl⟩, e⟩,
    fun ⟨_, ⟨x, h₁, h₂, h₃, rfl⟩, e⟩ => ⟨x, h₁, h₂, h₃, e⟩⟩

/-- The corners of the membranes are in the disc. -/
theorem loopPoints_mem (l : Bool) (j : Fin (loopPoints l true).length) :
    intPoint ((loopPoints l true).get j) ∈ disc := by
  have key : ∀ (l : Bool) (j : Fin (loopPoints l true).length),
      InRound ((loopPoints l true).get j) := by
    decide
  exact (intPoint_mem_disc _).2 (key l j)

/-- **The membrane to both crossings thick is made of two sheets.** -/
theorem hasRun_upTerm : HasRun (upTerm N l).pieces (fun i => trail (straightPaths l i))
    (fun i => trail (thickPaths l i)) IsPreconnected := by
  obtain ⟨off, ⟨hc, h, h'⟩, -⟩ := paths_table l
  exact (exists_thickFoam (standard l)).1.choose_spec.hasRun_of_both convex_disc (loopPoints_mem l)
    (interior_subset centre_mem_interior) (standard l).clear_straight ((standard l).clear_web _)
    (isRouted_straight l) (isRouted_thick l) off hc (by norm_num) h h'

/-- **The membrane from both crossings thick is made of two sheets.** -/
theorem hasRun_downTerm : HasRun (downTerm N l).pieces (fun i => trail (thickPaths l i))
    (fun i => trail (straightPaths l i)) IsPreconnected := by
  obtain ⟨off, -, hc, h, h'⟩ := paths_table l
  exact (exists_thickFoam (standard l)).2.choose_spec.hasRun_of_both convex_disc
    (fun j => loopPoints_mem l _) (interior_subset centre_mem_interior) ((standard l).clear_web _)
    (standard l).clear_straight (isRouted_thick l) (isRouted_straight l) (fun i => (off i).symm) hc
    (by norm_num) h h'

end StandardAntiBigon

end FloerLinks
