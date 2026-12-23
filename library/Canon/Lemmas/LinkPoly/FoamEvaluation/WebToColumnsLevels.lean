/-
Common levels for webs with the same events.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsLadder
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsCut

/-!
# Common levels

Two webs swept through the same events differ in the passages between them.  Levels without an
end point are inserted until both have the same events level by level.  Then the lists of strands
between consecutive levels correspond, with the same thicknesses, signs and meetings.

## Main definitions

* `GlFoam.PlaneWeb.IsLeveling`: levels with their events.
* `GlFoam.PlaneWeb.IsLadderLists`: the strands between the levels.

## Main results

* `GlFoam.PlaneWeb.exists_common_leveling`: common events level by level.
* `GlFoam.PlaneWeb.IsLeveling.exists_ladderLists`: the strands between the levels.
-/

namespace GlFoam

/-- The second list comes from the first by inserting empty levels. -/
inductive Pads : List (Option SliceEvent) → List (Option SliceEvent) → Prop
  /-- No level. -/
  | nil : Pads [] []
  /-- The first level is kept. -/
  | keep (a : Option SliceEvent) {k K : List (Option SliceEvent)} :
      Pads k K → Pads (a :: k) (a :: K)
  /-- An empty level is inserted. -/
  | insert {k K : List (Option SliceEvent)} : Pads k K → Pads k (none :: K)

/-- Lists with the same events have a common padding. -/
theorem Pads.exists_common : ∀ k₁ k₂ : List (Option SliceEvent),
    k₁.filterMap id = k₂.filterMap id → ∃ K, Pads k₁ K ∧ Pads k₂ K
  | [], [], _ => ⟨[], .nil, .nil⟩
  | none :: k₁, k₂, h => by
    obtain ⟨K, h₁, h₂⟩ := Pads.exists_common k₁ k₂ (by simpa using h)
    exact ⟨none :: K, .keep none h₁, .insert h₂⟩
  | [], none :: k₂, h => by
    obtain ⟨K, h₁, h₂⟩ := Pads.exists_common [] k₂ (by simpa using h)
    exact ⟨none :: K, .insert h₁, .keep none h₂⟩
  | some a :: k₁, none :: k₂, h => by
    obtain ⟨K, h₁, h₂⟩ := Pads.exists_common (some a :: k₁) k₂ (by simpa using h)
    exact ⟨none :: K, .insert h₁, .keep none h₂⟩
  | some a :: k₁, some b :: k₂, h => by
    simp only [List.filterMap_cons, id_eq, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨K, h₁, h₂⟩ := Pads.exists_common k₁ k₂ h
    exact ⟨some a :: K, .keep _ h₁, .keep _ h₂⟩
  | [], some b :: k₂, h => by simp at h
  | some a :: k₁, [], h => by simp at h
termination_by k₁ k₂ => k₁.length + k₂.length

/-- The signed thicknesses of the strands below each level. -/
def slabWeights (K : List (Option SliceEvent)) (i : ℕ) : List ℤ :=
  (K.take i).foldl (fun w k => nextWeights k w) []

namespace PlaneWeb

variable (Γ : PlaneWeb) (ε : ℝ)

/-- Increasing levels, among them all heights of end points, with their events. -/
structure IsLeveling (Lev : List ℝ) (K : List (Option SliceEvent)) : Prop
    extends Γ.IsCutting ε Lev where
  /-- There is one event for each level. -/
  length_eq : Lev.length = K.length
  /-- The events are those of the levels. -/
  kind : ∀ i < Lev.length, Γ.IsKind ε (Lev.getD i 0) (K.getD i none)

/-- A height in the slab below the level with the number `i`. -/
noncomputable def slabHeight (Lev : List ℝ) : ℕ → ℝ
  | 0 => Lev.getD 0 0 - 1
  | i + 1 => if i + 1 < Lev.length then (Lev.getD i 0 + Lev.getD (i + 1) 0) / 2
      else Lev.getD i 0 + 1

/-- The strands in the slabs, and which of those at one level pass through one point of it. -/
structure IsLadderLists (Lev : List ℝ) (K : List (Option SliceEvent))
    (L : ℕ → List (Fin Γ.numEdges)) : Prop where
  /-- The lists are those of the levels in the slabs. -/
  levelList : ∀ i ≤ Lev.length, Γ.IsLevelList ε (slabHeight Lev i) (L i)
  /-- The signed thicknesses follow from the events. -/
  weights : ∀ i ≤ Lev.length, (L i).map (Γ.signedThickness ε) = slabWeights K i
  /-- The points of a level follow from its event. -/
  order : ∀ j < Lev.length, ∀ (s s' : Bool) (k k' : ℕ) (e e' : Fin Γ.numEdges),
    (L (j + cond s 1 0))[k]? = some e → (L (j + cond s' 1 0))[k']? = some e' →
    (Γ.abscissa ε (Lev.getD j 0) e < Γ.abscissa ε (Lev.getD j 0) e' ↔
      strandPosition (K.getD j none) s k < strandPosition (K.getD j none) s' k')

variable {Γ ε}

/-- Levels with given events: the points above a height get them with empty levels inserted. -/
theorem exists_levels_of_pads {k K : List (Option SliceEvent)} (hP : Pads k K) :
    ∀ (pts : List (ℝ × ℝ)) (c : ℝ), pts.Pairwise (fun p q => level ε p < level ε q) →
      (∀ p ∈ pts, c < level ε p) → (∀ p ∈ pts, p ∈ Γ.points) →
      (∀ p ∈ Γ.points, level ε p < c ∨ p ∈ pts) → Γ.IsSweep ε → pts.map (Γ.eventAt ε) = k →
      ∃ LK : List (ℝ × Option SliceEvent), LK.map Prod.snd = K ∧
        (LK.map Prod.fst).Pairwise (· < ·) ∧ (∀ x ∈ LK, c < x.1 ∧ Γ.IsKind ε x.1 x.2) ∧
        ∀ p ∈ pts, level ε p ∈ LK.map Prod.fst := by
  induction hP with
  | nil =>
    intro pts c _ _ _ _ _ hk
    obtain rfl := List.map_eq_nil_iff.1 hk
    exact ⟨[], rfl, List.Pairwise.nil, by simp, by simp⟩
  | @keep a k K _ ih =>
    intro pts c hpair hlo hin hcov hs hk
    obtain ⟨p, rest, rfl⟩ : ∃ p rest, pts = p :: rest := by
      cases pts with
      | nil => simp at hk
      | cons p rest => exact ⟨p, rest, rfl⟩
    rw [List.map_cons, List.cons.injEq] at hk
    obtain ⟨rfl, hk⟩ := hk
    rw [List.pairwise_cons] at hpair
    obtain ⟨c', hc', hhi⟩ : ∃ c', level ε p < c' ∧ ∀ q ∈ rest, c' < level ε q := by
      cases rest with
      | nil => exact ⟨level ε p + 1, by linarith, by simp⟩
      | cons r rest =>
        have hpr := hpair.1 r List.mem_cons_self
        refine ⟨(level ε p + level ε r) / 2, by linarith, fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · linarith
        · linarith [(List.pairwise_cons.1 hpair.2).1 q hq]
    have hcp := hlo p List.mem_cons_self
    obtain ⟨LK, hK, hsorted, hprop, hcov'⟩ := ih rest c' hpair.2 hhi
      (fun q hq => hin q (List.mem_cons_of_mem _ hq)) (fun q hq => by
        rcases hcov q hq with h' | h'
        · exact Or.inl (by linarith)
        · rcases List.mem_cons.1 h' with rfl | h'
          · exact Or.inl hc'
          · exact Or.inr h') hs hk
    refine ⟨(level ε p, Γ.eventAt ε p) :: LK, by simp [hK], ?_, fun x hx => ?_, fun q hq => ?_⟩
    · refine List.pairwise_cons.2 ⟨fun y hy => ?_, hsorted⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      linarith [(hprop x hx).1]
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hcp, fun q hq he => by rw [hs.injOn hq (hin p List.mem_cons_self) he],
          fun hne => absurd rfl (hne p (hin p List.mem_cons_self))⟩
      · exact ⟨by linarith [(hprop x hx).1], (hprop x hx).2⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hcov' q hq)
  | @insert k K _ ih =>
    intro pts c hpair hlo hin hcov hs hk
    obtain ⟨t, c', htc, htc', hhi⟩ : ∃ t c', c < t ∧ t < c' ∧ ∀ q ∈ pts, c' < level ε q := by
      cases pts with
      | nil => exact ⟨c + 1, c + 2, by linarith, by linarith, by simp⟩
      | cons r rest =>
        have hr := hlo r List.mem_cons_self
        refine ⟨(2 * c + level ε r) / 3, (c + 2 * level ε r) / 3, by linarith, by linarith,
          fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · linarith
        · linarith [(List.pairwise_cons.1 hpair).1 q hq]
    obtain ⟨LK, hK, hsorted, hprop, hcov'⟩ := ih pts c' hpair hhi hin (fun q hq =>
      (hcov q hq).imp_left fun h' => by linarith) hs hk
    refine ⟨(t, none) :: LK, by simp [hK], ?_, fun x hx => ?_, fun q hq =>
      List.mem_cons_of_mem _ (hcov' q hq)⟩
    · refine List.pairwise_cons.2 ⟨fun y hy => ?_, hsorted⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      linarith [(hprop x hx).1]
    · rcases List.mem_cons.1 hx with rfl | hx
      · refine ⟨htc, fun q hq he => ?_, fun _ => rfl⟩
        exfalso
        rcases hcov q hq with h' | h'
        · linarith
        · linarith [hhi q h']
      · exact ⟨by linarith [(hprop x hx).1], (hprop x hx).2⟩

/-- Two webs with the same events have levels with the same events level by level. -/
theorem exists_common_leveling {Γ' : PlaneWeb} {ε' : ℝ} {es : List SliceEvent}
    (h : Γ.HasSweep ε es) (h' : Γ'.HasSweep ε' es) :
    ∃ Lev Lev' K, Γ.IsLeveling ε Lev K ∧ Γ'.IsLeveling ε' Lev' K := by
  obtain ⟨hs, pts, hmem, hpair, he⟩ := h
  obtain ⟨hs', pts', hmem', hpair', he'⟩ := h'
  obtain ⟨K, hP, hP'⟩ := Pads.exists_common (pts.map (Γ.eventAt ε)) (pts'.map (Γ'.eventAt ε'))
    (by rw [List.filterMap_map, List.filterMap_map]; exact he.trans he'.symm)
  have main : ∀ {Δ : PlaneWeb} {δ : ℝ} (l : List (ℝ × ℝ)), Δ.IsSweep δ →
      (∀ p, p ∈ l ↔ p ∈ Δ.points) → l.Pairwise (fun p q => level δ p < level δ q) →
      Pads (l.map (Δ.eventAt δ)) K → ∃ Lev, Δ.IsLeveling δ Lev K := by
    intro Δ δ l hsw hl hp hP
    obtain ⟨c, hc⟩ : ∃ c, ∀ q ∈ l, c < level δ q := by
      cases l with
      | nil => exact ⟨0, by simp⟩
      | cons p l =>
        rw [List.pairwise_cons] at hp
        refine ⟨level δ p - 1, fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · linarith
        · linarith [hp.1 q hq]
    obtain ⟨LK, hK, hsorted, hprop, hcov⟩ := exists_levels_of_pads hP l c hp hc
      (fun p hp => (hl p).1 hp) (fun p hp => Or.inr ((hl p).2 hp)) hsw rfl
    refine ⟨LK.map Prod.fst, ⟨hsorted, fun p hp => hcov p ((hl p).2 hp)⟩, by simp [← hK],
      fun i hi => ?_⟩
    rw [List.length_map] at hi
    rw [← hK, List.getD_eq_getElem _ _ (by simpa using hi),
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_map]
    exact (hprop _ (List.getElem_mem hi)).2
  obtain ⟨Lev, hLev⟩ := main pts hs hmem hpair hP
  obtain ⟨Lev', hLev'⟩ := main pts' hs' hmem' hpair' hP'
  exact ⟨Lev, Lev', K, hLev, hLev'⟩

/-- The slab heights lie strictly between the levels. -/
theorem IsCutting.slabHeight_bounds {Lev : List ℝ} (hL : Γ.IsCutting ε Lev) {i j : ℕ}
    (hi : i ≤ Lev.length) (hj : j < Lev.length) :
    (j < i → Lev.getD j 0 < slabHeight Lev i) ∧ (i ≤ j → slabHeight Lev i < Lev.getD j 0) := by
  have mono : ∀ {u v : ℕ}, v < Lev.length → u ≤ v → Lev.getD u 0 ≤ Lev.getD v 0 :=
    fun {u v} hv huv => by
      rcases eq_or_lt_of_le huv with rfl | hlt
      exacts [le_rfl, (hL.level_lt hlt hv).le]
  constructor <;> intro hji <;> cases i with
  | zero => first | omega | (simp only [slabHeight]; linarith [mono hj (Nat.zero_le j)])
  | succ i =>
    simp only [slabHeight]
    split_ifs with hlast
    · have := hL.level_lt (Nat.lt_succ_self i) hlast
      first
        | linarith [mono (Nat.lt_of_succ_lt hlast) (Nat.lt_succ_iff.1 hji)]
        | linarith [mono hj hji]
    · first | omega | linarith [mono (by omega : i < Lev.length) (Nat.lt_succ_iff.1 hji)]

/-- The strands between the levels. -/
theorem IsLeveling.exists_ladderLists (h : Γ.IsSweep ε) {Lev : List ℝ}
    {K : List (Option SliceEvent)} (hL : Γ.IsLeveling ε Lev K) :
    ∃ L, Γ.IsLadderLists ε Lev K L := by
  have hsep : ∀ j < Lev.length, ∀ q ∈ Γ.points, level ε q < slabHeight Lev j ∨
      level ε q = Lev.getD j 0 ∨ slabHeight Lev (j + 1) < level ε q := by
    intro j hj q hq
    obtain ⟨i, hi, hiq⟩ := exists_index_of_mem (hL.cover q hq)
    rw [← hiq]
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Or.inl ((hL.slabHeight_bounds (by omega) hi).1 hij)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((hL.slabHeight_bounds (by omega) hi).2 hij))
  have step : ∀ j < Lev.length, ∀ l, Γ.IsLevelList ε (slabHeight Lev j) l →
      l.map (Γ.signedThickness ε) = slabWeights K j →
      ∃ l', Γ.IsLevelList ε (slabHeight Lev (j + 1)) l' ∧
        l'.map (Γ.signedThickness ε) = slabWeights K (j + 1) ∧
        ∀ (s s' : Bool) (k k' : ℕ) (e e' : Fin Γ.numEdges), (cond s l' l)[k]? = some e →
          (cond s' l' l)[k']? = some e' →
          (Γ.abscissa ε (Lev.getD j 0) e < Γ.abscissa ε (Lev.getD j 0) e' ↔
            strandPosition (K.getD j none) s k < strandPosition (K.getD j none) s' k') := by
    intro j hj l hl hw
    obtain ⟨l', hl', hw', hord⟩ := hl.exists_next h
      ((hL.slabHeight_bounds hj.le hj).2 le_rfl)
      ((hL.slabHeight_bounds hj hj).1 (Nat.lt_succ_self j)) (hsep j hj) (hL.kind j hj)
    refine ⟨l', hl', ?_, hord⟩
    rw [hw', hw, slabWeights, slabWeights,
      List.take_succ_eq_append_getElem (by rw [← hL.length_eq]; exact hj), List.foldl_append,
      List.getD_eq_getElem _ _ (by rw [← hL.length_eq]; exact hj)]
    rfl
  have hex : ∀ i, ∃ l, i ≤ Lev.length → Γ.IsLevelList ε (slabHeight Lev i) l ∧
      l.map (Γ.signedThickness ε) = slabWeights K i := by
    intro i
    induction i with
    | zero =>
      refine ⟨[], fun _ => ⟨⟨List.Pairwise.nil, fun e => ⟨by simp, fun he => ?_⟩⟩, rfl⟩⟩
      rcases mem_crossing.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
      · obtain ⟨j, hj, hjq⟩ := exists_index_of_mem (hL.cover _ (tail_mem_points e))
        linarith [(hL.slabHeight_bounds (Nat.zero_le _) hj).2 (Nat.zero_le j)]
      · obtain ⟨j, hj, hjq⟩ := exists_index_of_mem (hL.cover _ (head_mem_points e))
        linarith [(hL.slabHeight_bounds (Nat.zero_le _) hj).2 (Nat.zero_le j)]
    | succ i ih =>
      obtain ⟨l, hl⟩ := ih
      by_cases hi : i + 1 ≤ Lev.length
      · obtain ⟨h1, h2⟩ := hl (by omega)
        obtain ⟨l', h3, h4, -⟩ := step i (by omega) l h1 h2
        exact ⟨l', fun _ => ⟨h3, h4⟩⟩
      · exact ⟨[], fun hc => absurd hc hi⟩
  choose L hLs using hex
  refine ⟨L, fun i hi => (hLs i hi).1, fun i hi => (hLs i hi).2,
    fun j hj s s' k k' e e' hk hk' => ?_⟩
  obtain ⟨l', h3, -, hord⟩ := step j hj (L j) (hLs j hj.le).1 (hLs j hj.le).2
  have heq : L (j + 1) = l' := eq_of_pairwise_lt_of_mem_iff _ (hLs (j + 1) hj).1.1 h3.1
    fun a => ((hLs (j + 1) hj).1.2 a).trans (h3.2 a).symm
  refine hord s s' k k' e e' ?_ ?_
  · cases s <;> simpa [heq] using hk
  · cases s' <;> simpa [heq] using hk'

end PlaneWeb

end GlFoam
