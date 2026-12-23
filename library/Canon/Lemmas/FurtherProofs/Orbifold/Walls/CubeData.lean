/-
Unique continuation for the equations between the links of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ClockCube
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.DataOff
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.WallLayers

/-!
# Unique continuation for the equations of a cube

The terms of the equations between two links live near the links in between whose cylinders have a
positive length.  These are at different places, and there the terms only depend on the slices.

## Main results

* `FurtherProofs.Orbifold.Passage.HasCubeTerms.mem_layeredData`: **unique continuation**.
* `FurtherProofs.Orbifold.Passage.HasCubeTerms.mem_dataOff`: the terms live near the walls.
-/

open scoped Manifold
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)
open SingularInstanton (differing)

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube

variable {n m : ℕ}

/-- The pieces between two links. -/
private theorem mem_differing_resolution {v s : Fin n → Fin (m + 2)} {i : Fin n}
    (hv : (v i : ℕ) ≤ 1) (h : s i < v i) : i ∈ differing (resolution v) (resolution s) := by
  have h1 : s i = 0 := Fin.ext (by rw [Fin.lt_def] at h; rw [Fin.val_zero]; omega)
  rw [mem_differing, resolution, resolution, if_pos h1, if_neg (h1 ▸ h).ne']
  exact one_ne_zero

variable {R R' : ℝ} {d : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n}

/-- The perturbations of pairs act near the pieces. -/
private theorem pairPath_eq_zero {a a' : ℝ} (hd : ∀ s r, r < s → (d s r).IsFor R s r)
    (ha : a < 1 / 4 ∨ 3 / 4 < a) (ha' : a' < 1 / 4 ∨ 3 / 4 < a') (s r : Fin n → Fin 2)
    (τ : Fin n → ℝ) : pairPath d s r τ a a' = 0 := by
  rw [pairPath]
  split_ifs with h1 h2
  · rw [smul_eq_zero]
    refine .inr (of_not_not fun h => ?_)
    obtain ⟨h3, h4, -⟩ := (hd s r h1).before_ne_zero h
    rcases ha' with h5 | h5 <;> linarith
  · rw [smul_eq_zero]
    refine .inr (of_not_not fun h => ?_)
    obtain ⟨h3, h4, -⟩ := (hd r s h2).after_ne_zero h
    rcases ha with h5 | h5 <;> linarith
  · rfl

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {S : (Fin n → Fin (m + 2)) → FloerSlice}
  {B : Set (Fin n → Fin (m + 2))} {K : ∀ v : B, Wall F (S v).datum r} {t : M → ℝ} {g : ℝ × ℝ → ℝ}
  {q : (Fin n → Fin (m + 2)) → M → ℝ} {v u s s' : B} {l : Times (changes v.1 u.1)}

variable (R v u l) in
/-- The links in between whose cylinders have a positive length. -/
private def active : Set B :=
  {s | u ≤ s ∧ s ≤ v ∧ cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1)
    (lastPieces l.1) ≠ 0}

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- These links are before or after each other. -/
private theorem le_or_le (h : IsClockCube t g q K) (hR : 0 ≤ R) (hs : s ∈ active R v u l)
    (hs' : s' ∈ active R v u l) : s ≤ s' ∨ s' ≤ s := by
  by_contra! h1
  obtain ⟨i, hi⟩ := not_forall.1 h1.1
  obtain ⟨j, hj⟩ := not_forall.1 h1.2
  rw [not_le] at hi hj
  have hv := h.le_one v.2
  have h2 := lt_of_cylinderWeight_ne_zero hs.2.2 j
    (mem_differing_resolution (hv j) (hj.trans_le (hs'.2.1 j))) i
    (mem_differing_resolution (h.le_one s.2 i) ((hs'.1 i).trans_lt hi))
  have h3 := lt_of_cylinderWeight_ne_zero hs'.2.2 i
    (mem_differing_resolution (hv i) (hi.trans_le (hs.2.1 i))) j
    (mem_differing_resolution (h.le_one s'.2 j) ((hs.1 j).trans_lt hj))
  linarith

variable {V : ∀ s : B, TermSpace (S s).datum} {p : Passage (K v) (K u)}
  {P : Family p.bundle (Times (changes v.1 u.1))} (hP : p.HasCubeTerms R V d P)

section Terms

variable {A A' : p.part → FormSpace} (hA : p.bundle.IsConnection A) {x : p.part}
include hP hA

/-- Near a wall the term only depends on the slices. -/
private theorem term_eq_of_slice (hA' : p.bundle.IsConnection A') (hs : s ∈ active R v u l)
    (hx : |(K s).place x| < r + 4)
    (hAA' : ∀ y : p.part, (K s).place y = (K s).place x → A y = A' y) :
    P.term l A x = P.term l A' x := by
  obtain ⟨x, hx'⟩ := x
  obtain ⟨⟨a, y⟩, hp, rfl⟩ := (K s).map.image_source_eq_target.superset ((K s).mem_target_iff.2 hx)
  rw [(K s).place_map hp] at hx
  rw [hP.term_eq hs.1 hs.2.1 hs.2.2 hA hx' hx, hP.term_eq hs.1 hs.2.1 hs.2.2 hA' hx' hx]
  refine congrArg (fun b => liftForm ((V s).value _ _ b y)) (funext fun z => ?_)
  have hz : (a, z) ∈ (K s).map.source := (K s).source_eq ▸ ⟨abs_lt.1 hx, trivial⟩
  unfold Passage.wallSlice
  split_ifs with h1
  · rw [hAA' ⟨_, h1⟩ (by rw [(K s).place_map hz, (K s).place_map hp])]
  · rw [hAA' ⟨_, h1⟩ (by rw [(K s).place_map hz, (K s).place_map hp])]
  · rfl

/-- The term vanishes at the boundary of the neighbourhoods of the walls. -/
private theorem term_eq_zero_of_lt (h : IsClockCube t g q K) (hr : 0 < r)
    (hd : ∀ s r, r < s → (d s r).IsFor R' s r)
    (hx : ∀ s ∈ active R v u l, r + 31 / 8 < |(K s).place x|) : P.term l A x = 0 := by
  by_cases h1 : ∃ s ∈ active R v u l, |(K s).place x| < r + 4
  · obtain ⟨s, hs, hxs⟩ := h1
    replace hx := hx s hs
    have hv : -1 * (K v).place x < r + 3 := p.isPiece.mem_iff.1 x.2 (.inl ())
    have hu : 1 * (K u).place x < r + 3 := p.isPiece.mem_iff.1 x.2 (.inr ())
    obtain ⟨x, hx'⟩ := x
    obtain ⟨⟨a, y⟩, hp, rfl⟩ :=
      (K s).map.image_source_eq_target.superset ((K s).mem_target_iff.2 hxs)
    rw [(K s).place_map hp] at hxs hx
    rw [hP.term_eq hs.1 hs.2.1 hs.2.2 hA hx' hxs]
    have h2 {s s' : B} (hs' : s < s') :
        (differing (resolution s'.1) (resolution s.1)).Nonempty := by
      obtain ⟨i, hi⟩ := (Pi.lt_def.1 hs').2
      exact ⟨i, mem_differing_resolution (h.le_one s'.2 i) hi⟩
    have h3 : vertexOnset R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1)
        (r + 33 / 8 + a) (r + 33 / 8 - a) = 0 := by
      rcases lt_abs.1 hx with h3 | h3
      · have h4 : u < s := hs.1.lt_of_ne <| by
          rintro rfl
          rw [(K _).place_map hp] at hu
          linarith
        rw [vertexOnset, onset_eq_zero (h2 h4) (by linarith), mul_zero, mul_zero]
      · have h4 : s < v := hs.2.1.lt_of_ne <| by
          rintro rfl
          rw [(K _).place_map hp] at hv
          linarith
        rw [vertexOnset, onset_eq_zero (h2 h4) (by linarith), zero_mul, mul_zero]
    have h4 : pairSum d R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1)
        (r + 33 / 8 + a) (r + 33 / 8 - a) = 0 := Finset.sum_eq_zero fun s' _ => by
      rw [pairPath_eq_zero hd, smul_zero]
      · rcases lt_abs.1 hx with h4 | h4
        exacts [.inr (by linarith), .inl (by linarith)]
      · rcases lt_abs.1 hx with h4 | h4
        exacts [.inl (by linarith), .inr (by linarith)]
    have h5 : liftForm 0 = 0 := PiLp.ext (Fin.cases rfl fun _ => rfl)
    simp [h3, h4, h5, TermSpace.value]
  · push Not at h1
    exact hP.term_eq_zero hA fun s h2 h3 h4 => h1 s ⟨h2, h3, h4⟩

end Terms

include hP in
/-- **Unique continuation** on ends which may begin early. -/
private theorem mem_layeredData_of_areEarlyEnds (h : IsClockCube t g q K) (hr : 0 < r)
    (huv : u < v) (hd : ∀ s r, r < s → (d s r).IsFor R' s r)
    (hQ : ∀ x : p.part, (∀ w, u < w → w < v → (x : M) ∉ (K w).core) → (P.metric l).toFun x = 1)
    (hR : 0 ≤ R) {b c : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (hc : 0 < c) (hc' : c ≤ 1)
    (hbc : b ≤ c + 7 / 8) {W} (hW : p.AreEarlyEnds b W) :
    (P.metric l, P.term l) ∈ W.layeredData c := by
  have hv : v ∈ active R v u l := ⟨huv.le, le_rfl, by simp [cylinderWeight, differing]⟩
  have hu : u ∈ active R v u l := ⟨le_rfl, huv.le, by simp [cylinderWeight, differing]⟩
  have h1 (k : Unit ⊕ Unit) : PreconnectedSpace
      (Bordism.slice (fun _ : Unit => S v) (fun _ : Unit => S u) k).Slice := by
    rcases k with k | k
    exacts [(S v).connectedSpace.toPreconnectedSpace, (S u).connectedSpace.toPreconnectedSpace]
  refine hW.mem_layeredData (σ := {s // s ∈ active R v u l ∧ u < s ∧ s < v})
    (L := fun s => (S s.1).datum) (u := fun s => K s.1) (a := r + 31 / 8) (fun s s' hne => ?_)
      (fun s k x hx => ?_) hr.le hb hb' hc hc' (by linarith) (by linarith) (by linarith)
        (fun k x hx => hQ x fun s hs hs' hxs => ?_)
          (fun {A x} hA h1 h2 => term_eq_zero_of_lt hP hA h hr hd fun s hs => ?_)
            (fun k {A A' x} hA hA' => ?_) fun s {A A' x} hA hA' => term_eq_of_slice hP hA hA' s.2.1
  · rcases le_or_le h hR s.2.1 s'.2.1 with h2 | h2
    · exact (h.areApart (h2.lt_of_ne fun h => hne (Subtype.ext h))).disjoint_core.symm
    · exact (h.areApart (h2.lt_of_ne fun h => hne (Subtype.ext h.symm))).disjoint_core
  · rcases k with k | k
    · have h2 := (h.areApart s.2.2.2).le_place_of_mem_core hx
      show -1 * (K v).place x ≤ -(r + 4)
      linarith
    · exact (h.areApart s.2.2.1).place_le_of_mem_core hx
  · rcases k with k | k
    · exact disjoint_left.1 (h.areApart hs').disjoint_core hx hxs
    · exact disjoint_left.1 (h.areApart hs).disjoint_core hxs hx
  · rcases hs.1.eq_or_lt with rfl | h3
    · exact h1 (.inr ())
    · rcases hs.2.1.eq_or_lt with rfl | h4
      · exact h1 (.inl ())
      · exact h2 ⟨s, hs, h3, h4⟩
  · rcases k with k | k
    exacts [term_eq_of_slice hP hA hA' hv, term_eq_of_slice hP hA hA' hu]

/-- **The terms have unique continuation**, also on early ends. -/
theorem Passage.HasCubeTerms.mem_layeredData (h : IsClockCube t g q K) (hr : 0 < r) (huv : u < v)
    {p : Passage (K v) (K u)} {P : Family p.bundle (Times (changes v.1 u.1))} (hR : 1 ≤ R)
    (hd : ∀ s r, r < s → (d s r).IsFor R' s r) (hP : p.HasCubeTerms R V d P) {W}
    (hW : p.AreEarlyEnds (15 / 16) W) {l}
    (hQ : ∀ x : p.part, (∀ w, u < w → w < v → (x : M) ∉ (K w).core) → (P.metric l).toFun x = 1) :
    (P.metric l, P.term l) ∈ W.layeredData (1 / 16) :=
  mem_layeredData_of_areEarlyEnds hP h hr huv hd hQ (zero_le_one.trans hR) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hW

/-- **The terms live near the walls.** -/
theorem Passage.HasCubeTerms.mem_dataOff {O : Set M} (h : IsClockCube t g q K) (hr : 0 < r)
    (huv : u < v) (hO : ∀ x ∈ O, ∀ v : B, x ∉ (K v).core) {p : Passage (K v) (K u)}
    {P : Family p.bundle (Times (changes v.1 u.1))} (hR : 1 ≤ R)
    (hd : ∀ s r, r < s → (d s r).IsFor R' s r) (hP : p.HasCubeTerms R V d P) {l}
    (hQ : ∀ x : p.part, (∀ w, u < w → w < v → (x : M) ∉ (K w).core) → (P.metric l).toFun x = 1) :
    (P.metric l, P.term l) ∈ p.dataOff O := by
  have h1 : p.AreEarlyEnds 0 p.ends := ⟨⟨0, 0, fun k x _ => by simp⟩, fun k t y ht => by
    rw [sub_zero]
    exact p.isPiece.coe_map_sign_mul k ht y⟩
  have h2 {s : B} {x : M} (hx : |(K s).place x| < r + 4) : x ∉ O := fun h =>
    hO x h s ((K s).target_subset ((K s).mem_target_iff.2 hx))
  refine ⟨⟨mem_layeredData_of_areEarlyEnds hP h hr huv hd hQ (zero_le_one.trans hR) le_rfl
    one_pos one_pos le_rfl (by norm_num) h1, fun x hx => hQ x fun s hs hs' hxs => ?_⟩,
    fun {A x} hA hx => hP.term_eq_zero hA fun s _ _ _ => not_lt.1 fun h => hx (h2 h),
    fun {A A'} hA hA' hAA' => funext fun x => ?_⟩
  · obtain ⟨k | k, hk⟩ | hx := hx
    · exact disjoint_left.1 (h.areApart hs').disjoint_core hk hxs
    · exact disjoint_left.1 (h.areApart hs).disjoint_core hxs hk
    · exact hO x hx s hxs
  · by_cases h3 : ∃ s ∈ active R v u l, |(K s).place x| < r + 4
    · obtain ⟨s, hs, hxs⟩ := h3
      exact term_eq_of_slice hP hA hA' hs hxs fun y hy => hAA' (h2 (hy ▸ hxs))
    · push Not at h3
      have h4 (s) (h5 : u ≤ s) (h6 : s ≤ v) (h7) := h3 s ⟨h5, h6, h7⟩
      exact (hP.term_eq_zero hA h4).trans (hP.term_eq_zero hA' h4).symm

end FurtherProofs.Orbifold
