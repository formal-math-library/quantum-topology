/-
Families with the terms of a cube are joined in long necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.JoinedClocks
import Canon.Lemmas.FurtherProofs.SingularCube.PairSums

/-!
# Joined terms

Between two links of a cube there are families of equations whose metrics are those of clocks and
whose terms live near the links in between.  If the changes before a link come long before those
after it, then the terms are those on both sides of this link.

## Main result

* `FurtherProofs.Orbifold.Passage.HasCubeTerms.isJoinedAlong`: **these families are joined**.
-/

open scoped Manifold
open Set
open FurtherProofs.InstantonKnot (Slab)
open SingularInstanton (differing)

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube

variable {n m : ℕ}

section Resolution

variable {v w s u : Fin n → Fin (m + 2)}

/-- Links with the last two pictures are ordered as the vertices of the small cube. -/
theorem resolution_le_iff (hs : ∀ i, (s i : ℕ) ≤ 1) : resolution s ≤ resolution w ↔ s ≤ w := by
  refine forall_congr' fun i => ?_
  have h1 := hs i
  simp only [resolution, Fin.le_def, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> simp <;> omega

theorem resolution_mono (h : s ≤ w) : resolution s ≤ resolution w := fun i => by
  have h1 : (s i : ℕ) ≤ w i := h i
  simp only [resolution, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> omega

/-- The last changes between two links. -/
theorem mem_changes_of_mem_differing (h : w ≤ v) {i : Fin n}
    (hi : i ∈ differing (resolution v) (resolution w)) : (i, 0) ∈ changes v w := by
  have h1 : (w i : ℕ) ≤ v i := h i
  simp only [mem_differing, resolution, Fin.ext_iff, Fin.val_zero] at hi
  simp only [mem_changes, Fin.val_zero]
  split_ifs at hi <;> simp at hi <;> omega

/-- The times on one side of a cut. -/
private theorem exists_lastPieces_part (h : w ≤ v) (l : Fin n × Fin (m + 1) → ℝ) : ∃ c,
    ∀ i ∈ differing (resolution v) (resolution w),
      lastPieces (part (changes v w) l).1 i = lastPieces l i + c :=
  ⟨-mean (changes v w) l, fun i hi => by
    rw [lastPieces, lastPieces, part_apply_of_mem _ (mem_changes_of_mem_differing h hi),
      sub_eq_add_neg]⟩

/-- If a gap is large, the last pieces after it are later. -/
private theorem add_le_of_le_gap (h₁ : u ≤ w) (h₂ : w ≤ v) {l : Fin n × Fin (m + 1) → ℝ} {c : ℝ}
    (h : c ≤ gap (changes v w) (changes w u) l) (i)
    (hi : i ∈ differing (resolution v) (resolution w)) (j)
    (hj : j ∈ differing (resolution w) (resolution u)) : lastPieces l i + c ≤ lastPieces l j := by
  have h3 := le_softMax (mem_changes_of_mem_differing h₂ hi) l
  have h4 := le_softMax (mem_changes_of_mem_differing h₁ hj) (-l)
  rw [gap] at h
  rw [Pi.neg_apply] at h4
  rw [lastPieces, lastPieces]
  linarith

/-- If the pieces before `w` come before those after `w`, then long cylinders lie over vertices
before or after `w`. -/
theorem le_or_le_of_cylinderWeight_ne_zero {v w s u : Fin n → Fin 2} {τ : Fin n → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hw : w ≤ v) (hu : u ≤ w) (hs : s ≤ v) (hu' : u ≤ s)
    (hτ : ∀ i ∈ differing v w, ∀ j ∈ differing w u, τ i ≤ τ j)
    (h : cylinderWeight T v s u τ ≠ 0) : s ≤ w ∨ w ≤ s := by
  by_contra! h1
  obtain ⟨i, hi⟩ := not_forall.1 h1.1
  obtain ⟨j, hj⟩ := not_forall.1 h1.2
  have key : ∀ a b c d : Fin 2, c ≤ a → d ≤ b → ¬c ≤ b → a ≠ b ∧ c ≠ d := by decide
  obtain ⟨h2, h3⟩ := key _ _ _ _ (hs i) (hu i) hi
  obtain ⟨h5, h4⟩ := key _ _ _ _ (hw j) (hu' j) hj
  linarith [hτ i (mem_differing.2 h2) j (mem_differing.2 h4),
    lt_of_cylinderWeight_ne_zero h j (mem_differing.2 h5) i (mem_differing.2 h3)]

end Resolution

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {S : (Fin n → Fin (m + 2)) → FloerSlice}
  {B : Set (Fin n → Fin (m + 2))} {K : ∀ v : B, Wall F (S v).datum r} {t : M → ℝ} {g : ℝ × ℝ → ℝ}
  {f : ℝ × ℝ × ℝ → ℝ} {q : (Fin n → Fin (m + 2)) → M → ℝ} {L : Slab r} {c R R' : ℝ}
  {v u w v' u' : B} {V : ∀ s : B, TermSpace (S s).datum}
  {d : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n}

namespace Passage.HasCubeTerms

/-- The terms of two families are equal at a point if those of the links near this point are. -/
private theorem term_eq_term {p : Passage (K v) (K u)} {p' : Passage (K v') (K u')}
    {P : Family p.bundle (Times (changes v.1 u.1))}
    {P' : Family p'.bundle (Times (changes v'.1 u'.1))} (hP : p.HasCubeTerms R V d P)
    (hP' : p'.HasCubeTerms R V d P') {l l' A A'} (hA : p.bundle.IsConnection A)
    (hA' : p'.bundle.IsConnection A') {x : M} (hx : x ∈ p.part) (hx' : x ∈ p'.part)
    (hs : ∀ s : B, |(K s).place x| < r + 4 → u ≤ s → s ≤ v →
      cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1) ≠ 0 →
        u' ≤ s ∧ s ≤ v')
    (h : ∀ s : B, |(K s).place x| < r + 4 → u' ≤ s → s ≤ v' → u ≤ s ∧ s ≤ v ∧
      cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1) =
        cylinderWeight R (resolution v'.1) (resolution s.1) (resolution u'.1) (lastPieces l'.1) ∧
      vertexOnset R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1)
          (r + 33 / 8 + (K s).place x) (r + 33 / 8 - (K s).place x) =
        vertexOnset R (resolution v'.1) (resolution s.1) (resolution u'.1) (lastPieces l'.1)
          (r + 33 / 8 + (K s).place x) (r + 33 / 8 - (K s).place x) ∧
      pairSum d R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1)
          (r + 33 / 8 + (K s).place x) (r + 33 / 8 - (K s).place x) =
        pairSum d R (resolution v'.1) (resolution s.1) (resolution u'.1) (lastPieces l'.1)
          (r + 33 / 8 + (K s).place x) (r + 33 / 8 - (K s).place x) ∧
      p.wallSlice s A ((K s).place x) = p'.wallSlice s A' ((K s).place x)) :
    P.term l A ⟨x, hx⟩ = P'.term l' A' ⟨x, hx'⟩ := by
  by_cases h0 : ∃ s : B, |(K s).place x| < r + 4 ∧ u' ≤ s ∧ s ≤ v' ∧
    cylinderWeight R (resolution v'.1) (resolution s.1) (resolution u'.1) (lastPieces l'.1) ≠ 0
  · obtain ⟨s, h1, h2, h3, h4⟩ := h0
    obtain ⟨h5, h6, h7, h8, h9, h10⟩ := h s h1 h2 h3
    obtain ⟨⟨q, y⟩, hq, rfl⟩ : ∃ z ∈ (K s).map.source, (K s).map z = x :=
      ⟨_, (K s).map.map_target ((K s).mem_target_iff.2 h1),
        (K s).map.right_inv ((K s).mem_target_iff.2 h1)⟩
    rw [(K s).place_map hq] at h1 h8 h9 h10
    rw [hP.term_eq h5 h6 (h7.trans_ne h4) hA hx h1, hP'.term_eq h2 h3 h4 hA' hx' h1, h8, h9, h10]
  · push Not at h0
    rw [hP.term_eq_zero hA fun s hu hv hw => not_lt.1 fun h1 => ?_,
      hP'.term_eq_zero hA' fun s hu hv hw => not_lt.1 fun h1 => hw (h0 s h1 hu hv)]
    obtain ⟨h2, h3⟩ := hs s h1 hu hv hw
    exact hw ((h s h1 h2 h3).2.2.1.trans (h0 s h1 h2 h3))

/-- **The connections on the slices** near a wall on one side of `w`, where `φ` is the identity or
changes the sign. -/
private theorem wallSlice_eq {p : Passage (K v) (K u)} {p' : Passage (K v') (K u')} {s : B}
    {φ : ℝ → ℝ} (hr : 0 < r) (h₁ : u < w) (h₂ : w < v)
    (hs : s = v' ∨ s = u' ↔ s = w ∨ s = v ∨ s = u)
    (hsw : s ≠ w → Disjoint (K s).core (K w).core ∧
      ∀ {y}, y ∈ (K s).core → φ ((K w).place y) ≤ -(r + 4))
    (hp : ∀ {y}, y ∈ p'.part ↔ y ∈ p.part ∧ φ ((K w).place y) < r + 3) {G : p.frame.Stretch}
    (hG : ∀ y : p.part, G.toFun y = (K w).metric.toFun y) {j : p'.part → p.part}
    (hj : ∀ y : p'.part, φ ((K w).place y) < r → (j y : M) = y) {x : M}
    (hx : |(K s).place x| < r + 4) (hxw : φ ((K w).place x) < r) {A A'} (hA : ∀ y : p'.part,
      max c (placeTime r (φ ((K w).place y))) = max c (placeTime r (φ ((K w).place x))) →
        G.components A (j y) = A' y) :
    p.wallSlice s A ((K s).place x) = p'.wallSlice s A' ((K s).place x) := by
  funext y
  have h3 : ((K s).place x, y) ∈ (K s).map.source := by
    rw [(K s).source_eq]
    exact ⟨abs_lt.1 hx, mem_univ _⟩
  have h4 := (K s).target_subset ((K s).map.map_source h3)
  have h5 : φ ((K w).place ((K s).map ((K s).place x, y))) < r ∧
      placeTime r (φ ((K w).place ((K s).map ((K s).place x, y)))) =
        placeTime r (φ ((K w).place x)) := by
    by_cases hs : s = w
    · subst hs
      rw [(K s).place_map h3]
      exact ⟨hxw, rfl⟩
    · have h6 := (hsw hs).2 h4
      have h7 := (hsw hs).2 ((K s).target_subset ((K s).mem_target_iff.2 hx))
      rw [placeTime_of_le (by linarith), placeTime_of_le (by linarith)]
      exact ⟨by linarith, rfl⟩
  rw [wallSlice, wallSlice]
  by_cases h6 : (K s).map ((K s).place x, y) ∈ p.part
  · have h7 := hp.2 ⟨h6, h5.1.trans (by linarith)⟩
    have h8 := hA ⟨_, h7⟩ (by rw [h5.2])
    rw [show j ⟨_, h7⟩ = ⟨_, h6⟩ from Subtype.ext (hj _ h5.1)] at h8
    rw [dif_pos h6, dif_pos h7, ← h8]
    congr 1
    funext i
    simp only [hs, MetricFrame.Stretch.components, hG]
    by_cases h9 : s = w
    · subst h9
      simp [h₁.ne', h₂.ne, Matrix.one_apply]
    · simp [h9, (K w).metric_eq_one (disjoint_left.1 (hsw h9).1 h4), Matrix.one_apply]
  · rw [dif_neg h6, dif_neg fun h7 => h6 (hp.1 h7).1]

/-- **Families with these terms are joined.** -/
theorem isJoinedAlong (h : IsClockCube t g q K) (hf : L.IsNeckClock g f) (h₁ : u < w) (h₂ : w < v)
    {p : Passage (K v) (K u)} {p' : Passage (K v) (K w)} {p'' : Passage (K w) (K u)}
    (k : p.Neck p' p'') {P : Family p.bundle (Times (changes v.1 u.1))}
    {P' : Family p'.bundle (Times (changes v.1 w.1))}
    {P'' : Family p''.bundle (Times (changes w.1 u.1))}
    (hQ : ∀ l, p.HasClock t (cubeClock t f q v u l) (P.metric l))
    (hQ' : ∀ l, p'.HasClock t (cubeClock t f q v w l) (P'.metric l))
    (hQ'' : ∀ l, p''.HasClock t (cubeClock t f q w u l) (P''.metric l)) (hc : 0 ≤ c) (hcr : c < r)
    (hR : 1 ≤ R) (hd : ∀ s r, r < s → (d s r).IsFor R' s r) (hP : p.HasCubeTerms R V d P)
    (hP' : p'.HasCubeTerms R V d P') (hP'' : p''.HasCubeTerms R V d P'')
    {g₀ : Times (changes v.1 w.1) × Times (changes w.1 u.1) → ℝ}
    (hg : IsFace (changes v.1 w.1) (changes w.1 u.1) id (isCut_changes h₁ h₂).equiv g₀) :
    k.IsJoinedAlong L P P' P'' (isCut_changes h₁ h₂).equiv
      fun l => g₀ l + (2 * (r + 4) + 5 / 4) := by
  have hr := k.neck.pos
  have hd' : ∀ s r, r < s → (d s r).IsFor (max R R') s r := fun s r hs =>
    (hd s r hs).mono (le_max_right R R')
  refine h.isJoinedAlong hf h₁ h₂ k hQ hQ' hQ'' hc hcr hg (t₀ := max R R' + 1) fun l hl => ?_
  have hτ : ∀ i ∈ differing (resolution v.1) (resolution w.1),
      ∀ j ∈ differing (resolution w.1) (resolution u.1),
        lastPieces l.1 i + max R R' + 1 ≤ lastPieces l.1 j := fun i hi j hj =>
    (add_assoc _ _ _).trans_le (add_le_of_le_gap h₁.le h₂.le hl i hi j hj)
  have hτ' : ∀ i ∈ differing (resolution v.1) (resolution w.1),
      ∀ j ∈ differing (resolution w.1) (resolution u.1),
        lastPieces l.1 i + R + 1 ≤ lastPieces l.1 j := fun i hi j hj => by
    linarith [hτ i hi j hj, le_max_left R R']
  have hs {s : B} (hu : u ≤ s) (hv : s ≤ v) (hw : cylinderWeight R (resolution v.1)
      (resolution s.1) (resolution u.1) (lastPieces l.1) ≠ 0) : s ≤ w ∨ w ≤ s :=
    (le_or_le_of_cylinderWeight_ne_zero (by linarith) (resolution_mono h₂.le)
      (resolution_mono h₁.le) (resolution_mono hv) (resolution_mono hu)
      (fun i hi j hj => by linarith [hτ' i hi j hj]) hw).imp
        (resolution_le_iff (h.le_one s.2)).1 (resolution_le_iff (h.le_one w.2)).1
  have hsw {s : B} (hs : resolution s.1 = resolution w.1) : s = w :=
    le_antisymm ((resolution_le_iff (h.le_one s.2)).1 hs.le)
      ((resolution_le_iff (h.le_one w.2)).1 hs.ge)
  have h3 := resolution_mono h₁.le
  have h4 := resolution_mono h₂.le
  have h5 := le_max_left R R'
  refine ⟨fun {A A' x} hA hA' hx hAA' => ?_, fun {A A' x} hA hA' hx hAA' => ?_⟩
  · obtain ⟨hxp, hxw⟩ := k.mem_left_iff.1 x.2
    rw [← h.place_eq] at hx hAA'
    have h6 : (K w).place x < r := (placeTime_lt_iff hr hxw).1 (by linarith)
    obtain ⟨e, he⟩ := exists_lastPieces_part h₂.le l.1
    rw [show k.neck.left x = ⟨x, hxp⟩ from Subtype.ext (k.coe_left x ((k.mem_source_left x).2 h6))]
    refine term_eq_term hP hP' hA hA' hxp x.2 (fun s hx hu hv hw => ⟨?_, hv⟩) fun s hx hw hv => ?_
    · refine (hs hu hv hw).elim (fun hs => hs.eq_or_lt.elim (·.ge) fun hs => ?_) id
      linarith [(h.areApart hs).place_le (x := x) (by linarith), (abs_lt.1 hx).1]
    · have h7 := resolution_mono hv
      have h8 := resolution_mono hw
      have h9 (hs : resolution s.1 = resolution w.1) : 1 ≤ r + 33 / 8 - (K s).place x := by
        rw [hsw hs]
        linarith
      refine ⟨h₁.le.trans hw, hv,
        (cylinderWeight_eq_left h7 h8 h3 hτ').trans (cylinderWeight_congr h7 h8 he).symm,
        (vertexOnset_eq_left hR h5 h7 h8 h3 hτ h9).trans (vertexOnset_congr h7 h8 he).symm,
        (pairSum_eq_left hR h5 hd' h7 h8 h3 hτ h9).trans (pairSum_congr hd' h7 h8 he).symm, ?_⟩
      have h10 (hs : s ≠ w) := h.areApart (hw.lt_of_ne' hs)
      refine wallSlice_eq (φ := fun z => z) hr h₁ h₂ ?_ (fun hs => ⟨(h10 hs).disjoint_core,
        fun hy => ?_⟩) k.mem_left_iff k.metric_eq
          (fun y hy => k.coe_left y ((k.mem_source_left y).2 hy)) hx h6 hAA'
      · have h11 := (h₁.trans_le hw).ne'
        tauto
      · exact (one_mul _).symm.trans_le ((h10 hs).place_le_of_mem_core hy)
  · obtain ⟨hxp, hxw⟩ := k.mem_right_iff.1 x.2
    rw [← h.place_eq] at hx hAA'
    have h6 : -(K w).place x < r := (placeTime_lt_iff hr hxw).1 (by linarith)
    obtain ⟨e, he⟩ := exists_lastPieces_part h₁.le l.1
    rw [show k.neck.right x = ⟨x, hxp⟩ from
      Subtype.ext (k.coe_right x ((k.mem_source_right x).2 h6))]
    refine term_eq_term hP hP'' hA hA' hxp x.2 (fun s hx hu hv hw => ⟨hu, ?_⟩) fun s hx hu hw => ?_
    · refine (hs hu hv hw).elim id fun hs => hs.eq_or_lt.elim (·.ge) fun hs => ?_
      linarith [(h.areApart hs).le_place (x := x) (by linarith), (abs_lt.1 hx).2]
    · have h7 := resolution_mono hu
      have h8 := resolution_mono hw
      have h9 (hs : resolution s.1 = resolution w.1) : 1 ≤ r + 33 / 8 + (K s).place x := by
        rw [hsw hs]
        linarith
      refine ⟨hu, hw.trans h₂.le,
        (cylinderWeight_eq_right h4 h8 h7 hτ').trans (cylinderWeight_congr h8 h7 he).symm,
        (vertexOnset_eq_right hR h5 h4 h8 h7 hτ h9).trans (vertexOnset_congr h8 h7 he).symm,
        (pairSum_eq_right hR h5 hd' h4 h8 h7 hτ h9).trans (pairSum_congr hd' h8 h7 he).symm, ?_⟩
      have h10 (hs : s ≠ w) := h.areApart (hw.lt_of_ne hs)
      refine wallSlice_eq (φ := Neg.neg) hr h₁ h₂ ?_ (fun hs => ⟨(h10 hs).disjoint_core.symm,
        fun hy => ?_⟩) k.mem_right_iff k.metric_eq
          (fun y hy => k.coe_right y ((k.mem_source_right y).2 hy)) hx h6 hAA'
      · have h11 := (hw.trans_lt h₂).ne
        tauto
      · linarith [(h10 hs).le_place_of_mem_core hy]

end Passage.HasCubeTerms

end FurtherProofs.Orbifold
