/-
Simple curves of normal loops on cusps.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Lemmas.TuraevViro.GluedTetrahedra

/-!
# Simple curves of normal loops

A point of a truncation triangle that lies inside one side is glued to its neighbour and to no
other point.  So a loop that meets every triangle at most once has a simple curve, that through the
middles of the sides, and the chords of a simple curve that cross one triangle between the same
sides keep their order.

## Main results

* `TuraevViro.GluedTetrahedra.CuspLoop.exists_isRealization`: every loop runs through the middles
  of the sides.
* `TuraevViro.GluedTetrahedra.CuspLoop.isSimpleRealization_of_injective`: a loop meeting each
  triangle once is simple.
* `TuraevViro.GluedTetrahedra.CuspLoop.SimpleCurve.entry_succ`: how the crossing points pass from
  one triangle to the next.
* `TuraevViro.GluedTetrahedra.CuspLoop.SimpleCurve.entry_lt_iff`: parallel chords keep their order.
* `TuraevViro.GluedTetrahedra.CuspLoop.not_isSimpleRealization_twice`: twice the same loop is no
  simple curve.
* `TuraevViro.GluedTetrahedra.CuspLoop.SimpleCurve.exit_add_exit_lt`,
  `TuraevViro.GluedTetrahedra.CuspLoop.SimpleCurve.entry_add_entry_lt`: chords around two corners
  of one side stay apart.
-/

noncomputable section

open Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A point with no vanishing coordinate but at `c` is glued only to itself and to the
corresponding point of the neighbouring side. -/
theorem eq_or_eq_neighbour_of_mk_eq {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    {c : Fin 4} (hd : ∀ d, (p.2 : Fin 4 → ℝ) d = 0 → d = c)
    (h : Quot.mk (GlueStep T.side T.perm T.ideal) p = Quot.mk _ q) :
    (q.1 = p.1 ∧ (q.2 : Fin 4 → ℝ) = p.2) ∨
      (q.1 = (T.neighbourSide p.1 c).1 ∧
        (q.2 : Fin 4 → ℝ) = (p.2 : Fin 4 → ℝ) ∘ (T.gluingPerm p.1 c).symm) := by
  set t' := (T.neighbourSide p.1 c).1 with ht'
  set g := T.gluingPerm p.1 c with hg
  let S : (Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) → Prop := fun r =>
    (r.1 = p.1 ∧ (r.2 : Fin 4 → ℝ) = p.2) ∨
      (r.1 = t' ∧ (r.2 : Fin 4 → ℝ) = (p.2 : Fin 4 → ℝ) ∘ g.symm)
  refine (QuotInvariant.iff_of_mk_eq (S := S) ?_ h).1 (.inl ⟨rfl, rfl⟩)
  rintro r r' ⟨f, h1, h2, h3, h4⟩
  have hn := T.neighbourSide_side_false f
  have hn' := T.neighbourSide_side_true f
  have hp := T.gluingPerm_side_false f
  have hp' := T.gluingPerm_side_true f
  constructor
  · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
    · have ec : (T.side (f, false)).2 = c := hd _ (by rw [← e2]; exact h2)
      rw [← h1, e1, ec] at hn hp
      exact .inr ⟨by rw [h3, ← hn], by rw [h4, e2, ← hp]⟩
    · rw [e2] at h2
      have ec : (T.side (f, false)).2 = (T.neighbourSide p.1 c).2 := by
        have := hd _ h2
        rw [Equiv.symm_apply_eq, hg, T.gluingPerm_apply_self] at this
        exact this
      have es : T.side (f, false) = T.neighbourSide p.1 c :=
        Prod.ext (h1.symm.trans e1) ec
      have e : T.side (f, true) = (p.1, c) := by
        rw [← hn, es, T.neighbourSide_neighbourSide]
      refine .inl ⟨by rw [h3, e], ?_⟩
      have ep : T.perm f = g.symm := by rw [← hp, es, T.gluingPerm_neighbourSide]
      rw [h4, e2, ep, Function.comp_assoc, Equiv.symm_symm, Equiv.symm_comp_self, Function.comp_id]
  · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
    · have h0 : (r'.2 : Fin 4 → ℝ) (T.side (f, true)).2 = 0 := by
        rw [h4, ← T.perm_apex f]; simpa using h2
      have ec : (T.side (f, true)).2 = c := hd _ (by rw [← e2]; exact h0)
      rw [← h3, e1, ec] at hn' hp'
      refine .inr ⟨by rw [h1, ← hn'], ?_⟩
      rw [← e2, h4, ← hg] at *
      rw [hp', Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    · have h0 : (r'.2 : Fin 4 → ℝ) (T.side (f, true)).2 = 0 := by
        rw [h4, ← T.perm_apex f]; simpa using h2
      rw [e2] at h0
      have ec : (T.side (f, true)).2 = (T.neighbourSide p.1 c).2 := by
        have := hd _ h0
        rw [Equiv.symm_apply_eq, hg, T.gluingPerm_apply_self] at this
        exact this
      have es : T.side (f, true) = T.neighbourSide p.1 c := Prod.ext (h3.symm.trans e1) ec
      have e : T.side (f, false) = (p.1, c) := by
        rw [← hn', es, T.neighbourSide_neighbourSide]
      refine .inl ⟨by rw [h1, e], ?_⟩
      have ep : (T.perm f).symm = g.symm := by rw [← hp', es, T.gluingPerm_neighbourSide]
      rw [ep, e2] at h4
      calc (r.2 : Fin 4 → ℝ) = ((r.2 : Fin 4 → ℝ) ∘ g.symm) ∘ g := by
            rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
        _ = ((p.2 : Fin 4 → ℝ) ∘ g.symm) ∘ g := by rw [← h4]
        _ = p.2 := by rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

namespace CuspLoop

/-- Two glued triangles have the middles of their glued sides in common. -/
theorem segmentPoint_zero_eq (π π' g : Equiv.Perm (Fin 4)) (h2 : π' 2 = g (π 3))
    (h0 : π' 0 = g (π 0)) :
    segmentPoint π' 0 = segmentPoint π 1 ∘ g.symm := by
  have h : ∀ π π' g : Equiv.Perm (Fin 4), π' 2 = g (π 3) → π' 0 = g (π 0) → ∀ c,
      (![0, 1, 2, 1] : Fin 4 → Fin 3) (π'.symm c) =
        (![0, 1, 1, 2] : Fin 4 → Fin 3) (π.symm (g.symm c)) := by
    intro π π' g h2 h0 c
    have e : ∀ i, π'.symm (g (π i)) = (g.trans π'.symm) (π i) := fun i => rfl
    have : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 3 = 2 → ∀ i,
        (![0, 1, 2, 1] : Fin 4 → Fin 3) (σ i) = (![0, 1, 1, 2] : Fin 4 → Fin 3) i := by
      decide
    simpa using this ((π.trans g).trans π'.symm)
      (by simp [← h0]) (by simp [← h2]) (π.symm (g.symm c))
  funext c
  have hc := h π π' g h2 h0 c
  simp only [segmentPoint, Function.comp_apply]
  generalize π'.symm c = i at hc ⊢
  generalize π.symm (g.symm c) = j at hc ⊢
  fin_cases i <;> fin_cases j <;> simp_all

/-- The end of each segment of a loop is glued to the beginning of the next one. -/
theorem mk_segmentPoint_one (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    (Quot.mk (TuraevViro.GlueStep T.side T.perm T.ideal) ⟨(L.step i).1,
        ⟨segmentPoint (L.step i).2 1, segmentPoint_mem _ _ _⟩⟩) =
      Quot.mk (TuraevViro.GlueStep T.side T.perm T.ideal) ⟨(L.step (i + 1)).1,
        ⟨segmentPoint (L.step (i + 1)).2 0, segmentPoint_mem _ _ _⟩⟩ := by
  have ht := L.tet_step_succ i
  have hv := L.vertex_step_succ i
  simp only [neighbourSide, gluingPerm] at ht hv
  generalize hp : T.side.symm ((L.step i).1, (L.step i).2 3) = p at ht hv
  obtain ⟨f, s⟩ := p
  have hside : T.side (f, s) = ((L.step i).1, (L.step i).2 3) := by
    rw [← hp, Equiv.apply_symm_apply]
  have ha := T.perm_apex f
  cases s with
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, if_false] at ht hv
    rw [hside, ← ht] at ha
    exact Quot.sound ⟨f, by rw [hside], by rw [hside]; simp [segmentPoint],
      by rw [← ht], segmentPoint_zero_eq _ _ _ ha.symm hv⟩
  | true =>
    simp only [Bool.not_true, if_true] at ht hv
    rw [hside, ← ht] at ha
    refine (Quot.sound ⟨f, by rw [← ht], by rw [← ht]; simp [segmentPoint],
      by rw [hside], ?_⟩).symm
    have h2 : (L.step (i + 1)).2 2 = (T.perm f).symm ((L.step i).2 3) :=
      (Equiv.eq_symm_apply _).2 ha
    funext c
    simp [segmentPoint_zero_eq _ _ _ h2 hv]

/-- Every loop has a realization: its segments close up to a closed path. -/
theorem exists_isRealization (L : T.CuspLoop) :
    ∃ (x : M) (γ : Path x x), L.IsRealization γ := by
  let seg : Fin (L.n + 1) → C(unitInterval, M) := fun i =>
    ⟨fun s => T.homeo (Quot.mk _ ⟨(L.step i).1, ⟨segmentPoint (L.step i).2 s,
        segmentPoint_mem _ _ _⟩⟩), by
      refine T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
        (Continuous.subtype_mk ?_ _)))
      refine continuous_pi fun c => ?_
      simp only [segmentPoint, Function.comp_apply]
      generalize ((L.step i).2.symm c) = j
      fin_cases j <;> simp <;> fun_prop⟩
  have glue : ∀ i, seg i 1 = seg (i + 1) 0 := fun i =>
    congrArg T.homeo (mk_segmentPoint_one L i)
  have hn : (0 : ℝ) < L.n + 1 := by positivity
  have hfin : ∀ t : unitInterval, min ⌊(t : ℝ) * (L.n + 1)⌋₊ L.n < L.n + 1 := fun t => by omega
  let loc : Fin (L.n + 1) → unitInterval → M := fun i t =>
    seg i (Set.projIcc 0 1 zero_le_one ((t : ℝ) * (L.n + 1) - (i : ℕ)))
  let g : unitInterval → M := fun t => loc ⟨_, hfin t⟩ t
  have hg : ∀ (i : Fin (L.n + 1)) (t : unitInterval), (i : ℕ) ≤ (t : ℝ) * (L.n + 1) →
      (t : ℝ) * (L.n + 1) ≤ (i : ℕ) + 1 → g t = loc i t := by
    intro i t h1 h2
    obtain h2 | h2 := h2.lt_or_eq
    · have : min ⌊(t : ℝ) * (L.n + 1)⌋₊ L.n = (i : ℕ) := by
        rw [(Nat.floor_eq_iff (mul_nonneg t.2.1 hn.le)).2 ⟨h1, h2⟩]
        omega
      simp only [g, show (⟨_, hfin t⟩ : Fin (L.n + 1)) = i from Fin.ext this]
    · have hf : ⌊(t : ℝ) * (L.n + 1)⌋₊ = (i : ℕ) + 1 := by
        rw [h2]; exact_mod_cast Nat.floor_natCast _
      by_cases hi : (i : ℕ) = L.n
      · have : min ⌊(t : ℝ) * (L.n + 1)⌋₊ L.n = (i : ℕ) := by omega
        simp only [g, show (⟨_, hfin t⟩ : Fin (L.n + 1)) = i from Fin.ext this]
      · have hv : ((i + 1 : Fin (L.n + 1)) : ℕ) = (i : ℕ) + 1 := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (a := 1) (by omega),
            Nat.mod_eq_of_lt (by omega)]
        have : (⟨_, hfin t⟩ : Fin (L.n + 1)) = i + 1 := Fin.ext (by rw [hv]; simp only; omega)
        rw [show g t = loc (i + 1) t from congrArg (fun j => loc j t) this]
        simp only [loc, h2, hv]
        push_cast
        rw [sub_self, add_sub_cancel_left, Set.projIcc_left, Set.projIcc_right]
        exact (glue i).symm
  have hc : Continuous g := by
    refine (locallyFinite_of_finite fun i : Fin (L.n + 1) =>
      {t : unitInterval | ((i : ℕ) : ℝ) ≤ (t : ℝ) * (L.n + 1) ∧
        (t : ℝ) * (L.n + 1) ≤ (i : ℕ) + 1}).continuous ?_ (fun i => ?_) fun i => ?_
    · refine Set.iUnion_eq_univ_iff.2 fun t => ⟨⟨_, hfin t⟩, ?_, ?_⟩
      · exact le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le (mul_nonneg t.2.1 hn.le))
      · simp only [Nat.cast_min]
        rcases le_total (⌊(t : ℝ) * (L.n + 1)⌋₊ : ℝ) L.n with h | h
        · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
        · rw [min_eq_right h]; nlinarith [t.2.2]
    · have hl : Continuous fun t : unitInterval => (t : ℝ) * (L.n + 1) :=
        continuous_subtype_val.mul continuous_const
      exact (isClosed_le continuous_const hl).inter (isClosed_le hl continuous_const)
    · refine (Continuous.continuousOn ?_).congr fun t ht => hg i t ht.1 ht.2
      exact (seg i).continuous.comp (continuous_projIcc.comp (by fun_prop))
  have h0 : g 0 = seg 0 0 := by
    rw [hg 0 0 (by simp) (by simp)]
    simp [loc]
  have h1 : g 1 = seg 0 0 := by
    rw [hg (Fin.last L.n) 1 (by simp) (by simp)]
    have : Fin.last L.n + 1 = 0 := Fin.ext (by simp)
    simpa [loc, this] using glue (Fin.last L.n)
  refine ⟨seg 0 0, ⟨⟨g, hc⟩, h0, h1⟩, fun i s => ?_⟩
  have hi : ((i : ℕ) : ℝ) + 1 ≤ L.n + 1 := by exact_mod_cast i.is_lt
  have hmem : ((i : ℕ) + (s : ℝ)) / (L.n + 1) ∈ unitInterval :=
    ⟨by have := s.2.1; positivity, by rw [div_le_one hn]; linarith [s.2.2]⟩
  rw [Path.extend_apply _ hmem]
  show g _ = seg i s
  rw [hg i _ (by simp [hn.ne', s.2.1]) (by simp [hn.ne', s.2.2])]
  simp [loc, hn.ne']

/-- The middle of a side. -/
def half : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Through the middles of the sides the chord is the segment of the step. -/
theorem chordPoint_half (π : Perm (Fin 4)) (s : unitInterval) :
    chordPoint π half half s = segmentPoint π s := by
  funext c
  simp only [chordPoint, segmentPoint, half, Function.comp_apply]
  generalize π.symm c = i
  fin_cases i <;> simp <;> ring

/-- The coordinate `2 / 3` tells the vertex of the triangle, and the only coordinate that can
vanish at a time `s < 1` is that of the entered side, at `s = 0`. -/
theorem chordPoint_apply (π : Perm (Fin 4)) (a b : Set.Ioo (0 : ℝ) 1) (s : unitInterval)
    (c : Fin 4) :
    (chordPoint π a b s c = 2 / 3 ↔ c = π 0) ∧
      ((s : ℝ) < 1 → (chordPoint π a b s c = 0 ↔ c = π 2 ∧ (s : ℝ) = 0)) := by
  obtain ⟨s, h0, h1⟩ := s
  obtain ⟨a, ha, ha'⟩ := a
  obtain ⟨b, hb, hb'⟩ := b
  obtain ⟨i, rfl⟩ := π.surjective c
  have x0 : s * b ≤ s ∧ 0 ≤ s * b := ⟨by nlinarith, by nlinarith⟩
  have y0 : (1 - s) * a ≤ 1 - s ∧ 0 ≤ (1 - s) * a := ⟨by nlinarith, by nlinarith⟩
  have m1 : 0 < 1 - (1 - s) * a - s * b := by
    rcases h1.eq_or_lt with rfl | hs
    · linarith
    · have : (1 - s) * a < 1 - s := mul_lt_of_lt_one_right (by linarith) ha'
      linarith
  have h2 : s < 1 → 0 < (1 - s) * a := fun hs => mul_pos (by linarith) ha
  fin_cases i
  · simp [chordPoint, π.injective.eq_iff]
  · simp [chordPoint, π.injective.eq_iff]
    exact ⟨fun h => by linarith, fun _ h => by linarith⟩
  · simp [chordPoint, π.injective.eq_iff]
    exact ⟨fun h => by linarith, fun _ h => absurd h hb.ne'⟩
  · simp [chordPoint, π.injective.eq_iff]
    exact ⟨fun h => by linarith, fun hs => ⟨fun h => by linarith, ha.ne'⟩⟩

variable {L : T.CuspLoop}

/-- The time at the parameter `s` of the step `i`. -/
def time (i : Fin (L.n + 1)) (s : unitInterval) : unitInterval :=
  ⟨((i : ℕ) + (s : ℝ)) / (L.n + 1), by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ L.n + 1 := by exact_mod_cast i.is_lt
    have hn : (0 : ℝ) < L.n + 1 := by positivity
    exact ⟨by have := s.2.1; positivity, by rw [div_le_one hn]; linarith [s.2.2]⟩⟩

/-- The time before the end of a step is before the end of the path. -/
theorem time_lt_one {i : Fin (L.n + 1)} {s : unitInterval} (hs : (s : ℝ) < 1) :
    (time i s : ℝ) < 1 := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ L.n + 1 := by exact_mod_cast i.is_lt
  simp only [time]
  rw [div_lt_one (by positivity)]
  linarith

/-- Times before the ends of steps determine step and parameter. -/
theorem time_inj {i j : Fin (L.n + 1)} {s s' : unitInterval} (hs : (s : ℝ) < 1) (hs' : (s' : ℝ) < 1)
    (h : time i s = time j s') : i = j ∧ s = s' := by
  have e : ((i : ℕ) : ℝ) + (s : ℝ) = (j : ℕ) + (s' : ℝ) := by
    have := congrArg Subtype.val h
    simp only [time] at this
    field_simp at this
    exact this
  have hij : i = j := by
    refine Fin.ext (le_antisymm ?_ ?_)
    · have : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith [s.2.1]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    · have : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith [s'.2.1]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  subst hij
  exact ⟨rfl, Subtype.ext (by linarith)⟩

/-- Every time before the end lies before the end of some step. -/
theorem exists_time (L : T.CuspLoop) {t : unitInterval} (ht : (t : ℝ) < 1) :
    ∃ (i : Fin (L.n + 1)) (s : unitInterval), (s : ℝ) < 1 ∧ time i s = t := by
  have hn : (0 : ℝ) < L.n + 1 := by positivity
  have h0 : 0 ≤ (t : ℝ) * (L.n + 1) := mul_nonneg t.2.1 hn.le
  have hm : ⌊(t : ℝ) * (L.n + 1)⌋₊ < L.n + 1 := (Nat.floor_lt h0).2 (by push_cast; nlinarith)
  refine ⟨⟨_, hm⟩, ⟨(t : ℝ) * (L.n + 1) - ⌊(t : ℝ) * (L.n + 1)⌋₊,
    sub_nonneg.2 (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one ((t : ℝ) * (L.n + 1))]⟩,
    by dsimp only; linarith [Nat.lt_floor_add_one ((t : ℝ) * (L.n + 1))], Subtype.ext ?_⟩
  simp only [time]
  field_simp
  ring

/-- Every time lies in some step. -/
theorem exists_time_eq (L : T.CuspLoop) (t : unitInterval) :
    ∃ (i : Fin (L.n + 1)) (s : unitInterval), time i s = t := by
  rcases t.2.2.lt_or_eq with ht | ht
  · obtain ⟨i, s, -, h⟩ := exists_time L ht
    exact ⟨i, s, h⟩
  · have hn : (L.n : ℝ) + 1 ≠ 0 := by positivity
    exact ⟨Fin.last L.n, 1, Subtype.ext (by simp [time, hn, ht])⟩

/-- Crossing a side brings the vertex and the side to the next step. -/
theorem gluingPerm_step_three (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 3) = (L.step (i + 1)).2 2 := by
  rw [T.gluingPerm_apply_self, ← L.tet_step_succ i]

/-- A loop that meets each truncation triangle at most once has a simple curve: every curve
through the middles of the sides. -/
theorem isSimpleRealization_of_injective
    (hinj : Function.Injective fun i => ((L.step i).1, (L.step i).2 0)) {x : M} {γ : Path x x}
    (h : L.IsRealization γ) : L.IsSimpleRealization γ := by
  have hγ : ∀ i s, γ (time i s) = T.homeo (Quot.mk _ ⟨(L.step i).1,
      ⟨segmentPoint (L.step i).2 s, segmentPoint_mem _ _ _⟩⟩) := fun i s => by
    rw [← Path.extend_apply γ (time i s).2]
    exact h i s
  refine ⟨fun t ht t' ht' e => ?_, fun _ => half, fun _ => half, fun i s => ?_⟩
  · obtain ⟨i, s, hs, rfl⟩ := exists_time L ht
    obtain ⟨j, s', hs', rfl⟩ := exists_time L ht'
    rw [hγ, hγ] at e
    have e := T.homeo.injective e
    have tri : ∀ {i j : Fin (L.n + 1)} {s s' : unitInterval}, (L.step j).1 = (L.step i).1 →
        segmentPoint (L.step j).2 s' = segmentPoint (L.step i).2 s → j = i := by
      intro i j s s' e1 e2
      refine hinj (Prod.ext e1 ?_)
      refine ((chordPoint_apply _ half half s _).1.1 ?_)
      rw [chordPoint_half, ← e2, ← chordPoint_half]
      exact (chordPoint_apply _ half half s' _).1.2 rfl
    have par : ∀ {i : Fin (L.n + 1)} {s s' : unitInterval},
        segmentPoint (L.step i).2 s' = segmentPoint (L.step i).2 s → s' = s := by
      intro i s s' e2
      have := congrFun e2 ((L.step i).2 2)
      simp [segmentPoint] at this
      exact Subtype.ext this
    suffices j = i ∧ s' = s by rw [this.1, this.2]
    by_cases h0 : (s : ℝ) = 0
    · rcases eq_or_eq_neighbour_of_mk_eq (c := (L.step i).2 2)
          (fun d hd => by
            rw [show ((⟨(L.step i).1, ⟨segmentPoint (L.step i).2 s, segmentPoint_mem _ _ _⟩⟩ :
              Σ t : T.Tet, truncatedTetrahedron (T.ideal t)).2 : Fin 4 → ℝ) =
              segmentPoint (L.step i).2 s from rfl, ← chordPoint_half] at hd
            exact (((chordPoint_apply _ half half s d).2 hs).1 hd).1) e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · obtain rfl := tri e1 e2
        exact ⟨rfl, par e2⟩
      · dsimp only at e1 e2
        set k := i - 1 with hk
        have hi : i = k + 1 := by simp [hk]
        have hn := L.tet_step_succ k
        rw [← hi] at hn
        have hg : T.gluingPerm (L.step i).1 ((L.step i).2 2) =
            (T.gluingPerm (L.step k).1 ((L.step k).2 3)).symm :=
          (congrArg (fun p : T.Tet × Fin 4 => T.gluingPerm p.1 p.2) hn).trans
            (T.gluingPerm_neighbourSide _ _)
        have ht : (T.neighbourSide (L.step i).1 ((L.step i).2 2)) =
            ((L.step k).1, (L.step k).2 3) :=
          (congrArg (fun p : T.Tet × Fin 4 => T.neighbourSide p.1 p.2) hn).trans
            (T.neighbourSide_neighbourSide _ _)
        rw [ht] at e1
        rw [hg, Equiv.symm_symm] at e2
        have h3 : segmentPoint (L.step j).2 s' ((L.step k).2 3) = 0 := by
          rw [e2, Function.comp_apply, L.gluingPerm_step_three k, ← hi]
          simp [segmentPoint, h0]
        have h4 : segmentPoint (L.step j).2 s' ((L.step k).2 0) = 2 / 3 := by
          rw [e2, Function.comp_apply, ← L.vertex_step_succ k, ← hi]
          simp [segmentPoint]
        have hjk : j = k := by
          refine hinj (Prod.ext e1 ?_)
          rw [← chordPoint_half] at h4
          exact ((chordPoint_apply _ half half s' _).1.1 h4).symm
        rw [← chordPoint_half, ← hjk] at h3
        have := (((chordPoint_apply _ half half s' _).2 hs').1 h3).1
        exact absurd ((L.step j).2.injective this) (by decide)
    · have hp : ∀ d, segmentPoint (L.step i).2 s d ≠ 0 := fun d hd => by
        rw [← chordPoint_half] at hd
        exact h0 (((chordPoint_apply _ half half s d).2 hs).1 hd).2
      have e' := (QuotInvariant.mk_eq_mk_iff_of_isolated
        (fun _ ⟨_, _, h2, _, _⟩ => hp _ h2) (fun r ⟨f, _, h2, _, h4⟩ => hp (T.side (f, true)).2 (by
          have := congrFun h4 (T.side (f, true)).2
          dsimp only at this
          rw [this, ← T.perm_apex f]
          simpa using h2))).1 e
      have e1 : (L.step j).1 = (L.step i).1 := (congrArg Sigma.fst e').symm
      have e2 : segmentPoint (L.step j).2 s' = segmentPoint (L.step i).2 s :=
        (congrArg (fun p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) =>
          (p.2 : Fin 4 → ℝ)) e').symm
      obtain rfl := tri e1 e2
      exact ⟨rfl, par e2⟩
  · refine ((Path.extend_apply γ (time i s).2).trans (hγ i s)).trans (congrArg T.homeo
        (congrArg (Quot.mk _) ?_))
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (chordPoint_half _ s).symm))

/-- A simple curve of a loop with the points at which it crosses the sides. -/
structure SimpleCurve (L : T.CuspLoop) where
  /-- The base point. -/
  base : M
  /-- The curve. -/
  path : Path base base
  /-- Where each step enters its triangle. -/
  entry : Fin (L.n + 1) → Set.Ioo (0 : ℝ) 1
  /-- Where each step leaves its triangle. -/
  exit : Fin (L.n + 1) → Set.Ioo (0 : ℝ) 1
  /-- It does not meet itself. -/
  injOn : Set.InjOn path {s | (s : ℝ) < 1}
  /-- It runs along the chords. -/
  apply_time : ∀ i s, path (time i s) = T.homeo (Quot.mk _ ⟨(L.step i).1,
    ⟨chordPoint (L.step i).2 (entry i) (exit i) s, chordPoint_mem _ _ _ s _⟩⟩)

/-- A simple realisation is a simple curve of the loop. -/
theorem IsSimpleRealization.nonempty_simpleCurve {x : M} {γ : Path x x}
    (h : L.IsSimpleRealization γ) : Nonempty L.SimpleCurve := by
  obtain ⟨hinj, a, b, hab⟩ := h
  exact ⟨⟨x, γ, a, b, hinj, fun i s => (Path.extend_apply γ (time i s).2).symm.trans (hab i s)⟩⟩

namespace SimpleCurve

variable (C : L.SimpleCurve)

/-- The point of the glued space at the parameter `s` of the step `i`. -/
def point (i : Fin (L.n + 1)) (s : unitInterval) : GluedSpace T.side T.perm T.ideal :=
  Quot.mk _ ⟨(L.step i).1,
    ⟨chordPoint (L.step i).2 (C.entry i) (C.exit i) s, chordPoint_mem _ _ _ s _⟩⟩

/-- Distinct steps and parameters before their ends give distinct points. -/
theorem point_inj {i j : Fin (L.n + 1)} {s s' : unitInterval} (hs : (s : ℝ) < 1)
    (hs' : (s' : ℝ) < 1) (h : C.point i s = C.point j s') : i = j ∧ s = s' := by
  refine time_inj hs hs' (C.injOn (time_lt_one hs) (time_lt_one hs') ?_)
  rw [C.apply_time, C.apply_time]
  exact congrArg T.homeo h

/-- Equal coordinates of two chords in one tetrahedron give equal points. -/
theorem point_eq {i j : Fin (L.n + 1)} (h : (L.step i).1 = (L.step j).1) {s s' : unitInterval}
    (e : chordPoint (L.step i).2 (C.entry i) (C.exit i) s =
      chordPoint (L.step j).2 (C.entry j) (C.exit j) s') : C.point i s = C.point j s' := by
  have key : ∀ {t t' : T.Tet}, t = t' → ∀ {v v' : Fin 4 → ℝ}
      (hv : v ∈ truncatedTetrahedron (T.ideal t)) (hv' : v' ∈ truncatedTetrahedron (T.ideal t')),
      v = v' → (⟨t, ⟨v, hv⟩⟩ : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) = ⟨t', ⟨v', hv'⟩⟩ :=
          by
    rintro t t' rfl v v' hv hv' rfl
    rfl
  exact congrArg (Quot.mk _) (key h _ _ e)

/-- Each step begins where the one before ends. -/
theorem point_one (i : Fin (L.n + 1)) : C.point i 1 = C.point (i + 1) 0 := by
  refine T.homeo.injective (Eq.trans (C.apply_time i 1).symm (Eq.trans ?_ (C.apply_time (i + 1) 0)))
  rcases Nat.lt_or_ge ((i : ℕ) + 1) (L.n + 1) with hi | hi
  · refine congrArg C.path (Subtype.ext ?_)
    have : ((i + 1 : Fin (L.n + 1)) : ℕ) = i + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt hi]
    simp [time, this]
  · obtain rfl : i = Fin.last L.n := Fin.ext (by have := i.is_lt; simp; omega)
    have h0 : Fin.last L.n + 1 = 0 := Fin.ext (by simp)
    have hn : (L.n : ℝ) + 1 ≠ 0 := by positivity
    rw [h0, show time (L := L) (Fin.last L.n) 1 = 1 from Subtype.ext (by simp [time, hn]),
      show time (L := L) 0 0 = 0 from Subtype.ext (by simp [time]), C.path.target, C.path.source]

/-- The crossing point, seen from the two triangles of its side: it is measured from the same
corner exactly when the gluing carries the corner to the next one. -/
theorem entry_succ (i : Fin (L.n + 1)) :
    (C.entry (i + 1) : ℝ) =
      if T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) = (L.step (i + 1)).2 1
        then (C.exit i : ℝ) else 1 - C.exit i := by
  set π := (L.step i).2
  set π' := (L.step (i + 1)).2
  set g := T.gluingPerm (L.step i).1 (π 3)
  have hb := (C.exit i).2
  have hd : ∀ d, chordPoint π (C.entry i) (C.exit i) 1 d = 0 → d = π 3 := by
    intro d hd
    obtain ⟨k, rfl⟩ := π.surjective d
    fin_cases k <;> simp [chordPoint] at hd ⊢ <;> linarith [hb.1, hb.2]
  rcases eq_or_eq_neighbour_of_mk_eq hd (C.point_one i) with ⟨e1, e2⟩ | ⟨-, e2⟩
  · dsimp only at e1 e2
    have hne := T.neighbourSide_ne (L.step i).1 (π 3)
    rw [← L.tet_step_succ i] at hne
    refine absurd (Prod.ext e1 ?_ :
      ((L.step (i + 1)).1, π' 2) = ((L.step i).1, π 3)) hne
    refine hd (π' 2) ?_
    rw [← congrFun e2 (π' 2)]
    simp [chordPoint, π']
  · dsimp only at e2
    have key := congrFun e2 (π' 3)
    obtain ⟨k, hk⟩ : ∃ k, g (π k) = π' 3 := ⟨π.symm (g.symm (π' 3)), by simp⟩
    have h0 : g (π 0) = π' 0 := (L.vertex_step_succ i).symm
    have h3 : g (π 3) = π' 2 := L.gluingPerm_step_three i
    have hk' : π.symm (g.symm (π' 3)) = k := by simp [← hk]
    simp only [chordPoint, Function.comp_apply] at key
    rw [show (L.step i).2 = π from rfl, hk'] at key
    have hk1 : g (π 1) = π' 1 ↔ k = 2 := by
      constructor
      · intro h1
        fin_cases k <;> simp_all [π'.injective.eq_iff]
      · rintro rfl
        obtain ⟨l, hl⟩ := π'.surjective (g (π 1))
        fin_cases l <;> first
          | exact hl.symm
          | (exfalso; simp_all [g.injective.eq_iff, π.injective.eq_iff])
    fin_cases k
    · simp_all [π'.injective.eq_iff]
    · simp [π'] at key
      rw [if_neg (fun h => by simpa using hk1.1 h)]
      linarith
    · simp [π'] at key
      rw [if_pos (hk1.2 rfl)]
      linarith
    · simp_all [π'.injective.eq_iff]

/-- Distinct steps in one triangle between the same sides do not cross: they are in the same
order on both sides. -/
theorem entry_lt_iff {i j : Fin (L.n + 1)} (hij : i ≠ j) (h : L.step i = L.step j) :
    ((C.entry i : ℝ) < C.entry j ↔ (C.exit i : ℝ) < C.exit j) ∧
      (C.entry i : ℝ) ≠ C.entry j := by
  have pt : ∀ {i j : Fin (L.n + 1)}, L.step i = L.step j → ∀ s s' : unitInterval,
      chordPoint (L.step i).2 (C.entry i) (C.exit i) s =
        chordPoint (L.step j).2 (C.entry j) (C.exit j) s' → C.point i s = C.point j s' :=
    fun h _ _ => C.point_eq (congrArg Prod.fst h)
  have hne : ∀ {i j : Fin (L.n + 1)}, i ≠ j → L.step i = L.step j →
      (C.exit i : ℝ) ≠ C.exit j := by
    intro i j hij h e
    refine hij (add_right_cancel (C.point_inj (i := i + 1) (j := j + 1) (s := 0) (s' := 0)
      (by simp) (by simp) ?_).1)
    rw [← C.point_one, ← C.point_one]
    exact pt h 1 1 (funext fun c => by simp [chordPoint, h, e])
  have hne' : ∀ {i j : Fin (L.n + 1)}, i ≠ j → L.step i = L.step j →
      (C.entry i : ℝ) ≠ C.entry j := by
    intro i j hij h e
    exact hij (C.point_inj (by simp) (by simp)
      (pt h 0 0 (funext fun c => by simp [chordPoint, h, e]))).1
  refine ⟨?_, hne' hij h⟩
  suffices key : ∀ {i j : Fin (L.n + 1)}, i ≠ j → L.step i = L.step j →
      (C.entry i : ℝ) < C.entry j → (C.exit i : ℝ) < C.exit j by
    refine ⟨key hij h, fun hb => ?_⟩
    rcases (hne' hij h).lt_or_gt with ha | ha
    · exact ha
    · exact absurd (key hij.symm h.symm ha) (by linarith)
  intro i j hij h ha
  by_contra hb
  have hb := lt_of_le_of_ne (not_lt.1 hb) (hne hij h).symm
  set a : ℝ := (C.entry i : ℝ) with hadef
  set b : ℝ := (C.exit i : ℝ) with hbdef
  set a' : ℝ := (C.entry j : ℝ) with hadef'
  set b' : ℝ := (C.exit j : ℝ) with hbdef'
  have p1 : 0 < a := (C.entry i).2.1
  have p2 : 0 < b' := (C.exit j).2.1
  set D := b * a' - a * b' with hD
  have hDpos : 0 < D := by nlinarith
  have hs : (a' - a) * b' / D ∈ unitInterval ∧ (a' - a) * b' / D < 1 ∧
      (a' - a) * b / D ∈ unitInterval ∧ (a' - a) * b / D < 1 := by
    have x1 : (a' - a) * b' / D < 1 := by rw [div_lt_one hDpos]; nlinarith
    have x2 : (a' - a) * b / D < 1 := by rw [div_lt_one hDpos]; nlinarith
    exact ⟨⟨div_nonneg (by nlinarith) hDpos.le, x1.le⟩, x1,
      ⟨div_nonneg (by nlinarith) hDpos.le, x2.le⟩, x2⟩
  refine hij (C.point_inj (s := ⟨_, hs.1⟩) (s' := ⟨_, hs.2.2.1⟩) hs.2.1 hs.2.2.2
    (pt h _ _ (funext fun c => ?_))).1
  simp only [chordPoint, h, Function.comp_apply, ← hadef, ← hbdef, ← hadef', ← hbdef']
  generalize (L.step j).2.symm c = k
  fin_cases k <;> simp <;> field_simp <;> rw [hD] <;> ring

/-- Two chords around different corners of one triangle that share the side through which they
leave it do not cross: the points on that side, measured from the two corners, add to less than
one. -/
theorem exit_add_exit_lt {i j : Fin (L.n + 1)} (ht : (L.step j).1 = (L.step i).1)
    (h : (L.step j).2 = (L.step i).2 * swap 1 2) : (C.exit i : ℝ) + C.exit j < 1 := by
  have hij : i ≠ j := by
    rintro rfl
    have := congrArg (fun σ : Perm (Fin 4) => σ 1) h
    simp [Perm.mul_apply] at this
  set π := (L.step i).2 with hπ
  set a : ℝ := (C.entry i : ℝ) with hadef
  set b : ℝ := (C.exit i : ℝ) with hbdef
  set a' : ℝ := (C.entry j : ℝ) with hadef'
  set b' : ℝ := (C.exit j : ℝ) with hbdef'
  obtain ⟨pa, qa⟩ := (C.entry i).2
  obtain ⟨pb, qb⟩ := (C.exit i).2
  obtain ⟨pa', qa'⟩ := (C.entry j).2
  obtain ⟨pb', qb'⟩ := (C.exit j).2
  simp only [← hadef, ← hbdef, ← hadef', ← hbdef'] at pa qa pb qb pa' qa' pb' qb'
  have coord : ∀ s s' : unitInterval, (1 - (s : ℝ)) * a = (1 - (s' : ℝ)) * a' →
      (s : ℝ) * b = 1 - (1 - (s' : ℝ)) * a' - s' * b' → C.point i s = C.point j s' := by
    intro s s' e1 e2
    refine C.point_eq ht.symm (funext fun c => ?_)
    obtain ⟨k, rfl⟩ := π.surjective c
    simp only [chordPoint, h, ← hπ, ← hadef, ← hbdef, ← hadef', ← hbdef', Function.comp_apply]
    rw [Equiv.symm_apply_apply, show Equiv.symm (π * swap (1 : Fin 4) 2) (π k) =
        swap (1 : Fin 4) 2 k by
      rw [Equiv.symm_apply_eq, Perm.mul_apply, swap_apply_self]]
    fin_cases k <;> simp [swap_apply_def] <;> linarith
  rcases lt_trichotomy (b + b') 1 with hlt | heq | hgt
  · exact hlt
  · have e : C.point (i + 1) 0 = C.point (j + 1) 0 := by
      rw [← C.point_one, ← C.point_one]
      exact coord 1 1 (by simp) (by simp; linarith)
    exact absurd (add_right_cancel (C.point_inj (by simp) (by simp) e).1) hij
  · set f0 := a + b' * (1 - a / a') - 1 with hf0
    set f1 := b + b' - 1 with hf1
    have h0 : f0 < 0 := by
      rcases le_or_gt a a' with hle | hle
      · have : 1 - a / a' < 1 := by linarith [div_pos pa pa']
        have : 0 ≤ 1 - a / a' := sub_nonneg.2 ((div_le_one pa').2 hle)
        have : a ≤ a / a' := by rw [le_div_iff₀ pa']; nlinarith
        nlinarith
      · have : 1 - a / a' < 0 := sub_neg.2 ((one_lt_div pa').2 hle)
        nlinarith
    set s := -f0 / (f1 - f0) with hs
    have hd : 0 < f1 - f0 := by linarith
    have s0 : 0 < s := div_pos (by linarith) hd
    have s1 : s < 1 := by rw [hs, div_lt_one hd]; linarith
    set s' := 1 - (1 - s) * a / a' with hs'
    have t1 : s' < 1 := by
      have : 0 < (1 - s) * a / a' := div_pos (by nlinarith) pa'
      linarith
    have hroot : s * b + b' + (1 - s) * a * (1 - b' / a') - 1 = 0 := by
      have : (1 - s) * f0 + s * f1 = 0 := by rw [hs]; field_simp; ring
      rw [← this, hf0, hf1]; ring
    have hroot' : s * b + s' * b' = 1 - (1 - s) * a := by
      rw [hs']
      have e : (1 - s) * a / a' * b' = (1 - s) * a * (b' / a') := by ring
      linear_combination hroot
    have t0 : 0 ≤ s' := by
      by_contra hneg
      have hlt : a' < (1 - s) * a := by
        have : 1 < (1 - s) * a / a' := by linarith [not_le.1 hneg]
        rwa [one_lt_div pa'] at this
      have hp : s' * b' < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) pb'
      have hq : s * b < s := by nlinarith
      nlinarith
    refine absurd (C.point_inj (s := ⟨s, s0.le, s1.le⟩) (s' := ⟨s', t0, t1.le⟩) s1 t1
      (coord _ _ ?_ ?_)).1 hij
    · show (1 - s) * a = (1 - s') * a'
      rw [hs']; field_simp; ring
    · show s * b = 1 - (1 - s') * a' - s' * b'
      have : (1 - s') * a' = (1 - s) * a := by rw [hs']; field_simp; ring
      linarith

/-- Two chords around different corners of one triangle that share the side through which they
enter it do not cross. -/
theorem entry_add_entry_lt {i j : Fin (L.n + 1)} (ht : (L.step j).1 = (L.step i).1)
    (h : (L.step j).2 = (L.step i).2 * swap 1 3) : (C.entry i : ℝ) + C.entry j < 1 := by
  have hij : i ≠ j := by
    rintro rfl
    have := congrArg (fun σ : Perm (Fin 4) => σ 1) h
    simp [Perm.mul_apply] at this
  set π := (L.step i).2 with hπ
  set a : ℝ := (C.entry i : ℝ) with hadef
  set b : ℝ := (C.exit i : ℝ) with hbdef
  set a' : ℝ := (C.entry j : ℝ) with hadef'
  set b' : ℝ := (C.exit j : ℝ) with hbdef'
  obtain ⟨pa, qa⟩ := (C.entry i).2
  obtain ⟨pb, qb⟩ := (C.exit i).2
  obtain ⟨pa', qa'⟩ := (C.entry j).2
  obtain ⟨pb', qb'⟩ := (C.exit j).2
  simp only [← hadef, ← hbdef, ← hadef', ← hbdef'] at pa qa pb qb pa' qa' pb' qb'
  have coord : ∀ s s' : unitInterval, (s : ℝ) * b = s' * b' →
      (1 - (s : ℝ)) * a = 1 - (1 - (s' : ℝ)) * a' - s' * b' → C.point i s = C.point j s' := by
    intro s s' e1 e2
    refine C.point_eq ht.symm (funext fun c => ?_)
    obtain ⟨k, rfl⟩ := π.surjective c
    simp only [chordPoint, h, ← hπ, ← hadef, ← hbdef, ← hadef', ← hbdef', Function.comp_apply]
    rw [Equiv.symm_apply_apply, show Equiv.symm (π * swap (1 : Fin 4) 3) (π k) =
        swap (1 : Fin 4) 3 k by
      rw [Equiv.symm_apply_eq, Perm.mul_apply, swap_apply_self]]
    fin_cases k <;> simp [swap_apply_def] <;> linarith
  rcases lt_trichotomy (a + a') 1 with hlt | heq | hgt
  · exact hlt
  · exact absurd (C.point_inj (s := 0) (s' := 0) (by simp) (by simp)
      (coord 0 0 (by simp) (by simp; linarith))).1 hij
  · set f0 := b + a' * (1 - b / b') - 1 with hf0
    set f1 := a + a' - 1 with hf1
    have h0 : f0 < 0 := by
      rcases le_or_gt b b' with hle | hle
      · have : 1 - b / b' < 1 := by linarith [div_pos pb pb']
        have : 0 ≤ 1 - b / b' := sub_nonneg.2 ((div_le_one pb').2 hle)
        have : b ≤ b / b' := by rw [le_div_iff₀ pb']; nlinarith
        nlinarith
      · have : 1 - b / b' < 0 := sub_neg.2 ((one_lt_div pb').2 hle)
        nlinarith
    set r := -f0 / (f1 - f0) with hr
    have hd : 0 < f1 - f0 := by linarith
    have r0 : 0 < r := div_pos (by linarith) hd
    have r1 : r < 1 := by rw [hr, div_lt_one hd]; linarith
    set s' := (1 - r) * b / b' with hs'
    have u0 : 0 < s' := div_pos (by nlinarith) pb'
    have hroot : r * a + a' + (1 - r) * b * (1 - a' / b') - 1 = 0 := by
      have : (1 - r) * f0 + r * f1 = 0 := by rw [hr]; field_simp; ring
      rw [← this, hf0, hf1]; ring
    have hroot' : r * a + (1 - s') * a' = 1 - (1 - r) * b := by
      rw [hs']
      have e : (1 - r) * b / b' * a' = (1 - r) * b * (a' / b') := by ring
      linear_combination hroot
    have u1 : s' < 1 := by
      by_contra hge
      have hlt : b' ≤ (1 - r) * b := by
        have : 1 ≤ (1 - r) * b / b' := not_lt.1 hge
        rwa [one_le_div pb'] at this
      have hp : (1 - s') * a' ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hge]) pa'.le
      have hq : r * a < r := by nlinarith
      nlinarith
    refine absurd (C.point_inj (s := ⟨1 - r, by linarith, by linarith⟩) (s' := ⟨s', u0.le, u1.le⟩)
      (by show 1 - r < 1; linarith) u1 (coord _ _ ?_ ?_)).1 hij
    · show (1 - r) * b = s' * b'
      rw [hs']; field_simp
    · show (1 - (1 - r)) * a = 1 - (1 - s') * a' - s' * b'
      have : s' * b' = (1 - r) * b := by rw [hs']; field_simp
      linarith

end SimpleCurve

/-- The step after the step `i` of a loop run through twice is the step after `i mod (n + 1)`. -/
theorem twice_succ (L : T.CuspLoop) (i : Fin (2 * L.n + 1 + 1)) :
    Fin.ofNat (L.n + 1) ((i + 1 : Fin (2 * L.n + 1 + 1)) : ℕ) =
      Fin.ofNat (L.n + 1) (i : ℕ) + 1 := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
  exact Nat.mod_mod_of_dvd _ ⟨2, by ring⟩

/-- The loop run through twice. -/
@[reducible] def twice (L : T.CuspLoop) : T.CuspLoop where
  n := 2 * L.n + 1
  step i := L.step (Fin.ofNat _ i)
  ideal_step i := L.ideal_step _
  tet_step_succ i := by rw [twice_succ]; exact L.tet_step_succ _
  vertex_step_succ i := by rw [twice_succ]; exact L.vertex_step_succ _

/-- On an oriented triangulation a loop passes from one triangle to the next with the corner it
cuts off on the same hand exactly when the gluing carries one corner to the other. -/
theorem corner_succ_iff (h : T.IsOrientedIdeal) (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) = (L.step (i + 1)).2 1 ↔
      Perm.sign (L.step (i + 1)).2 = Perm.sign (L.step i).2 := by
  set g := T.gluingPerm (L.step i).1 ((L.step i).2 3)
  set σ := ((L.step i).2)⁻¹ * g⁻¹ * (L.step (i + 1)).2 with hσ
  have e : (L.step (i + 1)).2 = g * (L.step i).2 * σ := by simp [hσ, mul_assoc]
  have key : ∀ σ : Perm (Fin 4), σ 0 = 0 → σ 2 = 3 → (σ 1 = 1 ↔ Perm.sign σ = -1) := by
    decide +kernel
  have h0 : σ 0 = 0 := by simp [hσ, L.vertex_step_succ i, g]
  have h2 : σ 2 = 3 := by simp [hσ, ← L.gluingPerm_step_three i, g]
  rw [e, Perm.sign_mul, Perm.sign_mul, h.sign_gluingPerm, Perm.mul_apply, Perm.mul_apply,
    (Equiv.injective _).eq_iff, (Equiv.injective _).eq_iff, eq_comm, key σ h0 h2]
  rcases Int.units_eq_one_or (Perm.sign (L.step i).2) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Perm.sign σ) with h3 | h3 <;> simp [h1, h3]

/-- Twice the same loop is no simple curve, when the hands of the corners are consistent around
it: the order of the two crossings of each side would be exchanged after one turn. -/
theorem not_isSimpleRealization_twice {L : T.CuspLoop} (ε : Fin (L.n + 1) → Bool)
    (hε : ∀ i, T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) =
      (L.step (i + 1)).2 1 ↔ ε (i + 1) = ε i)
    {x : M} (γ : Path x x) : ¬L.twice.IsSimpleRealization γ := fun h => by
  classical
  obtain ⟨C⟩ := h.nonempty_simpleCurve
  let m : Fin (L.twice.n + 1) := Fin.ofNat _ (L.n + 1)
  have hmod : ∀ k : Fin (L.twice.n + 1),
      Fin.ofNat (L.n + 1) ((k + m : Fin _) : ℕ) = Fin.ofNat (L.n + 1) (k : ℕ) := fun k => by
    apply Fin.ext
    simp only [m, Fin.ofNat, Fin.val_add, Nat.add_mod_mod]
    rw [Nat.mod_mod_of_dvd _ ⟨2, by ring⟩, Nat.add_mod_right]
  have hne : ∀ k : Fin (L.twice.n + 1), k ≠ k + m := fun k h => by
    have := congrArg Fin.val (left_eq_add.1 h)
    simp [m, Nat.mod_eq_of_lt (show L.n + 1 < L.twice.n + 1 by
      show L.n + 1 < 2 * L.n + 1 + 1; omega)] at this
  have hstep : ∀ k, L.twice.step k = L.twice.step (k + m) := fun k => congrArg L.step (hmod k).symm
  let P : Fin (L.twice.n + 1) → Bool := fun k =>
    xor (decide ((C.entry k : ℝ) < C.entry (k + m))) (ε (Fin.ofNat _ (k : ℕ)))
  have hP : ∀ k, P (k + 1) = P k := fun k => by
    have e₁ := C.entry_succ k
    have e₂ := C.entry_succ (k + m)
    rw [show k + m + 1 = k + 1 + m from add_right_comm k m 1, ← hstep (k + 1), ← hstep k] at e₂
    simp only [P, twice_succ]
    obtain ⟨hlt, hne'⟩ := C.entry_lt_iff (hne k) (hstep k)
    have hx : (C.exit k : ℝ) ≠ C.exit (k + m) := fun h => by
      rcases hne'.lt_or_gt with h' | h'
      · exact (hlt.1 h').ne h
      · have := (C.entry_lt_iff (hne k).symm (hstep k).symm).1.1 h'
        exact this.ne h.symm
    have hs : L.twice.step (k + 1) = L.step (Fin.ofNat _ (k : ℕ) + 1) :=
      congrArg L.step (twice_succ L k)
    by_cases hc : T.gluingPerm (L.twice.step k).1 ((L.twice.step k).2 3)
        ((L.twice.step k).2 1) = (L.twice.step (k + 1)).2 1
    · rw [if_pos hc] at e₁ e₂
      rw [show ε (Fin.ofNat _ (k : ℕ) + 1) = ε (Fin.ofNat _ (k : ℕ)) from
        (hε _).1 (by rw [hs] at hc; exact hc), e₁, e₂, decide_eq_decide.2 hlt.symm]
    · rw [if_neg hc] at e₁ e₂
      have hn : ε (Fin.ofNat _ (k : ℕ) + 1) = !ε (Fin.ofNat _ (k : ℕ)) := Bool.eq_not.2 fun h =>
        hc (by rw [hs]; exact (hε _).2 h)
      have hd : decide ((C.entry (k + 1) : ℝ) < C.entry (k + 1 + m)) =
          !decide ((C.entry k : ℝ) < C.entry (k + m)) := by
        rw [e₁, e₂, ← decide_not, decide_eq_decide, hlt, not_lt, sub_lt_sub_iff_left]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hx.symm⟩
      rw [hn, hd]
      simp
  have hall : ∀ j : ℕ, P (Fin.ofNat _ j) = P 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show Fin.ofNat (L.twice.n + 1) (j + 1) = Fin.ofNat _ j + 1 from
        Fin.ext (by simp [Fin.ofNat, Fin.val_add, Nat.add_mod]), hP, ih]
  have h1 : P m = P 0 := hall (L.n + 1)
  have h2 : m + m = 0 := by
    apply Fin.ext
    simp only [m, Fin.val_add, Fin.ofNat, ← Nat.add_mod]
    simp [show L.n + 1 + (L.n + 1) = L.twice.n + 1 by show _ = 2 * L.n + 1 + 1; ring]
  simp only [P, h2, zero_add] at h1
  rw [show Fin.ofNat (L.n + 1) (m : ℕ) = Fin.ofNat (L.n + 1) ((0 : Fin (L.twice.n + 1)) : ℕ) by
    simpa using hmod 0] at h1
  rcases (C.entry_lt_iff (hne 0) (hstep 0)).2.lt_or_gt with h | h <;> rw [zero_add] at h <;>
    simp [h, h.not_gt] at h1

end CuspLoop

end TuraevViro.GluedTetrahedra

end
