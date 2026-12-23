/-
The two turns of standard walls at a point over the end of an inner segment.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.EndTriangles
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.FanJunctions

/-!
# Where standard walls turn over an end

At an inner height over the outer end of an inner segment the middle rectangle has two sides of
its rim: each leads to a neighbouring level of the upright line or, at the level of a collar,
along that collar.  The walls of the foam have one triangle at each of them beside the collars.

## Main definitions

* `FloerLinks.TangleMaps.IsTurn`: the other ends of the sides of the middle rim at the point.
* `FloerLinks.TangleMaps.IsMiddleWall`: a triangle of the walls that is in no collar.

## Main results

* `FloerLinks.TangleMaps.WallFrame.exists_two_turns`: there are two turns, with their cells.
* `FloerLinks.TangleMaps.WallFrame.existsUnique_middleWall`: each has one triangle of the walls.
* `FloerLinks.TangleMaps.WallFrame.eq_of_turns`: no triangle of the walls has both.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

variable {Γ Γ' : PlaneWeb} (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') (ε ε' : ℝ)

/-- The other end of a side of the middle rim at the height `z` over the end `p` of `e`. -/
def IsTurn (e : Fin Γ.numEdges) (p : ℝ × ℝ) (z : ℝ) (a : (ℝ × ℝ) × ℝ) : Prop :=
  (a.1 = p ∧ ((a.2, z) ∈ rimSteps (localPieces U W) ε ε' p ∨
      (z, a.2) ∈ rimSteps (localPieces U W) ε ε' p)) ∨
    ((z = ε ∨ z = 1 - ε') ∧ a.2 = z ∧ a.1 ≠ p ∧ (a.1 = Γ.tail e ∨ a.1 = Γ.head e))

/-- A triangle of the walls with the points of no cell of an outer layer. -/
def IsMiddleWall (u : Fin W.numTriangles) : Prop :=
  ¬ IsLocal U W u ∧
    ∀ d : FanCell U W ε ε', d.1.2 ≠ 1 → range (W.vertex u) ≠ range (cellVertex U W ε ε' d)

variable {U W ε ε'} {e : Fin Γ.numEdges} {p : ℝ × ℝ} {z : ℝ}

namespace WallFrame

variable (h : WallFrame U W ε ε')
include h

/-- The levels of the outer layers. -/
theorem outer_layer_height (d : FanCell U W ε ε') (hd : d.1.2 ≠ 1) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ range (cellVertex U W ε ε' d)) : x.2 ≤ ε ∨ 1 - ε' ≤ x.2 := by
  have hm := (h.cell_mem_box d (subset_convexHull ℝ _ hx)).2
  obtain hl | hl : d.1.2 = 0 ∨ d.1.2 = 2 := by omega
  · rw [hl] at hm; exact Or.inl hm.2
  · rw [hl] at hm; exact Or.inr hm.1

variable (hx : IsOuterEnd U Γ e p)
include hx

/-- At a point of the standard walls at an inner height two steps meet, between the collars. -/
theorem exists_steps_at {t : Fin (fanSize U W ε ε')} (hz : z ∈ Ioo (0 : ℝ) 1)
    (ht : (p, z) ∈ range (fanVertex U W ε ε' t)) :
    z ∈ Icc ε (1 - ε') ∧ ∃ zl zu, (zl, z) ∈ uprightSteps U W ε ε' p ∧
      (z, zu) ∈ uprightSteps U W ε ε' p := by
  have hchain := h.uprightSteps_isChain hx.through hx.outer
  have hend : ∃ w ∈ uprightSteps U W ε ε' p, z = w.1 ∨ z = w.2 := by
    rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨d, rfl⟩ <;> rw [fanVertex_index] at ht
    · obtain ⟨i, hi⟩ := ht
      change W.vertex u.1 i = _ at hi
      obtain ⟨w, hw, hwi⟩ := h.exists_step_of_vertex hx.mem hx.through hx.outer hx.inner
        (i := i) (congrArg Prod.fst hi)
      rw [hi] at hwi
      exact ⟨w, hw, hwi⟩
    · change (p, z) ∈ range (cellVertex U W ε ε' d) at ht
      have hpd : p = Γ.tail d.1.1.1 ∨ p = Γ.head d.1.1.1 := by
        obtain ⟨q₁, q₂, -, -⟩ := (h.isLayer d.1).side_ends d.2.2
        rw [range_cellVertex, cell_centre] at ht
        rcases ht with q | q | q
        · rw [← q] at q₁; exact q₁
        · rw [← q] at q₂; exact q₂
        · exfalso
          have hmid : p = Γ.segmentMiddle d.1.1.1 := congrArg Prod.fst q
          have heq : d.1.1.1 = e := h.eq_of_outer hx d.1.1.2
            (hmid ▸ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩)
          rw [heq] at hmid
          obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne e
          exact hx.end_eq.elim (fun r => g₁ (hmid.symm.trans r.symm))
            fun r => g₂ (hmid.symm.trans r.symm)
      obtain ⟨w, hw, hsub⟩ := h.cell_face d hpd
      refine ⟨w, mem_iUnion.2 ⟨_, hw⟩, ?_⟩
      rcases hsub ⟨ht, rfl⟩ with q | q
      exacts [Or.inl (congrArg Prod.snd q), Or.inr (congrArg Prod.snd q)]
  obtain ⟨w, hw, hwz⟩ := hend
  obtain ⟨zl, hzl⟩ : ∃ zl, (zl, z) ∈ uprightSteps U W ε ε' p := by
    rcases hwz with rfl | rfl
    · obtain ⟨u, hu, q⟩ := hchain.exists_prev zero_lt_one hw hz.1.ne'
      exact ⟨u.1, q ▸ hu⟩
    · exact ⟨w.1, hw⟩
  obtain ⟨zu, hzu⟩ : ∃ zu, (z, zu) ∈ uprightSteps U W ε ε' p := by
    rcases hwz with rfl | rfl
    · exact ⟨w.2, hw⟩
    · obtain ⟨u, hu, q⟩ := hchain.exists_next hw hz.2.ne
      exact ⟨u.2, q ▸ hu⟩
  refine ⟨⟨?_, ?_⟩, zl, zu, hzl, hzu⟩
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hzl
    have hm := (h.layerSteps_isChain hx.through hx.outer l).mem _ hl
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    · exact (congrArg Prod.snd (show (zl, z) = (0, ε) from hl)).ge
    · exact le_trans (show ε ≤ zl from hm.1) hm.2.1.le
    · exfalso; linarith [show z = 1 from congrArg Prod.snd (show (zl, z) = _ from hl), hz.2]
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hzu
    have hm := (h.layerSteps_isChain hx.through hx.outer l).mem _ hl
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    · exfalso; linarith [show z = 0 from congrArg Prod.fst (show (z, zu) = _ from hl), hz.1]
    · exact le_trans hm.2.1.le (show zu ≤ 1 - ε' from hm.2.2)
    · exact (congrArg Prod.fst (show (z, zu) = (1 - ε', 1) from hl)).le

/-- A step at the height is in the middle layer or leads to a plane from a collar level. -/
theorem step_cases (hz : z ∈ Ioo (0 : ℝ) 1) {w : ℝ} :
    ((w, z) ∈ uprightSteps U W ε ε' p →
        (z = ε ∧ w = 0) ∨ (ε < z ∧ (w, z) ∈ rimSteps (localPieces U W) ε ε' p)) ∧
      ((z, w) ∈ uprightSteps U W ε ε' p →
        (z = 1 - ε' ∧ w = 1) ∨ (z < 1 - ε' ∧ (z, w) ∈ rimSteps (localPieces U W) ε ε' p)) := by
  constructor <;> intro hw <;> obtain ⟨l, hl⟩ := mem_iUnion.1 hw <;>
    have hm := (h.layerSteps_isChain hx.through hx.outer l).mem _ hl <;>
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  · have q : (w, z) = (0, ε) := hl
    exact Or.inl ⟨congrArg Prod.snd q, congrArg Prod.fst q⟩
  · exact Or.inr ⟨lt_of_le_of_lt (show ε ≤ w from hm.1) hm.2.1, hl⟩
  · exfalso; linarith [show z = 1 from congrArg Prod.snd (show (w, z) = _ from hl), hz.2]
  · exfalso; linarith [show z = 0 from congrArg Prod.fst (show (z, w) = _ from hl), hz.1]
  · exact Or.inr ⟨lt_of_lt_of_le hm.2.1 (show w ≤ 1 - ε' from hm.2.2), hl⟩
  · have q : (z, w) = (1 - ε', 1) := hl
    exact Or.inl ⟨congrArg Prod.fst q, congrArg Prod.snd q⟩

omit h hx in
/-- A turn is no point of the upright line at the height, and is not the point itself. -/
theorem turn_ne (hchain : IsStepChain ε (1 - ε') (rimSteps (localPieces U W) ε ε' p))
    {a : (ℝ × ℝ) × ℝ} (ha : IsTurn U W ε ε' e p z a) : a ≠ (p, z) := by
  rintro rfl
  rcases ha with ⟨-, q | q⟩ | ⟨-, -, q, -⟩
  · exact (hchain.mem _ q).2.1.ne rfl
  · exact (hchain.mem _ q).2.1.ne rfl
  · exact q rfl

/-- A turn is the far end of the middle rim's side at the point, which has one cell. -/
theorem exists_turn_cell {a : (ℝ × ℝ) × ℝ} (ha : IsTurn U W ε ε' e p z a) :
    ∃ d : FanCell U W ε ε', d.1 = (⟨e, hx.outer⟩, 1) ∧
      range (cellVertex U W ε ε' d) = {(p, z), a,
        (Γ.segmentMiddle e, (ε + (1 - ε')) / 2)} := by
  classical
  obtain ⟨ap, az⟩ := a
  rcases ha with ⟨rfl, q⟩ | ⟨hzl, haz, hne, hend⟩
  · obtain ⟨w, hw, hww⟩ : ∃ w ∈ layerSteps (localPieces U W) ε ε' ap (1 : Fin 3),
        ({(ap, w.1), (ap, w.2)} : Set ((ℝ × ℝ) × ℝ)) = {(ap, z), (ap, az)} := by
      rcases q with q | q
      exacts [⟨_, q, Set.pair_comm _ _⟩, ⟨_, q, rfl⟩]
    have key : ∀ σ, σ ∈ wallSides (localPieces U W) ε ε' (Γ.tail e) (Γ.head e) 1 →
        ({σ.1, σ.2} : Set ((ℝ × ℝ) × ℝ)) = {(ap, z), (ap, az)} → ∃ d : FanCell U W ε ε',
          d.1 = (⟨e, hx.outer⟩, 1) ∧ range (cellVertex U W ε ε' d) = {(ap, z), (ap, az),
            (Γ.segmentMiddle e, (ε + (1 - ε')) / 2)} := fun σ hσ hp => by
      refine ⟨⟨(⟨e, hx.outer⟩, 1), σ, hσ⟩, rfl, ?_⟩
      rw [range_cellVertex, cell_centre]
      change ({σ.1, σ.2, (Γ.segmentMiddle e, (ε + (1 - ε')) / 2)} : Set ((ℝ × ℝ) × ℝ)) = _
      ext x
      have := Set.ext_iff.1 hp x
      simp only [mem_insert_iff, mem_singleton_iff] at this ⊢
      tauto
    rcases hx.end_eq with r | r
    · exact key _ (Or.inl (Or.inr ⟨w, r ▸ hw, rfl⟩)) (by rw [r]; exact hww)
    · refine key _ (Or.inr ⟨w, r ▸ hw, rfl⟩) ?_
      rw [r, Set.pair_comm]; exact hww
  · change az = z at haz
    subst az
    obtain ⟨σ, hσ, hs⟩ : ∃ σ ∈ wallSides (localPieces U W) ε ε' (Γ.tail e) (Γ.head e) 1,
        ({σ.1, σ.2} : Set ((ℝ × ℝ) × ℝ)) = {(Γ.tail e, z), (Γ.head e, z)} := by
      rcases hzl with rfl | rfl
      exacts [⟨((Γ.head e, z), (Γ.tail e, z)), Or.inl (Or.inl (Or.inl rfl)), Set.pair_comm _ _⟩,
        ⟨((Γ.tail e, 1 - ε'), (Γ.head e, 1 - ε')), Or.inl (Or.inl (Or.inr rfl)), rfl⟩]
    refine ⟨⟨(⟨e, hx.outer⟩, 1), σ, hσ⟩, rfl, ?_⟩
    rw [range_cellVertex, cell_centre]
    change ({σ.1, σ.2, (Γ.segmentMiddle e, (ε + (1 - ε')) / 2)} : Set ((ℝ × ℝ) × ℝ)) = _
    dsimp only at hne hend ⊢
    ext x
    have := Set.ext_iff.1 hs x
    simp only [mem_insert_iff, mem_singleton_iff] at this ⊢
    rcases hend with rfl | rfl <;> rcases hx.end_eq with r | r
    · exact absurd r hne
    · rw [r] at this; tauto
    · rw [r] at this; tauto
    · exact absurd r hne

/-- **There are two turns.** -/
theorem exists_two_turns {t : Fin (fanSize U W ε ε')} (hz : z ∈ Ioo (0 : ℝ) 1)
    (ht : (p, z) ∈ range (fanVertex U W ε ε' t)) :
    ∃ a b, a ≠ b ∧ IsTurn U W ε ε' e p z a ∧ IsTurn U W ε ε' e p z b ∧
      ∀ x, IsTurn U W ε ε' e p z x → x = a ∨ x = b := by
  classical
  obtain ⟨-, zl, zu, hzl, hzu⟩ := h.exists_steps_at hx hz ht
  set q : ℝ × ℝ := if Γ.tail e = p then Γ.head e else Γ.tail e with hqdef
  have hq : q ≠ p ∧ (q = Γ.tail e ∨ q = Γ.head e) ∧
      ∀ r, r ≠ p → (r = Γ.tail e ∨ r = Γ.head e) → r = q := by
    rcases hx.end_eq with r | r
    · have hh : Γ.head e ≠ p := fun r' => Γ.tail_ne_head e (r.trans r'.symm)
      rw [hqdef, if_pos r]
      exact ⟨hh, Or.inr rfl, fun r' hr' h' => h'.resolve_left fun i => hr' (i.trans r)⟩
    · have hh : Γ.tail e ≠ p := fun r' => Γ.tail_ne_head e (r'.trans r.symm)
      rw [hqdef, if_neg hh]
      exact ⟨hh, Or.inl rfl, fun r' hr' h' => h'.resolve_right fun i => hr' (i.trans r)⟩
  have hlow := (h.step_cases hx hz).1 hzl
  have hupp := (h.step_cases hx hz).2 hzu
  have hup := h.uprightSteps_isChain hx.through hx.outer
  have hrim := h.rimSteps_isChain hx.through hx.outer
  have hinto : ∀ w, w ∈ rimSteps (localPieces U W) ε ε' p → w ∈ uprightSteps U W ε ε' p :=
    fun w hw => mem_iUnion.2 ⟨1, hw⟩
  let a : (ℝ × ℝ) × ℝ := if z = ε then (q, z) else (p, zl)
  let b : (ℝ × ℝ) × ℝ := if z = 1 - ε' then (q, z) else (p, zu)
  have hab : a ≠ b := by
    simp only [a, b]
    split_ifs with ha hb hb <;> intro r <;> rw [Prod.mk.injEq] at r
    · linarith [h.room]
    · exact hq.1 r.1
    · exact hq.1 r.1.symm
    · linarith [(hup.mem _ hzl).2.1, (hup.mem _ hzu).2.1, r.2]
  refine ⟨a, b, hab, ?_, ?_, ?_⟩
  · simp only [a]
    split_ifs with ha
    · exact Or.inr ⟨Or.inl ha, rfl, hq.1, hq.2.1⟩
    · exact Or.inl ⟨rfl, Or.inl (hlow.resolve_left fun r => ha r.1).2⟩
  · simp only [b]
    split_ifs with hb
    · exact Or.inr ⟨Or.inr hb, rfl, hq.1, hq.2.1⟩
    · exact Or.inl ⟨rfl, Or.inr (hupp.resolve_left fun r => hb r.1).2⟩
  · rintro ⟨xp, xz⟩ (⟨rfl, r | r⟩ | ⟨hzl', haz, hne, hend⟩)
    · have e₁ : (xz, z) = (zl, z) := hup.eq_of_snd (hinto _ r) hzl rfl
      have hm := hrim.mem _ r
      refine Or.inl ?_
      simp only [a]
      rw [if_neg fun i => by linarith [hm.1, hm.2.1]]
      rw [show xz = zl from congrArg Prod.fst e₁]
    · have e₁ : (z, xz) = (z, zu) := hup.eq_of_fst (hinto _ r) hzu rfl
      have hm := hrim.mem _ r
      refine Or.inr ?_
      simp only [b]
      rw [if_neg fun i => by linarith [hm.2.1, hm.2.2]]
      rw [show xz = zu from congrArg Prod.snd e₁]
    · change xz = z at haz
      subst xz
      have hxq : xp = q := hq.2.2 _ hne hend
      rcases hzl' with i | i
      · exact Or.inl (by simp only [a, if_pos i, hxq])
      · exact Or.inr (by simp only [b, if_pos i, hxq])

variable (hmid : ∀ e : Fin Γ.numEdges, (Γ.tail e ∉ U ∨ Γ.head e ∉ U) → ∀ z, z = ε ∨ z = 1 - ε' →
  ∀ t, (Γ.tail e, z) ∈ range (W.vertex t) → (Γ.head e, z) ∈ range (W.vertex t) →
    ∃ k, (W.vertex t k).1 = Γ.segmentMiddle e)
include hmid

omit h in
/-- A triangle with the point and a turn at a collar level has its apex over the middle. -/
theorem apex_of_far_turn {a : (ℝ × ℝ) × ℝ} (hzl : z = ε ∨ z = 1 - ε') (haz : a.2 = z)
    (hne : a.1 ≠ p) (hend : a.1 = Γ.tail e ∨ a.1 = Γ.head e) {u : Fin W.numTriangles}
    (hv : (p, z) ∈ range (W.vertex u)) (hau : a ∈ range (W.vertex u)) :
    ∃ k, (W.vertex u k).1 = Γ.segmentMiddle e := by
  have ha : a = (a.1, z) := Prod.ext rfl haz
  rw [ha] at hau
  rcases hend with r | r <;> rcases hx.end_eq with r' | r' <;> rw [r] at hau
  · exact absurd (r.trans r') hne
  · exact hmid e hx.outer z hzl u hau (r' ▸ hv)
  · exact hmid e hx.outer z hzl u (r' ▸ hv) hau
  · exact absurd (r.trans r') hne

/-- **No triangle of the walls has both turns.** -/
theorem eq_of_turns {a b : (ℝ × ℝ) × ℝ} (ha : IsTurn U W ε ε' e p z a)
    (hb : IsTurn U W ε ε' e p z b) {u : Fin W.numTriangles} (hv : (p, z) ∈ range (W.vertex u))
    (hau : a ∈ range (W.vertex u)) (hbu : b ∈ range (W.vertex u)) : a = b := by
  classical
  by_contra hab
  have hchain := h.rimSteps_isChain hx.through hx.outer
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hj⟩ := hau
  obtain ⟨k, hk⟩ := hbu
  have hij : i ≠ j := fun r => turn_ne hchain ha (by rw [← hj, ← r, hi])
  have hik : i ≠ k := fun r => turn_ne hchain hb (by rw [← hk, ← r, hi])
  have hjk : j ≠ k := fun r => hab (by rw [← hj, ← hk, r])
  have far : ∀ {a b : (ℝ × ℝ) × ℝ}, (z = ε ∨ z = 1 - ε') ∧ a.2 = z ∧ a.1 ≠ p ∧
      (a.1 = Γ.tail e ∨ a.1 = Γ.head e) → IsTurn U W ε ε' e p z b →
      (∀ m, W.vertex u m = (p, z) ∨ W.vertex u m = a ∨ W.vertex u m = b) →
      a ∈ range (W.vertex u) → False := by
    rintro a b ⟨hzl, haz, hne, hend⟩ hb hall hau
    obtain ⟨m, hm⟩ := apex_of_far_turn hx hmid hzl haz hne hend ⟨i, hi⟩ hau
    obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne e
    have hp' : p ≠ Γ.segmentMiddle e := fun r =>
      hx.end_eq.elim (fun r' => g₁ (r.symm.trans r'.symm)) fun r' => g₂ (r.symm.trans r'.symm)
    rcases hall m with r | r | r <;> rw [r] at hm
    · exact hp' hm
    · exact hend.elim (fun r' => g₁ (hm.symm.trans r')) fun r' => g₂ (hm.symm.trans r')
    · rcases hb with ⟨r', -⟩ | ⟨-, -, -, r'⟩
      · exact hp' (r'.symm.trans hm)
      · exact r'.elim (fun r'' => g₁ (hm.symm.trans r'')) fun r'' => g₂ (hm.symm.trans r'')
  have hall : ∀ m, W.vertex u m = (p, z) ∨ W.vertex u m = a ∨ W.vertex u m = b := fun m => by
    rcases (show m = i ∨ m = j ∨ m = k by omega) with rfl | rfl | rfl
    exacts [Or.inl hi, Or.inr (Or.inl hj), Or.inr (Or.inr hk)]
  rcases ha with ⟨ha, hsteps⟩ | ha
  · rcases hb with ⟨hb', -⟩ | hb
    · exact third_fst_ne hij hik hjk (congrArg Prod.fst hi) (by rw [hj]; exact ha)
        (by rw [hk]; exact hb')
    · exact far hb (Or.inl ⟨ha, hsteps⟩) (fun m => (hall m).imp_right Or.symm) ⟨k, hk⟩
  · exact far ha hb hall ⟨j, hj⟩

/-- **Each turn is with one middle triangle of the walls.** -/
theorem existsUnique_middleWall (hz : z ∈ Ioo (0 : ℝ) 1) {a : (ℝ × ℝ) × ℝ}
    (ha : IsTurn U W ε ε' e p z a) :
    ∃! u, IsMiddleWall U W ε ε' u ∧ (p, z) ∈ range (W.vertex u) ∧ a ∈ range (W.vertex u) := by
  classical
  have hroom := h.room
  obtain ⟨ap, az⟩ := a
  rcases ha with ⟨rfl, q⟩ | ⟨hzl, haz, hne, hend⟩
  · -- over the line the walls have one triangle
    have hchain := h.rimSteps_isChain hx.through hx.outer
    obtain ⟨t, hzaz, hv, hat⟩ : ∃ t, (ε ≤ z ∧ z ≤ 1 - ε' ∧ ε ≤ az ∧ az ≤ 1 - ε' ∧ z ≠ az) ∧
        (ap, z) ∈ range (W.vertex t) ∧ (ap, az) ∈ range (W.vertex t) := by
      rcases q with q | q <;>
        obtain ⟨t, -, h₁, h₂⟩ :=
          h.exists_local_of_step hx.mem hx.through hx.outer hx.inner q <;>
        obtain ⟨m₁, m₂, m₃⟩ := hchain.mem _ q <;> dsimp only at h₁ h₂ m₁ m₂ m₃
      exacts [⟨t, ⟨by linarith, m₃, m₁, by linarith, m₂.ne'⟩, h₂, h₁⟩,
        ⟨t, ⟨m₁, by linarith, by linarith, m₃, m₂.ne⟩, h₁, h₂⟩]
    obtain ⟨k, hk⟩ := exists_side hv hat fun r => hzaz.2.2.2.2 (congrArg Prod.snd r)
    have hends : tail W.vertex (t, k) ∈ ({(ap, z), (ap, az)} : Set ((ℝ × ℝ) × ℝ)) ∧
        head W.vertex (t, k) ∈ ({(ap, z), (ap, az)} : Set ((ℝ × ℝ) × ℝ)) ∧
        ∀ u, (tail W.vertex (t, k) ∈ range (W.vertex u) ∧
            head W.vertex (t, k) ∈ range (W.vertex u)) ↔
          ((ap, z) ∈ range (W.vertex u) ∧ (ap, az) ∈ range (W.vertex u)) := by
      rcases Sym2.eq_iff.1 hk with ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩ <;> rw [r₁, r₂] <;>
        simp [and_comm]
    obtain ⟨u, ⟨hu, hu₁, hu₂⟩, huniq⟩ := h.existsUnique_wall hx.mem hx.through hx.outer hx.inner
      (s := (t, k)) (by rcases hends.1 with r | r <;> rw [r])
      (by rcases hends.2.1 with r | r <;> rw [r])
    obtain ⟨huv, hua⟩ := (hends.2.2 u).1 ⟨hu₁, hu₂⟩
    refine ⟨u, ⟨⟨hu, fun d hd r => ?_⟩, huv, hua⟩, fun u' ⟨⟨hu', _⟩, hv', ha'⟩ =>
      huniq u' ⟨hu', (hends.2.2 u').2 ⟨hv', ha'⟩⟩⟩
    rw [r] at huv hua
    obtain ⟨hε, hε', haε, haε', hzne⟩ := hzaz
    have hb₁ := h.cell_mem_box d (subset_convexHull ℝ _ huv)
    have hb₂ := h.cell_mem_box d (subset_convexHull ℝ _ hua)
    obtain hl | hl : d.1.2 = 0 ∨ d.1.2 = 2 := by omega
    · rw [hl] at hb₁ hb₂
      exact hzne (by linarith [show z ≤ ε from hb₁.2.2, show az ≤ ε from hb₂.2.2])
    · rw [hl] at hb₁ hb₂
      exact hzne (by linarith [show 1 - ε' ≤ z from hb₁.2.1, show 1 - ε' ≤ az from hb₂.2.1])
  · -- along a collar level: the collar and one triangle
    change az = z at haz
    subst haz
    dsimp only at hne hend
    obtain ⟨d₀, hd₀l, hd₀⟩ : ∃ d : FanCell U W ε ε', d.1.2 ≠ 1 ∧
        range (cellVertex U W ε ε' d) ⊇ {(Γ.tail e, az), (Γ.head e, az)} := by
      rcases hzl with rfl | rfl
      · refine ⟨⟨(⟨e, hx.outer⟩, 0), ((Γ.tail e, az), (Γ.head e, az)),
          Or.inl (Or.inl (Or.inr rfl))⟩, show (0 : Fin 3) ≠ 1 by decide, ?_⟩
        rw [range_cellVertex]
        rintro x (r | r) <;> subst r
        exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
      · refine ⟨⟨(⟨e, hx.outer⟩, 2), ((Γ.head e, 1 - ε'), (Γ.tail e, 1 - ε')),
          Or.inl (Or.inl (Or.inl rfl))⟩, show (2 : Fin 3) ≠ 1 by decide, ?_⟩
        rw [range_cellVertex]
        rintro x (r | r) <;> subst r
        exacts [Or.inr (Or.inl rfl), Or.inl rfl]
    obtain ⟨t₀, -, ht₀⟩ := h.exists_collar_twin d₀ hd₀l
    have hboth : ({(p, az), (ap, az)} : Set ((ℝ × ℝ) × ℝ)) = {(Γ.tail e, az), (Γ.head e, az)} := by
      rcases hend with r | r <;> rcases hx.end_eq with r' | r'
      · exact absurd (r.trans r') hne
      · rw [r, r', Set.pair_comm]
      · rw [r, r']
      · exact absurd (r.trans r') hne
    have hin : (p, az) ∈ range (W.vertex t₀) ∧ (ap, az) ∈ range (W.vertex t₀) :=
      ⟨ht₀ ▸ hd₀ (hboth.le (Or.inl rfl)), ht₀ ▸ hd₀ (hboth.le (Or.inr rfl))⟩
    have hray : ∃ c : ℝ, 0 < c ∧ ap - p = c • (Γ.segmentMiddle e - p) := by
      refine ⟨2, two_pos, ?_⟩
      rcases hend with r | r <;> rcases hx.end_eq with r' | r'
      · exact absurd (r.trans r') hne
      · rw [r, ← r', PlaneWeb.segmentMiddle]; module
      · rw [r, ← r', PlaneWeb.segmentMiddle]; module
      · exact absurd (r.trans r') hne
    obtain ⟨c, hc, hxp⟩ := hray
    obtain ⟨u, hne', hall⟩ := h.exists_other_triangle hx hz (x := (ap, az)) hc hxp hin.1 hin.2
    obtain ⟨huv, hua⟩ := (hall u).2 (Or.inr rfl)
    refine ⟨u, ⟨⟨fun hl => ?_, fun d hd r => hne' ?_⟩, huv, hua⟩, fun u' ⟨⟨_, hu'⟩, hv', ha'⟩ => ?_⟩
    · obtain ⟨m, hm⟩ := hua
      have hin' : ap ∈ U := (show (W.vertex u m).1 = ap from congrArg Prod.fst hm) ▸ hl m
      exact h.ray_notMem hx hc (by rwa [← hxp, add_sub_cancel])
    · -- the collar alone contains the level edge
      have hd₁ : range (cellVertex U W ε ε' d) ⊇ {(Γ.tail e, az), (Γ.head e, az)} := by
        rw [← hboth, ← r]
        rintro x (i | i) <;> subst i
        exacts [huv, hua]
      have level : ∀ d : FanCell U W ε ε', d.1.2 ≠ 1 →
          range (cellVertex U W ε ε' d) ⊇ {(Γ.tail e, az), (Γ.head e, az)} →
          d.1.1.1 = e ∧ d.1.2 = (if az = ε then 0 else 2) ∧
            range (cellVertex U W ε ε' d) =
              {(Γ.tail e, az), (Γ.head e, az), cellVertex U W ε ε' d 2} := by
        intro d hd hsub
        have hT := h.cell_mem_box d (subset_convexHull ℝ _ (hsub (Or.inl rfl)))
        have hH := h.cell_mem_box d (subset_convexHull ℝ _ (hsub (Or.inr rfl)))
        have hde : d.1.1.1 = e := by
          refine h.eq_of_outer hx d.1.1.2 ?_
          rcases hx.end_eq with r | r <;> rw [← r]
          exacts [hT.1, hH.1]
        refine ⟨hde, ?_, ?_⟩
        · obtain hl | hl : d.1.2 = 0 ∨ d.1.2 = 2 := by omega
          · rw [hl] at hT ⊢
            rcases hzl with i | i
            · rw [if_pos i]
            · exfalso; linarith [show az ≤ ε from hT.2.2]
          · rw [hl] at hT ⊢
            rcases hzl with i | i
            · exfalso; linarith [show 1 - ε' ≤ az from hT.2.1]
            · rw [if_neg (by linarith)]
        · have hC : ∀ q : ℝ × ℝ, q = Γ.tail e ∨ q = Γ.head e →
              (q, az) ≠ cellVertex U W ε ε' d 2 := fun q hq i => by
            have hm : q = Γ.segmentMiddle e :=
              (congrArg Prod.fst i).trans (by rw [cell_centre, hde])
            obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne e
            exact hq.elim (fun r => g₁ (hm.symm.trans r)) fun r => g₂ (hm.symm.trans r)
          have h₁ := hsub (Or.inl rfl)
          have h₂ := hsub (Or.inr rfl)
          rw [range_cellVertex] at h₁ h₂ ⊢
          simp only [mem_insert_iff, mem_singleton_iff, hC _ (Or.inl rfl), hC _ (Or.inr rfl),
            or_false] at h₁ h₂
          have hne₂ : ((Γ.tail e, az) : (ℝ × ℝ) × ℝ) ≠ (Γ.head e, az) := fun i =>
            Γ.tail_ne_head e (congrArg Prod.fst i)
          rcases h₁ with i | i <;> rcases h₂ with j | j
          · exact absurd (i.trans j.symm) hne₂
          · rw [← i, ← j]
          · rw [← i, ← j]; exact Set.insert_comm _ _ _
          · exact absurd (i.trans j.symm) hne₂
      obtain ⟨e₁, l₁, r₁⟩ := level d hd hd₁
      obtain ⟨e₂, l₂, r₂⟩ := level d₀ hd₀l hd₀
      have hC : cellVertex U W ε ε' d 2 = cellVertex U W ε ε' d₀ 2 := by
        rw [cell_centre, cell_centre, e₁, e₂, l₁, l₂]
      exact W.triangle_injective (Finset.coe_injective (by
        simp only [Finset.coe_image, Finset.coe_univ, image_univ]
        rw [r, ht₀, r₁, r₂, hC]))
    · rcases (hall u').1 ⟨hv', ha'⟩ with r | r
      · exact absurd (r ▸ ht₀) (hu' d₀ hd₀l)
      · exact r

end WallFrame

end FloerLinks.TangleMaps

end
