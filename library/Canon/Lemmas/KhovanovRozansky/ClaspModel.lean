import Canon.Lemmas.KhovanovRozansky.TangencyModel

/-!
# The two chords with a clasp

The chords of `TangencyModel`, drawn like the pushed ones, except that the upper chord changes
sides between its two crossings with the straight one: it is over it at one of them and under it
at the other.  No tangency move leads from the two chords to this tangle.
-/

open Set Topology OneCobordism

namespace KhovanovRozansky.TangencyModel

open FlatStrip
open Twist (rot sq_rot rot_zero contDiff_sq_max)

/-- The factor by which the height of a chord over the abscissa `x` changes: it is negative between
`-1 / 5` and `1 / 5`, positive elsewhere, and `1` outside the cylinder of the twist. -/
noncomputable def claspFactor (x : ℝ) : ℝ := 1 - (100 / 21) ^ 2 * max (1 / 4 - x ^ 2) 0 ^ 2

/-- A point of the clasped chords: it lies over or under the one of the pushed chords. -/
noncomputable def claspPoint (a : Bool) (x : ℝ) : (ℝ × ℝ) × ℝ :=
  ((twist 1 (chordPoint a x)).1, (chordPoint a x).2 * claspFactor x)

/-- The factor lies between `-1` and `1`. -/
theorem sq_claspFactor_le (x : ℝ) : claspFactor x ^ 2 ≤ 1 := by
  have h0 := le_max_right (1 / 4 - x ^ 2) 0
  have h1 : max (1 / 4 - x ^ 2) 0 ≤ 1 / 4 := max_le (by nlinarith [sq_nonneg x]) (by norm_num)
  have h2 : max (1 / 4 - x ^ 2) 0 ^ 2 ≤ 1 / 16 := by nlinarith
  rw [sq_le_one_iff_abs_le_one, abs_le, claspFactor]
  constructor <;> nlinarith [sq_nonneg (max (1 / 4 - x ^ 2) 0)]

/-- The sign of the factor over the cylinder. -/
theorem claspFactor_sign {x : ℝ} (hx : x ^ 2 < 1 / 4) :
    (claspFactor x < 0 ↔ x ^ 2 < 1 / 25) ∧ (0 < claspFactor x ↔ 1 / 25 < x ^ 2) := by
  have e : claspFactor x = (x ^ 2 - 1 / 25) * (46 / 100 - x ^ 2) * (100 / 21) ^ 2 := by
    rw [claspFactor, max_eq_left (by linarith)]
    ring
  have hp : 0 < (46 / 100 - x ^ 2) * (100 / 21) ^ 2 := by nlinarith
  rw [e, mul_assoc]
  constructor
  · rw [mul_neg_iff]
    exact ⟨fun h => by rcases h with h | h <;> linarith [h.1, h.2],
      fun h => Or.inr ⟨by linarith, hp⟩⟩
  · rw [mul_pos_iff_of_pos_right hp, sub_pos]

/-- A point of the clasped chords is as far from the axis as the one of the chords. -/
theorem sq_claspPoint (a : Bool) (x : ℝ) :
    (claspPoint a x).1.1 ^ 2 + (claspPoint a x).1.2 ^ 2 = x ^ 2 + (40 / 401) ^ 2 :=
  (sq_rot _ _).trans (sq_chordPoint a x)

/-- The twist does not move the lower chord, nor the upper one outside the cylinder. -/
theorem fst_twist_chordPoint {a : Bool} {x : ℝ} (h : a = false ∨ 1 / 4 ≤ x ^ 2) :
    (twist 1 (chordPoint a x)).1 = (chordPoint a x).1 := by
  rcases h with rfl | h
  · show (rot (halfTan 1 (chordPoint false x)) _).1 = _
    rw [show halfTan 1 (chordPoint false x) = 0 by simp [Twist.halfTan, chordPoint], rot_zero]
  · exact congrArg Prod.fst (Twist.twist_of_le _ _ 1 (by rw [sq_chordPoint, radiusSq]; linarith))

/-- Outside the cylinder the clasped chords are the two chords. -/
theorem claspPoint_of_le {x : ℝ} (hx : 1 / 4 ≤ x ^ 2) (a : Bool) :
    claspPoint a x = chordPoint a x := by
  refine Prod.ext (fst_twist_chordPoint (Or.inr hx)) ?_
  show (chordPoint a x).2 * claspFactor x = _
  rw [claspFactor, max_eq_right (by linarith)]
  ring

/-- The two rows of the clasped chords do not meet. -/
theorem claspPoint_ne (x y : ℝ) : claspPoint true x ≠ claspPoint false y := by
  intro h
  have h0 : (claspPoint true x).1 = (claspPoint false y).1 := congrArg _ h
  have h1 : (twist 1 (chordPoint true x)).1 = (twist 1 (chordPoint false y)).1 := h0
  rcases lt_or_ge (x ^ 2) (1 / 4) with hx | hx
  · obtain ⟨-, hh⟩ := (fst_twist_eq_iff hx.le).1 h1
    have h2 : ((399 / 401) ^ 2 - x ^ 2) / 2 * claspFactor x = 0 * claspFactor y :=
      congrArg Prod.snd h
    rw [zero_mul] at h2
    have h3 : claspFactor x = 0 := (mul_eq_zero.1 h2).resolve_left (by nlinarith)
    have h4 : x ^ 2 = 1 / 25 := le_antisymm
      (not_lt.1 fun c => ((claspFactor_sign hx).2.2 c).ne' h3)
      (not_lt.1 fun c => ((claspFactor_sign hx).1.2 c).ne h3)
    have h5 : (-x) ^ 2 = (1 / 5) ^ 2 := by rw [neg_sq, h4]; norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h6 | h6 <;> rw [h6] at hh <;>
      norm_num [height] at hh
  · rw [fst_twist_chordPoint (Or.inr hx), fst_twist_chordPoint (Or.inl rfl)] at h1
    have := congrArg Prod.snd h1
    norm_num [chordPoint] at this

/-- The clasped chords are continuously differentiable paths. -/
theorem contDiff_clasp (a : Bool) : ContDiff ℝ 1 fun u => claspPoint a (abscissa u) := by
  have h1 : ContDiff ℝ 1 fun u => (twist 1 (chordPoint a (abscissa u))).1 :=
    contDiff_fst.comp ((Twist.contDiff_twist_at _ _ 1).1.comp (contDiff_chord a))
  have h2 : ContDiff ℝ 1 fun u => claspFactor (abscissa u) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_sq_max.comp
      (f := fun u => 1 / 4 - abscissa u ^ 2) (by unfold abscissa; fun_prop)))
  exact h1.prodMk ((contDiff_snd.comp (contDiff_chord a)).mul h2)

/-- The velocity of the clasped chords does not vanish. -/
theorem deriv_clasp_ne (a : Bool) (u : ℝ) : deriv (fun u => claspPoint a (abscissa u)) u ≠ 0 := by
  intro h
  have hd := ((contDiff_clasp a).differentiable one_ne_zero u).hasDerivAt
  rw [h] at hd
  have hx : HasDerivAt abscissa (798 / 401) u :=
    (((hasDerivAt_id u).mul_const (798 / 401 : ℝ)).const_add (-399 / 401)).congr_deriv (one_mul _)
  have hp := ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt).comp_hasDerivAt u hd
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt u hp
  have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt u hp
  rw [map_zero] at hp
  rw [map_zero, map_zero] at h1 h2
  -- the distance from the axis is stationary only over the centre
  have hr : HasDerivAt (fun u => abscissa u ^ 2 + (40 / 401) ^ 2) 0 u := by
    refine (((h1.pow 2).add (h2.pow 2)).congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => ?_)
    exact (sq_claspPoint a (abscissa u)).symm
  have hr' := hr.unique ((hx.pow 2).add_const ((40 / 401 : ℝ) ^ 2))
  have h0 : abscissa u = 0 := by
    norm_num at hr'
    exact hr'
  -- there the twisted chord is stationary too
  have hz : HasDerivAt (fun u => (chordPoint a (abscissa u)).2) 0 u := by
    cases a
    · exact hasDerivAt_const u (0 : ℝ)
    · refine (((hx.pow 2).const_sub ((399 / 401 : ℝ) ^ 2)).div_const 2).congr_deriv ?_
      simp [h0]
  have ht : HasDerivAt (fun u => twist 1 (chordPoint a (abscissa u))) 0 u := hp.prodMk hz
  have hS := (Twist.contDiff_twist_at contDiff_rate radiusSq 1).2.differentiable one_ne_zero
  have hc := (hS (twist 1 (chordPoint a (abscissa u)))).hasFDerivAt.comp_hasDerivAt u ht
  rw [map_zero] at hc
  refine deriv_chord_ne a u
    (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).deriv
  exact ((twist 1).symm_apply_apply (chordPoint a (abscissa u))).symm

/-- The two chords with a clasp. -/
noncomputable def clasped : BallTangle ends signs signs_balanced where
  onCircle := chords.onCircle
  N := rowsObj
  emb := arcMap rowsObj (fun t u => claspPoint (row t) (abscissa u)) 0
  isEmbedding := isEmbedding_arcMap rowsObj rfl _ _
    (fun t => (contDiff_clasp (row t)).continuous.comp continuous_subtype_val) (by
      intro t t' u u' h
      have ht : row t = row t' := by
        cases ht : row t <;> cases ht' : row t' <;> rw [ht, ht'] at h
        exacts [(claspPoint_ne _ _ h.symm).elim, (claspPoint_ne _ _ h).elim]
      rw [ht] at h
      have h0 : (claspPoint (row t') (abscissa u)).1 = (claspPoint (row t') (abscissa u')).1 :=
        congrArg _ h
      have h1 := injective_fst_twist (row t') h0
      refine ⟨?_, Subtype.ext (by simp only [abscissa] at h1; linarith)⟩
      rw [eq_of_row (t := t), eq_of_row (t := t')]
      simp only [ht])
  boundary i := by
    have h : chords.emb (rowsObj.boundary (.inr i)) = (ends i, 0) := chords.boundary i
    rw [← h]
    rcases i with ⟨a, b⟩
    cases b
    · rw [boundary_inr_of_not_isPlus rowsObj (y := ((a, false) : Bool × Bool)) rfl]
      exact claspPoint_of_le (by norm_num [abscissa]) _
    · rw [boundary_inr_of_isPlus rowsObj (y := ((a, true) : Bool × Bool)) rfl]
      exact claspPoint_of_le (by norm_num [abscissa]) _
  interior x hx := by
    have h := chords.interior x hx
    obtain ⟨t, u, rfl, -, -⟩ := exists_of_notMem_range_boundary rowsObj rfl hx
    have h' : (chordPoint (row t) (abscissa u)).1.1 ^ 2 +
      (chordPoint (row t) (abscissa u)).1.2 ^ 2 + (chordPoint (row t) (abscissa u)).2 ^ 2 < 1 := h
    rw [sq_chordPoint] at h'
    rw [arcMap_inl, sq_claspPoint]
    show _ + ((chordPoint (row t) (abscissa u)).2 * claspFactor (abscissa u)) ^ 2 < 1
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (sq_claspFactor_le (abscissa u))
      (sq_nonneg (chordPoint (row t) (abscissa u)).2)]
  regular := ⟨fun t => ⟨fun u => claspPoint (row t) (abscissa u), contDiff_clasp _,
    deriv_clasp_ne _, fun _ => rfl⟩, fun j => j.elim0⟩

/-- The clasped chords are drawn like the pushed ones. -/
theorem fst_clasped_emb (y : rowsObj.space) : (clasped.emb y).1 = (twist 1 (chords.emb y)).1 := by
  rcases y with ⟨t, u⟩ | ⟨j, -⟩
  · rfl
  · exact j.elim0

/-- The clasped chords have exactly two double points over the disc. -/
theorem ncard_doublePoints_clasped :
    ({x | ∃ y y', y ≠ y' ∧ (clasped.emb y).1 = x ∧ (clasped.emb y').1 = x} ∩ disc).ncard = 2 :=
  (congrArg (fun f : rowsObj.space → ℝ × ℝ =>
    ({x | ∃ y y', y ≠ y' ∧ f y = x ∧ f y' = x} ∩ disc).ncard) (funext fst_clasped_emb)).trans
    ncard_doublePoints

/-- The parts of the chords over the disc: the middle pieces, from the abscissa `-1 / 2` to
`1 / 2`, the upper one first. -/
noncomputable def middle (k : Fin 2) (u : unitInterval) : rowsObj.space :=
  .inl ⟨.inr ⟨(k == 0, false), by cases (k == 0) <;> rfl⟩,
    ⟨((u : ℝ) - 1 / 2 + 399 / 401) * (401 / 798), by nlinarith [u.2.1], by nlinarith [u.2.2]⟩⟩

/-- The distance of a middle piece from the axis. -/
theorem sq_middle (k : Fin 2) (u : unitInterval) :
    (chords.emb (middle k u)).1.1 ^ 2 + (chords.emb (middle k u)).1.2 ^ 2 =
      ((u : ℝ) - 1 / 2) ^ 2 + (40 / 401) ^ 2 := by
  refine (sq_chordPoint _ _).trans ?_
  simp only [abscissa]
  ring

/-- The middle pieces are the arcs over the disc of every tangle that keeps, on the chords, the
distance from the axis. -/
theorem hasArcs_middle (f : rowsObj.space → (ℝ × ℝ) × ℝ)
    (h : ∀ y, (f y).1.1 ^ 2 + (f y).1.2 ^ 2 =
      (chords.emb y).1.1 ^ 2 + (chords.emb y).1.2 ^ 2) :
    (∀ k, IsEmbedding (middle k)) ∧
      Pairwise (fun k l => Disjoint (range (middle k)) (range (middle l))) ∧
      (⋃ k, range (middle k)) = {y | (f y).1 ∈ disc} ∧
      ∀ k u, (f (middle k u)).1 ∈ frontier disc ↔ u = 0 ∨ u = 1 := by
  have hinj : ∀ k l u v, middle k u = middle l v → k = l ∧ u = v := by
    intro k l u v e
    have e1 := congrArg (fun x => (chords.emb x).1) e
    have eu : abscissa (((u : ℝ) - 1 / 2 + 399 / 401) * (401 / 798)) =
        abscissa (((v : ℝ) - 1 / 2 + 399 / 401) * (401 / 798)) := congrArg Prod.fst e1
    have ek : (if (k == 0) then (40 / 401 : ℝ) else -40 / 401) =
        if (l == 0) then 40 / 401 else -40 / 401 := congrArg Prod.snd e1
    refine ⟨?_, Subtype.ext (by simp only [abscissa] at eu; linarith)⟩
    fin_cases k <;> fin_cases l <;> first | rfl | norm_num at ek
  refine ⟨fun k => ?_, fun k l hkl => ?_, ?_, fun k u => ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ fun u v e => (hinj k k u v e).2).isEmbedding
    exact continuous_inl.comp (continuous_sigmaMk.comp (by fun_prop))
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, e⟩
    exact hkl (hinj k l u v e.symm).1
  · ext y
    show _ ↔ (f y).1.1 ^ 2 + (f y).1.2 ^ 2 ≤ radiusSq
    rw [h, mem_iUnion]
    constructor
    · rintro ⟨k, u, rfl⟩
      rw [sq_middle, radiusSq]
      nlinarith [u.2.1, u.2.2]
    · intro hy
      rcases y with ⟨t, w⟩ | ⟨j, -⟩
      swap
      · exact j.elim0
      have hy' : abscissa w ^ 2 + (40 / 401) ^ 2 ≤ radiusSq := (sq_chordPoint _ _).ge.trans hy
      rw [radiusSq] at hy'
      refine ⟨if row t then 0 else 1, ⟨abscissa w + 1 / 2, by nlinarith, by nlinarith⟩, ?_⟩
      conv_rhs => rw [eq_of_row (t := t)]
      refine congrArg Sum.inl (Sigma.ext ?_ (heq_of_eq ?_))
      · cases row t <;> rfl
      · exact Subtype.ext (by simp only [abscissa]; ring)
  · rw [mem_frontier_disc, h, sq_middle, radiusSq]
    constructor
    · intro e
      have e' : (u : ℝ) * ((u : ℝ) - 1) = 0 := by linarith
      rcases mul_eq_zero.1 e' with e' | e'
      · exact Or.inl (Subtype.ext e')
      · exact Or.inr (Subtype.ext (sub_eq_zero.1 e'))
    · rintro (rfl | rfl) <;> norm_num

/-- The middle pieces end where neither the push nor the clasp moves the chords. -/
theorem emb_middle_end (k : Fin 2) {u : unitInterval} (hu : u = 0 ∨ u = 1) :
    pushed.emb (middle k u) = chords.emb (middle k u) ∧
      clasped.emb (middle k u) = chords.emb (middle k u) := by
  have hx : (1 / 4 : ℝ) ≤ abscissa (((u : ℝ) - 1 / 2 + 399 / 401) * (401 / 798)) ^ 2 := by
    rcases hu with rfl | rfl <;> norm_num [abscissa]
  exact ⟨Prod.ext (fst_twist_chordPoint (Or.inr hx)) rfl, claspPoint_of_le hx _⟩

/-- The chords have no double points. -/
theorem injective_fst_chords : Function.Injective fun y => (chords.emb y).1 := by
  intro y y' e
  refine chords.isEmbedding.injective ?_
  have e : (chords.emb y).1 = (chords.emb y').1 := e
  rcases y with ⟨t, w⟩ | ⟨j, -⟩
  swap
  · exact j.elim0
  rcases y' with ⟨t', w'⟩ | ⟨j, -⟩
  swap
  · exact j.elim0
  have e2 : (if row t then (40 / 401 : ℝ) else -40 / 401) =
      if row t' then 40 / 401 else -40 / 401 := congrArg Prod.snd e
  have ht : row t = row t' := by
    revert e2
    cases row t <;> cases row t' <;> intro e2 <;> first | rfl | norm_num at e2
  refine Prod.ext e ?_
  show (if row t then _ else _ : ℝ) = if row t' then _ else _
  rw [ht, show abscissa w = abscissa w' from congrArg Prod.fst e]

/-- The row of a point of the chords. -/
def rowOf (y : rowsObj.space) : Bool := Sum.elim (fun z => row z.1) (fun _ => false) y

/-- The row is locally constant. -/
theorem continuous_rowOf : Continuous rowOf :=
  Continuous.sumElim
    (continuous_sigma fun t => (continuous_const : Continuous fun _ : unitInterval => row t))
    continuous_const

/-- The clasped chords cross twice over the disc, once with the one chord above and once with the
other. -/
theorem exists_clasp : ∃ y z y' z' : rowsObj.space,
    rowOf y = true ∧ rowOf z = false ∧ rowOf y' = true ∧ rowOf z' = false ∧
      (clasped.emb y).1 = (clasped.emb z).1 ∧ (clasped.emb y).1 ∈ disc ∧
      (clasped.emb y).2 < (clasped.emb z).2 ∧
      (clasped.emb y').1 = (clasped.emb z').1 ∧ (clasped.emb y').1 ∈ disc ∧
      (clasped.emb z').2 < (clasped.emb y').2 := by
  have hc : ContinuousOn height univ := by unfold height; fun_prop
  obtain ⟨a, ha, ha'⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (hc.mono (subset_univ _))
    (show (40 / 401 : ℝ) ∈ Ioo (height 0) (height (1 / 5)) by norm_num [height])
  obtain ⟨b, hb, hb'⟩ := intermediate_value_Ioo' (by norm_num : (1 / 5 : ℝ) ≤ 1 / 2)
    (hc.mono (subset_univ _))
    (show (40 / 401 : ℝ) ∈ Ioo (height (1 / 2)) (height (1 / 5)) by norm_num [height])
  have hpt : ∀ (r : Bool) (x : ℝ), 0 < x → x < 1 / 2 →
      ∃ y, rowOf y = r ∧ clasped.emb y = claspPoint r (-x) := by
    intro r x h0 h1
    refine ⟨.inl ⟨.inr ⟨(r, false), by cases r <;> rfl⟩,
      ⟨(-x + 399 / 401) * (401 / 798), by nlinarith, by nlinarith⟩⟩, rfl, ?_⟩
    show claspPoint r (abscissa _) = _
    simp only [abscissa]
    ring_nf
  have hmeet : ∀ x : ℝ, 0 < x → x < 1 / 2 → height x = 40 / 401 →
      (claspPoint true (-x)).1 = (claspPoint false (-x)).1 ∧ (claspPoint true (-x)).1 ∈ disc := by
    intro x h0 h1 hx
    refine ⟨(fst_twist_eq_iff (by nlinarith)).2 ⟨rfl, by rw [neg_neg]; exact hx⟩, ?_⟩
    show _ ^ 2 + _ ^ 2 ≤ radiusSq
    rw [sq_claspPoint, radiusSq]
    nlinarith
  obtain ⟨y, hy, ey⟩ := hpt true a ha.1 (by linarith [ha.2])
  obtain ⟨z, hz, ez⟩ := hpt false a ha.1 (by linarith [ha.2])
  obtain ⟨y', hy', ey'⟩ := hpt true b (by linarith [hb.1]) hb.2
  obtain ⟨z', hz', ez'⟩ := hpt false b (by linarith [hb.1]) hb.2
  obtain ⟨h1, h2⟩ := hmeet a ha.1 (by linarith [ha.2]) ha'
  obtain ⟨h3, h4⟩ := hmeet b (by linarith [hb.1]) hb.2 hb'
  refine ⟨y, z, y', z', hy, hz, hy', hz', ?_⟩
  rw [ey, ez, ey', ez']
  refine ⟨h1, h2, ?_, h3, h4, ?_⟩
  · show ((399 / 401) ^ 2 - (-a) ^ 2) / 2 * claspFactor (-a) < 0 * claspFactor (-a)
    rw [zero_mul]
    exact mul_neg_of_pos_of_neg (by nlinarith [ha.1, ha.2])
      ((claspFactor_sign (by nlinarith [ha.1, ha.2])).1.2 (by nlinarith [ha.1, ha.2]))
  · show 0 * claspFactor (-b) < ((399 / 401) ^ 2 - (-b) ^ 2) / 2 * claspFactor (-b)
    rw [zero_mul]
    exact mul_pos (by nlinarith [hb.1, hb.2])
      ((claspFactor_sign (by nlinarith [hb.1, hb.2])).2.2 (by nlinarith [hb.1, hb.2]))

end KhovanovRozansky.TangencyModel
