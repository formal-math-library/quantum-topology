/-
The pictures of the framed Homfly relations, seen from above.
-/
import Canon.Lemmas.Homfly.AxisStrands
import Canon.Lemmas.Homfly.DiagramSkein.Basic
import Canon.Lemmas.Knot.BallTangleCurves
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The pictures of the Homfly relations from above

The framed strands of the standard crossings, of the oriented smoothing and of the small circle have
a vertical field, and their vertical projections are immersed, with one transversal double point at
most.  Away from the middle the crossings and the smoothing are the four half axes.

## Main definitions

* `Homfly.IsPlanePicture P`: framed strands with a vertical field that are regular from above.
* `Homfly.halfAxes`: the framed points of the four half axes.
* `Homfly.middle`: the framed points over the middle square.

## Main results

* `Homfly.isPlanePicture_of_mem_crossings`, `Homfly.isPlanePicture_of_mem_circles`: the pictures,
  and their points away from the middle.
-/

open Diagram Knot Knot.BallCurve Set
open scoped ContDiff

noncomputable section

namespace Homfly

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The framed strands `P` have a vertical field, lie in the horizontal plane or close to the
origin, and are regular from above. -/
structure IsPlanePicture (P : Set (R3 × R3 × R3)) : Prop where
  /-- The field is vertical. -/
  vertical : ∀ q ∈ P, ∃ e b : ℝ, 0 < e ∧ q.2.2 = e • Homfly.vertical + b • q.2.1
  /-- The strands are flat or small. -/
  flat : ∀ q ∈ P, q.1 2 = 0 ∨ ∀ k, |q.1 k| ≤ 1
  /-- The strands are nowhere vertical. -/
  ne_zero : ∀ q ∈ P, vertProj q.2.1 ≠ 0
  /-- The double points are transversal. -/
  transversal : ∀ q ∈ P, ∀ q' ∈ P, vertProj q.1 = vertProj q'.1 → q.1 ≠ q'.1 →
    LinearIndependent ℝ ![vertProj q.2.1, vertProj q'.2.1]
  /-- There are no triple points. -/
  no_triple : ∀ q ∈ P, ∀ q' ∈ P, ∀ q'' ∈ P, vertProj q.1 = vertProj q'.1 →
    vertProj q'.1 = vertProj q''.1 → q.1 = q'.1 ∨ q'.1 = q''.1 ∨ q.1 = q''.1

/-- Flat strands with an embedded projection are regular from above. -/
private theorem isPlanePicture_of_flat {P : Set (R3 × R3 × R3)}
    (hv : ∀ q ∈ P, ∃ e b : ℝ, 0 < e ∧ q.2.2 = e • vertical + b • q.2.1)
    (h2 : ∀ q ∈ P, q.1 2 = 0) (h0 : ∀ q ∈ P, vertProj q.2.1 ≠ 0) : IsPlanePicture P := by
  have h : ∀ q ∈ P, ∀ q' ∈ P, vertProj q.1 = vertProj q'.1 → q.1 = q'.1 := fun q hq q' hq' e => by
    have e0 : q.1 0 = q'.1 0 := congrArg (fun v => v 0) e
    have e1 : q.1 1 = q'.1 1 := congrArg (fun v => v 1) e
    ext i
    fin_cases i
    exacts [e0, e1, (h2 q hq).trans (h2 q' hq').symm]
  exact ⟨hv, fun q hq => Or.inl (h2 q hq), h0,
    fun q hq q' hq' e hne => absurd (h q hq q' hq' e) hne,
    fun q hq q' hq' _ _ e _ => Or.inl (h q hq q' hq' e)⟩

/-- The vertical projection in coordinates. -/
private theorem vertProj_vec (a b d : ℝ) : vertProj (vec a b d) = !₂[a, b] := by
  ext i
  fin_cases i <;> simp [vertProj]

/-- The strands of a crossing of height `h` are regular from above. -/
private theorem isPlanePicture_cross {h : ℝ} (hh : |h| ≤ 1) :
    IsPlanePicture (framedPointsOn (AxisStrands.overCurve h) (fun _ => vertical) univ ∪
      framedPointsOn (AxisStrands.underCurve h) (fun _ => vertical) univ) := by
  set P := framedPointsOn (AxisStrands.overCurve h) (fun _ => vertical) univ ∪
    framedPointsOn (AxisStrands.underCurve h) (fun _ => vertical) univ with hP
  have hd : ∀ t, HasDerivAt (fun t => h * Skein.hill t) (h * deriv Skein.hill t) t := fun t =>
    ((Skein.contDiff_hill.differentiable (by simp)) t).hasDerivAt.const_mul h
  -- the points of the two strands
  have key : ∀ q ∈ P, ∃ t a z, 0 < a ∧
      ((q.1 = vec t 0 (h * Skein.hill t) ∧ q.2.1 = vec a 0 z) ∨
        (q.1 = vec 0 t (-(h * Skein.hill t)) ∧ q.2.1 = vec 0 a z)) := by
    rintro q (⟨t, -, a, e, b, ha, -, rfl⟩ | ⟨t, -, a, e, b, ha, -, rfl⟩)
    · refine ⟨t, a, a * (h * deriv Skein.hill t), ha, Or.inl ⟨rfl, ?_⟩⟩
      have h1 := (hasDerivAt_vec (hasDerivAt_id' t) (hasDerivAt_const t 0) (hd t)).deriv
      change a • deriv (fun t => vec t 0 (h * Skein.hill t)) t = _
      rw [h1, smul_vec, mul_one, mul_zero]
    · refine ⟨t, a, a * -(h * deriv Skein.hill t), ha, Or.inr ⟨rfl, ?_⟩⟩
      have h1 := (hasDerivAt_vec (hasDerivAt_const t 0) (hasDerivAt_id' t) (hd t).fun_neg).deriv
      change a • deriv (fun t => vec 0 t (-(h * Skein.hill t))) t = _
      rw [h1, smul_vec, mul_one, mul_zero]
  have hsmall : ∀ t : ℝ, h * Skein.hill t = 0 ∨ |t| ≤ 1 ∧ |h * Skein.hill t| ≤ 1 := fun t => by
    rcases le_total 1 |t| with h1 | h1
    · exact Or.inl (by rw [Skein.hill_of_one_le h1, mul_zero])
    · refine Or.inr ⟨h1, ?_⟩
      rw [abs_mul, abs_of_nonneg (Skein.hill_nonneg t)]
      exact mul_le_one₀ hh (Skein.hill_nonneg t) (Skein.hill_le_one t)
  have hli : ∀ {a b : ℝ}, 0 < a → 0 < b →
      LinearIndependent ℝ ![(!₂[a, 0] : EuclideanSpace ℝ (Fin 2)), !₂[0, b]] := fun ha hb => by
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have e0 := congrArg (fun v => v 0) hxy
    have e1 := congrArg (fun v => v 1) hxy
    simp [ha.ne', hb.ne'] at e0 e1
    exact ⟨e0, e1⟩
  have h01 : ∀ {s t : ℝ}, (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[0, t] → s = 0 ∧ t = 0 :=
    fun e => ⟨by simpa using congrArg (fun v => v 0) e, by
      simpa using (congrArg (fun v => v 1) e).symm⟩
  have h00 : ∀ {s t : ℝ}, (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[t, 0] → s = t :=
    fun e => by simpa using congrArg (fun v => v 0) e
  have h11 : ∀ {s t : ℝ}, (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) = !₂[0, t] → s = t :=
    fun e => by simpa using congrArg (fun v => v 1) e
  refine ⟨?_, fun q hq => ?_, fun q hq => ?_, fun q hq q' hq' e hne => ?_,
    fun q hq q' hq' q'' hq'' e e' => ?_⟩
  · rintro q (⟨t, -, a, e, b, ha, he, rfl⟩ | ⟨t, -, a, e, b, ha, he, rfl⟩) <;>
      exact ⟨e, b / a, he, by rw [smul_smul, div_mul_cancel₀ _ ha.ne']⟩
  · obtain ⟨t, a, z, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := key q hq <;> rw [h1]
    · rcases hsmall t with h2 | ⟨h2, h3⟩
      · exact Or.inl (by simp [h2])
      · exact Or.inr fun k => by fin_cases k <;> simp [-abs_mul, h2, h3]
    · rcases hsmall t with h2 | ⟨h2, h3⟩
      · exact Or.inl (by simp [h2])
      · exact Or.inr fun k => by fin_cases k <;> simp [-abs_mul, h2, h3]
  · obtain ⟨t, a, z, ha, ⟨-, h1⟩ | ⟨-, h1⟩⟩ := key q hq <;> rw [h1, vertProj_vec] <;> intro h0
    · exact ha.ne' (by simpa using congrArg (fun v => v 0) h0)
    · exact ha.ne' (by simpa using congrArg (fun v => v 1) h0)
  · obtain ⟨t, a, z, ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := key q hq <;>
      obtain ⟨t', a', z', ha', ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ := key q' hq' <;>
      rw [h1, h1', vertProj_vec, vertProj_vec] at e <;> rw [h2, h2', vertProj_vec, vertProj_vec]
    · exact absurd (by rw [h1, h1', h00 e]) hne
    · exact hli ha ha'
    · exact LinearIndependent.pair_symm_iff.1 (hli ha' ha)
    · exact absurd (by rw [h1, h1', h11 e]) hne
  · obtain ⟨t, a, z, ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := key q hq <;>
      obtain ⟨t', a', z', ha', ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ := key q' hq' <;>
      obtain ⟨t'', a'', z'', ha'', ⟨h1'', h2''⟩ | ⟨h1'', h2''⟩⟩ := key q'' hq'' <;>
      rw [h1, h1', vertProj_vec, vertProj_vec] at e <;>
      rw [h1', h1'', vertProj_vec, vertProj_vec] at e' <;> rw [h1, h1', h1'']
    · exact Or.inl (by rw [h00 e])
    · exact Or.inl (by rw [h00 e])
    · exact Or.inr (Or.inr (by rw [(h01 e).1, (h01 e'.symm).1]))
    · exact Or.inr (Or.inl (by rw [h11 e']))
    · exact Or.inr (Or.inl (by rw [h00 e']))
    · exact Or.inr (Or.inr (by rw [(h01 e.symm).2, (h01 e').2]))
    · exact Or.inl (by rw [h11 e])
    · exact Or.inl (by rw [h11 e])

/-- The framed points of the four half axes, with the vertical field. -/
def halfAxes : Set (R3 × R3 × R3) :=
  {q | ∃ d, (d = AxisStrands.axisOne ∨ d = AxisStrands.axisTwo) ∧ ∃ t a e b : ℝ, 2 < |t| ∧ 0 < a ∧
    0 < e ∧ q = (t • d, a • d, e • vertical + b • d)}

/-- The framed points over the middle square. -/
def middle : Set (R3 × R3 × R3) :=
  {q | |q.1 0| ≤ 2 ∧ |q.1 1| ≤ 2}

/-- Strands along the axes, with the vertical field, are the four half axes away from the
middle. -/
private theorem sdiff_middle_eq_halfAxes {n : ℕ} (S : AxisStrands.Strands n)
    (hf : ∀ i t, S.field i t = vertical) (hs : ∀ i t, |t| ≤ 2 → |S.curve i t 0| ≤ 2 ∧
      |S.curve i t 1| ≤ 2) (hI : ∀ d, (d = AxisStrands.axisOne ∨ d = AxisStrands.axisTwo) →
      d ∈ range S.dirIn ∧ d ∈ range S.dirOut) :
    (⋃ i, framedPointsOn (S.curve i) (S.field i) univ) \ middle = halfAxes := by
  have hbig : ∀ d, (d = AxisStrands.axisOne ∨ d = AxisStrands.axisTwo) → ∀ t : ℝ, 2 < |t| →
      ¬ (|(t • d) 0| ≤ 2 ∧ |(t • d) 1| ≤ 2) := by
    rintro d (rfl | rfl) t ht ⟨h0, h1⟩
    · simp [AxisStrands.axisOne] at h0
      linarith
    · simp [AxisStrands.axisTwo] at h1
      linarith
  ext q
  constructor
  · rintro ⟨hq, hm⟩
    obtain ⟨i, t, -, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
    have ht : 2 < |t| := not_le.1 fun h => hm (hs i t h)
    rcases lt_abs.1 ht with h | h
    · exact ⟨_, (S.isAxis i).2, t, a, e, b, ht, ha, he,
        by rw [hf, S.eq_out i t h.le, S.deriv_out i h]⟩
    · exact ⟨_, (S.isAxis i).1, t, a, e, b, ht, ha, he,
        by rw [hf, S.eq_in i t (by linarith), S.deriv_in i (by linarith)]⟩
  · rintro ⟨d, hd, t, a, e, b, ht, ha, he, rfl⟩
    refine ⟨mem_iUnion.2 ?_, hbig d hd t ht⟩
    rcases lt_abs.1 ht with h | h
    · obtain ⟨i, rfl⟩ := (hI d hd).2
      exact ⟨i, t, mem_univ t, a, e, b, ha, he,
        by rw [hf, S.eq_out i t h.le, S.deriv_out i h]⟩
    · obtain ⟨i, rfl⟩ := (hI d hd).1
      exact ⟨i, t, mem_univ t, a, e, b, ha, he,
        by rw [hf, S.eq_in i t (by linarith), S.deriv_in i (by linarith)]⟩

/-- A union over two indices. -/
private theorem iUnion_two {α : Type*} (s : Fin 2 → Set α) : ⋃ i, s i = s 0 ∪ s 1 := by
  ext x
  simp [Fin.exists_fin_two]

/-- The strands of the crossings away from the middle. -/
private theorem cross_sdiff_middle {h : ℝ} (hh : h = 1 ∨ h = -1) :
    (framedPointsOn (AxisStrands.overCurve h) (fun _ => vertical) univ ∪
      framedPointsOn (AxisStrands.underCurve h) (fun _ => vertical) univ) \ middle = halfAxes := by
  refine (congrArg (· \ middle) (iUnion_two _).symm).trans
    (sdiff_middle_eq_halfAxes (AxisStrands.crossStrands h hh) (fun _ _ => rfl)
      (fun i t ht => ?_) ?_)
  · fin_cases i <;>
      simp [AxisStrands.crossStrands, AxisStrands.overCurve, AxisStrands.underCurve, ht]
  · rintro d (rfl | rfl)
    exacts [⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩]

/-- The strands of the smoothing away from the middle. -/
private theorem orientedSmoothing_sdiff_middle : orientedSmoothing \ middle = halfAxes := by
  refine (congrArg (· \ middle) (iUnion_two _).symm).trans
    (sdiff_middle_eq_halfAxes AxisStrands.smoothStrands (fun _ _ => rfl) (fun i t ht => ?_) ?_)
  · have h1 : |t - Skein.smoothAbs t| ≤ 4 ∧ |t + Skein.smoothAbs t| ≤ 4 := by
      have h2 := Skein.smoothAbs_pos t
      have h3 := abs_le.1 ht
      rcases le_total (3 / 2) |t| with h4 | h4
      · rw [Skein.smoothAbs_eq_abs_of_le h4, abs_le, abs_le]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [abs_nonneg t]
      · have h5 := Skein.smoothAbs_le t
        have h6 := abs_le.1 h4
        rw [abs_le, abs_le]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    have h2 : |(t - Skein.smoothAbs t) / 2| ≤ 2 ∧ |(t + Skein.smoothAbs t) / 2| ≤ 2 := by
      rw [abs_div, abs_div, abs_two]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    fin_cases i
    · simpa [AxisStrands.smoothStrands, AxisStrands.smoothingArc_eq] using h2
    · simpa [AxisStrands.smoothStrands, AxisStrands.smoothingArc_eq, ← sub_eq_add_neg] using h2.symm
  · rintro d (rfl | rfl)
    exacts [⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩]

/-- The arcs of the smoothing are nowhere vertical. -/
private theorem vertProj_deriv_smoothingArc {σ t a : ℝ} (ha : 0 < a) :
    vertProj (a • deriv (smoothingArc σ) t) ≠ 0 := fun h0 => by
  have h1 := AxisStrands.deriv_sum_of (AxisStrands.contDiff_smoothingArc σ)
    (fun t => by simp [AxisStrands.smoothingArc_eq]; ring) t
  have e0 : a * deriv (smoothingArc σ) t 0 = 0 := congrArg (fun v => v 0) h0
  have e1 : a * deriv (smoothingArc σ) t 1 = 0 := congrArg (fun v => v 1) h0
  rw [(mul_eq_zero.1 e0).resolve_left ha.ne', (mul_eq_zero.1 e1).resolve_left ha.ne'] at h1
  norm_num at h1

/-- The crossings and the smoothing are regular from above, and the four half axes away from the
middle. -/
theorem isPlanePicture_of_mem_crossings {P : Set (R3 × R3 × R3)}
    (hP : P ∈ ({positiveCrossing, negativeCrossing, orientedSmoothing} : Set _)) :
    IsPlanePicture P ∧ P \ middle = halfAxes := by
  rcases hP with rfl | rfl | rfl
  · have h := isPlanePicture_cross (h := 1) (by simp)
    have h' := cross_sdiff_middle (h := 1) (Or.inl rfl)
    rw [AxisStrands.overCurve_one, AxisStrands.underCurve_one] at h h'
    exact ⟨h, h'⟩
  · have h := isPlanePicture_cross (h := -1) (by simp)
    have h' := cross_sdiff_middle (h := -1) (Or.inr rfl)
    rw [AxisStrands.overCurve_neg_one, AxisStrands.underCurve_neg_one] at h h'
    exact ⟨h, h'⟩
  · refine ⟨isPlanePicture_of_flat ?_ ?_ ?_, orientedSmoothing_sdiff_middle⟩
    · rintro q (⟨t, -, a, e, b, ha, he, rfl⟩ | ⟨t, -, a, e, b, ha, he, rfl⟩) <;>
        exact ⟨e, b / a, he, by rw [smul_smul, div_mul_cancel₀ _ ha.ne']⟩
    · rintro q (⟨t, -, a, e, b, ha, he, rfl⟩ | ⟨t, -, a, e, b, ha, he, rfl⟩) <;>
        simp [AxisStrands.smoothingArc_eq]
    · rintro q (⟨t, -, a, e, b, ha, he, rfl⟩ | ⟨t, -, a, e, b, ha, he, rfl⟩) <;>
        exact vertProj_deriv_smoothingArc ha

/-- The empty picture and the small circle are regular from above, and have no point away from the
middle. -/
theorem isPlanePicture_of_mem_circles {P : Set (R3 × R3 × R3)}
    (hP : P ∈ ({∅, trivialCircle} : Set (Set (R3 × R3 × R3)))) :
    IsPlanePicture P ∧ P \ middle = ∅ := by
  rcases hP with rfl | rfl
  · exact ⟨⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim,
      fun _ h => h.elim⟩, empty_sdiff _⟩
  · have hu : ⇑(unknot) = fun _ => unknotCurve := rfl
    refine ⟨isPlanePicture_of_flat ?_ ?_ ?_, sdiff_eq_empty.2 ?_⟩
    · rintro q ⟨t, -, a, e, b, ha, he, rfl⟩
      exact ⟨e, b / a, he, by rw [smul_smul, div_mul_cancel₀ _ ha.ne']⟩
    · rintro q ⟨t, -, a, e, b, ha, he, rfl⟩
      simp [hu, unknotCurve]
    · rintro q ⟨t, -, a, e, b, ha, he, rfl⟩ h0
      rw [hu, (hasDerivAt_unknotCurve t).deriv] at h0
      have e0 : a * -Real.sin t = 0 := congrArg (fun v => v 0) h0
      have e1 : a * Real.cos t = 0 := congrArg (fun v => v 1) h0
      have := Real.sin_sq_add_cos_sq t
      rw [neg_eq_zero.1 ((mul_eq_zero.1 e0).resolve_left ha.ne'),
        (mul_eq_zero.1 e1).resolve_left ha.ne'] at this
      norm_num at this
    · rintro q ⟨t, -, a, e, b, ha, he, rfl⟩
      have h0 := Real.abs_cos_le_one t
      have h1 := Real.abs_sin_le_one t
      simp only [middle, hu, unknotCurve, mem_ofPred_eq]
      exact ⟨h0.trans one_le_two, h1.trans one_le_two⟩

end Homfly
