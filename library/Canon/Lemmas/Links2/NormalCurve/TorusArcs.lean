/-
The arcs in which the triangulation of the once-punctured torus cuts the parallels of the meridian.
-/
import Canon.Lemmas.Links2.NormalCurve.TorusCurves
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Normal arcs on the triangulated once-punctured torus

The diagonal and the longitude cut the curve parallel to the meridian at the height `c` into two
straight arcs, one in each face.  Two further arcs in the first face are no normal arcs: one has a
kink, the other one a loop.

## Main definitions

* `Published2.NormalCurve.levelArc c f`: the arc in the face `f`, over the unit interval.
* `Published2.NormalCurve.levelPoint c f`: the same arc in the coordinates of the triangle.
* `Published2.NormalCurve.bentArc c`, `Published2.NormalCurve.loopArc`: the arcs with a kink and
  with a loop.
-/

open scoped Manifold ContDiff Topology
open Set Real Surface

attribute [local instance] finrank_real_complex_fact'

namespace Published2.NormalCurve

/-- The time at which the curve at the height `c` is at the point `t` of its arc in the face `f`. -/
noncomputable def levelTime (c : Ioo (0 : ℝ) 1) (f : Fin 2) (t : ℝ) : ℝ :=
  ![(c : ℝ), 0] f + ![1 - (c : ℝ), c] f * t

/-- The arc in the face `f` of the curve at the height `c`, as a curve which is at the ends of the
arc at the times `0` and `1`. -/
noncomputable def levelArc (c : Ioo (0 : ℝ) 1) (f : Fin 2) (t : ℝ) : puncturedTorus :=
  level c (levelTime c f t)

/-- The barycentric coordinates of the point `t` of the arc in the face `f`. -/
noncomputable def levelCoord (c : ℝ) (f : Fin 2) (t : ℝ) : Fin 3 → ℝ :=
  ![![(1 - c) * (1 - t), (1 - c) * t, c], ![1 - c, c * t, c * (1 - t)]] f

/-- The arc runs in the ideal triangle. -/
theorem levelCoord_mem {c t : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (f : Fin 2) :
    levelCoord c f t ∈ idealTriangle := by
  obtain ⟨h1, h2⟩ := ht
  obtain ⟨h3, h4⟩ := hc
  have h5 : 0 ≤ (1 - c) * t := mul_nonneg (by linarith) h1
  have h6 : 0 ≤ c * t := mul_nonneg h3.le h1
  have h7 : 0 ≤ (1 - c) * (1 - t) := mul_nonneg (by linarith) (by linarith)
  have h8 : 0 ≤ c * (1 - t) := mul_nonneg h3.le (by linarith)
  fin_cases f
  · refine ⟨⟨fun i => ?_, ?_⟩, fun i => ne_of_lt ?_⟩
    · fin_cases i <;> simp [levelCoord] <;> nlinarith
    · simp [Fin.sum_univ_three, levelCoord]
      ring
    · fin_cases i <;> simp [levelCoord] <;> nlinarith
  · refine ⟨⟨fun i => ?_, ?_⟩, fun i => ne_of_lt ?_⟩
    · fin_cases i <;> simp [levelCoord] <;> nlinarith
    · simp [Fin.sum_univ_three, levelCoord]
      ring
    · fin_cases i <;> simp [levelCoord] <;> nlinarith

/-- The arc in the face `f` of the curve at the height `c`, in the ideal triangle.  The times
outside the unit interval are moved to its ends. -/
noncomputable def levelPoint (c : Ioo (0 : ℝ) 1) (f : Fin 2) (t : ℝ) : idealTriangle :=
  ⟨levelCoord c f (projIcc 0 1 zero_le_one t), levelCoord_mem c.2 (projIcc 0 1 zero_le_one t).2 f⟩

/-- The coordinates of the arc at the times of the unit interval. -/
theorem levelPoint_coe (c : Ioo (0 : ℝ) 1) (f : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (levelPoint c f t : Fin 3 → ℝ) = levelCoord c f t := by
  change levelCoord c f (projIcc (0 : ℝ) 1 zero_le_one t) = _
  rw [projIcc_of_mem _ ht]

/-- The arc in the triangle is continuous. -/
theorem continuous_levelPoint (c : Ioo (0 : ℝ) 1) (f : Fin 2) : Continuous (levelPoint c f) := by
  have h : Continuous fun t : ℝ => ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases f <;> fin_cases i <;> simp [levelCoord] <;> fun_prop

/-- The characteristic map carries the arc in the triangle to the arc on the torus. -/
theorem faceMap_levelPoint (c : Ioo (0 : ℝ) 1) (f : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IdealTriangulation.puncturedTorus.faceMap f (levelPoint c f t) = levelArc c f t := by
  refine Subtype.ext ?_
  rw [IdealTriangulation.puncturedTorus_faceMap_coe]
  fin_cases f
  · change IdealTriangulation.torusMap 0 _ = _
    rw [IdealTriangulation.torusMap_zero]
    change (Circle.exp (2 * π * ((levelPoint c 0 t : Fin 3 → ℝ) 1 +
      (levelPoint c 0 t : Fin 3 → ℝ) 2)), Circle.exp (2 * π * (levelPoint c 0 t : Fin 3 → ℝ) 2)) =
      (Circle.exp (2 * π * levelTime c 0 t), Circle.exp (2 * π * c))
    rw [levelPoint_coe c 0 ht]
    simp only [levelCoord, levelTime, Matrix.cons_val]
    rw [add_comm]
  · change IdealTriangulation.torusMap 1 _ = _
    rw [IdealTriangulation.torusMap_one]
    change (Circle.exp (2 * π * (levelPoint c 1 t : Fin 3 → ℝ) 1), Circle.exp (2 * π *
      ((levelPoint c 1 t : Fin 3 → ℝ) 1 + (levelPoint c 1 t : Fin 3 → ℝ) 2))) =
      (Circle.exp (2 * π * levelTime c 1 t), Circle.exp (2 * π * c))
    rw [levelPoint_coe c 1 ht]
    simp only [levelCoord, levelTime, Matrix.cons_val]
    rw [zero_add, show (c : ℝ) * t + c * (1 - t) = c by ring]

/-- The arc runs inside the triangle between its ends. -/
theorem levelCoord_pos {c t : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (f : Fin 2)
    (i : Fin 3) : 0 < levelCoord c f t i := by
  have h1 := ht.1
  have h2 := sub_pos.2 ht.2
  have h3 := hc.1
  have h4 := sub_pos.2 hc.2
  fin_cases f <;> fin_cases i <;> simp [levelCoord] <;> nlinarith

/-- The ends of the two arcs lie on the side `2` at the time `0`, and on the sides `1` and `0` at
the time `1`. -/
theorem levelCoord_ends (c : ℝ) (f : Fin 2) :
    levelCoord c f 0 (2 + 2) = 0 ∧ levelCoord c f 1 (![1, 0] f + 2) = 0 := by
  fin_cases f
  · exact ⟨mul_zero _, by simp [levelCoord]⟩
  · exact ⟨mul_zero _, by simp [levelCoord]⟩

/-- The factor of the time in an arc is positive. -/
theorem levelTime_factor_pos (c : Ioo (0 : ℝ) 1) (f : Fin 2) : 0 < ![1 - (c : ℝ), c] f := by
  have h1 := c.2.1
  have h2 := sub_pos.2 c.2.2
  fin_cases f
  · exact h2
  · exact h1

/-- The arcs are smooth. -/
theorem contMDiff_levelArc (c : Ioo (0 : ℝ) 1) (f : Fin 2) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (levelArc c f) :=
  (contMDiff_level c).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff

/-- The arcs have nonzero velocities. -/
theorem velocity_levelArc_ne_zero (c : Ioo (0 : ℝ) 1) (f : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (levelArc c f) (Icc 0 1) t (1 : ℝ) ≠ 0 := by
  have h := (contMDiff_levelArc c f).mdifferentiable (by simp) t
  rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt h]
  refine velocity_ne_zero_of_angle h contMDiff_coordinates.1 (fun _ => rfl)
    ((((hasDerivAt_id t).const_mul (![1 - (c : ℝ), c] f)).const_add (![(c : ℝ), 0] f)).const_mul
      (2 * π)) ?_
  have := levelTime_factor_pos c f
  positivity

/-- An arc in the first face runs at the times from `c` to `1`, and one in the second face at the
times from `0` to `c`. -/
theorem levelTime_mem (c : Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    levelTime c 0 t ∈ Ioo (c : ℝ) 1 ∧ levelTime c 1 t ∈ Ioo 0 (c : ℝ) := by
  have h1 := c.2.1
  have h2 := sub_pos.2 c.2.2
  have h3 := ht.1
  have h4 := sub_pos.2 ht.2
  simp only [levelTime, Matrix.cons_val, mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- Inside the faces the arcs are simple and disjoint. -/
theorem eq_of_levelArc_eq {c d : Ioo (0 : ℝ) 1} {f g : Fin 2} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (h : levelArc c f s = levelArc d g t) : c = d ∧ f = g ∧ s = t := by
  obtain ⟨rfl, k, hk⟩ := eq_of_level_eq h
  have h1 := levelTime_mem c hs
  have h2 := levelTime_mem c ht
  have h3 := c.2.1
  have h4 := c.2.2
  have hI : ∀ f (t : ℝ), t ∈ Ioo (0 : ℝ) 1 → levelTime c f t ∈ Ioo (0 : ℝ) 1 := fun f t ht => by
    have h5 := levelTime_mem c ht
    fin_cases f
    · exact ⟨h3.trans h5.1.1, h5.1.2⟩
    · exact ⟨h5.2.1, h5.2.2.trans h4⟩
  have h5 := hI f s hs
  have h6 := hI g t ht
  have hk0 : k = 0 := by
    have h7 : (-1 : ℝ) < k := by linarith [h5.2, h6.1]
    have h8 : (k : ℝ) < 1 := by linarith [h5.1, h6.2]
    have h9 : -1 < k := by exact_mod_cast h7
    have h10 : k < 1 := by exact_mod_cast h8
    omega
  rw [hk0, Int.cast_zero, add_zero] at hk
  have hfg : f = g := by
    fin_cases f <;> fin_cases g
    · rfl
    · exact absurd hk (h2.2.2.trans h1.1.1).ne
    · exact absurd hk (h1.2.2.trans h2.1.1).ne'
    · rfl
  subst hfg
  refine ⟨rfl, rfl, ?_⟩
  have h7 : ![1 - (c : ℝ), c] f * (t - s) = 0 := by
    simp only [levelTime] at hk
    linarith
  linarith [(mul_eq_zero.1 h7).resolve_left (levelTime_factor_pos c f).ne']

/-- The arcs are simple, and the two ends of an arc are different. -/
theorem injOn_levelArc (c : Ioo (0 : ℝ) 1) (f : Fin 2) : InjOn (levelArc c f) (Icc 0 1) := by
  intro s hs t ht h
  obtain ⟨-, k, hk⟩ := eq_of_level_eq h
  have h1 := levelTime_factor_pos c f
  have h2 : ![1 - (c : ℝ), c] f < 1 := by
    have h3 := c.2.1
    have h4 := c.2.2
    fin_cases f
    · change 1 - (c : ℝ) < 1
      linarith
    · exact h4
  simp only [levelTime] at hk
  generalize ![1 - (c : ℝ), c] f = r at h1 h2 hk
  have h3 : r * (t - s) = k := by linarith
  have h4 : (-1 : ℝ) < k := by nlinarith [hs.1, hs.2, ht.1, ht.2]
  have h5 : (k : ℝ) < 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
  have h6 : -1 < k := by exact_mod_cast h4
  have h7 : k < 1 := by exact_mod_cast h5
  rw [show k = 0 by omega, Int.cast_zero] at h3
  linarith [(mul_eq_zero.1 h3).resolve_left h1.ne']

/-- The two arcs at the height `c` form the closed curve at this height. -/
theorem iUnion_levelArc (c : Ioo (0 : ℝ) 1) : ⋃ f, levelArc c f '' Icc 0 1 = range (level c) := by
  refine Subset.antisymm (iUnion_subset fun f => ?_) ?_
  · rintro _ ⟨t, -, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨t, rfl⟩
    obtain ⟨n, ⟨hn0, hn1⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (one_pos (α := ℝ)) t 0
    have h1 : level c t = level c (t + n • (1 : ℝ)) := ((periodic_level c).zsmul n t).symm
    have h3 := c.2.1
    have h4 := sub_pos.2 c.2.2
    rw [h1]
    generalize t + n • (1 : ℝ) = u at hn0 hn1
    rw [mem_iUnion]
    rcases le_total u c with hu | hu
    · refine ⟨1, u / c, ⟨by positivity, (div_le_one h3).2 hu⟩, congrArg (level c) ?_⟩
      simp only [levelTime, Matrix.cons_val]
      field_simp
      ring
    · refine ⟨0, (u - c) / (1 - c), ⟨div_nonneg (by linarith) h4.le,
        (div_le_one h4).2 (by linarith)⟩, congrArg (level c) ?_⟩
      simp only [levelTime, Matrix.cons_val]
      field_simp
      ring

section Chord

/-- The points of the segments in which the parallels of the meridian meet a face have different
heights. -/
theorem disjoint_segment_levelPoint {c d : Ioo (0 : ℝ) 1} (h : c ≠ d) (f : Fin 2) :
    Disjoint (segment ℝ (levelPoint c f 0 : Fin 3 → ℝ) (levelPoint c f 1))
      (segment ℝ (levelPoint d f 0 : Fin 3 → ℝ) (levelPoint d f 1)) := by
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have key : ∀ e : Ioo (0 : ℝ) 1, ∀ x ∈ segment ℝ (levelPoint e f 0 : Fin 3 → ℝ) (levelPoint e f 1),
      x (![2, 0] f) = ![(e : ℝ), 1 - e] f := by
    rintro e _ ⟨a, b, -, -, hab, rfl⟩
    rw [levelPoint_coe e f h0, levelPoint_coe e f h1]
    fin_cases f
    · change a * (e : ℝ) + b * e = e
      rw [← add_mul, hab, one_mul]
    · change a * (1 - (e : ℝ)) + b * (1 - e) = 1 - e
      rw [← add_mul, hab, one_mul]
  refine disjoint_left.2 fun x hx hx' => h (Subtype.ext ?_)
  have h2 := (key c x hx).symm.trans (key d x hx')
  fin_cases f
  · exact h2
  · exact sub_right_injective h2

/-- The ends of the two arcs at the height `c` are glued to each other. -/
theorem faceMap_levelPoint_ends (c : Ioo (0 : ℝ) 1) :
    IdealTriangulation.puncturedTorus.faceMap 0 (levelPoint c 0 0) =
        IdealTriangulation.puncturedTorus.faceMap 1 (levelPoint c 1 1) ∧
      IdealTriangulation.puncturedTorus.faceMap 0 (levelPoint c 0 1) =
        IdealTriangulation.puncturedTorus.faceMap 1 (levelPoint c 1 0) := by
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  rw [faceMap_levelPoint c 0 h0, faceMap_levelPoint c 0 h1, faceMap_levelPoint c 1 h0,
    faceMap_levelPoint c 1 h1]
  constructor
  · exact congrArg (level c) (by simp [levelTime])
  · have h2 := periodic_level c 0
    rw [zero_add] at h2
    refine Eq.trans (congrArg (level c) ?_) (h2.trans (congrArg (level c) ?_)) <;> simp [levelTime]

/-- The chords in which finitely or infinitely many parallels of the meridian meet the faces: the
chord `p` belongs to the curve `p.1` and the face `p.2`, and it has two ends. -/
noncomputable def levelChord {ι : Type*} (c : ι → Ioo (0 : ℝ) 1) (p : ι × Fin 2) :
    Fin 2 → idealTriangle :=
  ![levelPoint (c p.1) p.2 0, levelPoint (c p.1) p.2 1]

/-- Every end of a chord in a face is glued to an end of the chord in the other face. -/
theorem exists_levelChord_mate {ι : Type*} (c : ι → Ioo (0 : ℝ) 1) (p : ι × Fin 2) (a : Fin 2) :
    ∃ q b, (q, b) ≠ (p, a) ∧ IdealTriangulation.puncturedTorus.faceMap q.2 (levelChord c q b) =
      IdealTriangulation.puncturedTorus.faceMap p.2 (levelChord c p a) := by
  obtain ⟨i, f⟩ := p
  have h := faceMap_levelPoint_ends (c i)
  fin_cases f <;> fin_cases a
  · exact ⟨(i, 1), 1, by simp, h.1.symm⟩
  · exact ⟨(i, 1), 0, by simp, h.2.symm⟩
  · exact ⟨(i, 0), 1, by simp, h.2⟩
  · exact ⟨(i, 0), 0, by simp, h.1⟩

/-- The ends of a chord lie on two different sides of its face. -/
theorem exists_levelChord_sides {ι : Type*} (c : ι → Ioo (0 : ℝ) 1) (p : ι × Fin 2) :
    ∃ k l : Fin 3, k ≠ l ∧ (levelChord c p 0 : Fin 3 → ℝ) (k + 2) = 0 ∧
      (levelChord c p 1 : Fin 3 → ℝ) (l + 2) = 0 := by
  obtain ⟨i, f⟩ := p
  refine ⟨2, ![1, 0] f, by fin_cases f <;> decide, ?_, ?_⟩
  · change (levelPoint (c i) f 0 : Fin 3 → ℝ) _ = 0
    rw [levelPoint_coe _ f (left_mem_Icc.2 zero_le_one)]
    exact (levelCoord_ends _ f).1
  · change (levelPoint (c i) f 1 : Fin 3 → ℝ) _ = 0
    rw [levelPoint_coe _ f (right_mem_Icc.2 zero_le_one)]
    exact (levelCoord_ends _ f).2

end Chord

section Bent

/-- A change of time on the unit interval which is once continuously differentiable, not twice. -/
noncomputable def bentTime (t : ℝ) : ℝ :=
  (2 + (2 * t - 1) + (2 * t - 1) * |2 * t - 1|) / 4

/-- The derivative of the change of time. -/
theorem hasDerivAt_bentTime (t : ℝ) : HasDerivAt bentTime (1 / 2 + |2 * t - 1|) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  have h2 : HasDerivAt (fun t : ℝ => (2 * t - 1) * |2 * t - 1|) (2 * |2 * t - 1| * 2) t :=
    (hasDerivAt_mul_abs (2 * t - 1)).comp t (h := fun t : ℝ => 2 * t - 1) h1
  have h3 : HasDerivAt bentTime ((2 + 2 * |2 * t - 1| * 2) / 4) t :=
    ((h1.const_add 2).add h2).div_const 4
  rwa [show (2 + 2 * |2 * t - 1| * 2) / 4 = 1 / 2 + |2 * t - 1| by ring] at h3

/-- The change of time maps the unit interval to itself and fixes its ends. -/
theorem bentTime_facts : bentTime 0 = 0 ∧ bentTime 1 = 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, bentTime t ∈ Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, bentTime t ∈ Ioo (0 : ℝ) 1 := by
  have h1 : StrictMono bentTime := strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_bentTime t).deriv]
    positivity
  have h2 : bentTime 0 = 0 := by norm_num [bentTime]
  have h3 : bentTime 1 = 1 := by norm_num [bentTime]
  refine ⟨h2, h3, fun t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
  · exact h2 ▸ h1.monotone ht.1
  · exact h3 ▸ h1.monotone ht.2
  · exact h2 ▸ h1 ht.1
  · exact h3 ▸ h1 ht.2

/-- An arc of a parallel of the meridian with a change of time which is not smooth. -/
noncomputable def bentArc (c : Ioo (0 : ℝ) 1) (t : ℝ) : puncturedTorus :=
  levelArc c 0 (bentTime t)

/-- It has nonzero velocities. -/
theorem velocity_bentArc_ne_zero (c : Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (bentArc c) (Icc 0 1) t (1 : ℝ) ≠ 0 := by
  have h : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (bentArc c) t :=
    ((contMDiff_levelArc c 0).mdifferentiable (by simp) _).comp t
      (hasDerivAt_bentTime t).differentiableAt.mdifferentiableAt
  rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt h]
  refine velocity_ne_zero_of_angle h contMDiff_coordinates.1 (fun _ => rfl)
    ((((hasDerivAt_bentTime t).const_mul (![1 - (c : ℝ), c] 0)).const_add
      (![(c : ℝ), 0] 0)).const_mul (2 * π)) ?_
  have := levelTime_factor_pos c 0
  positivity

/-- It is not smooth. -/
theorem not_contMDiffOn_bentArc (c : Ioo (0 : ℝ) 1) :
    ¬ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (bentArc c) (Icc 0 1) := by
  intro h
  set r : ℝ := 2 * π * (1 - c) / 4 with hr
  have hr0 : r ≠ 0 := by
    have := sub_pos.2 c.2.2
    positivity
  -- the sine of the angle, seen from the point at the time `1 / 2`
  have h1 : ContDiffAt ℝ ∞ (fun t => sin (2 * π * levelTime c 0 (bentTime t) -
      2 * π * levelTime c 0 (bentTime (1 / 2)))) (1 / 2) := by
    have h2 := ((contMDiff_imagMul (Circle.exp (-(2 * π * levelTime c 0 (bentTime (1 / 2)))))).comp
      contMDiff_coordinates.1).contMDiffAt.comp (1 / 2 : ℝ)
      (h.contMDiffAt (x := 1 / 2) (Icc_mem_nhds (by norm_num) (by norm_num)))
    convert h2.contDiffAt using 1
    funext t
    change _ = (((Circle.exp (2 * π * levelTime c 0 (bentTime t)) : Circle) : ℂ) * _).im
    rw [← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      sub_eq_add_neg]
  -- in the coordinate `x` with the origin at this time the angle is a multiple of `x + x |x|`
  have h2 : ContDiffAt ℝ 2 (fun x : ℝ => arcsin (sin (r * (x + x * |x|)))) 0 := by
    have h3 : ContDiffAt ℝ ∞ (fun x : ℝ => (x + 1) / 2) 0 := by fun_prop
    have h4 := contDiffAt_infty.1 (ContDiffAt.comp (0 : ℝ) (by rwa [zero_add]) h3) 2
    refine (ContDiffAt.comp (0 : ℝ) (contDiffAt_arcsin (by simp) (by simp))
      h4).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, levelTime, bentTime, Matrix.cons_val]
    congr 2
    rw [show 2 * ((x + 1) / 2) - 1 = x by ring, show (2 : ℝ) * (1 / 2) - 1 = 0 by ring, hr]
    ring
  refine not_contDiffAt_mul_abs (((h2.div_const r).sub contDiffAt_id).congr_of_eventuallyEq ?_)
  have h5 : Continuous fun x : ℝ => r * (x + x * |x|) := by fun_prop
  filter_upwards [h5.continuousAt.preimage_mem_nhds (Icc_mem_nhds (a := -(π / 2)) (b := π / 2)
    (by simp [pi_pos]) (by simp [pi_pos]))] with x hx
  simp only [id_eq]
  rw [arcsin_sin hx.1 hx.2]
  field_simp
  ring

end Bent

section Loop

/-- For a point of the upper half of the unit circle. -/
theorem loop_bound {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 + y ^ 2 = 1) :
    (1 / 2 - y) * (4 * x + y) ≤ 2 ∧ (0 < y → (1 / 2 - y) * (4 * x + y) < 2) := by
  have h1 : x ≤ 1 := by nlinarith
  have h2 : -1 ≤ x := by nlinarith
  have h3 : y ≤ 1 := by nlinarith
  have key : (1 / 2 - y) * (4 * x + y) ≤ 2 - y / 2 := by
    rcases le_total y (1 / 2) with h4 | h4
    · nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h4) (by linarith : 0 ≤ x + 1)]
  exact ⟨by linarith, fun h0 => by linarith⟩

/-- The barycentric coordinates of an arc with a loop, which is a part of a limaçon: the factor
`1 / 2 - sin (π t)` vanishes twice. -/
noncomputable def loopCoord (t : ℝ) : Fin 3 → ℝ :=
  ![1 / 4 - (1 / 2 - sin (π * t)) * (4 * cos (π * t) + sin (π * t)) / 8,
    1 / 4 - (1 / 2 - sin (π * t)) * (4 * -cos (π * t) + sin (π * t)) / 8,
    1 / 2 + (1 / 2 - sin (π * t)) * sin (π * t) / 4]

/-- The last coordinate is between `0` and `1` at all times. -/
theorem loopCoord_two_mem (t : ℝ) : loopCoord t 2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 := neg_one_le_sin (π * t)
  have h2 := sin_le_one (π * t)
  change 1 / 2 + (1 / 2 - sin (π * t)) * sin (π * t) / 4 ∈ Ioo (0 : ℝ) 1
  constructor <;> nlinarith

/-- The arc runs in the ideal triangle, and inside it between its ends. -/
theorem loopCoord_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : loopCoord t ∈ idealTriangle ∧
    (t ∈ Ioo (0 : ℝ) 1 → ∀ i, 0 < loopCoord t i) := by
  have hy : 0 ≤ sin (π * t) := sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, ht.1])
    (by nlinarith [pi_pos, ht.2])
  have h1 := loop_bound hy (cos_sq_add_sin_sq (π * t))
  have h2 := loop_bound hy ((congrArg (· + _) (neg_sq _)).trans (cos_sq_add_sin_sq (π * t)))
  have h3 := loopCoord_two_mem t
  have h0 : 0 ≤ loopCoord t 0 := by
    change 0 ≤ 1 / 4 - (1 / 2 - sin (π * t)) * (4 * cos (π * t) + sin (π * t)) / 8
    linarith [h1.1]
  have h0' : 0 ≤ loopCoord t 1 := by
    change 0 ≤ 1 / 4 - (1 / 2 - sin (π * t)) * (4 * -cos (π * t) + sin (π * t)) / 8
    linarith [h2.1]
  have hs : loopCoord t 0 + loopCoord t 1 + loopCoord t 2 = 1 := by
    simp only [loopCoord, Matrix.cons_val]
    ring
  refine ⟨⟨⟨fun i => ?_, (Fin.sum_univ_three _).trans hs⟩, fun i => ne_of_lt ?_⟩, fun ht i => ?_⟩
  · fin_cases i
    exacts [h0, h0', h3.1.le]
  · fin_cases i
    · change loopCoord t 0 < 1
      linarith [h3.1]
    · change loopCoord t 1 < 1
      linarith [h3.1]
    · exact h3.2
  · have hy : 0 < sin (π * t) := sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos, ht.1])
      (by nlinarith [pi_pos, ht.2])
    fin_cases i
    · change 0 < 1 / 4 - (1 / 2 - sin (π * t)) * (4 * cos (π * t) + sin (π * t)) / 8
      linarith [h1.2 hy]
    · change 0 < 1 / 4 - (1 / 2 - sin (π * t)) * (4 * -cos (π * t) + sin (π * t)) / 8
      linarith [h2.2 hy]
    · exact h3.1

/-- An arc in the first face with a loop. -/
noncomputable def loopArc : ℝ → puncturedTorus :=
  angleCurve (fun t => loopCoord t 1 + loopCoord t 2) (fun t => loopCoord t 2) fun t =>
    exp_ne_one ⟨_, loopCoord_two_mem t⟩

/-- It is smooth. -/
theorem contMDiff_loopArc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ loopArc := by
  have h1 : ContDiff ℝ ∞ fun t => loopCoord t 1 := by
    simp only [loopCoord, Matrix.cons_val]
    fun_prop
  have h2 : ContDiff ℝ ∞ fun t => loopCoord t 2 := by
    simp only [loopCoord, Matrix.cons_val]
    fun_prop
  exact contMDiff_angleCurve (h1.add h2) h2 _

/-- It has nonzero velocities. -/
theorem velocity_loopArc_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) loopArc (Icc 0 1) t (1 : ℝ) ≠ 0 := by
  have h := contMDiff_loopArc.mdifferentiable (by simp) t
  rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt h]
  have hπ : HasDerivAt (fun t => π * t) π t := by simpa using (hasDerivAt_id t).const_mul π
  have hs := hπ.sin
  have hc := hπ.cos
  have h2 := ((((hs.const_sub (1 / 2)).mul hs).div_const 4).const_add (1 / 2))
  have h1 := ((((hs.const_sub (1 / 2)).mul ((hc.neg.const_mul 4).add hs)).div_const 8).const_sub
    (1 / 4)).add h2
  by_cases h0 : cos (π * t) * (1 - 4 * sin (π * t)) = 0
  · refine velocity_ne_zero_of_angle h contMDiff_coordinates.1 (fun _ => rfl)
      (h1.const_mul (2 * π)) (mul_ne_zero (by positivity) fun h3 => ?_)
    have h4 := sin_sq_add_cos_sq (π * t)
    simp only [Pi.neg_apply, Pi.add_apply] at h3
    generalize sin (π * t) = y at h0 h3 h4
    generalize cos (π * t) = x at h0 h3 h4
    have h5 : π * (2 * (y ^ 2 - x ^ 2) - y) = 0 := by linear_combination 4 * h3 - π / 4 * h0
    have h6 := (mul_eq_zero.1 h5).resolve_left pi_ne_zero
    rcases mul_eq_zero.1 h0 with h0 | h0 <;> nlinarith
  · refine velocity_ne_zero_of_angle h contMDiff_coordinates.2 (fun _ => rfl)
      (h2.const_mul (2 * π)) (mul_ne_zero (by positivity) fun h3 => h0 ?_)
    exact (mul_eq_zero.1 (by linear_combination 8 * h3 : π * _ = 0)).resolve_left pi_ne_zero

/-- The arc in the triangle.  The times outside the unit interval are moved to its ends. -/
noncomputable def loopPoint (t : ℝ) : idealTriangle :=
  ⟨loopCoord (projIcc 0 1 zero_le_one t), (loopCoord_mem (projIcc 0 1 zero_le_one t).2).1⟩

/-- The arc runs inside the first face from one side to a different side. -/
theorem loopPoint_spec : Continuous loopPoint ∧ (∀ t ∈ Icc (0 : ℝ) 1,
      IdealTriangulation.puncturedTorus.faceMap 0 (loopPoint t) = loopArc t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < (loopPoint t : Fin 3 → ℝ) i) ∧
    (loopPoint 0 : Fin 3 → ℝ) 0 = 0 ∧ (loopPoint 1 : Fin 3 → ℝ) 1 = 0 := by
  have h : ∀ t ∈ Icc (0 : ℝ) 1, (loopPoint t : Fin 3 → ℝ) = loopCoord t := fun t ht => by
    change loopCoord (projIcc (0 : ℝ) 1 zero_le_one t) = _
    rw [projIcc_of_mem _ ht]
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · have h1 : Continuous fun t : ℝ => ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) :=
      continuous_subtype_val.comp continuous_projIcc
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp [loopCoord] <;> fun_prop
  · refine Subtype.ext ?_
    rw [IdealTriangulation.puncturedTorus_faceMap_coe, IdealTriangulation.torusMap_zero]
    change (Circle.exp (2 * π * ((loopPoint t : Fin 3 → ℝ) 1 + (loopPoint t : Fin 3 → ℝ) 2)),
      Circle.exp (2 * π * (loopPoint t : Fin 3 → ℝ) 2)) = _
    rw [h t ht]
    rfl
  · rw [h t (Ioo_subset_Icc_self ht)]
    exact (loopCoord_mem (Ioo_subset_Icc_self ht)).2 ht
  · rw [h 0 (left_mem_Icc.2 zero_le_one)]
    simp only [loopCoord, Matrix.cons_val, mul_zero, sin_zero, cos_zero]
    norm_num
  · rw [h 1 (right_mem_Icc.2 zero_le_one)]
    simp only [loopCoord, Matrix.cons_val, mul_one, sin_pi, cos_pi]
    norm_num

/-- It crosses itself. -/
theorem loopArc_eq : loopArc (1 / 6) = loopArc (5 / 6) := by
  have h1 : sin (π * (1 / 6)) = 1 / 2 := by
    rw [← sin_pi_div_six]
    congr 1
    ring
  have h2 : sin (π * (5 / 6)) = 1 / 2 := by
    rw [← sin_pi_div_six, ← sin_pi_sub]
    congr 1
    ring
  refine Subtype.ext ?_
  simp only [loopArc, angleCurve, loopCoord, Matrix.cons_val, h1, h2, sub_self, zero_mul]

end Loop

end Published2.NormalCurve
