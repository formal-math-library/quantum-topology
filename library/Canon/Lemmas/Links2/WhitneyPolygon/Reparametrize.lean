/-
Whitney polygons composed with maps of the disk that respect the sides.
-/
import Canon.Lemmas.Links2.WhitneyPolygon.MoveVertices
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Maps of the disk that respect the sides of a polygon

Let `f` be a map of the closed disk to itself that carries the circle to itself, every vertex of a
polygon `P` to the vertex of the same index of a polygon `Q`, and the sides of `P` into those of `Q`
so that no side goes around the circle.  Whitney polygons for `Q` composed with `f` are Whitney
polygons for `P`, and their classes do not depend on `f`.

## Main statements

* `Published2.WhitneyPolygon.homotopicWith_comp`: two such maps give homotopic polygons.
* `Published2.WhitneyPolygon.mk_comp_eq_pull`: the class of the composite is that of the polygon
  whose vertices are moved.
-/

open Metric Set Complex

open scoped Real

noncomputable section

namespace Published2.WhitneyPolygon

variable {m : ℕ}

/-- The map `f` of the closed disk *respects the sides* of the polygons with the vertices `P` and
`Q`, in terms of a continuous function `g` of the angles: on one turn it carries `exp (i t)` to `exp
(i g(t))`, every vertex to that of the same index, and every side into that of the same index. -/
structure RespectsSides (P Q : PolygonVertices m)
    (f : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) (g : ℝ → ℝ) : Prop where
  continuous : Continuous g
  map_exp : ∀ t ∈ Icc (P.angle (Fin.last (m + 1))) (P.angle (Fin.last (m + 1)) + 2 * π),
    ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (t * I) → (f z : ℂ) = Complex.exp (g t * I)
  map_angle : ∀ k, g (P.angle k) = Q.angle k
  map_side : ∀ j : Fin (m + 1), ∀ t ∈ Icc (P.angle j.succ) (P.angle j.castSucc),
    g t ∈ Icc (Q.angle j.succ) (Q.angle j.castSucc)

theorem respectsSides_moveMap (P Q : PolygonVertices m) :
    RespectsSides P Q (moveMap P Q) (interp P Q) :=
  ⟨continuous_interp P Q, fun _ ht _ hz => moveMap_exp P Q ht hz, interp_angle P Q,
    fun j _ ht => interp_mem P Q j ht⟩

variable {P Q : PolygonVertices m} {X : Type*} [TopologicalSpace X] {T : Fin (m + 1) → Set X}
  {x : Fin m → X} {y : X} {u : C(closedBall (0 : ℂ) 1, X)}
  {f f' : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} {g g' : ℝ → ℝ}

theorem RespectsSides.isWhitneyPolygon_comp (hf : RespectsSides P Q f g)
    (hu : IsWhitneyPolygon Q T x y u) : IsWhitneyPolygon P T x y (u.comp f) :=
  comp_of_angles hu hf.map_exp hf.map_angle hf.map_side

/-- A homotopy of maps of the disk all of which respect the sides gives one of polygons. -/
theorem homotopicWith_of_homotopy (F : ContinuousMap.Homotopy f f')
    (hF : ∀ s, ∃ g, RespectsSides P Q (F.curry s) g) (hu : IsWhitneyPolygon Q T x y u) :
    ContinuousMap.HomotopicWith (u.comp f) (u.comp f') (IsWhitneyPolygon P T x y) :=
  ⟨{
    toFun := fun p => u (F p)
    continuous_toFun := u.continuous.comp F.continuous
    map_zero_left := fun z => congrArg u (F.apply_zero z)
    map_one_left := fun z => congrArg u (F.apply_one z)
    prop' := fun s => (hF s).elim fun _ h => h.isWhitneyPolygon_comp hu }⟩

/-- A continuous function of directions, multiplied by the distance from the origin, is
continuous. -/
theorem continuous_norm_mul {K : Real.Angle → ℝ} (hK : Continuous K) :
    Continuous fun z : ℂ => ‖z‖ * K (arg z) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * π)))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    change Filter.Tendsto _ _ (nhds (‖(0 : ℂ)‖ * K (arg 0)))
    rw [norm_zero, zero_mul]
    refine squeeze_zero_norm (a := fun z : ℂ => ‖z‖ * C) (fun w => ?_) ?_
    · rw [norm_mul, norm_norm]
      exact mul_le_mul_of_nonneg_left (hC _ (mem_univ _)) (norm_nonneg _)
    · have : Filter.Tendsto (fun z : ℂ => ‖z‖ * C) (nhds 0) (nhds (‖(0 : ℂ)‖ * C)) :=
        (continuous_norm.mul continuous_const).tendsto _
      simpa using this
  · exact continuous_norm.continuousAt.mul (hK.continuousAt.comp
      (f := fun w : ℂ => ((arg w : ℝ) : Real.Angle)) (Complex.continuousAt_arg_coe_angle hz))

theorem homotopicWith_comp (hf : RespectsSides P Q f g) (hf' : RespectsSides P Q f' g')
    (hu : IsWhitneyPolygon Q T x y u) :
    ContinuousMap.HomotopicWith (u.comp f) (u.comp f') (IsWhitneyPolygon P T x y) := by
  set a := P.angle (Fin.last (m + 1)) with ha
  have e0 : a + 2 * π = P.angle 0 := by rw [ha, P.angle_last, sub_add_cancel]
  -- the difference of the two functions of angles, as a function of directions
  let h : ℝ → ℝ := fun t => g' t - g t + t
  have hc : Continuous h := (hf'.continuous.sub hf.continuous).add continuous_id
  have hh : h (a + 2 * π) = h a + 2 * π := by
    have e1 : g' (a + 2 * π) = Q.angle 0 := by rw [e0, hf'.map_angle]
    have e2 : g (a + 2 * π) = Q.angle 0 := by rw [e0, hf.map_angle]
    have e3 : g' a = Q.angle (Fin.last _) := hf'.map_angle _
    have e4 : g a = Q.angle (Fin.last _) := hf.map_angle _
    simp only [h, e1, e2, e3, e4]
    ring
  have hK := continuous_displacement hc hh
  -- the first map turned by a part of this difference
  let F (s : ℝ) (z : ℂ) : ℂ := Complex.exp ((s * (‖z‖ * displacement h a (arg z)) : ℝ) * I)
  have hFc : Continuous fun p : ℝ × ℂ => F p.1 p.2 := by
    have := (continuous_norm_mul hK).comp (continuous_snd (X := ℝ) (Y := ℂ))
    have h1 : Continuous fun p : ℝ × ℂ => p.1 * (‖p.2‖ * displacement h a (arg p.2)) :=
      continuous_fst.mul this
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  have hFn (s : ℝ) (z : ℂ) : ‖F s z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let G (s : ℝ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) := ⟨fun z => ⟨f z * F s z, by
    rw [mem_closedBall_zero_iff, norm_mul, hFn, mul_one]
    exact mem_closedBall_zero_iff.1 (f z).2⟩, by
      have : Continuous fun z : closedBall (0 : ℂ) 1 => F s z :=
        hFc.comp (continuous_const.prodMk continuous_subtype_val)
      exact Continuous.subtype_mk ((continuous_subtype_val.comp f.continuous).mul this) _⟩
  have hexp {t : ℝ} (ht : t ∈ Icc a (a + 2 * π)) (s : ℝ) {z : closedBall (0 : ℂ) 1}
      (hz : (z : ℂ) = Complex.exp (t * I)) :
      (G s z : ℂ) = Complex.exp ((g t + s * (g' t - g t) : ℝ) * I) := by
    have h1 : ((arg (z : ℂ) : ℝ) : Real.Angle) = t := by
      rw [hz, Complex.arg_exp_mul_I]
      exact Real.Angle.coe_toIocMod t _
    change (f z : ℂ) * Complex.exp ((s * (‖(z : ℂ)‖ * displacement h a (arg (z : ℂ))) : ℝ) * I) = _
    rw [hf.map_exp t ht z hz, h1, displacement_coe hh ht, hz, Complex.norm_exp_ofReal_mul_I,
      ← Complex.exp_add, ← add_mul, ← ofReal_add]
    simp only [h, one_mul, add_sub_cancel_right]
  have hG (s : unitInterval) : RespectsSides P Q (G s) fun t => g t + s * (g' t - g t) := by
    refine ⟨hf.continuous.add (continuous_const.mul (hf'.continuous.sub hf.continuous)),
      fun t ht z hz => hexp ht s hz, fun k => ?_, fun j t ht => ?_⟩
    · rw [hf.map_angle, hf'.map_angle, sub_self, mul_zero, add_zero]
    · have e : g t + (s : ℝ) * (g' t - g t) = (1 - (s : ℝ)) * g t + s * g' t := by ring
      rw [e]
      exact convex_Icc (𝕜 := ℝ) _ _ (hf.map_side j t ht) (hf'.map_side j t ht)
        (by linarith [s.2.2]) s.2.1 (by ring)
  -- the map turned by the whole difference agrees with the second map on the circle
  have hmem (s : unitInterval) (z : closedBall (0 : ℂ) 1) :
      ((1 - (s : ℝ) : ℝ) : ℂ) * G 1 z + ((s : ℝ) : ℂ) * f' z ∈ closedBall (0 : ℂ) 1 := by
    have h0 : (0 : ℝ) ≤ 1 - s := by linarith [s.2.2]
    have := (convex_closedBall (0 : ℂ) 1) (G 1 z).2 (f' z).2 h0 s.2.1 (by ring)
    simpa using this
  let H₁ : ContinuousMap.Homotopy f (G 1) :=
    { toFun := fun p => G p.1 p.2
      continuous_toFun := by
        refine Continuous.subtype_mk ((continuous_subtype_val.comp
          (f.continuous.comp continuous_snd)).mul ?_) _
        exact hFc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun z => Subtype.ext (by simp [G, F])
      map_one_left := fun z => rfl }
  let H₂ : ContinuousMap.Homotopy (G 1) f' :=
    { toFun := fun p => ⟨_, hmem p.1 p.2⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun z => Subtype.ext (by simp)
      map_one_left := fun z => Subtype.ext (by simp) }
  refine (homotopicWith_of_homotopy H₁ (fun s => ⟨_, hG s⟩) hu).trans
    (homotopicWith_of_homotopy H₂ (fun s => ⟨g', hf'.continuous, fun t ht z hz => ?_,
      hf'.map_angle, hf'.map_side⟩) hu)
  have h1 := hexp ht 1 hz
  rw [one_mul, add_sub_cancel] at h1
  change ((1 - (s : ℝ) : ℝ) : ℂ) * G 1 z + ((s : ℝ) : ℂ) * f' z = _
  rw [h1, hf'.map_exp t ht z hz, ← add_mul, ← ofReal_add, sub_add_cancel, ofReal_one, one_mul]

/-- The class of a polygon composed with a map of the disk that respects the sides is the class with
the vertices moved. -/
theorem mk_comp_eq_pull (hf : RespectsSides P Q f g) (hu : IsWhitneyPolygon Q T x y u) :
    (Quot.mk _ ⟨u.comp f, hf.isWhitneyPolygon_comp hu⟩ : PolygonClass P T x y) =
      pull P Q T x y (Quot.mk _ ⟨u, hu⟩) :=
  Quot.sound (homotopicWith_comp hf (respectsSides_moveMap P Q) hu)

end Published2.WhitneyPolygon
