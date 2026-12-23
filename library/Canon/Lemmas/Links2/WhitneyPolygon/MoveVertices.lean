/-
Moving the vertices of a polygon along the unit circle does not change its homotopy classes.
-/
import Canon.Published2.WhitneyPolygon.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Moving the vertices of a polygon

Two sets of vertices on the unit circle with the same number of elements are exchanged by a map of
the closed disk that turns every radius.  Composition with it carries Whitney polygons for the one
set of vertices to Whitney polygons for the other, and gives a bijection of the homotopy classes.

## Main statement

* `Published2.WhitneyPolygon.nonempty_equiv`: the homotopy classes of Whitney polygons do not
  depend on the positions of the vertices, up to a bijection.
-/

open Metric Set Complex

open scoped Real

noncomputable section

namespace Published2.WhitneyPolygon

variable {m : ℕ}

/-! ### Turning the radii of the disk -/

/-- The point `z` of the plane turned by `s` times the angle that `K` gives for its direction. -/
def turn (K : Real.Angle → ℝ) (s : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp ((s * K (arg z) : ℝ) * I)

theorem norm_turn (K : Real.Angle → ℝ) (s : ℝ) (z : ℂ) : ‖turn K s z‖ = ‖z‖ := by
  rw [turn, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The turned point depends continuously on the point and on the factor. -/
theorem continuous_turn {K : Real.Angle → ℝ} (hK : Continuous K) :
    Continuous fun p : ℝ × ℂ => turn K p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, z⟩
  by_cases hz : z = 0
  · subst hz
    have h0 : turn K s 0 = 0 := by simp [turn]
    change Filter.Tendsto _ _ (nhds (turn K s 0))
    rw [h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_turn]
    have : Filter.Tendsto (fun p : ℝ × ℂ => ‖p.2‖) (nhds (s, 0)) (nhds ‖(0 : ℂ)‖) :=
      (continuous_norm.comp continuous_snd).tendsto _
    simpa using this
  · have h1 : ContinuousAt (fun p : ℝ × ℂ => K (arg p.2)) (s, z) :=
      hK.continuousAt.comp
        (ContinuousAt.comp (f := fun p : ℝ × ℂ => p.2) (g := fun w => ((arg w : ℝ) : Real.Angle))
          (Complex.continuousAt_arg_coe_angle hz) continuousAt_snd)
    refine continuousAt_snd.mul ?_
    refine (Complex.continuous_exp.continuousAt).comp ?_
    exact (Complex.continuous_ofReal.continuousAt.comp (continuousAt_fst.mul h1)).mul
      continuousAt_const

/-- The value of a turn at a point of the unit circle. -/
theorem turn_exp (K : Real.Angle → ℝ) (s t : ℝ) :
    turn K s (Complex.exp (t * I)) = Complex.exp ((t + s * K t : ℝ) * I) := by
  have h : ((arg (Complex.exp (t * I)) : ℝ) : Real.Angle) = t := by
    rw [Complex.arg_exp_mul_I]
    exact Real.Angle.coe_toIocMod t _
  rw [turn, h, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The composite of two turns, at a point of the unit disk off its centre, depends on the radius
only through a factor. -/
theorem turn_mul_exp (K : Real.Angle → ℝ) (s t : ℝ) {r : ℝ} (hr : 0 < r) :
    turn K s (r * Complex.exp (t * I)) = r * Complex.exp ((t + s * K t : ℝ) * I) := by
  have h : ((arg (r * Complex.exp (t * I)) : ℝ) : Real.Angle) = t := by
    rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
    exact Real.Angle.coe_toIocMod t _
  rw [turn, h, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-! ### The function of angles that carries one set of vertices to another -/

/-- The function of angles that carries the angles of the vertices `P` to those of the vertices
`Q` and is affine on every side. -/
def interp (P Q : PolygonVertices m) (t : ℝ) : ℝ :=
  Q.angle (Fin.last (m + 1)) + ∑ j : Fin (m + 1),
    (Q.angle j.castSucc - Q.angle j.succ) / (P.angle j.castSucc - P.angle j.succ) *
      max 0 (min (t - P.angle j.succ) (P.angle j.castSucc - P.angle j.succ))

theorem angle_succ_lt (P : PolygonVertices m) (j : Fin (m + 1)) :
    P.angle j.succ < P.angle j.castSucc :=
  P.strictAnti_angle Fin.castSucc_lt_succ

theorem continuous_interp (P Q : PolygonVertices m) : Continuous (interp P Q) := by
  unfold interp
  fun_prop

theorem monotone_interp (P Q : PolygonVertices m) : Monotone (interp P Q) := by
  intro s t hst
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  have h1 := angle_succ_lt P j
  have h2 := angle_succ_lt Q j
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (by linarith))
  exact max_le_max le_rfl (min_le_min (by linarith) le_rfl)

/-- The function carries the angle of every vertex to that of the other vertex of the same
index. -/
theorem interp_angle (P Q : PolygonVertices m) (k : Fin (m + 2)) :
    interp P Q (P.angle k) = Q.angle k := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [interp, Finset.sum_eq_zero, add_zero]
    intro j _
    have h : P.angle (Fin.last (m + 1)) ≤ P.angle j.succ :=
      P.strictAnti_angle.antitone (Fin.le_last _)
    rw [max_eq_left ((min_le_left _ _).trans (by linarith)), mul_zero]
  | cast i ih =>
    have key : ∀ j : Fin (m + 1),
        (Q.angle j.castSucc - Q.angle j.succ) / (P.angle j.castSucc - P.angle j.succ) *
          max 0 (min (P.angle i.castSucc - P.angle j.succ)
            (P.angle j.castSucc - P.angle j.succ)) =
        (Q.angle j.castSucc - Q.angle j.succ) / (P.angle j.castSucc - P.angle j.succ) *
          max 0 (min (P.angle i.succ - P.angle j.succ) (P.angle j.castSucc - P.angle j.succ)) +
          if j = i then Q.angle i.castSucc - Q.angle i.succ else 0 := by
      intro j
      have hj := angle_succ_lt P j
      rcases lt_trichotomy j i with h | rfl | h
      · have h1 : P.angle i.castSucc ≤ P.angle j.succ :=
          P.strictAnti_angle.antitone (Fin.succ_le_castSucc_iff.2 h)
        have h2 := angle_succ_lt P i
        rw [if_neg h.ne, add_zero, max_eq_left ((min_le_left _ _).trans (by linarith)),
          max_eq_left ((min_le_left _ _).trans (by linarith))]
      · rw [if_pos rfl, min_self, sub_self, max_eq_right (by linarith),
          max_eq_left (min_le_left _ _), mul_zero, zero_add, div_mul_cancel₀ _ (by linarith)]
      · have h1 : P.angle j.castSucc ≤ P.angle i.succ :=
          P.strictAnti_angle.antitone (Fin.succ_le_castSucc_iff.2 h)
        have h2 := angle_succ_lt P i
        rw [if_neg h.ne', add_zero, min_eq_right (by linarith), min_eq_right (by linarith)]
    rw [interp, Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i fun _ => Q.angle i.castSucc - Q.angle i.succ,
      if_pos (Finset.mem_univ _), ← add_assoc]
    change interp P Q (P.angle i.succ) + _ = _
    rw [ih]
    ring

/-- The function carries the angles on a side to angles on the side of the same index. -/
theorem interp_mem (P Q : PolygonVertices m) (j : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Icc (P.angle j.succ) (P.angle j.castSucc)) :
    interp P Q t ∈ Icc (Q.angle j.succ) (Q.angle j.castSucc) :=
  ⟨interp_angle P Q j.succ ▸ monotone_interp P Q ht.1,
    interp_angle P Q j.castSucc ▸ monotone_interp P Q ht.2⟩

/-! ### The map of the disk -/

/-- The displacement of the angles under a function that is compatible with full turns, as a
function of directions. -/
def displacement (h : ℝ → ℝ) (a : ℝ) : Real.Angle → ℝ :=
  haveI : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  AddCircle.liftIco (2 * π) a fun t => h t - t

theorem displacement_coe {h : ℝ → ℝ} {a : ℝ} (hh : h (a + 2 * π) = h a + 2 * π) {t : ℝ}
    (ht : t ∈ Icc a (a + 2 * π)) : displacement h a t = h t - t := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  rcases eq_or_lt_of_le ht.2 with rfl | h2
  · have e : ((a + 2 * π : ℝ) : Real.Angle) = (a : ℝ) := by
      rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    rw [e]
    refine (AddCircle.liftIco_coe_apply (p := 2 * π)
      ⟨le_rfl, lt_add_of_pos_right a Real.two_pi_pos⟩).trans ?_
    rw [hh]
    ring
  · exact AddCircle.liftIco_coe_apply (p := 2 * π) ⟨ht.1, h2⟩

theorem continuous_displacement {h : ℝ → ℝ} {a : ℝ} (hc : Continuous h)
    (hh : h (a + 2 * π) = h a + 2 * π) : Continuous (displacement h a) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  refine AddCircle.liftIco_continuous (p := 2 * π) ?_ (hc.sub continuous_id).continuousOn
  simp only [hh]
  ring

/-- Every point of the plane is its distance from the origin times a point `exp (i t)` with `t` in
a given interval of length `2π`. -/
theorem exists_eq_norm_mul_exp (a : ℝ) (z : ℂ) :
    ∃ t ∈ Icc a (a + 2 * π), z = ‖z‖ * Complex.exp (t * I) := by
  refine ⟨toIcoMod Real.two_pi_pos a (arg z),
    Ico_subset_Icc_self (toIcoMod_mem_Ico Real.two_pi_pos a (arg z)), ?_⟩
  have e : Circle.exp (toIcoMod Real.two_pi_pos a (arg z)) = Circle.exp (arg z) := by
    rw [← Real.Angle.toCircle_coe, ← Real.Angle.toCircle_coe, Real.Angle.coe_toIcoMod]
  rw [← Circle.coe_exp, e, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- The map of the closed disk that turns its radii by `s` times the displacement of `h`. -/
def diskMap (h : ℝ → ℝ) (a : ℝ) (hc : Continuous h) (hh : h (a + 2 * π) = h a + 2 * π) (s : ℝ) :
    C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨turn (displacement h a) s z, by
    rw [mem_closedBall_zero_iff, norm_turn]
    exact mem_closedBall_zero_iff.1 z.2⟩
  continuous_toFun := continuous_induced_rng.2
    ((continuous_turn (continuous_displacement hc hh)).comp
      (continuous_const.prodMk continuous_subtype_val))

theorem continuous_diskMap {h : ℝ → ℝ} {a : ℝ} (hc : Continuous h)
    (hh : h (a + 2 * π) = h a + 2 * π) :
    Continuous fun p : ℝ × closedBall (0 : ℂ) 1 => diskMap h a hc hh p.1 p.2 :=
  continuous_induced_rng.2 ((continuous_turn (continuous_displacement hc hh)).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

theorem diskMap_mul_exp {h : ℝ → ℝ} {a : ℝ} (hc : Continuous h)
    (hh : h (a + 2 * π) = h a + 2 * π) {t r : ℝ} (s : ℝ) (ht : t ∈ Icc a (a + 2 * π))
    (hr : 0 ≤ r) {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = r * Complex.exp (t * I)) :
    (diskMap h a hc hh s z : ℂ) = r * Complex.exp ((t + s * (h t - t) : ℝ) * I) := by
  change turn (displacement h a) s z = _
  rcases hr.eq_or_lt with rfl | hr
  · rw [hz]
    simp [turn]
  · rw [hz, turn_mul_exp _ _ _ hr, displacement_coe hh ht]

theorem diskMap_exp {h : ℝ → ℝ} {a : ℝ} (hc : Continuous h)
    (hh : h (a + 2 * π) = h a + 2 * π) {t : ℝ} (s : ℝ) (ht : t ∈ Icc a (a + 2 * π))
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = Complex.exp (t * I)) :
    (diskMap h a hc hh s z : ℂ) = Complex.exp ((t + s * (h t - t) : ℝ) * I) := by
  have e := diskMap_mul_exp hc hh s ht zero_le_one (z := z) (by rw [hz, ofReal_one, one_mul])
  rwa [ofReal_one, one_mul] at e

/-! ### The classes of polygons -/

theorem interp_add_two_pi (P Q : PolygonVertices m) :
    interp P Q (P.angle (Fin.last (m + 1)) + 2 * π) =
      interp P Q (P.angle (Fin.last (m + 1))) + 2 * π := by
  have h : P.angle (Fin.last (m + 1)) + 2 * π = P.angle 0 := by
    rw [P.angle_last]
    ring
  rw [h, interp_angle, interp_angle, Q.angle_last]
  ring

/-- The map of the disk that carries the vertices `P` to the vertices `Q`. -/
def moveMap (P Q : PolygonVertices m) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  diskMap (interp P Q) (P.angle (Fin.last (m + 1))) (continuous_interp P Q)
    (interp_add_two_pi P Q) 1

/-- The angles on the sides of a polygon lie in one full turn. -/
theorem mem_turn (P : PolygonVertices m) (j : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Icc (P.angle j.succ) (P.angle j.castSucc)) :
    t ∈ Icc (P.angle (Fin.last (m + 1))) (P.angle (Fin.last (m + 1)) + 2 * π) := by
  refine ⟨(P.strictAnti_angle.antitone (Fin.le_last _)).trans ht.1, ht.2.trans ?_⟩
  rw [P.angle_last, sub_add_cancel]
  exact P.strictAnti_angle.antitone (Fin.zero_le _)

theorem moveMap_mul_exp (P Q : PolygonVertices m) {t r : ℝ}
    (ht : t ∈ Icc (P.angle (Fin.last (m + 1))) (P.angle (Fin.last (m + 1)) + 2 * π))
    (hr : 0 ≤ r) {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = r * Complex.exp (t * I)) :
    (moveMap P Q z : ℂ) = r * Complex.exp (interp P Q t * I) := by
  rw [moveMap, diskMap_mul_exp _ _ _ ht hr hz, one_mul, add_sub_cancel]

theorem moveMap_exp (P Q : PolygonVertices m) {t : ℝ}
    (ht : t ∈ Icc (P.angle (Fin.last (m + 1))) (P.angle (Fin.last (m + 1)) + 2 * π))
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = Complex.exp (t * I)) :
    (moveMap P Q z : ℂ) = Complex.exp (interp P Q t * I) := by
  rw [moveMap, diskMap_exp _ _ _ ht hz, one_mul, add_sub_cancel]

variable {X : Type*} [TopologicalSpace X] {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- A map of the disk that respects the sides of the polygons with the vertices `P` and `Q`, in
terms of the angles of the points on the circle. -/
theorem comp_of_angles {P Q : PolygonVertices m} (h : IsWhitneyPolygon Q T x y u)
    {f : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} {g : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (P.angle (Fin.last (m + 1))) (P.angle (Fin.last (m + 1)) + 2 * π),
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (t * I) →
        (f z : ℂ) = Complex.exp (g t * I))
    (hv : ∀ k, g (P.angle k) = Q.angle k)
    (hg : ∀ j : Fin (m + 1), ∀ t ∈ Icc (P.angle j.succ) (P.angle j.castSucc),
      g t ∈ Icc (Q.angle j.succ) (Q.angle j.castSucc)) :
    IsWhitneyPolygon P T x y (u.comp f) := by
  have h0 (k : Fin (m + 1)) : P.angle k.castSucc ∈
      Icc (P.angle (Fin.last (m + 1))) (P.angle (Fin.last (m + 1)) + 2 * π) :=
    mem_turn P k ⟨(angle_succ_lt P k).le, le_rfl⟩
  refine ⟨fun z hz => h.1 _ ?_, fun i z hz => h.2.1 i _ ?_, fun j t ht z hz =>
    h.2.2 j (g t) (hg j t ht) _ (hf t (mem_turn P j ht) z hz)⟩
  · rw [hf _ (h0 0) z hz]
    exact congrArg (fun s : ℝ => Complex.exp (s * I)) (hv 0)
  · rw [hf _ (h0 i.succ) z hz, hv]

/-- Composition with the map of the disk that moves the vertices. -/
theorem comp_moveMap {P Q : PolygonVertices m} (h : IsWhitneyPolygon Q T x y u) :
    IsWhitneyPolygon P T x y (u.comp (moveMap P Q)) :=
  comp_of_angles h (fun _ ht _ hz => moveMap_exp P Q ht hz) (interp_angle P Q)
    fun j _ ht => interp_mem P Q j ht

/-- The map of classes given by the map of the disk that moves the vertices. -/
def pull (P Q : PolygonVertices m) (T : Fin (m + 1) → Set X) (x : Fin m → X) (y : X) :
    PolygonClass Q T x y → PolygonClass P T x y :=
  Quot.lift (fun u => Quot.mk _ ⟨u.1.comp (moveMap P Q), comp_moveMap u.2⟩) fun _ _ ⟨F⟩ =>
    Quot.sound ⟨{
      toFun := fun p => F (p.1, moveMap P Q p.2)
      continuous_toFun := F.continuous.comp
        (continuous_fst.prodMk ((moveMap P Q).continuous.comp continuous_snd))
      map_zero_left := fun z => F.apply_zero (moveMap P Q z)
      map_one_left := fun z => F.apply_one (moveMap P Q z)
      prop' := fun t => comp_moveMap (F.prop t) }⟩

/-- Moving the vertices away and back does not change the classes: the composite turns the radii of
the disk within the sides, and is deformed to the identity by turning them less and less. -/
theorem pull_pull (P Q : PolygonVertices m) (T : Fin (m + 1) → Set X) (x : Fin m → X) (y : X)
    (φ : PolygonClass Q T x y) : pull Q P T x y (pull P Q T x y φ) = φ := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  have hc : Continuous (interp P Q ∘ interp Q P) :=
    (continuous_interp P Q).comp (continuous_interp Q P)
  have e0 : Q.angle (Fin.last (m + 1)) + 2 * π = Q.angle 0 := by
    rw [Q.angle_last]
    ring
  have hper : (interp P Q ∘ interp Q P) (Q.angle (Fin.last (m + 1)) + 2 * π) =
      (interp P Q ∘ interp Q P) (Q.angle (Fin.last (m + 1))) + 2 * π := by
    rw [e0, Function.comp_apply, Function.comp_apply, interp_angle, interp_angle, interp_angle,
      interp_angle, e0]
  have hpoly (s : unitInterval) : IsWhitneyPolygon Q T x y (u.comp (diskMap _ _ hc hper s)) := by
    refine comp_of_angles (g := fun t => t + s * ((interp P Q ∘ interp Q P) t - t)) hu
      (fun t ht z hz => diskMap_exp hc hper s ht hz) (fun k => ?_) fun j t ht => ?_
    · simp only [Function.comp_apply, interp_angle]
      ring
    · have h1 := interp_mem P Q j (interp_mem Q P j ht)
      have h2 : t + (s : ℝ) * ((interp P Q ∘ interp Q P) t - t) =
          (1 - (s : ℝ)) * t + (s : ℝ) * (interp P Q ∘ interp Q P) t := by ring
      rw [h2]
      exact convex_Icc (𝕜 := ℝ) _ _ ht h1 (by linarith [s.2.2]) s.2.1 (by ring)
  have hom : ContinuousMap.HomotopicWith u ((u.comp (moveMap P Q)).comp (moveMap Q P))
      (IsWhitneyPolygon Q T x y) := by
    refine ⟨{
      toFun := fun p => u (diskMap _ _ hc hper p.1 p.2)
      continuous_toFun := u.continuous.comp ((continuous_diskMap hc hper).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      map_zero_left := fun z => ?_
      map_one_left := fun z => ?_
      prop' := fun s => hpoly s }⟩
    · refine congrArg u (Subtype.ext ?_)
      change turn _ ((0 : unitInterval) : ℝ) z = z
      simp [turn]
    · refine congrArg u (Subtype.ext ?_)
      obtain ⟨t, ht, hz⟩ := exists_eq_norm_mul_exp (Q.angle (Fin.last (m + 1))) (z : ℂ)
      have h2 : interp Q P t ∈
          Icc (P.angle (Fin.last (m + 1))) (P.angle (Fin.last (m + 1)) + 2 * π) := by
        have e1 := monotone_interp Q P ht.1
        have e2 := monotone_interp Q P ht.2
        rw [interp_angle] at e1
        rw [interp_add_two_pi, interp_angle] at e2
        exact ⟨e1, e2⟩
      rw [moveMap_mul_exp P Q h2 (norm_nonneg _) (moveMap_mul_exp Q P ht (norm_nonneg _) hz),
        diskMap_mul_exp hc hper _ ht (norm_nonneg _) hz, Icc.coe_one, one_mul, add_sub_cancel]
      rfl
  exact (Quot.sound hom).symm

/-- The homotopy classes of Whitney polygons do not depend on the positions of the vertices on the
circle, up to a bijection, which composes polygons with a map of the disk that carries the sides of
the one polygon to those of the other. -/
theorem nonempty_equiv (P Q : PolygonVertices m) (T : Fin (m + 1) → Set X) (x : Fin m → X)
    (y : X) : Nonempty (PolygonClass P T x y ≃ PolygonClass Q T x y) :=
  ⟨⟨pull Q P T x y, pull P Q T x y, pull_pull Q P T x y, pull_pull P Q T x y⟩⟩

end Published2.WhitneyPolygon
