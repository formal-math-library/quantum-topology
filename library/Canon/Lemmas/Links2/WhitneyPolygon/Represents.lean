/-
Polygons whose vertices move, and their classes.
-/
import Canon.Lemmas.Links2.WhitneyPolygon.MoveVertices
import Canon.Published2.WhitneyPolygon.Moduli

/-!
# Deformations of polygons with moving vertices

The map of the disk that carries the vertices of one polygon to those of another depends
continuously on the vertices.  So a deformation of Whitney polygons with moving vertices becomes a
homotopy of Whitney polygons with fixed vertices.

## Main results

* `Published2.WhitneyPolygon.continuous_moveMap`: the map of the disk depends continuously on the
  vertices.
* `Published2.WhitneyPolygon.isPolygonRepresentative_iff`: a polygon represents the class to which
  its own class is carried when the vertices are moved.
-/

open Complex Metric Set

open scoped Real

noncomputable section

namespace Published2.WhitneyPolygon

variable {m : ℕ}

/-- The function that carries the angles of the vertices `V` to those of `W` depends continuously on
the vertices. -/
theorem continuous_interp_family {Y : Type*} [TopologicalSpace Y] {V W : Y → PolygonVertices m}
    (hV : ∀ j, Continuous fun s => (V s).angle j) (hW : ∀ j, Continuous fun s => (W s).angle j)
    {f : Y → ℝ} (hf : Continuous f) : Continuous fun s => interp (V s) (W s) (f s) := by
  unfold interp
  refine (hW _).add (continuous_finsetSum _ fun j _ => ?_)
  refine (((hW _).sub (hW _)).div ((hV _).sub (hV _)) fun s => ?_).mul (by fun_prop)
  exact (sub_pos.2 (angle_succ_lt (V s) j)).ne'

/-- The map of the disk that carries the vertices `V` to `W` depends continuously on the
vertices. -/
theorem continuous_moveMap {V W : unitInterval → PolygonVertices m}
    (hV : ∀ j, Continuous fun s => (V s).angle j) (hW : ∀ j, Continuous fun s => (W s).angle j) :
    Continuous fun p : unitInterval × closedBall (0 : ℂ) 1 => moveMap (V p.1) (W p.1) p.2 := by
  -- polar coordinates, with the angles counted from the last vertex on
  let q (p : unitInterval × Icc (0 : ℝ) 1 × Icc (0 : ℝ) (2 * π)) :
      unitInterval × closedBall (0 : ℂ) 1 :=
    (p.1, ⟨(p.2.1 : ℝ) * exp (((V p.1).angle (Fin.last (m + 1)) + p.2.2 : ℝ) * I), by
      rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg p.2.1.2.1]
      exact p.2.1.2.2⟩)
  have hV' : Continuous fun p : unitInterval × Icc (0 : ℝ) 1 × Icc (0 : ℝ) (2 * π) =>
      (V p.1).angle (Fin.last (m + 1)) + p.2.2 :=
    ((hV _).comp continuous_fst).add (by fun_prop)
  have hq : Continuous q := continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)
  have hqs : Function.Surjective q := by
    rintro ⟨s, z⟩
    obtain ⟨t, ht, hz⟩ := exists_eq_norm_mul_exp ((V s).angle (Fin.last (m + 1))) (z : ℂ)
    refine ⟨(s, ⟨‖(z : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩,
      ⟨t - (V s).angle (Fin.last (m + 1)), by linarith [ht.1], by linarith [ht.2]⟩),
      Prod.ext rfl (Subtype.ext ?_)⟩
    change (‖(z : ℂ)‖ : ℂ) * exp (((V s).angle (Fin.last (m + 1)) +
      (t - (V s).angle (Fin.last (m + 1))) : ℝ) * I) = z
    rw [add_sub_cancel, ← hz]
  rw [(hq.isClosedMap.isQuotientMap hq hqs).continuous_iff, continuous_induced_rng]
  have e (p : unitInterval × Icc (0 : ℝ) 1 × Icc (0 : ℝ) (2 * π)) :
      (moveMap (V (q p).1) (W (q p).1) (q p).2 : ℂ) = (p.2.1 : ℝ) *
        exp (interp (V p.1) (W p.1) ((V p.1).angle (Fin.last (m + 1)) + p.2.2) * I) :=
    moveMap_mul_exp (V p.1) (W p.1) ⟨by linarith [p.2.2.2.1], by linarith [p.2.2.2.2]⟩ p.2.1.2.1 rfl
  have := continuous_interp_family (fun j => (hV j).comp continuous_fst)
    (fun j => (hW j).comp continuous_fst) hV'
  exact Continuous.congr (by fun_prop) fun p => (e p).symm

/-- Vertices that stay where they are do not move the angles. -/
theorem interp_self (P : PolygonVertices m) {t : ℝ}
    (ht : t ∈ Icc (P.angle (Fin.last (m + 1))) (P.angle (Fin.last (m + 1)) + 2 * π)) :
    interp P P t = t := by
  have h0 : P.angle (Fin.last (m + 1)) + 2 * π = P.angle 0 := by
    rw [P.angle_last]
    ring
  rw [h0] at ht
  have key (j : Fin (m + 1)) : (P.angle j.castSucc - P.angle j.succ) /
      (P.angle j.castSucc - P.angle j.succ) *
        max 0 (min (t - P.angle j.succ) (P.angle j.castSucc - P.angle j.succ)) =
      min t (P.angle j.castSucc) - min t (P.angle j.succ) := by
    have := angle_succ_lt P j
    rw [div_self (by linarith), one_mul]
    rcases le_total t (P.angle j.succ) with h | h <;>
      rcases le_total t (P.angle j.castSucc) with h' | h' <;>
      simp [h, h'] <;> linarith
  rw [interp, Finset.sum_congr rfl fun j _ => key j, Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_castSucc fun k => min t (P.angle k)
  have h2 := Fin.sum_univ_succ fun k => min t (P.angle k)
  rw [min_eq_right ht.1] at h1
  rw [min_eq_left ht.2] at h2
  linarith

/-- Vertices that stay where they are do not move the points of the disk. -/
theorem moveMap_self (P : PolygonVertices m) : moveMap P P = .id _ := by
  ext z
  obtain ⟨t, ht, hz⟩ := exists_eq_norm_mul_exp (P.angle (Fin.last (m + 1))) (z : ℂ)
  rw [moveMap_mul_exp P P ht (norm_nonneg _) hz, interp_self P ht, ← hz, ContinuousMap.id_apply]

variable {X : Type*} [TopologicalSpace X] {P Q : PolygonVertices m} {T : Fin (m + 1) → Set X}
  {x : Fin m → X} {y : X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- A polygon represents the class to which its own class is carried when the vertices are
moved. -/
theorem isPolygonRepresentative_iff {φ : PolygonClass P T x y} : IsPolygonRepresentative Q u φ ↔
    ∃ h : IsWhitneyPolygon Q T x y u, pull P Q T x y (Quot.mk _ ⟨u, h⟩) = φ := by
  constructor
  · rintro ⟨v, rfl, H, V, rfl, rfl, hV, h⟩
    have h0 := h 0
    rw [H.source] at h0
    have hc : Continuous fun p : unitInterval × closedBall (0 : ℂ) 1 => H p.1 :=
      H.continuous.comp continuous_fst
    have hm := continuous_moveMap (V := fun _ => V 1) (fun _ => continuous_const) hV
    refine ⟨h0, Quot.sound ⟨{
      toFun := fun p => H p.1 (moveMap (V 1) (V p.1) p.2)
      continuous_toFun := hc.eval hm
      map_zero_left := fun z => by rw [H.source]; rfl
      map_one_left := fun z => by rw [H.target, moveMap_self]; rfl
      prop' := fun t => comp_moveMap (h t) }⟩⟩
  · rintro ⟨h, rfl⟩
    -- the vertices move with constant speed
    let V (t : unitInterval) : PolygonVertices m :=
      { angle := fun j => (1 - (t : ℝ)) * Q.angle j + t * P.angle j
        strictAnti_angle := fun i j hij => by
          have h1 := Q.strictAnti_angle hij
          have h2 := P.strictAnti_angle hij
          have h3 := t.2.1
          have h4 := t.2.2
          dsimp only
          rcases h3.eq_or_lt with h3 | h3
          · rw [← h3]
            linarith
          · nlinarith
        angle_last := by
          rw [Q.angle_last, P.angle_last]
          ring }
    have hV (j) : Continuous fun t => (V t).angle j := by
      change Continuous fun t : unitInterval => (1 - (t : ℝ)) * Q.angle j + t * P.angle j
      fun_prop
    have h0 : V 0 = Q := by
      cases Q
      simp [V]
    have h1 : V 1 = P := by
      cases P
      simp [V]
    refine ⟨⟨u.comp (moveMap P Q), comp_moveMap h⟩, rfl, {
      toFun := fun t => u.comp (moveMap (V t) Q)
      continuous_toFun := ?_
      source' := by rw [h0, moveMap_self, ContinuousMap.comp_id]
      target' := by rw [h1] }, V, h0, h1, hV, fun t => comp_moveMap h⟩
    have hm := continuous_moveMap (W := fun _ => Q) hV fun _ => continuous_const
    exact ContinuousMap.continuous_of_continuous_uncurry _ (u.continuous.comp hm)

end Published2.WhitneyPolygon
