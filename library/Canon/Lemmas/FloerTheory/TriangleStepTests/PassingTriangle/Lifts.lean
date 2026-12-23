/-
Lifts to the plane of the triangles of a steep line, a longitude and its finger.
-/
import Canon.Lemmas.FurtherTheory.TriangleClass.MultiplicitiesDetermine
import Canon.Lemmas.FloerTheory.TriangleStepTests.PassingTriangle.Curves
import Canon.Lemmas.HeegaardFloer.TorusDisk

/-!
# Triangles of a steep line, a longitude and its finger

Every Whitney triangle of the three circles with the top generator of the longitude and the finger
in one corner lifts to the plane.  There its sides lie on the lines of the circles through one
crossing, and the number of turns that the side on the longitude makes determines its class.

## Main definitions

* `FloerTheory.PassingTriangle.IsLift`: the lifts.

## Main results

* `FloerTheory.PassingTriangle.exists_isLift`: every triangle has one.
* `FloerTheory.PassingTriangle.IsLift.mk_eq_mk`: the number of turns determines the class.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open HeegaardFloer.TorusDisk
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle

noncomputable section

namespace FloerTheory.PassingTriangle

/-- A disc in the first symmetric product of the torus. -/
abbrev Disc := C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)

/-- The triangles whose third corner is the crossing `i` of the line and the finger. -/
abbrev IsTriangle (i : Fin 3) (u : Disc) : Prop :=
  IsWhitneyTriangle (torus (range ∘ steep)) (torus (range ∘ upperCircle))
    (torus (range ∘ finger)) startCorner topCorner (corner i) u

/-- The classes of these triangles. -/
abbrev CornerClass (i : Fin 3) := TriangleClass (torus (range ∘ steep))
  (torus (range ∘ upperCircle)) (torus (range ∘ finger)) startCorner topCorner (corner i)

/-- The longitude is parametrised by the second angle. -/
theorem upperCircle_exp (k : Fin (1 + 1 - 1)) (v : ℝ) :
    upperCircle k (Circle.exp (π + v)) = pt 0 v :=
  Prod.ext (congrArg Circle.exp (add_zero π).symm) rfl

/-- The finger is parametrised by the second angle. -/
theorem finger_exp (k : Fin (1 + 1 - 1)) (v : ℝ) :
    finger k (Circle.exp (π + v)) = pt (-Real.cos v) v := by
  refine Prod.ext ?_ rfl
  show Circle.exp (fingerHeight 1 _) = Circle.exp (π + -Real.cos v)
  rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm π v,
    Real.cos_add_pi]

theorem isCurveFamily_steep : CurveFamily.IsCurveFamily steep :=
  Diag.isCurveFamily_of_isSmoothEmbedding isSmoothEmbedding_steep
    fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h

theorem isCurveFamily_upperCircle : CurveFamily.IsCurveFamily upperCircle :=
  Diag.isCurveFamily_of_isSmoothEmbedding
    (fun i => fingerAt_zero ▸ isSmoothEmbedding_fingerAt 0 i)
    fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h

theorem isCurveFamily_finger : CurveFamily.IsCurveFamily finger :=
  Diag.isCurveFamily_of_isSmoothEmbedding (isSmoothEmbedding_fingerAt 1)
    fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h

/-- The map `w` lifts the triangle `u` to the plane of the coordinates `u` and `v`: its sides lie on
the line `v = 4 u`, the finger `u = - cos v` and the longitude `u = 0`, and the side on the
longitude starts `k` turns above the top generator. -/
structure IsLift (i : Fin 3) (u : Disc) (w : C(closedBall (0 : ℂ) 1, ℂ)) (k : ℤ) : Prop where
  pt_eq (z : closedBall (0 : ℂ) 1) : pt (w z).re (w z).im = coord (u z)
  im_eq {t : ℝ} : t ∈ Icc (-(π / 2)) (π / 2) → (w (circlePt t)).im = 4 * (w (circlePt t)).re
  re_eq {t : ℝ} : t ∈ Icc (π / 2) π → (w (circlePt t)).re = -Real.cos (w (circlePt t)).im
  re_eq_zero {t : ℝ} : t ∈ Icc π (3 * π / 2) → (w (circlePt t)).re = 0
  start_im : (w (circlePt π)).im = -(π / 2) + k * (2 * π)
  vertex_re : (w (circlePt (π / 2))).re = crossing i

/-- Every triangle has a lift. -/
theorem exists_isLift {i : Fin 3} {u : Disc} (hu : IsTriangle i u) : ∃ w k, IsLift i u w k := by
  obtain ⟨hx, hy, hv, hr, hl, hup⟩ := hu
  have hπ := Real.pi_pos
  obtain ⟨w', hw0, hw'⟩ := TorusDisk.exists_lift
    ⟨fun ζ => coord (u ζ), contMDiff_coord.continuous.comp u.continuous⟩ (circlePt (-(π / 2)))
    ⟨π + 0, π + 0⟩ (by
      show _ = coord (u _)
      rw [hx _ coe_circlePt_neg_pi_div_two, startCorner, coord_single]
      rfl)
  let w : C(closedBall (0 : ℂ) 1, ℂ) := w' - ContinuousMap.const _ ⟨π, π⟩
  have hw : ∀ ζ, pt (w ζ).re (w ζ).im = coord (u ζ) := fun ζ => by
    rw [show coord (u ζ) = AngleTorus.proj (w' ζ) from (hw' ζ).symm, pt]
    exact congrArg _ (Complex.ext (add_sub_cancel π _) (add_sub_cancel π _))
  have hw0' : w (circlePt (-(π / 2))) = 0 := by
    show w' _ - _ = _
    rw [hw0, add_zero]
    exact sub_self _
  have hexp : ∀ {a : ℝ} {n : ℤ}, a = n * (2 * π) → Circle.exp a = 1 := fun {a n} h => by
    rw [h, Circle.exp_int_mul_two_pi]
  let re' : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun ζ => (w ζ).re, by fun_prop⟩
  let st : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun ζ => (w ζ).im - 4 * (w ζ).re, by fun_prop⟩
  let cv : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun ζ => (w ζ).re + Real.cos (w ζ).im, by fun_prop⟩
  have sideA : ∀ t ∈ Icc (-(π / 2)) (π / 2), Circle.exp (st (circlePt t)) = 1 := by
    intro t ht
    have h := (mem_torus_iff _ _).1 (hr (circlePt t) (norm_circlePt t) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht))
    rw [← hw] at h
    obtain ⟨n, hn⟩ := pt_mem_steep.1 h
    exact hexp (n := n) (sub_eq_of_eq_add' hn)
  have sideB : ∀ t ∈ Icc π (3 * π / 2), Circle.exp (re' (circlePt t)) = 1 := by
    intro t ht
    have h := (mem_torus_iff _ _).1 (hl (circlePt t) (norm_circlePt t) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])))
    rw [← hw] at h
    obtain ⟨n, hn⟩ := pt_mem_upper.1 h
    exact hexp (n := n) hn
  have sideC : ∀ t ∈ Icc (π / 2) π, Circle.exp (cv (circlePt t)) = 1 := by
    intro t ht
    have h := (mem_torus_iff _ _).1 (hup (circlePt t) (norm_circlePt t) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2))
    rw [← hw] at h
    obtain ⟨n, hn⟩ := pt_mem_finger.1 h
    exact hexp (n := n) (show (w _).re + Real.cos (w _).im = _ by rw [hn]; ring)
  have hA : ∀ {t : ℝ}, t ∈ Icc (-(π / 2)) (π / 2) →
      (w (circlePt t)).im = 4 * (w (circlePt t)).re := fun {t} ht => by
    have := apply_circlePt_eq st sideA ht (t' := -(π / 2)) ⟨le_rfl, by linarith⟩
    rw [show st (circlePt (-(π / 2))) = 0 by simp [st, hw0']] at this
    exact sub_eq_zero.1 this
  have hB : ∀ {t : ℝ}, t ∈ Icc π (3 * π / 2) → (w (circlePt t)).re = 0 := fun {t} ht => by
    refine (apply_circlePt_eq re' sideB ht (t' := 3 * π / 2) ⟨by linarith, le_rfl⟩).trans ?_
    rw [circlePt_three_pi_div_two]
    exact congrArg Complex.re hw0'
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (w (circlePt π)).im = -(π / 2) + k * (2 * π) := by
    refine exp_pi_add_eq_iff.1 ?_
    have := (hw (circlePt π)).trans (by rw [hy _ Complex.exp_pi_mul_I, topCorner, coord_single])
    exact congrArg Prod.snd this
  have hC : ∀ {t : ℝ}, t ∈ Icc (π / 2) π →
      (w (circlePt t)).re = -Real.cos (w (circlePt t)).im := fun {t} ht => by
    have := apply_circlePt_eq cv sideC ht (t' := π) ⟨by linarith, le_rfl⟩
    rw [show cv (circlePt π) = 0 by
      show (w (circlePt π)).re + Real.cos (w (circlePt π)).im = 0
      rw [hB ⟨le_rfl, by linarith⟩, hk, Real.cos_add_int_mul_two_pi, Real.cos_neg,
        Real.cos_pi_div_two, add_zero]] at this
    exact eq_neg_of_add_eq_zero_left this
  refine ⟨w, k, hw, hA, hC, hB, hk, ?_⟩
  have h1 := hC (t := π / 2) ⟨le_rfl, by linarith⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (w (circlePt (π / 2))).re = crossing i + n * (2 * π) := by
    refine exp_pi_add_eq_iff.1 ?_
    have := (hw (circlePt (π / 2))).trans (by
      rw [hv _ coe_circlePt_pi_div_two, corner, coord_single])
    exact congrArg Prod.fst this
  have h3 := crossing_add_cos i
  have hn0 : n = 0 := by
    have h4 : |(n : ℝ) * (2 * π)| < 1 * (2 * π) := by
      rw [show (n : ℝ) * (2 * π) = (w (circlePt (π / 2))).re - crossing i by linarith, abs_lt]
      constructor <;> linarith [Real.neg_one_le_cos (w (circlePt (π / 2))).im,
        Real.cos_le_one (w (circlePt (π / 2))).im, Real.neg_one_le_cos (4 * crossing i),
        Real.cos_le_one (4 * crossing i), Real.pi_gt_three]
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h4
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right h4 Real.two_pi_pos.le)
  rw [hn, hn0, Int.cast_zero, zero_mul, add_zero]

/-! ### The sides -/

/-- The angles of the sides of a lifted triangle on their circles. -/
def sideAngles (w : C(closedBall (0 : ℂ) 1, ℂ)) : ℕ → Fin 1 → ℝ → ℝ
  | 0, _, t => π + (w (circlePt t)).re
  | _, _, t => π + (w (circlePt t)).im

/-- They are boundary lifts of the triangle. -/
theorem IsLift.isBoundaryLift {i : Fin 3} {u : Disc} {w : C(closedBall (0 : ℂ) 1, ℂ)} {k : ℤ}
    (h : IsLift i u w k) : ∀ j < 3, IsBoundaryLift
      (Polygon.triangleFamilies steep upperCircle finger j) u (Polygon.triangleTimes j)
      (Polygon.triangleTimes (j + 1)) (sideAngles w j) := by
  have hre : Continuous fun t => π + (w (circlePt t)).re :=
    continuous_const.add (Complex.continuous_re.comp (w.continuous.comp continuous_circlePt))
  have him : Continuous fun t => π + (w (circlePt t)).im :=
    continuous_const.add (Complex.continuous_im.comp (w.continuous.comp continuous_circlePt))
  have key : ∀ (t : ℝ) {c : Fin 1 → Circle → AngleTorus} {s : Circle},
      c 0 s = pt (w (circlePt t)).re (w (circlePt t)).im →
        (SymmetricProductSpace.mk fun j => c j s) =
          diskExtension u (Complex.exp (t * Complex.I)) := fun t {c s} e => by
    rw [show diskExtension u (Complex.exp (t * Complex.I)) = u (circlePt t) from
      dif_pos (mem_closedBall_zero_iff.2 (norm_circlePt t).le), ← single_coord (u _), ← h.pt_eq,
      ← e]
    exact congrArg _ (funext fun j => by rw [Subsingleton.elim (α := Fin 1) j 0])
  intro j hj
  match j, hj with
  | 0, _ =>
    refine ⟨fun _ => hre.continuousOn, fun t ht => key t ?_⟩
    rw [h.im_eq ht]
    exact steep_exp 0 _
  | 1, _ =>
    refine ⟨fun _ => him.continuousOn, fun t ht => key t ?_⟩
    rw [h.re_eq ht]
    exact finger_exp 0 _
  | 2, _ =>
    refine ⟨fun _ => him.continuousOn, fun t ht => key t ?_⟩
    rw [h.re_eq_zero ht]
    exact upperCircle_exp 0 _

/-- The ends of the sides. -/
theorem IsLift.ends {i : Fin 3} {u : Disc} {w : C(closedBall (0 : ℂ) 1, ℂ)} {k : ℤ}
    (h : IsLift i u w k) : (w (circlePt (-(π / 2)))).re = 0 ∧
      (w (circlePt (π / 2))).im = 4 * crossing i ∧ (w (circlePt (3 * π / 2))).im = 0 := by
  have hπ := Real.pi_pos
  have h0 : (w (circlePt (-(π / 2)))).re = 0 :=
    circlePt_three_pi_div_two ▸ h.re_eq_zero ⟨by linarith, le_rfl⟩
  refine ⟨h0, h.vertex_re ▸ h.im_eq ⟨by linarith, le_rfl⟩, ?_⟩
  rw [circlePt_three_pi_div_two, h.im_eq ⟨le_rfl, by linarith⟩, h0, mul_zero]

/-- **Triangles with equally many turns have one class.** -/
theorem IsLift.mk_eq_mk {i : Fin 3} {u u' : Disc} {w w' : C(closedBall (0 : ℂ) 1, ℂ)} {k : ℤ}
    (h : IsLift i u w k) (h' : IsLift i u' w' k) (hu : IsTriangle i u) (hu' : IsTriangle i u') :
    (Quot.mk _ ⟨u, hu⟩ : CornerClass i) = Quot.mk _ ⟨u', hu'⟩ := by
  obtain ⟨u₁, hu₁, hh, hbd⟩ := FurtherTheory.exists_homotopicWith_eq_on_circle isCurveFamily_steep
    isCurveFamily_upperCircle isCurveFamily_finger hu hu' h.isBoundaryLift h'.isBoundaryLift
    fun j hj _ => by
      obtain ⟨a1, a2, a3⟩ := h.ends
      obtain ⟨b1, b2, b3⟩ := h'.ends
      match j, hj with
      | 0, _ =>
        exact congrArg₂ (fun a b => (π + a) - (π + b)) (h.vertex_re.trans h'.vertex_re.symm)
          (a1.trans b1.symm)
      | 1, _ =>
        exact congrArg₂ (fun a b => (π + a) - (π + b)) (h.start_im.trans h'.start_im.symm)
          (a2.trans b2.symm)
      | 2, _ =>
        exact congrArg₂ (fun a b => (π + a) - (π + b)) (a3.trans b3.symm)
          (h.start_im.trans h'.start_im.symm)
  refine (Quot.sound hh : _ = Quot.mk _ ⟨u₁, hu₁⟩).trans
    (FurtherTheory.triangleClass_eq_of_homotopicRel hu₁ hu'
      (FurtherTheory.homotopicRel_of_differenceDisk (h := hbd)
        (DomainDetermines.homotopicRel_const_of_genus_one Surface.isOfType_torus rfl _
          fun z hz => FurtherTheory.differenceDisk_of_norm_eq_one hz)))

end FloerTheory.PassingTriangle

end
