/-
Coordinates of the shell in which the exterior of a knot and the torus piece meet.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Glued

/-!
# The shell of a closed manifold of a knot

The open exterior of a knot and the piece of the three-torus are glued along a shell, a torus times
an interval.  Its points are given by a longitude, a meridian and a radius, in the exterior and in
the piece.

## Main definitions and results

* `FurtherProofs.InstantonKnot.ShellPoint`
* `FurtherProofs.InstantonKnot.ShellPoint.inPiece`
* `FurtherProofs.InstantonKnot.ShellPoint.inExterior`
* `FurtherProofs.InstantonKnot.ShellPoint.exists_section`
-/

open Set Topology Real GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

/-- The coordinates of a shell: the longitude, the meridian and the radius. -/
abbrev ShellPoint : Type := Circle × Circle × Ioo (1 : ℝ) 2

/-- The square point of a shell point. -/
def ShellPoint.square (x : ShellPoint) : ℂ := squarePoint (x.2.2.1 ^ 2)⁻¹ x.1

/-- The square point lies inside the square, on the level of the radius. -/
theorem ShellPoint.square_mem (x : ShellPoint) :
    x.square.re ^ 2 < 1 ∧ x.square.im ^ 2 < 1 ∧ squareLevel x.square = (x.2.2.1 ^ 2)⁻¹ := by
  obtain ⟨h0, h1⟩ := inv_sq_mem x.2.2.2.1.le
  have h2 : (x.2.2.1 ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith [x.2.2.2.1])
  have h := (squarePoint_mem h0 h1 (circle_re_sq_add x.1)).2.2 h2
  exact ⟨h.1, h.2, squareLevel_squarePoint h0 h1 (circle_re_sq_add x.1)⟩

/-- The square point is continuous. -/
theorem ShellPoint.continuous_square : Continuous ShellPoint.square := by
  have h : Continuous fun a : ℝ × ℂ => squarePoint a.1 a.2 := by
    unfold squarePoint squareRadius
    have h1 : ∀ a : ℝ × ℂ, (1 + √(1 - 4 * a.1 * (a.2.re ^ 2 * a.2.im ^ 2))) ≠ 0 := fun a => by
      positivity
    exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (Continuous.div (by fun_prop) (by fun_prop) h1))).mul continuous_snd
  refine h.comp (f := fun x : ShellPoint => ((x.2.2.1 ^ 2)⁻¹, (x.1 : ℂ))) ?_
  refine Continuous.prodMk (Continuous.inv₀ (by fun_prop) fun x => ?_) (by fun_prop)
  exact pow_ne_zero 2 (one_pos.trans x.2.2.2.1).ne'

/-- The point of the piece of the torus of a shell point. -/
def ShellPoint.inPiece (x : ShellPoint) : piece :=
  ⟨squareInTorus x.2.1 x.square, squareInTorus_mem_piece _ x.square_mem.1.le x.square_mem.2.1.le (by
    rw [x.square_mem.2.2, one_div]
    exact inv_strictAnti₀ (pow_pos (one_pos.trans x.2.2.2.1) 2)
      (by nlinarith [x.2.2.2.1, x.2.2.2.2]))⟩

/-- The point of the piece is continuous. -/
theorem ShellPoint.continuous_inPiece : Continuous ShellPoint.inPiece :=
  (continuous_squareInTorus.comp
    ((continuous_fst.comp continuous_snd).prodMk continuous_square)).subtype_mk _

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

namespace ShellPoint

open GaugeAnalysis.KnotExterior

/-- The disc coordinate of a shell point. -/
def disc (x : ShellPoint) : ℂ := (x.2.2.1 : ℂ) * x.2.1

/-- The norm of the disc coordinate. -/
theorem norm_disc (x : ShellPoint) : ‖x.disc‖ = x.2.2.1 := by
  rw [disc, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (one_pos.trans x.2.2.2.1).le]

/-- The direction of the disc coordinate. -/
theorem phase_disc (x : ShellPoint) : phase x.disc = x.2.1 :=
  phase_ofReal_mul (one_pos.trans x.2.2.2.1) _

/-- The point of the open exterior of a shell point. -/
def inExterior (x : ShellPoint) : exteriorInterior T :=
  ⟨tubePoint T x.1 x.disc, (apply_mem_exteriorInterior_iff T _ _).2 (x.norm_disc ▸ x.2.2.2.1)⟩

/-- The point of the open exterior is continuous. -/
theorem continuous_inExterior : Continuous (inExterior T) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
  refine ContinuousAt.comp (g := fun a : ℂ × ℂ => tubePoint T a.1 a.2)
    (f := fun x : ShellPoint => ((x.1 : ℂ), x.disc))
    (contMDiffAt_tubePoint T (Circle.coe_ne_zero x.1) x.disc).continuousAt ?_
  unfold disc
  fun_prop

/-- The two points of a shell point are glued. -/
theorem inl_inExterior (x : ShellPoint) :
    (gluing T).inl (x.inExterior T) = (gluing T).inr x.inPiece := by
  have h1 : 1 < ‖x.disc‖ := x.norm_disc ▸ x.2.2.2.1
  have h2 : ‖x.disc‖ < 2 := x.norm_disc ▸ x.2.2.2.2
  refine (gluing T).inl_eq_inr_iff.2 ⟨⟨(Complex.arg x.1, x.disc),
    ⟨trivial, mem_ball_zero_iff.2 h2⟩, rfl⟩, Subtype.ext ((coe_toPiece T h1.le h2).trans ?_)⟩
  rw [toTorus, discCoord_apply, phase_disc, (shell_data T).2, norm_disc, Circle.exp_arg]
  rfl

/-- **The coordinates of the shell.** -/
theorem exists_section : ∃ s : C(↥(range (gluing T).inl ∩ range (gluing T).inr), ShellPoint),
    (∀ y, (gluing T).inl ((s y).inExterior T) = y) ∧ ∀ y x, y.1 = (gluing T).inl (x.inExterior T) →
      s y = x := by
  let e : exteriorInterior T ≃ₜ range (gluing T).inl :=
    (gluing T).isOpenEmbedding_inl.isEmbedding.toHomeomorph
  let x : ↥(range (gluing T).inl ∩ range (gluing T).inr) → exteriorInterior T := fun y =>
    e.symm ⟨y, y.2.1⟩
  have hxc : Continuous x := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hx : ∀ y, (gluing T).inl (x y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply _)
  have hU : ∀ y, ∃ (t : ℝ) (w : ℂ), 1 < ‖w‖ ∧ ‖w‖ < 2 ∧ T 0 (t, w) = (x y).1 := fun y => by
    obtain ⟨z, hz⟩ := y.2.2
    exact exists_of_mem_shellBand T ((gluing T).inl_eq_inr_iff.1 ((hx y).trans hz.symm)).1
  have hr : ∀ y, ‖discCoord T (x y).1‖ ∈ Ioo (1 : ℝ) 2 := fun y => by
    obtain ⟨t, w, h1, h2, h⟩ := hU y
    rw [← h, discCoord_apply]
    exact ⟨h1, h2⟩
  have hmem : ∀ y, (x y).1 ∈ range (T 0) := fun y => by
    obtain ⟨t, w, -, -, h⟩ := hU y
    exact ⟨_, h⟩
  have hdc : Continuous fun y => discCoord T (x y).1 := continuous_iff_continuousAt.2 fun y =>
    (contMDiffAt_discCoord T (hmem y)).continuousAt.comp (f := fun y => (x y).1)
      (continuous_subtype_val.comp hxc).continuousAt
  have hac : Continuous fun y => angleCoord T (x y).1 := continuous_iff_continuousAt.2 fun y =>
    (contMDiffAt_angleCoord T (hmem y)).continuousAt.comp (f := fun y => (x y).1)
      (continuous_subtype_val.comp hxc).continuousAt
  have hpc : Continuous fun y => phase (discCoord T (x y).1) :=
    continuous_iff_continuousAt.2 fun y =>
      (contMDiffAt_phase (norm_pos_iff.1 (one_pos.trans (hr y).1))).continuousAt.comp
        (f := fun y => discCoord T (x y).1) hdc.continuousAt
  let s : C(↥(range (gluing T).inl ∩ range (gluing T).inr), ShellPoint) :=
    ⟨fun y => (angleCoord T (x y).1, phase (discCoord T (x y).1), ⟨‖discCoord T (x y).1‖, hr y⟩),
      hac.prodMk (hpc.prodMk (hdc.norm.subtype_mk _))⟩
  refine ⟨s, fun y => (congrArg _ (Subtype.ext ?_)).trans (hx y), fun y z h => ?_⟩
  · obtain ⟨t, w, h1, h2, h⟩ := hU y
    have hw : w ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
    have e1 : (s y).disc = w := by
      show (‖discCoord T (x y).1‖ : ℂ) * phase (discCoord T (x y).1) = w
      rw [← h, discCoord_apply, coe_phase hw, mul_div_cancel₀]
      exact_mod_cast norm_ne_zero_iff.2 hw
    have e2 : (s y).1 = Circle.exp t := by
      show angleCoord T (x y).1 = _
      rw [← h, angleCoord_apply]
    show tubePoint T (s y).1 (s y).disc = (x y).1
    rw [e1, e2, ← h]
    exact tube_apply_eq_of_exp_eq T (Circle.exp_arg _) w
  · have h1 : x y = z.inExterior T := (gluing T).inl_injective ((hx y).trans h)
    have h2 : discCoord T (x y).1 = z.disc := by rw [h1]; exact discCoord_apply T _ _
    have h3 : angleCoord T (x y).1 = z.1 := by
      rw [h1]
      exact (angleCoord_apply T _ _).trans (Circle.exp_arg _)
    exact Prod.ext h3 (Prod.ext ((congrArg phase h2).trans z.phase_disc)
      (Subtype.ext ((congrArg norm h2).trans z.norm_disc)))

end ShellPoint

end FurtherProofs.InstantonKnot

end
