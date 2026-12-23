/-
The closed core of a handle and the discs of a handle chart.
-/
import Canon.Lemmas.Lasagna.TwoHandle.HandleChart
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.BallPair

/-!
# The closed core of a handle in a chart

A handle chart of a 2-handlebody continues the handle into the ball.  A flat disc of the chart
that reaches into the ball is closed by a disc of the ball.  For a two-cocycle this sphere has the
value of the core of the handle closed by the cone on the core of the tube.

## Main results

* `FurtherNotions.QuadraticCorrection.discValue_eq_coreDisc`: discs in the handle.
* `FurtherNotions.QuadraticCorrection.capValue_eq_of_chart`: the value of the closed core.
-/

open Set Metric AlgebraicTopology Topology
open FloerTheory.NegativeDefinite FloerTheory.NegativeDefinite.SpinC
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : E4 → W}
  {η : Fin m → ℂ × ℂ → W} {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]

/-- A disc in a handle with the rim of the core has the value of the core. -/
theorem discValue_eq_coreDisc (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    {y : singularCochain W G 2} (hy : singularCoboundary R W G 2 y = 0) (j : Fin m)
    {D : C(closedBall (0 : ℂ) 1, W)} (hD : ∀ z, D z ∈ range (handleMap φ j))
    (hrim : ∀ z, D (discRim z) = η j (z, 0)) :
    discValue y D = discValue y (coreDisc φ j ⟨0, mem_closedBall_self zero_le_one⟩) := by
  have h := SpinSurface.isHandleMaps hW
  have := h.t2Space
  have hη : ∀ q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1, handleMap φ j q = η j (q.1, q.2) :=
    fun q => (hW.2.1 j q).symm
  have hinj : Function.Injective (handleMap φ j) := fun q q' e => by
    rw [hη, hη] at e
    have e1 := h.injOn_handle j ⟨q.1.2, q.2.2⟩ ⟨q'.1.2, q'.2.2⟩ e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e1)) (Subtype.ext (congrArg Prod.snd e1))
  have hemb : IsEmbedding (handleMap φ j) :=
    ((map_continuous (handleMap φ j)).isClosedEmbedding hinj).isEmbedding
  choose D' hD' using hD
  let E : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :=
    ⟨D', hemb.continuous_iff.2 ((map_continuous D).congr fun c => (hD' c).symm)⟩
  have hE : (handleMap φ j).comp E = D := ContinuousMap.ext hD'
  rw [← hE]
  refine discValue_comp_eq R hy (handleMap φ j) (D' := ⟨fun z => (z, ⟨0, mem_closedBall_self
    zero_le_one⟩), by fun_prop⟩) fun z => hinj ?_
  exact (hD' _).trans ((hrim z).trans (hη (discRim z, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)

/-- **The value of the closed core in a chart.**  A flat disc of a handle chart is closed by any
disc of the ball with the same rim. -/
theorem capValue_eq_of_chart (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (H : Lasagna.HandleChart oW b η T) {y : singularCochain W G 2}
    (hy : singularCoboundary R W G 2 y = 0) (j : Fin m) {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ < 2) {w : ℂ}
    (hw : ‖w‖ < 1) {D : C(closedBall (0 : ℂ) 1, W)} (hD : ∀ z, D z = H j (ρ * (z : ℂ), w))
    {E : C(closedBall (0 : ℂ) 1, closedBall (0 : E4) 1)}
    (hE : ∀ z : Circle, (E (discRim z) : E4) = (2 - ρ) • (T j (Complex.arg z, w) : E4)) :
    capValue φ y j = discValue y ((ballMap φ).comp E) - discValue y D := by
  have h := SpinSurface.isHandleMaps hW
  have : ContractibleSpace (closedBall (0 : E4) 1) :=
    (convex_closedBall (0 : E4) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨K, hK⟩ := exists_coboundary_eq R (y := singularCochainMap R G 2 (ballMap φ) y)
    (by rw [← singularCochainMap_singularCoboundary, hy, map_zero])
  let r : unitInterval → ℝ := fun s => 1 + s * (ρ - 1)
  have hr : ∀ s, 1 ≤ r s ∧ r s < 2 := fun s => by
    have h3 := s.2.1
    have h4 := s.2.2
    constructor <;> simp only [r] <;> nlinarith
  have hrc : Continuous r := by fun_prop
  have hsw : ∀ s : unitInterval, ‖((s : ℝ) : ℂ) * w‖ < 1 := fun s => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt hw
  have hdom : ∀ p : unitInterval × closedBall (0 : ℂ) 1,
      (((r p.1 : ℝ) : ℂ) * (p.2 : ℂ), ((p.1 : ℝ) : ℂ) * w) ∈ Lasagna.handleDomain := fun p => by
    refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 (hsw p.1)⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hr p.1).1)]
    exact (mul_le_of_le_one_right (zero_le_one.trans (hr p.1).1)
      (mem_closedBall_zero_iff.1 p.2.2)).trans_lt (hr p.1).2
  let Φ : C(unitInterval × closedBall (0 : ℂ) 1, W) :=
    ⟨fun p => H j (((r p.1 : ℝ) : ℂ) * (p.2 : ℂ), ((p.1 : ℝ) : ℂ) * w),
      continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (g := H j)
        (f := fun p : unitInterval × closedBall (0 : ℂ) 1 =>
          (((r p.1 : ℝ) : ℂ) * (p.2 : ℂ), ((p.1 : ℝ) : ℂ) * w))
        (H.isLocalDiffeomorphAt' j _ (hdom p)).contMDiffAt.continuousAt (by fun_prop)⟩
  let l : C(unitInterval × Circle, closedBall (0 : E4) 1) :=
    ⟨fun p => ⟨(2 - r p.1) • (T j (Complex.arg p.2, ((p.1 : ℝ) : ℂ) * w) : E4), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (by linarith [(hr p.1).2])]
      linarith [(hr p.1).1]⟩, by
      refine Continuous.subtype_mk ((continuous_const.sub (hrc.comp continuous_fst)).smul
        (continuous_subtype_val.comp ?_)) _
      exact (SpinSurface.continuousOn_apply_arg T j).comp_continuous
        (f := fun p : unitInterval × Circle => ((p.2 : ℂ), ((p.1 : ℝ) : ℂ) * w)) (by fun_prop)
        fun p => Circle.coe_ne_zero p.2⟩
  have key := discValue_sub_eq_of_homotopy R hy hK Φ l fun s z => by
    have h3 : ‖((r s : ℝ) : ℂ) * (z : ℂ)‖ = r s := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans (hr s).1)]
    show H j (((r s : ℝ) : ℂ) * (z : ℂ), ((s : ℝ) : ℂ) * w) = ballMap φ (l (s, z))
    refine (H.eq_radial' j _ _ (h3.symm ▸ (hr s).1) (h3.symm ▸ (hr s).2) (hsw s)).trans ?_
    rw [h3, Complex.arg_real_mul _ (one_pos.trans_le (hr s).1)]
    exact hW.1 (l (s, z))
  have hball : ∀ E' : C(closedBall (0 : ℂ) 1, closedBall (0 : E4) 1),
      discValue y ((ballMap φ).comp E') = loopValue K (E'.comp discRim) := fun E' => by
    rw [← discValue_map R, ← hK, discValue_coboundary]
  have e0 : l.comp (annulusRim 0) = (coneDisc T j 0).comp discRim := ContinuousMap.ext fun z =>
    Subtype.ext (by
      show (2 - r 0) • (T j (Complex.arg z, (((0 : unitInterval) : ℝ) : ℂ) * w) : E4) =
        ‖(z : ℂ)‖ • (T j (Complex.arg z, 0) : E4)
      simp only [r, Set.Icc.coe_zero, zero_mul, Complex.ofReal_zero, Circle.norm_coe]
      norm_num)
  have e1 : l.comp (annulusRim 1) = E.comp discRim := ContinuousMap.ext fun z => Subtype.ext (by
      refine Eq.trans ?_ (hE z).symm
      show (2 - r 1) • (T j (Complex.arg z, (((1 : unitInterval) : ℝ) : ℂ) * w) : E4) = _
      simp only [r, Set.Icc.coe_one, one_mul, Complex.ofReal_one]
      ring_nf)
  have d1 : Φ.comp ⟨fun a => (1, a), by fun_prop⟩ = D := ContinuousMap.ext fun z => by
    refine Eq.trans ?_ (hD z).symm
    show H j (((r 1 : ℝ) : ℂ) * (z : ℂ), (((1 : unitInterval) : ℝ) : ℂ) * w) = _
    simp [r]
  have d0 : discValue y (Φ.comp ⟨fun a => (0, a), by fun_prop⟩) =
      discValue y (coreDisc φ j ⟨0, mem_closedBall_self zero_le_one⟩) := by
    have hΦ : ∀ z, Φ (0, z) = H j (z, 0) := fun z => by
      show H j (((r 0 : ℝ) : ℂ) * (z : ℂ), (((0 : unitInterval) : ℝ) : ℂ) * w) = _
      simp [r]
    refine discValue_eq_coreDisc (R := R) hW hy j (fun z => ?_) fun z => ?_
    · obtain ⟨q, hq, e⟩ := H.mem_handle' j z 0 (mem_closedBall_zero_iff.1 z.2) (by simp)
      exact ⟨(⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), (hW.2.1 j _).symm.trans (e.trans (hΦ z).symm)⟩
    · refine (hΦ _).trans ((H.eq_radial' j z 0 (Circle.norm_coe z).ge
        ((Circle.norm_coe z).trans_lt one_lt_two) (by simp)).trans ?_)
      rw [Circle.norm_coe, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
      exact (h.ball_eq_handle_iff (norm_eq_of_mem_sphere _).le
        ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe z).le, mem_closedBall_self zero_le_one⟩).2
        ⟨Circle.norm_coe z, rfl⟩
  rw [e0, e1, d0, d1, ← hball, ← hball] at key
  rw [capValue, ← neg_sub, key, neg_sub]

end FurtherNotions.QuadraticCorrection

end
