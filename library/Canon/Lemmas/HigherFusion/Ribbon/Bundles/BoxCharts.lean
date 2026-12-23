import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ConicallySmooth
import Canon.Lemmas.Topology.Conical.Folds.Covers

/-!
# Box charts of manifolds with walls

The charts of a family of manifolds with walls give parametrisations of its members by boxes, or by
the parts of boxes on some sides of the wall.

## Main results

* `HigherFusion.WalledFamily.eventually_isBoxChart`
-/

open Set Filter Topology Topology.Fold
open scoped ContDiff

noncomputable section

namespace HigherFusion

variable {a : Fin 3 → ℝ}

/-- The point of `ℝ³` with given coordinates in the box at the point `a` of a wall. -/
def ofBox (a : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 2) × ℝ) : Fin 3 → ℝ :=
  ![a 0 + z.1 0, a 1 + z.1 1, z.2]

/-- The coordinates of a point of `ℝ³` in the box at the point `a` of a wall. -/
def toBox (a y : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (WithLp.toLp 2 ![y 0 - a 0, y 1 - a 1], y 2)

theorem contDiff_ofBox : ContDiff ℝ ∞ (ofBox a) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> dsimp [ofBox] <;> fun_prop

theorem contDiff_toBox : ContDiff ℝ ∞ (toBox a) := by
  refine (PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => ?_)).prodMk (contDiff_apply ℝ ℝ 2)
  fin_cases i <;> dsimp <;> fun_prop

theorem toBox_ofBox (z : EuclideanSpace ℝ (Fin 2) × ℝ) : toBox a (ofBox a z) = z := by
  refine Prod.ext (PiLp.ext fun i => ?_) rfl
  fin_cases i <;> simp [toBox, ofBox]

theorem ofBox_toBox (y : Fin 3 → ℝ) : ofBox a (toBox a y) = y := by
  funext i
  fin_cases i <;> simp [toBox, ofBox]

theorem ofBox_zero (ha : a 2 = 0) : ofBox a 0 = a := by
  funext i
  fin_cases i <;> simp [ofBox, ha]

/-- What holds near the centre holds in small boxes. -/
theorem eventually_forall_mem_box {p : EuclideanSpace ℝ (Fin 2) × ℝ → Prop}
    (h : ∀ᶠ z in 𝓝 0, p z) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ box (EuclideanSpace ℝ (Fin 2)) δ, p z := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ z hz
  rw [box_eq_ball] at hz
  exact h z (Metric.ball_subset_ball hδ.2.le hz)

namespace WalledFamily

variable {Q : ParameterSpace} {W : WalledFamily Q} {q : Q.Point} {x : Fin W.dim → ℝ}
  {m : Set ℝ × Set ℝ} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}

/-- The charts of a family of manifolds with walls are box charts of its members. -/
theorem eventually_isBoxChart (h : (W.withFrame 0).IsChartAt {q} (x, q) m φ κ)
    (hx : (x, q) ∈ W.space) (h0 : φ (x, Q.vec q) 2 = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsBoxChart {y | (y, q) ∈ W.space} {y | (y, q) ∈ W.wall}
      {k | ((k : ℤ) : ℝ) ∈ m.1} δ (fun z => κ (ofBox (φ (x, Q.vec q)) z, Q.vec q))
        fun y => toBox (φ (x, Q.vec q)) (φ (y, Q.vec q)) := by
  have h1 : Tendsto (fun z => (ofBox (φ (x, Q.vec q)) z, Q.vec q)) (𝓝 0)
      (𝓝 (φ (x, Q.vec q), Q.vec q)) :=
    (contDiff_ofBox.continuous.tendsto' _ _ (ofBox_zero h0)).prodMk_nhds tendsto_const_nhds
  have h2 : Tendsto (fun z => κ (ofBox (φ (x, Q.vec q)) z, Q.vec q)) (𝓝 0) (𝓝 x) := by
    have h3 := h.contDiffAt_symm.self_of_nhds.continuousAt.tendsto
    rw [(h.mem_space.self_of_nhds.1 hx).2.2] at h3
    exact h3.comp h1
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1
    (((Continuous.prodMk_left q).continuousAt.eventually h.mem_space).and
      (((Continuous.prodMk_left q).continuousAt.eventually h.mem_wall).and
        ((Continuous.prodMk_left (Q.vec q)).continuousAt.eventually h.contDiffAt)))
  have hφN : ∀ y ∈ N, ContDiffAt ℝ ∞ (fun y => toBox (φ (x, Q.vec q)) (φ (y, Q.vec q))) y :=
    fun y hy => contDiff_toBox.contDiffAt.comp y
      (ContDiffAt.comp y (g := φ) (hN y hy).2.2 (contDiffAt_id.prodMk contDiffAt_const))
  filter_upwards [eventually_forall_mem_box ((h1.eventually h.contDiffAt_symm).and
    ((h1.eventually h.left_inv).and (h2.eventually (hNo.mem_nhds hxN))))] with δ hδ
  have h3 : ∀ z ∈ sideBox (EuclideanSpace ℝ (Fin 2)) {k | ((k : ℤ) : ℝ) ∈ m.1} δ,
      (κ (ofBox (φ (x, Q.vec q)) z, Q.vec q), q) ∈ W.space := fun z hz => by
    obtain ⟨-, h4, h5⟩ := hδ z hz.1
    refine (hN _ h5).1.2 ⟨rfl, ?_, ?_⟩
    · change φ (κ (ofBox _ z, Q.vec q), Q.vec q) 2 ∈ m.1
      rw [h4]
      exact (mem_range_height_iff_of_mem_wallModels h.mem_wallModels).1 hz.2
    · exact congrArg (fun a => κ (a, Q.vec q)) h4
  refine ⟨fun z hz => ?_, ?_, fun z hz => ?_, ?_, ?_⟩
  · exact (ContDiffAt.comp z (g := κ) (hδ z hz).1
      (contDiff_ofBox.contDiffAt.prodMk contDiffAt_const)).contDiffWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    exact (hφN _ (hδ z hz.1).2.2).contDiffWithinAt
  · exact (congrArg _ (hδ z hz.1).2.1).trans (toBox_ofBox z)
  · refine ⟨_, ContinuousOn.isOpen_inter_preimage
      (fun y hy => (hφN y hy).continuousAt.continuousWithinAt) hNo
        (box_eq_ball (E := EuclideanSpace ℝ (Fin 2)) (δ := δ) ▸ Metric.isOpen_ball), ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyN, hyδ⟩
      obtain ⟨-, h4, h5⟩ := (hN y hyN).1.1 hy
      refine ⟨_, ⟨hyδ, (mem_range_height_iff_of_mem_wallModels h.mem_wallModels).2 h4⟩, ?_⟩
      exact (congrArg (fun a => κ (a, Q.vec q)) (ofBox_toBox _)).trans h5
    · rintro ⟨z, hz, rfl⟩
      refine ⟨h3 z hz, (hδ z hz.1).2.2, ?_⟩
      change toBox _ (φ (κ (ofBox _ z, Q.vec q), Q.vec q)) ∈ box (EuclideanSpace ℝ (Fin 2)) δ
      rw [(hδ z hz.1).2.1, toBox_ofBox]
      exact hz.1
  · have h4 : ∀ z ∈ sideBox (EuclideanSpace ℝ (Fin 2)) {k | ((k : ℤ) : ℝ) ∈ m.1} δ,
        ((κ (ofBox (φ (x, Q.vec q)) z, Q.vec q), q) ∈ W.wall ↔ z.2 ∈ m.2) := fun z hz => by
      obtain ⟨-, h4, h5⟩ := hδ z hz.1
      refine (hN _ h5).2.1.trans ((and_iff_right (h3 z hz)).trans ?_)
      change φ (κ (ofBox _ z, Q.vec q), Q.vec q) 2 ∈ m.2 ↔ _
      rw [h4]
      rfl
    rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
    · exact .inr ⟨by simp, fun z hz => (h4 z hz).not.2 id⟩
    all_goals exact .inl fun z hz => h4 z hz

end WalledFamily

end HigherFusion

end
