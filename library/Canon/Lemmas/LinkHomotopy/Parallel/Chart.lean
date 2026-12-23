/-
Charts of a complement near an arc, with polar coordinates around the arc.
-/
import Canon.Lemmas.LinkHomotopy.Parallel.Killing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Polar charts of a complement

Near an arc the complement is an image of a product of an interval of levels with a punctured
disc.  In polar coordinates this product is covered by a convex set, so its points are joined
inside it, and an abelian invariant of its loops is determined by its value on any circle about
the arc.

## Main results

* `LinkHomotopy.PolarChart`: such a chart.
* `LinkHomotopy.PolarChart.exists_path`: its points are joined inside it.
* `LinkHomotopy.PolarChart.eq_one`: an invariant that dies on one circle dies on all its loops.
-/

open Set Metric
open scoped Topology unitInterval

noncomputable section

namespace LinkHomotopy

variable {E : Type*} [TopologicalSpace E] {C : Set E}

/-- A piece `W ∩ C` of a set `C`, the image of levels in a convex set times radii in a convex set
of positive numbers times angles, with a continuous inverse into the punctured discs. -/
structure PolarChart (C : Set E) where
  /-- The piece of the space. -/
  W : Set E
  /-- The levels. -/
  levels : Set ℝ
  /-- The radii. -/
  radii : Set ℝ
  /-- The parametrisation. -/
  param : ℝ × ℂ → E
  /-- The coordinates. -/
  coord : E → ℝ × ℂ
  convex_levels : Convex ℝ levels
  convex_radii : Convex ℝ radii
  radii_pos : ∀ r ∈ radii, 0 < r
  continuousOn_param : ContinuousOn param (levels ×ˢ {w | ‖w‖ ∈ radii})
  mapsTo_param : MapsTo param (levels ×ˢ {w | ‖w‖ ∈ radii}) (W ∩ C)
  continuousOn_coord : ContinuousOn coord (W ∩ C)
  mapsTo_coord : MapsTo coord (W ∩ C) (levels ×ˢ {w | ‖w‖ ∈ radii})
  param_coord : ∀ x ∈ W ∩ C, param (coord x) = x

namespace PolarChart

variable (K : PolarChart C)

/-- The polar coordinates: level, radius and angle. -/
def dom : Set (ℝ × ℝ × ℝ) := K.levels ×ˢ (K.radii ×ˢ univ)

/-- The point with given polar coordinates. -/
def polar (z : ℝ × ℝ × ℝ) : E :=
  K.param (z.1, (z.2.1 : ℂ) * Circle.exp z.2.2)

/-- The point of radius `r` in the punctured disc. -/
theorem polar_mem {z : ℝ × ℝ × ℝ} (hz : z ∈ K.dom) :
    (z.1, (z.2.1 : ℂ) * Circle.exp z.2.2) ∈ K.levels ×ˢ {w : ℂ | ‖w‖ ∈ K.radii} := by
  refine ⟨hz.1, ?_⟩
  show ‖(z.2.1 : ℂ) * Circle.exp z.2.2‖ ∈ K.radii
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (K.radii_pos _ hz.2.1).le]
  exact hz.2.1

/-- The polar map into the chart. -/
def polarMap : C(K.dom, E) :=
  ⟨fun z => K.polar z, K.continuousOn_param.comp_continuous (by fun_prop) fun z => K.polar_mem z.2⟩

/-- The polar map stays in the piece. -/
theorem polarMap_mem (z : K.dom) : K.polarMap z ∈ K.W ∩ C :=
  K.mapsTo_param (K.polar_mem z.2)

/-- The polar coordinates form a convex set. -/
theorem convex_dom : Convex ℝ K.dom :=
  K.convex_levels.prod (K.convex_radii.prod convex_univ)

/-- Polar coordinates shifted by a full turn. -/
def turn (k : ℤ) (z : K.dom) : K.dom :=
  ⟨(z.1.1, z.1.2.1, z.1.2.2 + k * (2 * Real.pi)), z.2.1, z.2.2.1, mem_univ _⟩

/-- Full turns do not move the point. -/
theorem polarMap_turn (k : ℤ) (z : K.dom) : K.polarMap (K.turn k z) = K.polarMap z := by
  show K.param _ = K.param _
  simp only [turn, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- The segment between two polar coordinates. -/
def segment (z z' : K.dom) : Path z z' :=
  (Path.segment (z : ℝ × ℝ × ℝ) z').subtypeMk
    (Path.segment_mem_of_convex K.convex_dom z.2 z'.2)

/-- The circle of radius `r` at the level `τ`. -/
def circle {τ r : ℝ} (h : (τ, r, (0 : ℝ)) ∈ K.dom) :
    Path (K.polarMap ⟨_, h⟩) (K.polarMap ⟨_, h⟩) :=
  ((K.segment ⟨_, h⟩ (K.turn 1 ⟨_, h⟩)).map K.polarMap.continuous).cast rfl
    (K.polarMap_turn 1 _).symm

/-- The points of a circle. -/
theorem circle_apply {τ r : ℝ} (h : (τ, r, (0 : ℝ)) ∈ K.dom) (t : I) :
    K.circle h t = K.param (τ, (r : ℂ) * Circle.exp (2 * Real.pi * t)) := by
  show K.polar (Path.segment (τ, r, (0 : ℝ)) (τ, r, 0 + ((1 : ℤ) : ℝ) * (2 * Real.pi)) t) = _
  simp only [polar, Path.segment_apply, AffineMap.lineMap_apply_module, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul]
  push_cast
  ring_nf

/-- The points of a circle have its level and its radius. -/
theorem circle_mem {τ r : ℝ} (h : (τ, r, (0 : ℝ)) ∈ K.dom) (t : I) :
    ∃ w : ℂ, ‖w‖ = r ∧ K.circle h t = K.param (τ, w) := by
  refine ⟨_, ?_, K.circle_apply h t⟩
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (K.radii_pos r h.2.1).le]

/-- The points of the piece have polar coordinates. -/
theorem exists_polarMap_eq {x : E} (hx : x ∈ K.W ∩ C) : ∃ z, K.polarMap z = x := by
  obtain ⟨h1, h2⟩ := K.mapsTo_coord hx
  refine ⟨⟨((K.coord x).1, ‖(K.coord x).2‖, Complex.arg (K.coord x).2), h1, h2, mem_univ _⟩, ?_⟩
  show K.param _ = x
  simp only [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  exact K.param_coord x hx

/-- The points of the piece are joined inside it. -/
theorem exists_path {y z : E} (hy : y ∈ K.W ∩ C) (hz : z ∈ K.W ∩ C) :
    ∃ q : Path y z, ∀ t, q t ∈ K.W ∩ C := by
  obtain ⟨a, rfl⟩ := K.exists_polarMap_eq hy
  obtain ⟨a', rfl⟩ := K.exists_polarMap_eq hz
  exact ⟨(K.segment a a').map K.polarMap.continuous, fun t => K.polarMap_mem _⟩

variable {A : Type*} [Group A] {Φ : ∀ a b : E, Path a b → A}

/-- **The loops of a chart are powers of any circle**, joined to the base point inside the chart. -/
theorem exists_zpow (hΦ : VanKampen.IsCocycleOn C Φ) {τ r : ℝ} (h : (τ, r, (0 : ℝ)) ∈ K.dom)
    {y : E} (d : Path y (K.polarMap ⟨_, h⟩)) (hd : ∀ t, d t ∈ K.W ∩ C) (l : Path y y)
    (hl : ∀ t, l t ∈ K.W ∩ C) :
    ∃ k : ℤ, Φ _ _ l = Φ _ _ d * Φ _ _ (K.circle h) ^ k * (Φ _ _ d)⁻¹ := by
  classical
  have : ContractibleSpace K.dom := K.convex_dom.contractibleSpace ⟨_, h⟩
  let V : K.dom → K.dom → A := fun a b => Φ _ _ ((K.segment a b).map K.polarMap.continuous)
  have hG : ∀ z : K.dom, K.polarMap z ∈ C := fun z => (K.polarMap_mem z).2
  have hpath : ∀ {a b : K.dom} (q : Path a b), Φ _ _ (q.map K.polarMap.continuous) = V a b :=
    fun q => hΦ.map_eq K.polarMap hG q _
  have htrans : ∀ a b c, V a b * V b c = V a c := fun a b c => by
    rw [← hpath ((K.segment a b).trans (K.segment b c)), hΦ.map_trans K.polarMap hG]
  have hself : ∀ a, V a a = 1 := fun a => mul_eq_left.1 (htrans a a a)
  have hshift : ∀ k a b, V (K.turn k a) (K.turn k b) = V a b := fun k a b => by
    let q : Path (K.turn k a) (K.turn k b) := (K.segment a b).map (f := K.turn k) (by
      unfold turn
      fun_prop)
    rw [← hpath q]
    exact VanKampen.congr_of_forall_eq Φ _ _ fun t => K.polarMap_turn k _
  let o : K.dom := ⟨_, h⟩
  have hone : ∀ a, V a (K.turn 1 a) = V a o * Φ _ _ (K.circle h) * (V a o)⁻¹ := fun a => by
    have h0 : V o (K.turn 1 o) = Φ _ _ (K.circle h) :=
      VanKampen.congr_of_forall_eq Φ _ _ fun t => rfl
    rw [← h0, eq_mul_inv_iff_mul_eq, htrans, ← hshift 1 a o, htrans]
  have hturn : ∀ (k : ℤ) a, V a (K.turn k a) = V a o * Φ _ _ (K.circle h) ^ k * (V a o)⁻¹ := by
    intro k a
    have e0 : ∀ b, K.turn 0 b = b := fun b => Subtype.ext (by simp [turn])
    have eadd : ∀ m b, K.turn m (K.turn 1 b) = K.turn (m + 1) b := fun m b =>
      Subtype.ext (by simp [turn]; ring)
    have hstep : ∀ m, V a (K.turn (m + 1) a) = V a (K.turn m a) * V a (K.turn 1 a) := fun m => by
      rw [← htrans a (K.turn m a), ← eadd, hshift]
    rw [← conj_zpow, ← hone]
    induction k using Int.induction_on with
    | zero => rw [e0, hself, zpow_zero]
    | succ i ih => rw [hstep, ih, zpow_add_one]
    | pred i ih =>
      rw [zpow_sub_one, eq_mul_inv_iff_mul_eq, ← hstep, sub_add_cancel, ih]
  -- the loops of the chart in polar coordinates
  have hy : y ∈ K.W ∩ C := by simpa using hl 0
  obtain ⟨a, ha, hlift⟩ : ∃ a : K.dom, K.polarMap a = y ∧
      ∀ m : Path y y, (∀ t, m t ∈ K.W ∩ C) → ∃ k : ℤ, Φ _ _ m = V a (K.turn k a) := by
    have hpos : ∀ x ∈ K.W ∩ C, 0 < ‖(K.coord x).2‖ := fun x hx =>
      K.radii_pos _ (K.mapsTo_coord hx).2
    have hu : ∀ x ∈ K.W ∩ C, (K.coord x).2 / (‖(K.coord x).2‖ : ℂ) ∈ sphere (0 : ℂ) 1 :=
      fun x hx => mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (hpos x hx).ne'])
    obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (⟨_, hu y hy⟩ : Circle)
    have hpolar : ∀ x (hx : x ∈ K.W ∩ C) (θ : ℝ), Circle.exp θ = (⟨_, hu x hx⟩ : Circle) →
        K.polar ((K.coord x).1, ‖(K.coord x).2‖, θ) = x := fun x hx θ hθ => by
      show K.param _ = x
      simp only [hθ]
      show K.param (_, (‖(K.coord x).2‖ : ℂ) * ((K.coord x).2 / (‖(K.coord x).2‖ : ℂ))) = x
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hpos x hx).ne')]
      exact K.param_coord x hx
    let a : K.dom := ⟨((K.coord y).1, ‖(K.coord y).2‖, θ₀), (K.mapsTo_coord hy).1,
      (K.mapsTo_coord hy).2, mem_univ _⟩
    refine ⟨a, hpolar y hy θ₀ hθ₀, fun m hm => ?_⟩
    have hmc : Continuous fun t => K.coord (m t) :=
      K.continuousOn_coord.comp_continuous m.continuous hm
    let u : C(I, Circle) := ⟨fun t => ⟨_, hu (m t) (hm t)⟩,
      Continuous.subtype_mk (hmc.snd.div (Complex.continuous_ofReal.comp hmc.snd.norm) fun t =>
        Complex.ofReal_ne_zero.2 (hpos _ (hm t)).ne') _⟩
    have hum : ∀ t, m t = y → u t = Circle.exp θ₀ := fun t ht => by
      rw [hθ₀]
      exact Subtype.ext (congrArg (fun x => (K.coord x).2 / (‖(K.coord x).2‖ : ℂ)) ht)
    let θ := Circle.isCoveringMap_exp.liftPath u θ₀ (hum 0 m.source)
    have hθ : ∀ t, Circle.exp (θ t) = u t :=
      congrFun (Circle.isCoveringMap_exp.liftPath_lifts ..)
    have hθ0 : θ 0 = θ₀ := Circle.isCoveringMap_exp.liftPath_zero ..
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hθ 1).trans (hum 1 m.target))
    let q : Path a (K.turn k a) :=
      { toFun := fun t => ⟨((K.coord (m t)).1, ‖(K.coord (m t)).2‖, θ t),
          (K.mapsTo_coord (hm t)).1, (K.mapsTo_coord (hm t)).2, mem_univ _⟩
        continuous_toFun := Continuous.subtype_mk
          (hmc.fst.prodMk (hmc.snd.norm.prodMk θ.continuous)) _
        source' := Subtype.ext (by simp [hθ0, a])
        target' := Subtype.ext (by simp [turn, hk, a]) }
    refine ⟨k, ?_⟩
    rw [← hpath q]
    exact VanKampen.congr_of_forall_eq Φ _ _ fun t => (hpolar (m t) (hm t) (θ t) (hθ t)).symm
  subst ha
  obtain ⟨k, hk⟩ := hlift l hl
  obtain ⟨m, hm⟩ := hlift (d.trans ((K.segment o a).map K.polarMap.continuous))
    (Path.trans_mem hd fun t => K.polarMap_mem _)
  rw [hΦ.1 _ _ (fun t => (hd t).2) fun t => hG _, hpath, hturn,
    show V o a = (V a o)⁻¹ from eq_inv_of_mul_eq_one_left (by rw [htrans, hself]),
    mul_left_inj] at hm
  refine ⟨k, ?_⟩
  rw [hk, hturn, hm]
  group

/-- **An invariant that dies on one circle dies on all loops of the chart.** -/
theorem eq_one (hΦ : VanKampen.IsCocycleOn C Φ) {τ r : ℝ} (h : (τ, r, (0 : ℝ)) ∈ K.dom)
    (hc : Φ _ _ (K.circle h) = 1) {y : E} (l : Path y y) (hl : ∀ t, l t ∈ K.W ∩ C) :
    Φ _ _ l = 1 := by
  obtain ⟨d, hd⟩ := K.exists_path (by simpa using hl 0) (K.polarMap_mem ⟨_, h⟩)
  obtain ⟨k, hk⟩ := K.exists_zpow hΦ h d hd l hl
  rw [hk, hc, one_zpow, mul_one, mul_inv_cancel]

end PolarChart

end LinkHomotopy

end
