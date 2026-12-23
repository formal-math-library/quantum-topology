/-
Homeomorphisms that move a graph inside a solid of revolution to another graph.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Moving a graph inside the ball

Over a point `z = (a, b)` with `s = a² + b² < 2` the ball of radius `√3` has the height interval
`|y| < √(3 - s)`.  Given the heights `p z` and `q z` in it, the fibre coordinate `η ∈ [-1, 1]` is
affine on both sides of `p z`, and a family of homeomorphisms of the plane, indexed by the time
and by `η`, is transported by it to the height `q` of the image.  Outside this region nothing
moves.

## Main definitions and results

* `InstantonFloer.CubeExample.interp`, `interpInv`: the piecewise affine maps of an interval.
* `InstantonFloer.CubeExample.IsPlanarFamily`, `IsHeight`: the data.
* `InstantonFloer.CubeExample.graphShift`, `graphShift_graphShift`, `continuous_graphShift`: the
  map, its inverse and its continuity.
-/

open Set Filter Topology

noncomputable section

namespace InstantonFloer.CubeExample

/-- The point of `[-L, L]` with the parameter `η`, affine on both sides of the node `p`. -/
def interp (L p η : ℝ) : ℝ := p * (1 - |η|) + L * η

/-- The parameter of the point `y`. -/
def interpInv (L p y : ℝ) : ℝ := ((y - p) * L + p * |y - p|) / (L ^ 2 - p ^ 2)

variable {L p q y η : ℝ}

/-- The denominator of the parameter is positive. -/
theorem interp_denom_pos (h : |p| < L) : 0 < L ^ 2 - p ^ 2 := by
  nlinarith [abs_nonneg p, sq_abs p]

/-- The parameter of an interpolated point. -/
theorem interpInv_interp (h : |p| < L) (η : ℝ) : interpInv L p (interp L p η) = η := by
  have hd := interp_denom_pos h
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [interpInv, interp, div_eq_iff hd.ne']
  rcases le_or_gt 0 η with he | he
  · rw [abs_of_nonneg he, abs_of_nonneg (by nlinarith)]
    ring
  · rw [abs_of_neg he, abs_of_neg (by nlinarith)]
    ring

/-- The point with the parameter of `y` is `y`. -/
theorem interp_interpInv (h : |p| < L) (y : ℝ) : interp L p (interpInv L p y) = y := by
  have hd := interp_denom_pos h
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [interp, interpInv, abs_div, abs_of_pos hd]
  rcases le_or_gt 0 (y - p) with he | he
  · rw [abs_of_nonneg he, abs_of_nonneg (by nlinarith)]
    field_simp
    ring
  · rw [abs_of_neg he, abs_of_neg (by nlinarith)]
    field_simp
    ring

/-- The points with parameter in `(-1, 1)` are those in `(-L, L)`. -/
theorem abs_interp_lt_iff (h : |p| < L) : |interp L p η| < L ↔ |η| < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [interp, abs_lt, abs_lt]
  rcases le_or_gt 0 η with he | he
  · rw [abs_of_nonneg he]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith
  · rw [abs_of_neg he]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith

/-- The parameter of a point of `(-L, L)` lies in `(-1, 1)`. -/
theorem abs_interpInv_lt_one (h : |p| < L) (hy : |y| < L) : |interpInv L p y| < 1 := by
  rwa [← abs_interp_lt_iff h, interp_interpInv h]

/-- The parameter of an end of the interval has absolute value `1`. -/
theorem abs_interpInv_eq_one (h : |p| < L) (hy : |y| = L) : |interpInv L p y| = 1 := by
  have hL : 0 ≤ L := (abs_nonneg p).trans h.le
  have e1 : interpInv L p L = 1 := by simpa [interp] using interpInv_interp h 1
  have e2 : interpInv L p (-L) = -1 := by simpa [interp] using interpInv_interp h (-1)
  rcases (abs_eq hL).1 hy with rfl | rfl
  · rw [e1, abs_one]
  · rw [e2, abs_neg, abs_one]

/-- Two interpolated points differ by at most the differences of the nodes and of the radii. -/
theorem abs_interp_sub_le {L' : ℝ} (hη : |η| ≤ 1) :
    |interp L' q η - interp L p η| ≤ |q - p| + |L' - L| := by
  have e : interp L' q η - interp L p η = (q - p) * (1 - |η|) + (L' - L) * η := by
    unfold interp
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - |η|)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [abs_nonneg η])
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hη

/-- `s = a² + b²`. -/
def planeSq (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2

/-- The radius of the height interval over `z`. -/
def halfWidth (z : ℝ × ℝ) : ℝ := √(3 - planeSq z)

/-- The squared distance from the origin of the plane is continuous. -/
theorem continuous_planeSq : Continuous planeSq := by
  unfold planeSq
  fun_prop

/-- The half width is continuous. -/
theorem continuous_halfWidth : Continuous halfWidth :=
  Real.continuous_sqrt.comp (continuous_const.sub continuous_planeSq)

/-- A family of homeomorphisms of the plane, indexed by time and fibre coordinate, supported in
`s < 2` and trivial at the ends of the fibre, with its inverse. -/
structure IsPlanarFamily (Φ Ψ : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  continuous : Continuous fun x : ℝ × ℝ × ℝ × ℝ => Φ x.1 x.2.1 x.2.2
  outside : ∀ t η z, 2 ≤ planeSq z → Φ t η z = z
  fibre_end : ∀ t η z, |η| = 1 → Φ t η z = z
  inside : ∀ t η z, planeSq z < 2 → planeSq (Φ t η z) < 2
  left_inv : ∀ t η z, Ψ t η (Φ t η z) = z

/-- A height over the disc `s < 2` inside the ball, with the value `a b` on the circle `s = 2`. -/
structure IsHeight (p : ℝ × ℝ → ℝ) : Prop where
  continuous : Continuous p
  bound : ∀ z, planeSq z < 2 → |p z| < halfWidth z
  rim : ∀ z, planeSq z = 2 → p z = z.1 * z.2

/-- The image of a point of the region under the transported family. -/
def graphShiftMap (p q : ℝ × ℝ → ℝ) (Φ : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ) (x : ℝ × (ℝ × ℝ) × ℝ) :
    ℝ × (ℝ × ℝ) × ℝ :=
  (x.1, Φ x.1 (interpInv (halfWidth x.2.1) (p x.2.1) x.2.2) x.2.1,
    interp (halfWidth (Φ x.1 (interpInv (halfWidth x.2.1) (p x.2.1) x.2.2) x.2.1))
      (q (Φ x.1 (interpInv (halfWidth x.2.1) (p x.2.1) x.2.2) x.2.1))
      (interpInv (halfWidth x.2.1) (p x.2.1) x.2.2))

/-- The transported family on the region `s < 2`, `|y| < √(3 - s)`, the identity elsewhere. -/
def graphShift (p q : ℝ × ℝ → ℝ) (Φ : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ) (x : ℝ × (ℝ × ℝ) × ℝ) :
    ℝ × (ℝ × ℝ) × ℝ :=
  if planeSq x.2.1 < 2 ∧ |x.2.2| < halfWidth x.2.1 then graphShiftMap p q Φ x else x

variable {P Q : ℝ × ℝ → ℝ} {Φ Ψ : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ}

/-- The time is kept. -/
theorem graphShift_fst (x : ℝ × (ℝ × ℝ) × ℝ) : (graphShift P Q Φ x).1 = x.1 := by
  unfold graphShift
  split <;> rfl

/-- Outside the region nothing moves. -/
theorem graphShift_of_not {x : ℝ × (ℝ × ℝ) × ℝ}
    (h : ¬(planeSq x.2.1 < 2 ∧ |x.2.2| < halfWidth x.2.1)) : graphShift P Q Φ x = x := if_neg h

/-- The graph of the first height goes to the graph of the second one. -/
theorem graphShift_graph (hP : IsHeight P) (t : ℝ) {z : ℝ × ℝ} (hz : planeSq z < 2) :
    graphShift P Q Φ (t, z, P z) = (t, Φ t 0 z, Q (Φ t 0 z)) := by
  have h0 : interpInv (halfWidth z) (P z) (P z) = 0 := by simp [interpInv]
  rw [graphShift, if_pos ⟨hz, hP.bound z hz⟩, graphShiftMap, h0]
  simp [interp]

/-- The shift with the inverse family and the heights exchanged is a left inverse. -/
theorem graphShift_graphShift (hΦ : IsPlanarFamily Φ Ψ) (hP : IsHeight P) (hQ : IsHeight Q)
    (x : ℝ × (ℝ × ℝ) × ℝ) : graphShift Q P Ψ (graphShift P Q Φ x) = x := by
  obtain ⟨t, z, y⟩ := x
  by_cases h : planeSq z < 2 ∧ |y| < halfWidth z
  · have hη := abs_interpInv_lt_one (hP.bound z h.1) h.2
    set η := interpInv (halfWidth z) (P z) y with hηd
    have hz' := hΦ.inside t η z h.1
    have e : graphShift P Q Φ (t, z, y) =
        (t, Φ t η z, interp (halfWidth (Φ t η z)) (Q (Φ t η z)) η) := if_pos h
    rw [e, graphShift, if_pos ⟨hz', (abs_interp_lt_iff (hQ.bound _ hz')).2 hη⟩, graphShiftMap,
      interpInv_interp (hQ.bound _ hz'), hΦ.left_inv, hηd, interp_interpInv (hP.bound z h.1)]
  · rw [graphShift_of_not (x := (t, z, y)) h, graphShift_of_not (x := (t, z, y)) h]

/-- The shift is continuous. -/
theorem continuous_graphShift (hΦ : IsPlanarFamily Φ Ψ) (hP : IsHeight P) (hQ : IsHeight Q) :
    Continuous (graphShift P Q Φ) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨t₀, z₀, y₀⟩ := x₀
  rcases lt_trichotomy (planeSq z₀) 2 with hz | hz | hz
  · -- over the open disc
    have ho : IsOpen {x : ℝ × (ℝ × ℝ) × ℝ | planeSq x.2.1 < 2} :=
      isOpen_lt (continuous_planeSq.comp (continuous_fst.comp continuous_snd)) continuous_const
    have hG : ∀ x : ℝ × (ℝ × ℝ) × ℝ, planeSq x.2.1 < 2 → ContinuousAt (graphShiftMap P Q Φ) x := by
      intro x hx
      have hd := interp_denom_pos (hP.bound _ hx)
      have hw := continuous_halfWidth.comp (continuous_fst.comp
        (continuous_snd : Continuous (Prod.snd : ℝ × (ℝ × ℝ) × ℝ → _)))
      have hp := hP.continuous.comp (continuous_fst.comp
        (continuous_snd : Continuous (Prod.snd : ℝ × (ℝ × ℝ) × ℝ → _)))
      have hy : Continuous fun x : ℝ × (ℝ × ℝ) × ℝ => x.2.2 := by fun_prop
      have hη : ContinuousAt
          (fun x : ℝ × (ℝ × ℝ) × ℝ => interpInv (halfWidth x.2.1) (P x.2.1) x.2.2) x :=
        ContinuousAt.div (((hy.sub hp).mul hw).add (hp.mul (hy.sub hp).abs)).continuousAt
          ((hw.pow 2).sub (hp.pow 2)).continuousAt hd.ne'
      have hz' : ContinuousAt (fun x : ℝ × (ℝ × ℝ) × ℝ =>
          Φ x.1 (interpInv (halfWidth x.2.1) (P x.2.1) x.2.2) x.2.1) x :=
        hΦ.continuous.continuousAt.comp (f := fun x : ℝ × (ℝ × ℝ) × ℝ =>
          (x.1, interpInv (halfWidth x.2.1) (P x.2.1) x.2.2, x.2.1))
          (continuousAt_fst.prodMk (hη.prodMk (by fun_prop)))
      refine continuousAt_fst.prodMk (hz'.prodMk ?_)
      exact ((hQ.continuous.continuousAt.comp hz').mul (continuousAt_const.sub hη.abs)).add
        ((continuous_halfWidth.continuousAt.comp hz').mul hη)
    refine ContinuousWithinAt.continuousAt (s := {x | planeSq x.2.1 < 2}) ?_ (ho.mem_nhds hz)
    refine ContinuousOn.continuousWithinAt ?_ hz
    have e : EqOn (graphShift P Q Φ)
        (fun x => if |x.2.2| < halfWidth x.2.1 then graphShiftMap P Q Φ x else x)
        {x | planeSq x.2.1 < 2} := fun x hx => by
      simp [graphShift, show planeSq x.2.1 < 2 from hx]
    refine ContinuousOn.congr ?_ e
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro ⟨t, z, y⟩ ⟨hx, hf⟩
      have hy : |y| = halfWidth z :=
        frontier_lt_subset_eq (by fun_prop) (continuous_halfWidth.comp (by fun_prop)) hf
      have hb := hP.bound z hx
      have h1 := abs_interpInv_eq_one hb hy
      simp only [graphShiftMap, hΦ.fibre_end _ _ _ h1]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      have h2 := interp_interpInv hb y
      rw [interp, h1, sub_self, mul_zero, zero_add] at h2 ⊢
      exact h2
    · exact fun x hx => (hG x hx.1).continuousWithinAt
    · exact continuousOn_id
  · -- at the rim
    have hfix : graphShift P Q Φ (t₀, z₀, y₀) = (t₀, z₀, y₀) :=
      graphShift_of_not fun h => h.1.ne hz
    rw [ContinuousAt, hfix]
    have hd : ∀ ε > 0, ∀ᶠ x : ℝ × (ℝ × ℝ) × ℝ in 𝓝 (t₀, z₀, y₀), ∀ η ∈ Icc (-1 : ℝ) 1,
        dist (Φ x.1 η x.2.1) x.2.1 + |Q (Φ x.1 η x.2.1) - P x.2.1| +
          |halfWidth (Φ x.1 η x.2.1) - halfWidth x.2.1| < ε := by
      intro ε hε
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun η _ => ?_
      have hc : Continuous fun w : (ℝ × (ℝ × ℝ) × ℝ) × ℝ => Φ w.1.1 w.2 w.1.2.1 :=
        hΦ.continuous.comp (f := fun w : (ℝ × (ℝ × ℝ) × ℝ) × ℝ => (w.1.1, w.2, w.1.2.1))
          (by fun_prop)
      have hz1 : Continuous fun w : (ℝ × (ℝ × ℝ) × ℝ) × ℝ => w.1.2.1 := by fun_prop
      refine (((hc.dist hz1).add ((hQ.continuous.comp hc).sub (hP.continuous.comp hz1)).abs).add
        ((continuous_halfWidth.comp hc).sub (continuous_halfWidth.comp hz1)).abs).continuousAt
        |>.eventually_lt continuousAt_const ?_
      simp [hΦ.outside _ _ _ hz.ge, hP.rim _ hz, hQ.rim _ hz, hε]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hd (ε / 2) (by linarith),
      Metric.ball_mem_nhds _ (by linarith : 0 < ε / 2)] with x hx hball
    rw [Metric.mem_ball] at hball
    by_cases h : planeSq x.2.1 < 2 ∧ |x.2.2| < halfWidth x.2.1
    · have hb := hP.bound _ h.1
      have hη := abs_interpInv_lt_one hb h.2
      have hη' := hx _ (abs_le.1 hη.le)
      set η := interpInv (halfWidth x.2.1) (P x.2.1) x.2.2 with hηd
      have h3 := abs_interp_sub_le (L := halfWidth x.2.1) (p := P x.2.1)
        (L' := halfWidth (Φ x.1 η x.2.1)) (q := Q (Φ x.1 η x.2.1)) hη.le
      rw [hηd, interp_interpInv hb, ← hηd] at h3
      have h1 : dist (graphShift P Q Φ x) x < ε / 2 := by
        rw [graphShift, if_pos h, graphShiftMap, ← hηd, Prod.dist_eq, Prod.dist_eq, Real.dist_eq,
          sub_self, abs_zero, Real.dist_eq]
        have := dist_nonneg (x := Φ x.1 η x.2.1) (y := x.2.1)
        have := abs_nonneg (Q (Φ x.1 η x.2.1) - P x.2.1)
        have := abs_nonneg (halfWidth (Φ x.1 η x.2.1) - halfWidth x.2.1)
        exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
      calc dist (graphShift P Q Φ x) (t₀, z₀, y₀)
          ≤ dist (graphShift P Q Φ x) x + dist x (t₀, z₀, y₀) := dist_triangle _ _ _
        _ < ε := by linarith
    · rw [graphShift_of_not h]
      linarith
  · -- outside
    refine continuousAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_planeSq.comp (continuous_fst.comp continuous_snd)).continuousAt
      |>.eventually_const_lt hz] with x hx
    exact graphShift_of_not fun h => (lt_trans h.1 hx).false

/-- The shift as a homeomorphism. -/
def graphShiftHomeo (hΦ : IsPlanarFamily Φ Ψ) (hΨ : IsPlanarFamily Ψ Φ) (hP : IsHeight P)
    (hQ : IsHeight Q) : ℝ × (ℝ × ℝ) × ℝ ≃ₜ ℝ × (ℝ × ℝ) × ℝ where
  toFun := graphShift P Q Φ
  invFun := graphShift Q P Ψ
  left_inv := graphShift_graphShift hΦ hP hQ
  right_inv := graphShift_graphShift hΨ hQ hP
  continuous_toFun := continuous_graphShift hΦ hP hQ
  continuous_invFun := continuous_graphShift hΨ hQ hP

end InstantonFloer.CubeExample
