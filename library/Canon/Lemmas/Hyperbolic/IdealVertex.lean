/-
Limits at the sphere at infinity of the upper half-space: uniqueness, the action of the upper
triangular matrices, and the corners of the ideal triangle with vertices `0`, `1`, `∞`.
-/
import Canon.Hyperbolic.IdealVertex
import Canon.Lemmas.Hyperbolic.PleatedSurface
import Canon.Lemmas.Teichmuller.IdealSquare

/-!
# Ideal vertices

The filter `Hyperbolic.idealNhds w` of the neighbourhoods of a point at infinity `w` is read in
coordinates: for a point `b` of the plane the coordinates tend to `(b, 0)`, and for `∞` they
leave every compact set (`tendsto_idealNhds_coe_iff`, `tendsto_idealNhds_infty_iff`).  Limits at
infinity are unique (`HasIdealVertex.unique`).  An upper triangular matrix of `SL(2, ℂ)` acts on
the upper half-space by an affine map of the coordinates, which carries the limit `b` to
`(a b + b') / d` and the limit `∞` to `∞` (`HasIdealVertex.smul_of_lower_left_eq_zero`).  The
chart `triangleChart` of the ideal triangle with vertices `0`, `1`, `∞` has these points as its
ideal vertices at the corners `0`, `1`, `2` (`hasIdealVertex_triangleChart`).
-/

open Topology Filter Matrix

open scoped OnePoint

namespace Hyperbolic

open UpperHalfSpace Pleated Geodesic

/-- The point `b` of the plane at infinity: a map tends to it when its complex coordinate tends
to `b` and its height to `0`. -/
theorem tendsto_idealNhds_coe_iff {α : Type*} {l : Filter α} {h : α → UpperHalfSpace} {b : ℂ} :
    Tendsto h l (idealNhds (b : OnePoint ℂ)) ↔
      Tendsto (fun a => ((h a).z, (h a).t)) l (𝓝 ((b, 0) : ℂ × ℝ)) := by
  unfold idealNhds
  rw [tendsto_comap_iff, OnePoint.map_some]
  exact (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).symm

/-- The point `∞`: a map tends to it when its coordinates leave every compact subset of
`ℂ × ℝ`. -/
theorem tendsto_idealNhds_infty_iff {α : Type*} {l : Filter α} {h : α → UpperHalfSpace} :
    Tendsto h l (idealNhds ∞) ↔
      Tendsto (fun a => ((h a).z, (h a).t)) l (cocompact (ℂ × ℝ)) := by
  unfold idealNhds
  rw [tendsto_comap_iff, OnePoint.map_infty, ← coclosedCompact_eq_cocompact,
    ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
  rfl

/-- A map whose height tends to infinity tends to the point `∞`. -/
theorem tendsto_idealNhds_infty_of_t {α : Type*} {l : Filter α} {h : α → UpperHalfSpace}
    (ht : Tendsto (fun a => (h a).t) l atTop) : Tendsto h l (idealNhds ∞) := by
  rw [tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun a => ?_) ht
  exact (le_abs_self _).trans (norm_snd_le ((h a).z, (h a).t))

/-- The points at infinity are separated: a map has at most one limit at infinity along a
nontrivial filter. -/
theorem eq_of_tendsto_idealNhds {α : Type*} {l : Filter α} [l.NeBot] {h : α → UpperHalfSpace}
    {w w' : OnePoint ℂ} (hw : Tendsto h l (idealNhds w)) (hw' : Tendsto h l (idealNhds w')) :
    w = w' := by
  unfold idealNhds at hw hw'
  rw [tendsto_comap_iff] at hw hw'
  have h1 := tendsto_nhds_unique hw hw'
  have hinj : Function.Injective fun b : ℂ => ((b, 0) : ℂ × ℝ) := fun a b hab =>
    congrArg Prod.fst hab
  exact Option.map_injective hinj h1

/-- A map from the ideal triangle has at most one ideal vertex at each corner. -/
theorem HasIdealVertex.unique {h : Surface.idealTriangle → UpperHalfSpace} {i : Fin 3}
    {w w' : OnePoint ℂ} (hw : HasIdealVertex h i w) (hw' : HasIdealVertex h i w') : w = w' := by
  have := Teichmuller.idealVertex_neBot i
  exact eq_of_tendsto_idealNhds hw hw'

/-- The ideal vertices of a map depend only on its values. -/
theorem HasIdealVertex.congr {h h' : Surface.idealTriangle → UpperHalfSpace} {i : Fin 3}
    {w : OnePoint ℂ} (hw : HasIdealVertex h i w) (e : ∀ y, h' y = h y) : HasIdealVertex h' i w := by
  have : h' = h := funext e
  rwa [this]

/-- An upper triangular matrix `!![a, b; 0, d]` of `SL(2, ℂ)` carries the neighbourhoods of a
point `x` of the plane at infinity to those of `(a x + b) / d`, and the neighbourhoods of `∞` to
those of `∞`. -/
theorem tendsto_smul_idealNhds_of_lower_left_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ)
    (hc : g 1 0 = 0) (w : OnePoint ℂ) :
    Tendsto (fun p : UpperHalfSpace => g • p) (idealNhds w)
      (idealNhds (w.map fun x => (g 0 0 * x + g 0 1) / g 1 1)) := by
  have hdet := det_eq g
  rw [hc, mul_zero, sub_zero] at hdet
  have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hn : Complex.normSq (g 1 1) ≠ 0 := fun h0 => hd (Complex.normSq_eq_zero.mp h0)
  have hz : ∀ p : UpperHalfSpace, (g • p).z = (g 0 0 * p.z + g 0 1) / g 1 1 :=
    smul_z_of_lower_left_eq_zero g hc
  have ht : ∀ p : UpperHalfSpace, (g • p).t = p.t / Complex.normSq (g 1 1) :=
    smul_t_of_lower_left_eq_zero g hc
  induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.map_infty, tendsto_idealNhds_infty_iff]
    have h1 : Tendsto (fun p : UpperHalfSpace => (p.z, p.t)) (idealNhds ∞) (cocompact (ℂ × ℝ)) :=
      tendsto_idealNhds_infty_iff.mp tendsto_id
    have hA : Continuous fun q : ℂ × ℝ => ((g 0 0 * q.1 + g 0 1) / g 1 1,
        q.2 / Complex.normSq (g 1 1)) := by
      fun_prop
    have hB : Continuous fun q : ℂ × ℝ => ((g 1 1 * q.1 - g 0 1) / g 0 0,
        q.2 * Complex.normSq (g 1 1)) := by
      fun_prop
    have hBA : Function.LeftInverse
        (fun q : ℂ × ℝ => ((g 1 1 * q.1 - g 0 1) / g 0 0, q.2 * Complex.normSq (g 1 1)))
        (fun q : ℂ × ℝ => ((g 0 0 * q.1 + g 0 1) / g 1 1, q.2 / Complex.normSq (g 1 1))) := by
      intro q
      refine Prod.ext ?_ ?_
      · simp only
        field_simp
        ring
      · simp only
        field_simp
    refine ((hBA.isClosedEmbedding hB hA).tendsto_cocompact.comp h1).congr fun p => ?_
    simp only [Function.comp_apply, hz, ht]
  | coe x =>
    rw [OnePoint.map_some, tendsto_idealNhds_coe_iff]
    have h1 : Tendsto (fun p : UpperHalfSpace => (p.z, p.t)) (idealNhds (x : OnePoint ℂ))
        (𝓝 ((x, 0) : ℂ × ℝ)) := tendsto_idealNhds_coe_iff.mp tendsto_id
    have h2 : Tendsto (fun q : ℂ × ℝ => ((g 0 0 * q.1 + g 0 1) / g 1 1,
        q.2 / Complex.normSq (g 1 1))) (𝓝 ((x, 0) : ℂ × ℝ))
        (𝓝 ((g 0 0 * x + g 0 1) / g 1 1, 0 / Complex.normSq (g 1 1))) := by
      apply Continuous.tendsto
      fun_prop
    rw [zero_div] at h2
    refine (h2.comp h1).congr fun p => ?_
    simp only [Function.comp_apply, hz, ht]

/-- An upper triangular matrix `!![a, b; 0, d]` of `SL(2, ℂ)` carries an ideal vertex `w` of a map
from the ideal triangle to the ideal vertex `(a w + b) / d` of the moved map, and the ideal
vertex `∞` to `∞`. -/
theorem HasIdealVertex.smul_of_lower_left_eq_zero {h : Surface.idealTriangle → UpperHalfSpace}
    {i : Fin 3} {w : OnePoint ℂ} (hw : HasIdealVertex h i w) (g : SpecialLinearGroup (Fin 2) ℂ)
    (hc : g 1 0 = 0) :
    HasIdealVertex (fun y => g • h y) i (w.map fun x => (g 0 0 * x + g 0 1) / g 1 1) :=
  (tendsto_smul_idealNhds_of_lower_left_eq_zero g hc w).comp hw

/-- The coordinates of `triangleChart`, as a function of three real numbers. -/
theorem coords_triangleChart (x : Surface.idealTriangle) :
    ((triangleChart x).z, (triangleChart x).t) =
      (((x.1 1 / (x.1 0 + x.1 1) : ℝ) : ℂ),
        √(x.1 0 * x.1 1 + x.1 1 * x.1 2 + x.1 2 * x.1 0) / (x.1 0 + x.1 1)) :=
  rfl

/-- The chart of the ideal triangle with vertices `0`, `1`, `∞` has the ideal vertex `0` at the
corner `0`. -/
theorem hasIdealVertex_triangleChart_zero :
    HasIdealVertex triangleChart 0 ((0 : ℂ) : OnePoint ℂ) := by
  unfold HasIdealVertex
  rw [tendsto_idealNhds_coe_iff]
  have hG : ContinuousAt (fun x : Fin 3 → ℝ => (((x 1 / (x 0 + x 1) : ℝ) : ℂ),
      √(x 0 * x 1 + x 1 * x 2 + x 2 * x 0) / (x 0 + x 1))) (Pi.single 0 1) := by
    have h0 : (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 + (Pi.single (0 : Fin 3) (1 : ℝ) :
        Fin 3 → ℝ) 1 ≠ 0 := by
      simp
    fun_prop (disch := exact h0)
  have h1 := hG.tendsto.comp (tendsto_comap (f := (Subtype.val : Surface.idealTriangle →
    Fin 3 → ℝ)) (x := 𝓝 (Pi.single 0 1)))
  refine (h1.congr fun x => (coords_triangleChart x).symm).trans_eq ?_
  simp

/-- The chart of the ideal triangle with vertices `0`, `1`, `∞` has the ideal vertex `1` at the
corner `1`. -/
theorem hasIdealVertex_triangleChart_one :
    HasIdealVertex triangleChart 1 ((1 : ℂ) : OnePoint ℂ) := by
  unfold HasIdealVertex
  rw [tendsto_idealNhds_coe_iff]
  have hG : ContinuousAt (fun x : Fin 3 → ℝ => (((x 1 / (x 0 + x 1) : ℝ) : ℂ),
      √(x 0 * x 1 + x 1 * x 2 + x 2 * x 0) / (x 0 + x 1))) (Pi.single 1 1) := by
    have h0 : (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 + (Pi.single (1 : Fin 3) (1 : ℝ) :
        Fin 3 → ℝ) 1 ≠ 0 := by
      simp
    fun_prop (disch := exact h0)
  have h1 := hG.tendsto.comp (tendsto_comap (f := (Subtype.val : Surface.idealTriangle →
    Fin 3 → ℝ)) (x := 𝓝 (Pi.single 1 1)))
  refine (h1.congr fun x => (coords_triangleChart x).symm).trans_eq ?_
  simp

/-- The chart of the ideal triangle with vertices `0`, `1`, `∞` has the ideal vertex `∞` at the
corner `2`: its height tends to infinity there. -/
theorem hasIdealVertex_triangleChart_two : HasIdealVertex triangleChart 2 ∞ := by
  refine tendsto_idealNhds_infty_of_t ?_
  have hval : Tendsto (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ)
      (comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 2 1)))
      (𝓝 (Pi.single 2 1)) := tendsto_comap
  have hD0 : Tendsto (fun x : Surface.idealTriangle => x.1 0 + x.1 1)
      (comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 2 1))) (𝓝 0) := by
    have hc : Continuous fun x : Fin 3 → ℝ => x 0 + x 1 := by fun_prop
    have h1 := (hc.tendsto (Pi.single 2 1)).comp hval
    have e : (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 +
        (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1 = 0 := by
      simp
    rw [e] at h1
    exact h1
  have hD : Tendsto (fun x : Surface.idealTriangle => x.1 0 + x.1 1)
      (comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 2 1))) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hD0
      (Eventually.of_forall fun x => add_pos_of_mem_idealTriangle x.2)
  have hx2 : ∀ᶠ x : Surface.idealTriangle in
      comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 2 1)),
      1 / 4 < x.1 2 := by
    have hc : Continuous fun x : Fin 3 → ℝ => x 2 := by fun_prop
    have h1 := (hc.tendsto (Pi.single 2 1)).comp hval
    have h2 : (1 / 4 : ℝ) < (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 2 := by
      simp
      norm_num
    exact h1.eventually (lt_mem_nhds h2)
  have hlim : Tendsto (fun d : ℝ => (2 * √d)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun d : ℝ => 2 * √d := by fun_prop
      have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h1
    · filter_upwards [self_mem_nhdsWithin] with d hd
      have : 0 < √d := Real.sqrt_pos.mpr hd
      show 0 < 2 * √d
      positivity
  refine tendsto_atTop_mono' _ ?_ (hlim.comp hD)
  filter_upwards [hx2] with x hx
  have hpos := add_pos_of_mem_idealTriangle x.2
  have h0 : 0 ≤ x.1 0 := x.2.1.1 0
  have h1 : 0 ≤ x.1 1 := x.2.1.1 1
  show (2 * √(x.1 0 + x.1 1))⁻¹ ≤
    √(x.1 0 * x.1 1 + x.1 1 * x.1 2 + x.1 2 * x.1 0) / (x.1 0 + x.1 1)
  have hs : 0 < √(x.1 0 + x.1 1) := Real.sqrt_pos.mpr hpos
  have hle : √(x.1 0 + x.1 1) / 2 ≤ √(x.1 0 * x.1 1 + x.1 1 * x.1 2 + x.1 2 * x.1 0) := by
    rw [show √(x.1 0 + x.1 1) / 2 = √((x.1 0 + x.1 1) / 4) by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [mul_nonneg h0 h1]
  rw [le_div_iff₀ hpos]
  calc (2 * √(x.1 0 + x.1 1))⁻¹ * (x.1 0 + x.1 1)
      = √(x.1 0 + x.1 1) / 2 := by
        have e : x.1 0 + x.1 1 = √(x.1 0 + x.1 1) * √(x.1 0 + x.1 1) :=
          (Real.mul_self_sqrt hpos.le).symm
        rw [mul_inv, mul_assoc]
        nth_rewrite 2 [e]
        field_simp
    _ ≤ _ := hle

/-- The chart of the ideal triangle with vertices `0`, `1`, `∞` has the ideal vertices `0`, `1`,
`∞` at the corners `0`, `1`, `2`. -/
theorem hasIdealVertex_triangleChart (i : Fin 3) :
    HasIdealVertex triangleChart i
      (![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] i) := by
  fin_cases i
  · exact hasIdealVertex_triangleChart_zero
  · exact hasIdealVertex_triangleChart_one
  · exact hasIdealVertex_triangleChart_two

end Hyperbolic
