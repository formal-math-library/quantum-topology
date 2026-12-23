/-
The flat disc spanned by the standard unknot in Euclidean 3-space.
-/
import Canon.Knot.Seifert
import Canon.Knot.Standard
import Canon.Lemmas.Knot.PlaneCircleComplement
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.FundamentalGroup.Abelianization
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The flat disc of the standard unknot

The standard unknot of `ℝ³` is the unit circle of the plane `z = 0`, and it bounds the flat unit
disc of that plane.  This file collects what the tests of Seifert surfaces and Seifert matrices
need about this disc, in terms that do not mention Seifert matrices:

* the disc is a surface of genus zero with one boundary circle (`Knot.planeDisc_isOfType`), smooth
  near its interior points (`Knot.isSurfaceAt_planeDisc`) and with the circle as boundary curve
  (`Knot.isSurfaceWithEdgeAt_planeDisc`);
* a curve that stays in the disc has a horizontal velocity, and at a boundary point its velocity
  does not point outwards (`Knot.planeDisc_velocity`);
* the disc is convex, so its abelianised fundamental group is trivial
  (`Knot.subsingleton_abelianization_planeDisc`);
* `Knot.radialCurve`, a curve running from the boundary circle into the disc.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- The flat unit disc of the plane `z = 0` in `ℝ³`. -/
def planeDisc : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}

/-- Membership in the flat disc, spelled out. -/
theorem mem_planeDisc {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ planeDisc ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := Iff.rfl

/-- The image of the standard unknot is the unit circle of the plane `z = 0`. -/
theorem carrier_unknot : unknot.carrier = planeCircle := by
  rw [← range_unknotCurve]
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨0, t, rfl⟩

/-- The component of the standard unknot is the curve `t ↦ (cos t, sin t, 0)`. -/
theorem unknot_apply (i : Fin 1) (t : ℝ) : unknot i t = unknotCurve t := rfl

/-- The velocity of the standard unknot at `t` is `(-sin t, cos t, 0)`. -/
theorem deriv_unknot (i : Fin 1) (t : ℝ) :
    deriv (unknot i) t = (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) :=
  (hasDerivAt_unknotCurve t).deriv

/-- The flat disc is convex. -/
theorem convex_planeDisc : Convex ℝ planeDisc := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx2, hx1⟩ := hx
  obtain ⟨hy2, hy1⟩ := hy
  have hb' : b = 1 - a := by linarith
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx2, hy2, mul_zero, add_zero]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
        a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) -
          a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      rw [hb']; ring
    have h2 : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
    have h3 : a * (x 0 ^ 2 + x 1 ^ 2) ≤ a * 1 := mul_le_mul_of_nonneg_left hx1 ha
    have h4 : b * (y 0 ^ 2 + y 1 ^ 2) ≤ b * 1 := mul_le_mul_of_nonneg_left hy1 hb
    linarith

/-- The origin lies in the flat disc. -/
theorem zero_mem_planeDisc : (0 : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc := by
  simp [planeDisc]

/-- A curve that stays in the flat disc from time `0` on has a horizontal velocity at `0`. -/
theorem velocity_two_eq_zero_of_mem_planeDisc {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ s, 0 ≤ s → γ s ∈ planeDisc)
    (hw : HasDerivWithinAt γ w (Set.Ici 0) 0) : w 2 = 0 := by
  have h1 : HasDerivWithinAt (fun s => γ s 2) (w 2) (Set.Ici 0) 0 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt (0 : ℝ) hw
  have h2 : HasDerivWithinAt (fun s => γ s 2) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)).congr
      (fun s hs => (hγ s hs).1) (hγ 0 le_rfl).1
  exact (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ h1 h2

/-- A curve that starts on the boundary circle of the flat disc and stays in the disc has, at the
start, a velocity that does not point outwards. -/
theorem velocity_inner_nonpos_of_mem_planeDisc {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ s, 0 ≤ s → γ s ∈ planeDisc)
    (hw : HasDerivWithinAt γ w (Set.Ici 0) 0) (h0 : γ 0 0 ^ 2 + γ 0 1 ^ 2 = 1) :
    γ 0 0 * w 0 + γ 0 1 * w 1 ≤ 0 := by
  have hc : ∀ i : Fin 3, HasDerivWithinAt (fun s => γ s i) (w i) (Set.Ici 0) 0 := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt (0 : ℝ) hw
  have h1 : HasDerivWithinAt (fun s => γ s 0 ^ 2 + γ s 1 ^ 2)
      (2 * γ 0 0 ^ 1 * w 0 + 2 * γ 0 1 ^ 1 * w 1) (Set.Ici 0) 0 :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Ioi)).mp h1.Ioi_of_Ici
  have h3 : 2 * γ 0 0 ^ 1 * w 0 + 2 * γ 0 1 ^ 1 * w 1 ≤ 0 := by
    refine le_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    rw [slope_def_field]
    apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
    have := (hγ s hs'.le).2
    linarith
  linarith

/-- The abelianised fundamental group of the flat disc is trivial. -/
theorem subsingleton_abelianization_planeDisc (x : planeDisc) :
    Subsingleton (Abelianization (FundamentalGroup planeDisc x)) := by
  have : ContractibleSpace planeDisc :=
    convex_planeDisc.contractibleSpace ⟨0, zero_mem_planeDisc⟩
  exact FundamentalGroup.subsingleton_abelianization_of_simplyConnectedSpace x

/-- A basis of a trivial abelian group indexed by `Fin r` has `r = 0`. -/
theorem eq_zero_of_basis_of_subsingleton {r : ℕ} {A : Type*} [AddCommGroup A] [Subsingleton A]
    (b : Module.Basis (Fin r) ℤ A) : r = 0 := by
  by_contra hr
  exact b.ne_zero ⟨0, Nat.pos_of_ne_zero hr⟩ (Subsingleton.elim _ _)

/-- The flat disc is homeomorphic to the closed unit disc of the Euclidean plane. -/
noncomputable def planeDiscHomeomorphClosedBall :
    planeDisc ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun x := ⟨!₂[(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1], by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    simpa [Fin.sum_univ_two] using x.2.2⟩
  invFun y := ⟨!₂[(y : EuclideanSpace ℝ (Fin 2)) 0, (y : EuclideanSpace ℝ (Fin 2)) 1, 0], by
    have hy := y.2
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
      EuclideanSpace.norm_sq_eq] at hy
    refine ⟨rfl, ?_⟩
    simpa [Fin.sum_univ_two] using hy⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact x.2.1.symm
  right_inv y := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The flat disc is a surface of genus zero with one boundary circle. -/
theorem planeDisc_isOfType : Surface.IsOfType planeDisc 0 1 0 :=
  Surface.isOfType_closedBall_euclidean.of_homeomorph planeDiscHomeomorphClosedBall.symm

/-- The third coordinate, as a smooth function on `ℝ³`. -/
theorem contMDiff_coord_two :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 2 :=
  (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff

/-- The differential of the third coordinate is the third coordinate of the tangent vector. -/
theorem mfderiv_coord_two (p v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ) (fun x : EuclideanSpace ℝ (Fin 3) => x 2) p v = v 2 := by
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.fderiv

/-- The function `1 - x² - y²` is smooth on `ℝ³`. -/
theorem contMDiff_one_sub_sq :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x : EuclideanSpace ℝ (Fin 3) => 1 - x 0 ^ 2 - x 1 ^ 2 := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ((contDiff_const.sub (h0.pow 2)).sub (h1.pow 2)).contMDiff

/-- The differential of the function `1 - x² - y²`. -/
theorem mfderiv_one_sub_sq (p v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ) (fun x : EuclideanSpace ℝ (Fin 3) => 1 - x 0 ^ 2 - x 1 ^ 2) p v =
      -(2 * p 0 * v 0) - 2 * p 1 * v 1 := by
  have h0 := ((EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
  have h1 := ((EuclideanSpace.proj (1 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
  have h := ((hasFDerivAt_const (1 : ℝ) p).sub h0).sub h1
  rw [mfderiv_eq_fderiv]
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  simp

/-- Near a point off its boundary circle, the flat disc is a smooth surface. -/
theorem isSurfaceAt_planeDisc {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ planeDisc \ planeCircle) :
    IsSurfaceAt planeDisc p := by
  have hp1 : p 0 ^ 2 + p 1 ^ 2 < 1 := by
    rcases lt_or_eq_of_le hp.1.2 with h | h
    · exact h
    · exact absurd ⟨h, hp.1.1⟩ hp.2
  refine isSurfaceAt_of_levelSet (U := {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < 1})
    (f := fun x : EuclideanSpace ℝ (Fin 3) => x 2) ?_
    (show p ∈ {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < 1} from hp1)
    contMDiff_coord_two.contMDiffOn ?_ ?_
  · have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2 := by fun_prop
    exact isOpen_lt h0 continuous_const
  · intro h
    have h2 := mfderiv_coord_two p (EuclideanSpace.single 2 1)
    have h3 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      simp
    rw [h, h3] at h2
    have h4 : (0 : ℝ) = 1 := h2
    exact zero_ne_one h4
  · ext x
    simp only [Set.mem_inter_iff, mem_planeDisc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h2, -⟩, h1⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨⟨h2, h1.le⟩, h1⟩

/-- Near a point of its boundary circle, the flat disc is a smooth surface with that circle as
boundary curve. -/
theorem isSurfaceWithEdgeAt_planeDisc {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ planeCircle) :
    IsSurfaceWithEdgeAt planeDisc planeCircle p := by
  refine isSurfaceWithEdgeAt_of_levelSet (U := Set.univ)
    (f := fun x : EuclideanSpace ℝ (Fin 3) => x 2)
    (h := fun x : EuclideanSpace ℝ (Fin 3) => 1 - x 0 ^ 2 - x 1 ^ 2)
    (v := (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))
    (w := (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)))
    isOpen_univ (Set.mem_univ p) contMDiff_coord_two.contMDiffOn contMDiff_one_sub_sq.contMDiffOn
    ?_ ?_ ?_ ?_ ?_
  · have h3 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      simp
    rw [mfderiv_coord_two, h3]
    exact one_ne_zero (α := ℝ)
  · rw [mfderiv_coord_two]
    rfl
  · rw [mfderiv_one_sub_sq]
    have h1 : p 0 ^ 2 + p 1 ^ 2 = 1 := hp.1
    have e0 : (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) 0 = p 0 := rfl
    have e1 : (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) 1 = p 1 := rfl
    rw [e0, e1]
    intro h
    have h' : p 0 * p 0 + p 1 * p 1 = 1 := by rw [← sq, ← sq]; exact h1
    have h'' : -(2 * p 0 * p 0) - 2 * p 1 * p 1 = (0 : ℝ) := h
    have h3 : (1 : ℝ) = 0 := by linear_combination (-1 / 2 : ℝ) * h'' - h'
    exact one_ne_zero h3
  · ext x
    simp only [Set.mem_inter_iff, mem_planeDisc, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    constructor
    · rintro ⟨h2, h1⟩
      exact ⟨h2, by linarith⟩
    · rintro ⟨h2, h1⟩
      exact ⟨h2, by linarith⟩
  · ext x
    simp only [Set.mem_inter_iff, planeCircle, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by linarith⟩
    · rintro ⟨h2, h1⟩
      exact ⟨by linarith, h2⟩

/-- A point of the boundary curve of a surface with edge lies on the surface. -/
theorem mem_of_isSurfaceWithEdgeAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {F C : Set M} {p : M}
    (h : IsSurfaceWithEdgeAt F C p) (hp : p ∈ C) : p ∈ F := by
  obtain ⟨φ, -, hpφ, hF, hC⟩ := h
  have h1 : φ p ∈ φ '' (φ.source ∩ C) := ⟨p, ⟨hpφ, hp⟩, rfl⟩
  rw [hC] at h1
  have h2 : φ p ∈ φ '' (φ.source ∩ F) := by
    rw [hF]
    exact ⟨h1.1, h1.2.1, le_of_eq h1.2.2.symm⟩
  obtain ⟨x, ⟨hx, hxF⟩, hxp⟩ := h2
  rwa [← φ.injOn hx hpφ hxp]

/-! ### The vertical normal field of the flat disc -/

/-- The inner product with a multiple of the third basis vector is that multiple of the third
coordinate. -/
theorem inner_single_two (c : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (EuclideanSpace.single (2 : Fin 3) c) w = c * w 2 := by
  simp [EuclideanSpace.inner_single_left]

/-- The determinant of a vector `w`, the vertical vector `(0, 0, c)` and the velocity of the
standard unknot at time `t` is `-c` times the inner product of `w` with the point
`(cos t, sin t, 0)` of the unknot. -/
theorem det_single_two_deriv_unknot (w : EuclideanSpace ℝ (Fin 3)) (c t : ℝ) (i : Fin 1) :
    (Matrix.of ![w.ofLp, (EuclideanSpace.single (2 : Fin 3) c).ofLp,
      (deriv (unknot i) t).ofLp]).det = -c * (Real.cos t * w 0 + Real.sin t * w 1) := by
  rw [deriv_unknot, Matrix.det_fin_three]
  simp
  ring

/-- For a curve that stays in the flat disc from time `0` on, with velocity `w` at time `0`: the
velocity is orthogonal to the vertical vector `(0, 0, c)`, and if the curve starts at the point
`unknot i t` of the boundary circle then the determinant of `w`, `(0, 0, c)` and the velocity of
the unknot is `c` times a non-negative number. -/
theorem planeDisc_velocity {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ planeDisc) (hw : HasDerivWithinAt γ w (Set.Ici 0) 0) (c : ℝ) :
    inner ℝ (EuclideanSpace.single (2 : Fin 3) c) w = 0 ∧
      ∀ (i : Fin 1) (t : ℝ), γ 0 = unknot i t →
        ∃ d : ℝ, 0 ≤ d ∧ (Matrix.of ![w.ofLp, (EuclideanSpace.single (2 : Fin 3) c).ofLp,
          (deriv (unknot i) t).ofLp]).det = c * d := by
  refine ⟨?_, fun i t h0 => ?_⟩
  · rw [inner_single_two, velocity_two_eq_zero_of_mem_planeDisc hγ hw, mul_zero]
  · have e0 : γ 0 0 = Real.cos t := by rw [h0]; rfl
    have e1 : γ 0 1 = Real.sin t := by rw [h0]; rfl
    have h1 : γ 0 0 ^ 2 + γ 0 1 ^ 2 = 1 := by rw [e0, e1]; exact Real.cos_sq_add_sin_sq t
    have h2 := velocity_inner_nonpos_of_mem_planeDisc hγ hw h1
    rw [e0, e1] at h2
    refine ⟨-(Real.cos t * w 0 + Real.sin t * w 1), by linarith, ?_⟩
    rw [det_single_two_deriv_unknot]
    ring

/-- The curve `s ↦ (exp (-s), 0, 0)`: it starts at the point `(1, 0, 0)` of the unit circle and
runs into the flat disc along a radius. -/
noncomputable def radialCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.exp (-s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- The radial curve stays in the flat disc from time `0` on. -/
theorem radialCurve_mem_planeDisc (s : ℝ) (hs : 0 ≤ s) : radialCurve s ∈ planeDisc := by
  have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  refine ⟨by simp [radialCurve], ?_⟩
  simp only [radialCurve, PiLp.smul_apply, smul_eq_mul]
  simp
  nlinarith

/-- The radial curve starts at the point `(1, 0, 0)` of the unknot. -/
theorem radialCurve_zero (i : Fin 1) : radialCurve 0 = unknot i 0 := by
  ext j
  fin_cases j <;> simp [radialCurve, unknot_apply, unknotCurve]

/-- The radial curve starts with velocity `(-1, 0, 0)`. -/
theorem hasDerivWithinAt_radialCurve :
    HasDerivWithinAt radialCurve (-EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Set.Ici 0) 0 := by
  have h : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-1) 0 := by
    have := (hasDerivAt_neg (0 : ℝ)).exp
    simpa using this
  have h3 : HasDerivWithinAt
      (fun s : ℝ => Real.exp (-s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      ((-1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Set.Ici 0) 0 :=
    (h.smul_const _).hasDerivWithinAt
  rw [neg_one_smul] at h3
  exact h3

end Knot
