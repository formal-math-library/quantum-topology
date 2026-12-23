/-
Cups under Jordan curves of the complex plane, as level sets of a smooth minimum.
-/
import Canon.Lemmas.Analysis.SoftMinZero
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Jordan.DefiningFunction
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.InnermostCurve
import Canon.Lemmas.Jordan.SchoenfliesTheorem
import Canon.Lemmas.Knot.SeifertAlgorithm.Picture
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Surface.MarkedDisc

/-!
# Cups under Jordan curves

Let `J` be a smooth Jordan curve of the plane `ℂ` and `g` a defining function of `J`, negative
inside.  The *cup* of depth `D` under `J` is the set of the points `(p, z)` of space with `p` in
the closed cell of `J`, `z ≤ 0` and `Real.softMin 1 (z + D) (- g p) = 0`: the vertical wall under
`J` from the height `0` down to the height `1 - D`, a rounded corner, and a flat bottom at the
height `-D` over the points where `g ≤ -1`.  A cup is compact, a smooth surface below the height
`0`, and an embedded closed disc whose boundary circle is the curve at height `0`.  Under
finitely many pairwise disjoint smooth Jordan curves there are pairwise disjoint cups: a curve
that contains more curves gets a deeper cup, and its defining function is scaled to be at most
`-1` on the cells of the curves inside it.  This file contains auxiliary definitions and lemmas
only.

## Main statements

* `Jordan.IsJordanCurve.nested_or_disjoint`: disjoint Jordan curves are nested or have disjoint
  cells.
* `Knot.SeifertAlgorithm.Cup.isSurfaceAt_carrier`: a cup is a smooth surface below height `0`.
* `Knot.SeifertAlgorithm.Cup.exists_disc_carrier`: a cup is a disc, parametrised along its rim as
  the curve is.
* `Knot.SeifertAlgorithm.exists_cups`: disjoint cups under disjoint smooth Jordan curves.
-/

open Set Metric
open scoped ContDiff Manifold

noncomputable section

namespace Jordan

/-- Two disjoint Jordan curves of the plane are nested, or their closed cells are disjoint. -/
theorem IsJordanCurve.nested_or_disjoint {J K : Set ℂ} (hJ : IsJordanCurve J)
    (hK : IsJordanCurve K) (hd : Disjoint J K) :
    cell K ⊆ inside J ∨ cell J ⊆ inside K ∨ Disjoint (cell J) (cell K) := by
  obtain ⟨x, hx⟩ := hK.nonempty
  by_cases hxc : x ∈ cell J
  · exact Or.inl (hJ.cell_subset_inside_of_mem hK hd.symm hx hxc)
  obtain ⟨y, hy⟩ := hJ.nonempty
  by_cases hyc : y ∈ cell K
  · exact Or.inr (Or.inl (hK.cell_subset_inside_of_mem hJ hd hy hyc))
  refine Or.inr (Or.inr ?_)
  have hxo : x ∈ outside J :=
    (mem_inside_or_mem_outside fun h => hxc (subset_cell J h)).resolve_left
      fun h => hxc (inside_subset_cell J h)
  have hyo : y ∈ outside K :=
    (mem_inside_or_mem_outside fun h => hyc (subset_cell K h)).resolve_left
      fun h => hyc (inside_subset_cell K h)
  have hKo : K ⊆ outside J := subset_outside_of_isPreconnected hK.isPreconnected hd.symm hx hxo
  have hJo : J ⊆ outside K := subset_outside_of_isPreconnected hJ.isPreconnected hd hy hyo
  exact ((disjoint_cell_outside K).mono_right (hJ.cell_subset_outside hJo hKo)).symm

end Jordan

namespace Knot.SeifertAlgorithm

namespace Cup

/-- The shadow of a point of space: the complex number made of its first two coordinates, as a
continuous linear map. -/
def shadow : E3 →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj 0)) +
    (Complex.ofRealCLM.comp (EuclideanSpace.proj 1)).smulRight Complex.I

/-- The shadow of a point, by coordinates. -/
theorem shadow_apply (q : E3) : shadow q = ⟨q 0, q 1⟩ := by
  apply Complex.ext <;> simp [shadow]

/-- The point of space over the point `w` of the plane at height `z`. -/
def point (w : ℂ) (z : ℝ) : E3 := !₂[w.re, w.im, z]

/-- The shadow of the point over `w` is `w`. -/
@[simp] theorem shadow_point (w : ℂ) (z : ℝ) : shadow (point w z) = w := by
  rw [shadow_apply]
  apply Complex.ext <;> simp [point]

/-- The height of the point at height `z` is `z`. -/
@[simp] theorem point_apply_two (w : ℂ) (z : ℝ) : point w z 2 = z := by
  simp [point]

/-- A point of space lies over its shadow at its height. -/
theorem point_shadow (q : E3) : point (shadow q) (q 2) = q := by
  ext i
  fin_cases i <;> simp [point, shadow_apply]

/-- The point over `w` at height `z` depends continuously on `w` and `z`. -/
theorem continuous_point : Continuous fun p : ℂ × ℝ => point p.1 p.2 := by
  unfold point
  fun_prop

/-- The height, the third coordinate, is continuous. -/
theorem continuous_height : Continuous fun q : E3 => q 2 := by
  fun_prop

/-- The function `g` is a defining function of the Jordan curve `J` on the open set `W`, which
contains the closed cell of `J`: it is smooth, vanishes in `W` exactly on `J`, is negative inside
`J` and non-negative at the other points of `W`, and its differential vanishes nowhere on `J`. -/
structure IsDefining (J W : Set ℂ) (g : ℂ → ℝ) : Prop where
  isOpen : IsOpen W
  cell_subset : Jordan.cell J ⊆ W
  contDiff : ContDiff ℝ ∞ g
  eq_zero_iff : ∀ z ∈ W, g z = 0 ↔ z ∈ J
  neg : ∀ z ∈ Jordan.inside J, g z < 0
  nonneg : ∀ z ∈ W, z ∉ Jordan.inside J → 0 ≤ g z
  fderiv_ne_zero : ∀ z ∈ J, fderiv ℝ g z ≠ 0

variable {J W : Set ℂ} {g : ℂ → ℝ} {D : ℝ}

/-- A smooth Jordan curve has a defining function. -/
theorem exists_isDefining {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hsm : ∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p) :
    ∃ (W : Set ℂ) (f : ℂ → ℝ), IsDefining (range γ) W f := by
  obtain ⟨W, f, h1, h2, h3, h4, h5, h6, h7⟩ := PlaneCurve.exists_definingFunction hγ hinj hsm
  exact ⟨W, f, h1, h2, h3, h4, h5, h6, h7⟩

/-- A positive multiple of a defining function is a defining function. -/
theorem IsDefining.const_mul (h : IsDefining J W g) {c : ℝ} (hc : 0 < c) :
    IsDefining J W fun z => c * g z where
  isOpen := h.isOpen
  cell_subset := h.cell_subset
  contDiff := contDiff_const.mul h.contDiff
  eq_zero_iff z hz := by
    rw [mul_eq_zero, or_iff_right hc.ne']
    exact h.eq_zero_iff z hz
  neg z hz := mul_neg_of_pos_of_neg hc (h.neg z hz)
  nonneg z hz hz' := mul_nonneg hc.le (h.nonneg z hz hz')
  fderiv_ne_zero z hz := by
    have hd : DifferentiableAt ℝ g z := (h.contDiff.differentiable (by simp)) z
    rw [fderiv_const_mul hd]
    exact smul_ne_zero hc.ne' (h.fderiv_ne_zero z hz)

/-- A defining function can be scaled to be at most `-1` on a compact set inside the curve. -/
theorem IsDefining.exists_le_neg_one (h : IsDefining J W g) {K : Set ℂ} (hK : IsCompact K)
    (hKJ : K ⊆ Jordan.inside J) :
    ∃ g' : ℂ → ℝ, IsDefining J W g' ∧ ∀ z ∈ K, g' z ≤ -1 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨g, h, by simp⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne h.contDiff.continuous.continuousOn
  have hneg : g x₀ < 0 := h.neg _ (hKJ hx₀)
  have hc : 0 < 1 / (-g x₀) := one_div_pos.2 (neg_pos.2 hneg)
  refine ⟨fun z => 1 / (-g x₀) * g z, h.const_mul hc, fun z hz => ?_⟩
  have h1 : g z ≤ g x₀ := hmax hz
  have h2 : 1 / (-g x₀) * g x₀ = -1 := by
    rw [one_div, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]
  calc 1 / (-g x₀) * g z ≤ 1 / (-g x₀) * g x₀ := mul_le_mul_of_nonneg_left h1 hc.le
    _ = -1 := h2

/-! ### One cup -/

/-- The **cup** of depth `D` under the curve `J`, with defining function `g`: the points over the
closed cell of `J`, not above height `0`, on the rounded corner that follows the vertical wall
`g = 0` from height `0` down and then the flat bottom at height `-D`. -/
def carrier (J : Set ℂ) (g : ℂ → ℝ) (D : ℝ) : Set E3 :=
  {q | shadow q ∈ Jordan.cell J ∧ q 2 ≤ 0 ∧ Real.softMin 1 (q 2 + D) (-g (shadow q)) = 0}

/-- The heights of a cup of depth `D` are at least `-D`. -/
theorem neg_le_of_mem_carrier {q : E3} (hq : q ∈ carrier J g D) : -D ≤ q 2 := by
  have := (Real.nonneg_of_softMin_eq_zero hq.2.2).1
  linarith

/-- The function whose zero set carries the cup. -/
def level (g : ℂ → ℝ) (D : ℝ) (q : E3) : ℝ :=
  Real.softMin 1 (q 2 + D) (-g (shadow q))

/-- The level function of a cup is smooth. -/
theorem contDiff_level (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (level g D) :=
  ContDiff.softMin 1 (by fun_prop) (hg.comp shadow.contDiff).neg

/-- A cup is closed. -/
theorem isClosed_carrier (hJ : Jordan.IsJordanCurve J) (h : IsDefining J W g) :
    IsClosed (carrier J g D) := by
  have h1 : IsClosed {q : E3 | shadow q ∈ Jordan.cell J} :=
    hJ.isCompact_cell.isClosed.preimage shadow.continuous
  have h2 : IsClosed {q : E3 | q 2 ≤ 0} := isClosed_le continuous_height continuous_const
  have h3 : IsClosed {q : E3 | level g D q = 0} :=
    isClosed_eq (contDiff_level h.contDiff).continuous continuous_const
  exact h1.inter (h2.inter h3)

/-- A cup is compact. -/
theorem isCompact_carrier (hJ : Jordan.IsJordanCurve J) (h : IsDefining J W g) :
    IsCompact (carrier J g D) := by
  refine IsCompact.of_isClosed_subset
    ((hJ.isCompact_cell.prod (isCompact_Icc (a := -D) (b := 0))).image continuous_point)
    (isClosed_carrier hJ h) ?_
  intro q hq
  exact ⟨(shadow q, q 2), ⟨hq.1, neg_le_of_mem_carrier hq, hq.2.1⟩, point_shadow q⟩

/-- Above the height `1 - D` a cup is the vertical wall under the curve. -/
theorem mem_carrier_iff_of_le (h : IsDefining J W g) {q : E3} (hq : 1 - D ≤ q 2) :
    q ∈ carrier J g D ↔ q 2 ≤ 0 ∧ shadow q ∈ J := by
  have ha : 1 ≤ q 2 + D := by linarith
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [Real.softMin_eq_zero_iff_of_one_le ha, neg_eq_zero] at h3
    exact ⟨h2, (h.eq_zero_iff _ (h.cell_subset h1)).1 h3⟩
  · rintro ⟨h2, h1⟩
    have h1' := Jordan.subset_cell J h1
    refine ⟨h1', h2, ?_⟩
    rw [Real.softMin_eq_zero_iff_of_one_le ha, neg_eq_zero]
    exact (h.eq_zero_iff _ (h.cell_subset h1')).2 h1

/-- Over the points where the defining function is at most `-1` a cup is flat, at depth `D`. -/
theorem eq_neg_of_mem_carrier {q : E3} (hq : q ∈ carrier J g D) (hg : g (shadow q) ≤ -1) :
    q 2 = -D := by
  have h3 := hq.2.2
  rw [Real.softMin_eq_zero_iff_of_one_le_right (by linarith)] at h3
  linarith

/-- The differential of the level function of a cup: a convex combination of the differential
of the height and of the opposite of the differential of the defining function. -/
theorem hasFDerivAt_level (hg : ContDiff ℝ ∞ g) (q : E3) :
    HasFDerivAt (level g D)
      ((1 - Real.softStep ((q 2 + D - -g (shadow q)) / 1)) •
          (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) +
        Real.softStep ((q 2 + D - -g (shadow q)) / 1) •
          (-((fderiv ℝ g (shadow q)).comp shadow))) q := by
  have h1 : HasFDerivAt (fun y : E3 => y 2 + D)
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) q := by
    have := ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := q)).add_const D
    exact this
  have h2 : HasFDerivAt (fun y : E3 => -g (shadow y))
      (-((fderiv ℝ g (shadow q)).comp shadow)) q :=
    (((hg.differentiable (by simp)) (shadow q)).hasFDerivAt.comp q shadow.hasFDerivAt).neg
  exact HasFDerivAt.softMin one_ne_zero h1 h2

/-- The differential of the level function of a cup does not vanish on the cup. -/
theorem fderiv_level_ne_zero (h : IsDefining J W g) {q : E3} (hq : q ∈ carrier J g D) :
    fderiv ℝ (level g D) q ≠ 0 := by
  rw [(hasFDerivAt_level h.contDiff q).fderiv]
  set S := Real.softStep ((q 2 + D - -g (shadow q)) / 1) with hS
  intro h0
  rcases lt_or_ge ((q 2 + D - -g (shadow q)) / 1) 1 with hlt | hge
  · -- the vertical direction
    have h1 := congrArg (fun L : E3 →L[ℝ] ℝ => L (point 0 1)) h0
    have hS1 : S < 1 := Real.softStep_lt_one hlt
    simp at h1
    linarith
  · -- on the wall
    have hS1 : S = 1 := Real.softStep_of_ge hge
    have hw : -g (shadow q) = 0 := by
      have := hq.2.2
      rwa [Real.softMin_of_ge one_pos (by rw [div_one] at hge; linarith)] at this
    have hJ : shadow q ∈ J := (h.eq_zero_iff _ (h.cell_subset hq.1)).1 (neg_eq_zero.1 hw)
    apply h.fderiv_ne_zero _ hJ
    ext u
    have h1 := congrArg (fun L : E3 →L[ℝ] ℝ => L (point u 0)) h0
    simp [hS1] at h1
    simpa using h1

/-- At its points below height `0` a cup is a smooth surface. -/
theorem isSurfaceAt_carrier (h : IsDefining J W g) {q : E3} (hq : q ∈ carrier J g D)
    (hz : q 2 < 0) : IsSurfaceAt (carrier J g D) q := by
  have hU : IsOpen {y : E3 | shadow y ∈ W ∧ y 2 < 0} :=
    (h.isOpen.preimage shadow.continuous).inter (isOpen_lt continuous_height continuous_const)
  refine isSurfaceAt_of_levelSet hU ⟨h.cell_subset hq.1, hz⟩ (f := level g D)
    (contMDiffOn_iff_contDiffOn.2 (contDiff_level h.contDiff).contDiffOn) ?_ ?_
  · rw [mfderiv_eq_fderiv]
    exact fderiv_level_ne_zero h hq
  · ext y
    constructor
    · rintro ⟨hy, hyU⟩
      exact ⟨hy.2.2, hyU⟩
    · rintro ⟨hy0, hyW, hyz⟩
      refine ⟨⟨?_, hyz.le, hy0⟩, hyW, hyz⟩
      have hw : g (shadow y) ≤ 0 := by
        have := (Real.nonneg_of_softMin_eq_zero hy0).2
        linarith
      by_cases hin : shadow y ∈ Jordan.inside J
      · exact Jordan.inside_subset_cell J hin
      · have h0 : g (shadow y) = 0 := le_antisymm hw (h.nonneg _ hyW hin)
        exact Jordan.subset_cell J ((h.eq_zero_iff _ hyW).1 h0)

/-! ### A cup is a disc -/

/-- A compact set which a continuous injective map carries onto the closed unit disc of `ℂ` is
the range of an embedded disc, inverse to that map. -/
theorem exists_disc_of_image_eq {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {Ψ : X → ℂ} (hc : ContinuousOn Ψ K) (hinj : InjOn Ψ K)
    (himg : Ψ '' K = closedBall 0 1) :
    ∃ e : C(closedBall (0 : ℂ) 1, X), Function.Injective e ∧ range e = K ∧
      ∀ u, Ψ (e u) = u := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let φ : K → closedBall (0 : ℂ) 1 := fun x => ⟨Ψ x, himg ▸ mem_image_of_mem Ψ x.2⟩
  have hφc : Continuous φ := (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _
  have hφb : Function.Bijective φ := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))
    · intro u
      obtain ⟨x, hx, hxu⟩ : (u : ℂ) ∈ Ψ '' K := by
        rw [himg]
        exact u.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxu⟩
  let E : K ≃ₜ closedBall (0 : ℂ) 1 :=
    hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb)
  refine ⟨⟨fun u => (E.symm u : X), continuous_subtype_val.comp E.symm.continuous⟩, ?_, ?_, ?_⟩
  · intro u v huv
    exact E.symm.injective (Subtype.ext huv)
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact (E.symm u).2
    · intro hx
      exact ⟨E ⟨x, hx⟩, by simp⟩
  · intro u
    have : φ (E.symm u) = u := E.apply_symm_apply u
    exact congrArg Subtype.val this

/-- The coordinate along the wall of a cup of depth `D`: `0` up to the height `1 - D`, then
increasing linearly to `1` at height `0`. -/
def wallParam (D : ℝ) (q : E3) : ℝ := max 0 (q 2 + D - 1) / (D - 1)

/-- The coordinate along the wall is not negative. -/
theorem wallParam_nonneg (hD : 1 < D) (q : E3) : 0 ≤ wallParam D q :=
  div_nonneg (le_max_left _ _) (by linarith)

/-- The coordinate along the wall vanishes up to the height `1 - D`. -/
theorem wallParam_of_le {q : E3} (hq : q 2 + D ≤ 1) : wallParam D q = 0 := by
  rw [wallParam, max_eq_left (by linarith), zero_div]

/-- The coordinate along the wall from the height `1 - D` on. -/
theorem wallParam_of_ge {q : E3} (hq : 1 ≤ q 2 + D) :
    wallParam D q = (q 2 + D - 1) / (D - 1) := by
  rw [wallParam, max_eq_right (by linarith)]

/-- The coordinate along the wall is continuous. -/
theorem continuous_wallParam : Continuous (wallParam D) := by
  unfold wallParam
  fun_prop

/-- The map that flattens a cup onto the closed unit disc: the disc of radius `1 / 2` is the
image of the part below the wall, by the map `H` of the cell, and the wall is spread radially
over the annulus between the radii `1 / 2` and `1`. -/
def flatten (H : ℂ → ℂ) (D : ℝ) (q : E3) : ℂ :=
  ((1 + wallParam D q) / 2) • H (shadow q)

/-- **A cup is a disc whose boundary circle is its rim.**  The cup of depth `D > 1` under a
Jordan curve `γ` is the range of an embedding of the closed unit disc which maps the point `ζ` of
the unit circle to the point over `γ ζ` at height `0`. -/
theorem exists_disc_carrier {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (h : IsDefining (range γ) W g) (hD : 1 < D) :
    ∃ e : C(closedBall (0 : ℂ) 1, E3), Function.Injective e ∧
      range e = carrier (range γ) g D ∧
        ∀ ζ : Circle, e (Surface.circlePoint ζ) = point (γ ζ) 0 := by
  obtain ⟨H, hHc, hHinj, hHimg, hHγ⟩ := Jordan.schoenflies (γ := γ)
    (γ' := fun ζ : Circle => (ζ : ℂ)) hγ hinj continuous_subtype_val Circle.coe_injective
  have hcell : Jordan.cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [Jordan.range_coe_circle, Jordan.cell, Jordan.inside_sphere one_pos]
    exact ball_union_sphere
  rw [hcell] at hHimg
  have hJ : Jordan.IsJordanCurve (range γ) := ⟨γ, hγ, hinj, rfl⟩
  have hD' : 0 < D - 1 := by linarith
  have hnorm_le : ∀ p ∈ Jordan.cell (range γ), ‖H p‖ ≤ 1 := fun p hp => by
    have : H p ∈ closedBall (0 : ℂ) 1 := hHimg ▸ mem_image_of_mem H hp
    simpa using this
  have hnorm_eq : ∀ p ∈ range γ, ‖H p‖ = 1 := by
    rintro _ ⟨ζ, rfl⟩
    rw [hHγ]
    exact Circle.norm_coe ζ
  have hhigh : ∀ q ∈ carrier (range γ) g D, 1 < q 2 + D → shadow q ∈ range γ :=
    fun q hq h1 => ((mem_carrier_iff_of_le h (by linarith)).1 hq).2
  have hn : ∀ y : E3, ‖flatten H D y‖ = (1 + wallParam D y) / 2 * ‖H (shadow y)‖ := by
    intro y
    have := wallParam_nonneg hD y
    rw [flatten, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpt : ∀ q q' : E3, shadow q = shadow q' → q 2 = q' 2 → q = q' := by
    intro q q' hs hz
    rw [← point_shadow q, ← point_shadow q', hs, hz]
  -- the flattening map is injective on the cup
  have hinjΨ : InjOn (flatten H D) (carrier (range γ) g D) := by
    have hmix : ∀ q ∈ carrier (range γ) g D, ∀ q' ∈ carrier (range γ) g D,
        q 2 + D ≤ 1 → 1 < q' 2 + D → flatten H D q ≠ flatten H D q' := by
      intro q hq q' hq' h1 h2 hqq
      have n1 := hn q
      have n2 := hn q'
      rw [wallParam_of_le h1] at n1
      rw [hnorm_eq _ (hhigh q' hq' h2), wallParam_of_ge h2.le] at n2
      have h3 := hnorm_le _ hq.1
      have h4 : 0 < (q' 2 + D - 1) / (D - 1) := div_pos (by linarith) hD'
      rw [hqq] at n1
      linarith
    intro q hq q' hq' hqq
    rcases le_or_gt (q 2 + D) 1 with h1 | h1 <;> rcases le_or_gt (q' 2 + D) 1 with h2 | h2
    · have hH : H (shadow q) = H (shadow q') := by
        simp only [flatten, wallParam_of_le h1, wallParam_of_le h2] at hqq
        exact smul_right_injective ℂ (by norm_num : ((1 + 0) / 2 : ℝ) ≠ 0) hqq
      have hs : shadow q = shadow q' := hHinj hq.1 hq'.1 hH
      refine hpt q q' hs ?_
      have z1 := hq.2.2
      have z2 := hq'.2.2
      rw [← hs] at z2
      by_cases hJmem : shadow q ∈ range γ
      · have g0 : g (shadow q) = 0 := (h.eq_zero_iff _ (h.cell_subset hq.1)).2 hJmem
        rw [g0, neg_zero, Real.softMin_zero_right_eq_zero_iff] at z1 z2
        linarith
      · have hin : shadow q ∈ Jordan.inside (range γ) := hq.1.resolve_right hJmem
        have := Real.eq_of_softMin_eq_zero (neg_pos.2 (h.neg _ hin)) z1 z2
        linarith
    · exact absurd hqq (hmix q hq q' hq' h1 h2)
    · exact absurd hqq.symm (hmix q' hq' q hq h2 h1)
    · have n1 := hn q
      have n2 := hn q'
      rw [hnorm_eq _ (hhigh q hq h1)] at n1
      rw [hnorm_eq _ (hhigh q' hq' h2)] at n2
      rw [hqq] at n1
      have hl : wallParam D q = wallParam D q' := by linarith
      have hz : q 2 = q' 2 := by
        rw [wallParam_of_ge h1.le, wallParam_of_ge h2.le] at hl
        have := (div_left_inj' hD'.ne').1 hl
        linarith
      have hH : H (shadow q) = H (shadow q') := by
        simp only [flatten, hl] at hqq
        have := wallParam_nonneg hD q'
        exact smul_right_injective ℂ (by positivity : ((1 + wallParam D q') / 2 : ℝ) ≠ 0) hqq
      exact hpt q q' (hHinj hq.1 hq'.1 hH) hz
  -- its image is the closed unit disc
  have himgΨ : flatten H D '' carrier (range γ) g D = closedBall 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      rw [mem_closedBall_zero_iff, hn q]
      have h1 := hnorm_le _ hq.1
      have h2 := wallParam_nonneg hD q
      have h3 : wallParam D q ≤ 1 := by
        rw [wallParam, div_le_one hD']
        exact max_le (by linarith) (by linarith [hq.2.1])
      have h4 := norm_nonneg (H (shadow q))
      nlinarith
    · intro u hu
      rw [mem_closedBall_zero_iff] at hu
      rcases le_or_gt ‖u‖ (1 / 2) with hu2 | hu2
      · have h2u : (2 : ℝ) • u ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith
        rw [← hHimg] at h2u
        obtain ⟨p, hp, hpu⟩ := h2u
        by_cases hpJ : p ∈ range γ
        · refine ⟨point p (1 - D), ?_, ?_⟩
          · rw [mem_carrier_iff_of_le h (by simp)]
            simp only [point_apply_two, shadow_point]
            exact ⟨by linarith, hpJ⟩
          · rw [flatten, wallParam_of_le (by simp), shadow_point, hpu, smul_smul]
            norm_num
        · have hin : p ∈ Jordan.inside (range γ) := hp.resolve_right hpJ
          obtain ⟨a, ha0, ha1, haz⟩ := Real.exists_softMin_eq_zero (neg_pos.2 (h.neg _ hin))
          refine ⟨point p (a - D),
            ⟨by simpa using hp, by simp; linarith, by simpa using haz⟩, ?_⟩
          rw [flatten, wallParam_of_le (by simp; linarith), shadow_point, hpu, smul_smul]
          norm_num
      · have hu0 : ‖u‖ ≠ 0 := by linarith
        have hζ : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0]
        refine ⟨point (γ (Circle.ofNormEqOne _ hζ)) ((2 * ‖u‖ - 2) * (D - 1)), ?_, ?_⟩
        · rw [mem_carrier_iff_of_le h (by simp; nlinarith)]
          simp only [point_apply_two, shadow_point]
          exact ⟨by nlinarith, mem_range_self _⟩
        · have hw : wallParam D
              (point (γ (Circle.ofNormEqOne _ hζ)) ((2 * ‖u‖ - 2) * (D - 1))) =
                2 * ‖u‖ - 1 := by
            rw [wallParam_of_ge (by simp; nlinarith), point_apply_two]
            field_simp
            ring
          rw [flatten, hw, shadow_point, hHγ]
          show ((1 + (2 * ‖u‖ - 1)) / 2) • ((‖u‖⁻¹ : ℝ) • u) = u
          rw [smul_smul]
          have : (1 + (2 * ‖u‖ - 1)) / 2 * ‖u‖⁻¹ = 1 := by
            field_simp
            ring
          rw [this, one_smul]
  have hcont : ContinuousOn (flatten H D) (carrier (range γ) g D) := by
    refine ContinuousOn.smul
      ((continuous_const.add continuous_wallParam).div_const 2).continuousOn ?_
    exact hHc.comp shadow.continuous.continuousOn fun q hq => hq.1
  obtain ⟨e, he, hrange, hinv⟩ :=
    exists_disc_of_image_eq (isCompact_carrier hJ h) hcont hinjΨ himgΨ
  refine ⟨e, he, hrange, fun ζ => ?_⟩
  have hmem : point (γ ζ) 0 ∈ carrier (range γ) g D := by
    rw [mem_carrier_iff_of_le h (by simp; linarith)]
    simp
  refine hinjΨ (hrange ▸ mem_range_self _) hmem ?_
  rw [hinv]
  have hw : wallParam D (point (γ ζ) 0) = 1 := by
    rw [wallParam_of_ge (by simp; linarith), point_apply_two]
    field_simp
    ring
  rw [flatten, hw, shadow_point, hHγ]
  norm_num
  rfl

end Cup

/-! ### Cups under a family of curves -/

open Cup in
/-- **Cups under disjoint circles.**  Under finitely many pairwise disjoint smooth Jordan curves
of the plane there are pairwise disjoint compact sets of space, the cups, one for each curve,
none of them above height `0`.  Above the height `-1` each cup is the vertical wall under its
curve; below height `0` it is a smooth surface; and it is an embedded closed disc whose boundary
circle is the curve at height `0`, parametrised as the curve is. -/
theorem exists_cups {ι : Type*} [Finite ι] (γ : ι → Circle → ℂ)
    (hγ : ∀ j, Continuous (γ j)) (hinj : ∀ j, Function.Injective (γ j))
    (hsm : ∀ j, ∀ p ∈ range (γ j), PlaneCurve.IsCurveAt (range (γ j)) p)
    (hdisj : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) :
    ∃ cup : ι → Set E3,
      (∀ j, IsCompact (cup j)) ∧ Pairwise (fun i j => Disjoint (cup i) (cup j)) ∧
      (∀ j, ∀ q ∈ cup j, q 2 ≤ 0 ∧ (⟨q 0, q 1⟩ : ℂ) ∈ Jordan.cell (range (γ j))) ∧
      (∀ j q, -1 ≤ q 2 → (q ∈ cup j ↔ q 2 ≤ 0 ∧ (⟨q 0, q 1⟩ : ℂ) ∈ range (γ j))) ∧
      (∀ j, ∀ q ∈ cup j, q 2 < 0 → Knot.IsSurfaceAt (cup j) q) ∧
      ∀ j, ∃ e : C(closedBall (0 : ℂ) 1, E3), Function.Injective e ∧ range e = cup j ∧
        ∀ ζ : Circle, e (Surface.circlePoint ζ) = !₂[(γ j ζ).re, (γ j ζ).im, 0] := by
  classical
  have hJ : ∀ j, Jordan.IsJordanCurve (range (γ j)) := fun j => ⟨γ j, hγ j, hinj j, rfl⟩
  -- the circles inside a circle, and the union of their cells
  set inner : ι → Set ι := fun j => {i | range (γ i) ⊆ Jordan.inside (range (γ j))}
    with hinner
  have hcellin : ∀ j, ∀ i ∈ inner j,
      Jordan.cell (range (γ i)) ⊆ Jordan.inside (range (γ j)) := by
    intro j i hi
    obtain ⟨x, hx⟩ := (hJ i).nonempty
    have hij : i ≠ j := by
      rintro rfl
      exact (Jordan.disjoint_inside _).le_bot ⟨hi hx, hx⟩
    exact (hJ j).cell_subset_inside_of_mem (hJ i) (hdisj hij) hx
      (Jordan.inside_subset_cell _ (hi hx))
  have hKc : ∀ j, IsCompact (⋃ i ∈ inner j, Jordan.cell (range (γ i))) := fun j =>
    (Set.toFinite (inner j)).isCompact_biUnion fun i _ => (hJ i).isCompact_cell
  have hKs : ∀ j, (⋃ i ∈ inner j, Jordan.cell (range (γ i))) ⊆ Jordan.inside (range (γ j)) :=
    fun j => iUnion₂_subset (hcellin j)
  -- defining functions, at most `-1` on the cells of the inner circles
  have hdef : ∀ j, ∃ (W : Set ℂ) (g : ℂ → ℝ), IsDefining (range (γ j)) W g ∧
      ∀ z ∈ ⋃ i ∈ inner j, Jordan.cell (range (γ i)), g z ≤ -1 := by
    intro j
    obtain ⟨W, f, hf⟩ := exists_isDefining (hγ j) (hinj j) (hsm j)
    obtain ⟨g, hg, hg1⟩ := hf.exists_le_neg_one (hKc j) (hKs j)
    exact ⟨W, g, hg, hg1⟩
  choose W g hg hg1 using hdef
  -- the depths
  set D : ι → ℝ := fun j => ((inner j).ncard : ℝ) + 2 with hD
  have hD2 : ∀ j, 2 ≤ D j := fun j => by
    have : (0 : ℝ) ≤ ((inner j).ncard : ℝ) := Nat.cast_nonneg _
    simp only [hD]
    linarith
  have hDlt : ∀ j, ∀ i ∈ inner j, D i < D j := by
    intro j i hi
    have hsub : inner i ⊂ inner j := by
      refine ⟨fun k hk => ?_, fun hji => ?_⟩
      · exact fun x hx => hcellin j i hi (Jordan.inside_subset_cell _ (hk hx))
      · obtain ⟨x, hx⟩ := (hJ i).nonempty
        exact (Jordan.disjoint_inside _).le_bot ⟨hji hi hx, hx⟩
    have := Set.ncard_lt_ncard hsub (Set.toFinite _)
    simp only [hD]
    exact_mod_cast Nat.add_lt_add_right this 2
  -- an inner cup lies above the outer cup
  have hnest : ∀ j, ∀ i ∈ inner j, Disjoint (carrier (range (γ i)) (g i) (D i))
      (carrier (range (γ j)) (g j) (D j)) := by
    intro j i hi
    rw [Set.disjoint_left]
    intro q hqi hqj
    have h1 : g j (shadow q) ≤ -1 := hg1 j _ (mem_biUnion hi hqi.1)
    have h2 := eq_neg_of_mem_carrier hqj h1
    have h3 := neg_le_of_mem_carrier hqi
    have h4 := hDlt j i hi
    linarith
  refine ⟨fun j => carrier (range (γ j)) (g j) (D j),
    fun j => isCompact_carrier (hJ j) (hg j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rcases (hJ i).nested_or_disjoint (hJ j) (hdisj hij) with h | h | h
    · -- circle `j` inside circle `i`
      exact (hnest i j fun x hx => h (Jordan.subset_cell _ hx)).symm
    · exact hnest j i fun x hx => h (Jordan.subset_cell _ hx)
    · rw [Set.disjoint_left]
      intro q hqi hqj
      exact h.le_bot ⟨hqi.1, hqj.1⟩
  · intro j q hq
    rw [← shadow_apply]
    exact ⟨hq.2.1, hq.1⟩
  · intro j q hq
    rw [← shadow_apply]
    exact mem_carrier_iff_of_le (hg j) (by linarith [hD2 j])
  · intro j q hq hz
    exact isSurfaceAt_carrier (hg j) hq hz
  · intro j
    exact exists_disc_carrier (hγ j) (hinj j) (hg j) (by linarith [hD2 j])

end Knot.SeifertAlgorithm
