/-
Collars of the tori round the circles of a link.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.ClosureSides
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Collars of tori

The tori with radii near `5 / 4` round the circles of a link are the levels of open collars.  The
exterior of the link may be embedded in another manifold.

## Main definition and results

* `FurtherProofs.TightWeb.torusCollar`: the collars.
* `FurtherProofs.TightWeb.IsInserted.isLocalDiffeomorph_torusCollar`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- The radius of the torus at the height `s`. -/
def collarRadius (s : ℝ) : ℝ := 5 / 4 + Real.arctan (s / 8) / 10

theorem contDiff_collarRadius : ContDiff ℝ ∞ collarRadius :=
  contDiff_const.add ((Real.contDiff_arctan.comp (contDiff_id.div_const 8)).div_const 10)

theorem collarRadius_mem (s : ℝ) : collarRadius s ∈ Ioo (109 / 100 : ℝ) (141 / 100) := by
  have h1 := Real.arctan_lt_pi_div_two (s / 8)
  have h2 := Real.neg_pi_div_two_lt_arctan (s / 8)
  have h3 := Real.pi_lt_d2
  constructor <;> simp only [collarRadius] <;> linarith

theorem collarRadius_pos (s : ℝ) : 0 < collarRadius s := by
  linarith [(collarRadius_mem s).1]

theorem collarRadius_injective : Injective collarRadius := fun s t h => by
  have h1 : Real.arctan (s / 8) = Real.arctan (t / 8) := by
    simp only [collarRadius] at h
    linarith
  have h2 := Real.arctan_injective h1
  linarith

/-- The radii near `5 / 4` are those of small heights. -/
theorem map_collarRadius : map collarRadius (𝓝 0) = 𝓝 (5 / 4) := by
  have h1 : HasStrictDerivAt collarRadius _ 0 :=
    (((Real.hasStrictDerivAt_arctan _).comp (0 : ℝ)
      ((hasStrictDerivAt_id (0 : ℝ)).div_const 8)).div_const 10).const_add _
  have h2 := h1.map_nhds_eq (by norm_num)
  rwa [show collarRadius 0 = 5 / 4 by simp [collarRadius]] at h2

/-- The radii of the tori of height at most two. -/
theorem collarRadius_lt {s : ℝ} (hs : s ≤ 2) : collarRadius s < 13 / 10 := by
  have h1 : s / 8 < Real.tan (1 / 2) :=
    (by linarith : s / 8 < 1 / 2).trans (Real.lt_tan (by norm_num) (by linarith [Real.pi_gt_three]))
  have h2 := Real.arctan_strictMono h1
  rw [Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at h2
  simp only [collarRadius]
  linarith

theorem collarRadius_neg (s : ℝ) : collarRadius (-s) = 5 / 2 - collarRadius s := by
  simp only [collarRadius, neg_div, Real.arctan_neg]
  ring

/-- The tori of large height. -/
theorem exists_collarRadius_eq : ∃ s, 2 ≤ s ∧ collarRadius s = 7 / 5 := by
  have h1 : (3 / 2 : ℝ) < Real.tan (3 / 2) :=
    Real.lt_tan (by norm_num) (by linarith [Real.pi_gt_three])
  refine ⟨8 * Real.tan (3 / 2), by linarith, ?_⟩
  rw [collarRadius, mul_div_cancel_left₀ _ (by norm_num), Real.arctan_tan
    (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
  norm_num

/-- The parameters of the collars as a local diffeomorphism. -/
private theorem isLocalDiffeomorph_parameter : IsLocalDiffeomorph 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℂ) ∞
    fun p : (ℝ × ℝ) × ℝ => (p.1.1, Manifold.polar 1 (collarRadius p.2, p.1.2)) := by
  intro p
  obtain ⟨d, hd, h1⟩ : ∃ d, d ≠ 0 ∧ HasDerivAt collarRadius d p.2 :=
    ⟨_, by positivity, (((Real.hasDerivAt_arctan _).comp p.2
      ((hasDerivAt_id p.2).div_const 8)).div_const 10).const_add _⟩
  set D := Manifold.polarFDeriv 1 (collarRadius p.2, p.1.2)
  have hD := Manifold.bijective_polarFDeriv (p := (collarRadius p.2, p.1.2)) one_ne_zero
    (collarRadius_pos p.2).ne'
  have h2 := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have h3 := h2.fst.prodMk ((Manifold.hasFDerivAt_polar 1 (collarRadius p.2, p.1.2)).comp p
    ((h1.hasFDerivAt.comp p hasFDerivAt_snd).prodMk h2.snd))
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun q =>
    (contDiff_fst.fst.prodMk ((Manifold.contDiff_polar 1).comp ((contDiff_collarRadius.comp
      contDiff_snd).prodMk contDiff_fst.snd))).contDiffAt) h3 ⟨fun v w h => ?_, fun w => ?_⟩
  · obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h
    have h6 : ((v.2 * d, v.1.2) : ℝ × ℝ) = (w.2 * d, w.1.2) := hD.1 h5
    exact Prod.ext (Prod.ext h4 (Prod.ext_iff.1 h6).2)
      (mul_right_cancel₀ hd (Prod.ext_iff.1 h6).1)
  · obtain ⟨v, hv⟩ := hD.2 w.2
    have h4 : ((v.1 / d * d, v.2) : ℝ × ℝ) = v := Prod.ext (div_mul_cancel₀ v.1 hd) rfl
    exact ⟨((w.1, v.2), v.1 / d), Prod.ext rfl ((congrArg D h4).trans hv)⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace Space N] {n : ℕ} {L : Knot.Link (𝓡 3) N n}
  {T : Knot.Tube L} {Z : Type} {J : N → Z}

/-- The collar of the torus of radius `5 / 4` round the circle `i`, in the manifold `Z`. -/
def torusCollar (T : Knot.Tube L) (J : N → Z) (i : Fin n) (p : (Circle × Circle) × ℝ) : Z :=
  J (T i (Complex.arg (p.1.1 : ℂ), collarRadius p.2 * p.1.2))

theorem torusCollar_exp (i : Fin n) (t : ℝ) (z : Circle) (s : ℝ) :
    torusCollar T J i ((Circle.exp t, z), s) = J (T i (t, collarRadius s * z)) :=
  congrArg J (T.apply_arg_exp i t _)

theorem level_collarRadius (i : Fin n) (t : ℝ) (z : Circle) (s : ℝ) :
    level T (T i (t, collarRadius s * z)) = collarRadius s ^ 2 - 1 := by
  have h1 := collarRadius_mem s
  rw [level_apply, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (by linarith [h1.1]),
    GaugeAnalysis.KnotExterior.profile_of_le]
  nlinarith [h1.1, h1.2]

theorem level_collarRadius_pos (i : Fin n) (t : ℝ) (z : Circle) (s : ℝ) :
    0 < level T (T i (t, collarRadius s * z)) := by
  rw [level_collarRadius]
  nlinarith [(collarRadius_mem s).1]

variable [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} [TopologicalSpace Z]
  [ChartedSpace Space Z] [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z}

/-- **The collars are smooth.** -/
theorem IsInserted.isLocalDiffeomorph_torusCollar (hJ : IsInserted T oN oZ J) (i : Fin n) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (torusCollar T J i) := by
  rintro ⟨⟨a, b⟩, s⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective a
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective b
  have h1 := ((Manifold.isLocalDiffeomorph_circleExp (n := ∞)).prodMap
    (Manifold.isLocalDiffeomorph_circleExp (n := ∞))).prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  refine Manifold.isLocalDiffeomorphAt_of_comp_right
    (j := Prod.map (Prod.map Circle.exp Circle.exp) id) (w := ((t, θ), s)) (h1 ((t, θ), s)) ?_
  have h2 (p : (ℝ × ℝ) × ℝ) : T i (p.1.1, Manifold.polar 1 (collarRadius p.2, p.1.2)) =
      T i (p.1.1, collarRadius p.2 * Circle.exp p.1.2) := by
    simp [Manifold.polar]
  have h3 := (((isLocalDiffeomorph_parameter ((t, θ), s)).comp _ _
    (T.isLocalDiffeomorphAt_self i _)).comp _ _ (hJ.isLocalDiffeomorphAt _ (by
      rw [comp_apply, h2]
      exact level_collarRadius_pos i t (Circle.exp θ) s)))
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
    ← chartedSpaceSelf_prod] at h3
  exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h3 (.of_forall fun p =>
    (congrArg J (h2 p)).trans (torusCollar_exp i p.1.1 (Circle.exp p.1.2) p.2).symm)

/-- **The collars are embedded and disjoint.** -/
theorem IsInserted.eq_of_torusCollar_eq (hJ : IsInserted T oN oZ J) {i j : Fin n}
    {p q : (Circle × Circle) × ℝ} (h : torusCollar T J i p = torusCollar T J j q) :
    i = j ∧ p = q := by
  obtain ⟨⟨a, b⟩, s⟩ := p
  obtain ⟨⟨a', b'⟩, s'⟩ := q
  obtain ⟨rfl, h1, k, hk⟩ := T.injective (hJ.injOn (level_collarRadius_pos i _ b s)
    (level_collarRadius_pos j _ b' s') h)
  have h2 := congrArg norm h1
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Complex.norm_of_nonneg (collarRadius_pos s).le, Complex.norm_of_nonneg (collarRadius_pos s').le]
    at h2
  obtain rfl := collarRadius_injective h2
  have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (collarRadius_pos s).ne') h1
  refine ⟨rfl, Prod.ext (Prod.ext ?_ (Subtype.ext h3)) rfl⟩
  rw [← Circle.exp_arg a, ← Circle.exp_arg a', Circle.exp_eq_exp]
  exact ⟨k, sub_eq_iff_eq_add'.1 hk⟩

/-- The part inside the tori is open. -/
theorem IsInserted.isOpen_inside [T2Space N] (hJ : IsInserted T oN oZ J) :
    IsOpen (J '' {y | 3 / 4 < level T y}) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy' : 0 < level T y := lt_trans (by norm_num) hy
  rw [← (hJ.isLocalDiffeomorphAt y hy').map_nhds_eq']
  exact image_mem_map
    ((isOpen_lt continuous_const (contMDiff_level T).continuous).mem_nhds hy)

variable [T2Space N] [CompactSpace N] [T2Space Z]

/-- The parts of the exterior at some distance from the link are closed. -/
theorem IsInserted.isClosed_image (hJ : IsInserted T oN oZ J) {a : ℝ} (ha : 0 < a) :
    IsClosed (J '' {y | a ≤ level T y}) :=
  (((isClosed_le continuous_const (contMDiff_level T).continuous).isCompact).image_of_continuousOn
    fun y hy => (hJ.isLocalDiffeomorphAt y
      (ha.trans_le hy)).contMDiffAt.continuousAt.continuousWithinAt).isClosed

/-- The closures of the collars lie in the exterior of the link. -/
theorem IsInserted.exists_of_mem_closure (hJ : IsInserted T oN oZ J) {i : Fin n} {z : Z}
    (hz : z ∈ closure (range (torusCollar T J i))) : ∃ y, 0 < level T y ∧ J y = z := by
  obtain ⟨y, hy, rfl⟩ := closure_minimal (by
    rintro _ ⟨⟨⟨a, b⟩, s⟩, rfl⟩
    refine mem_image_of_mem J ?_
    show 1 / 10 ≤ level T _
    rw [level_collarRadius]
    nlinarith [(collarRadius_mem s).1]) (hJ.isClosed_image (by norm_num)) hz
  exact ⟨y, lt_of_lt_of_le (by norm_num) hy, rfl⟩

end FurtherProofs.TightWeb
