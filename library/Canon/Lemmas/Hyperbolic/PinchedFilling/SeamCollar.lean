/-
Collars of the seam between the core of a cusped hyperbolic manifold and a solid torus.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.Setup
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Collars of the seam of a filled cusp

Point-set tools for the parametrisations of the model of a Dehn filling through the seam along
which a solid torus is attached to the core.

* `Hyperbolic.PinchedFilling.isLocalHomeomorph_prodMap`: products of local homeomorphisms.
* `Hyperbolic.PinchedFilling.isOpenEmbedding_of_discrete`: a map on a product with a discrete
  space is an open embedding when its slices are open embeddings with disjoint ranges.
* `Hyperbolic.PinchedFilling.discCollar`: the collar `(s, u) ↦ e^{-s} u` of the boundary circle
  in the closed unit disc, an open embedding onto the punctured disc.
* `Hyperbolic.PinchedFilling.rayCollar`: the collar `s ↦ 1 + e^{-s}` of the level `2` in the
  ray `[1, ∞)`, an embedding onto `(1, 2]`.
* `Hyperbolic.PinchedFilling.seamCoord`, `seamRadius`, `seamPartialHomeomorph`: the coordinate
  across the seam of a tube, a homeomorphism of the interval `(0, R + log 2)` of radii onto the
  line which matches the two collars: `e^{-s} = r / R` inside the seam and
  `1 + e^{s} = 2 e^{R - r}` outside.
-/

open Metric Set Topology
open scoped NNReal

noncomputable section

namespace Hyperbolic

namespace PinchedFilling

/-- A product of two local homeomorphisms is a local homeomorphism. -/
theorem isLocalHomeomorph_prodMap {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {f : X → Y} {g : X' → Y'}
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) : IsLocalHomeomorph (Prod.map f g) := by
  intro p
  obtain ⟨e₁, h₁, rfl⟩ := hf p.1
  obtain ⟨e₂, h₂, rfl⟩ := hg p.2
  exact ⟨e₁.prod e₂, ⟨h₁, h₂⟩, rfl⟩

/-- A map on a product with a discrete space whose slices are open embeddings with pairwise
disjoint ranges is an open embedding. -/
theorem isOpenEmbedding_of_discrete {ι Y Z : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : ι × Y → Z}
    (hf : ∀ i, IsOpenEmbedding fun y => f (i, y))
    (hd : Pairwise (Function.onFun Disjoint fun i => range fun y => f (i, y))) :
    IsOpenEmbedding f := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun i => (hf i).continuous) ?_ ?_
  · rintro ⟨i, y⟩ ⟨j, y'⟩ h
    by_cases hij : i = j
    · subst hij
      rw [(hf i).injective h]
    · exact absurd h fun h => Set.disjoint_left.1 (hd hij) ⟨y, rfl⟩ ⟨y', h.symm⟩
  · intro U hU
    have : f '' U = ⋃ i, (fun y => f (i, y)) '' {y | (i, y) ∈ U} := by
      ext z
      simp only [mem_image, mem_iUnion, mem_ofPred_eq, Prod.exists]
    rw [this]
    exact isOpen_iUnion fun i => (hf i).isOpenMap _ (hU.preimage (Continuous.prodMk_right i))

/-- The collar of the boundary circle in the closed unit disc: the point `e^{-s} u` for `s ≥ 0`
and `u` on the unit circle. -/
def discCollar (p : ℝ≥0 × Circle) : closedBall (0 : ℂ) 1 :=
  ⟨(Real.exp (-(p.1 : ℝ)) : ℂ) * (p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 p.1.2)⟩

/-- The underlying complex number of a point of the collar of the disc. -/
theorem coe_discCollar (p : ℝ≥0 × Circle) :
    (discCollar p : ℂ) = (Real.exp (-(p.1 : ℝ)) : ℂ) * (p.2 : ℂ) :=
  rfl

/-- The absolute value of a point of the collar of the disc. -/
theorem norm_discCollar (p : ℝ≥0 × Circle) : ‖(discCollar p : ℂ)‖ = Real.exp (-(p.1 : ℝ)) := by
  rw [coe_discCollar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The collar of the disc starts at the boundary circle. -/
theorem discCollar_zero (u : Circle) : discCollar (0, u) = SolidTorusExtension.circleToDisc u := by
  apply Subtype.ext
  simp [coe_discCollar, SolidTorusExtension.circleToDisc]

/-- The collar of the disc as a homeomorphism onto the punctured closed disc. -/
def discCollarHomeomorph : ℝ≥0 × Circle ≃ₜ {ζ : closedBall (0 : ℂ) 1 // (ζ : ℂ) ≠ 0} where
  toFun p := ⟨discCollar p, by
    rw [coe_discCollar]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') p.2.coe_ne_zero⟩
  invFun ζ := (⟨-Real.log ‖(ζ.1 : ℂ)‖, neg_nonneg.2
      (Real.log_nonpos (norm_nonneg _) (mem_closedBall_zero_iff.1 ζ.1.2))⟩,
    SolidTorusExtension.toCircle ((ζ.1 : ℂ) / ‖(ζ.1 : ℂ)‖) (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 ζ.2)]))
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show -Real.log ‖(discCollar p : ℂ)‖ = p.1
      rw [norm_discCollar, Real.log_exp, neg_neg]
    · show (discCollar p : ℂ) / ‖(discCollar p : ℂ)‖ = p.2
      rw [norm_discCollar, coe_discCollar,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
  right_inv ζ := by
    refine Subtype.ext (Subtype.ext ?_)
    have h0 : ‖(ζ.1 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 ζ.2
    show ((Real.exp (-(-Real.log ‖(ζ.1 : ℂ)‖)) : ℝ) : ℂ) * ((ζ.1 : ℂ) / ‖(ζ.1 : ℂ)‖) = ζ.1
    rw [neg_neg, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) h0.symm),
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0)]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (NNReal.continuous_coe.comp continuous_fst).neg)).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    have hv : Continuous fun ζ : {ζ : closedBall (0 : ℂ) 1 // (ζ : ℂ) ≠ 0} => (ζ.1 : ℂ) :=
      continuous_subtype_val.comp continuous_subtype_val
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact (hv.norm.log fun ζ => norm_ne_zero_iff.2 ζ.2).neg
    · exact hv.div (Complex.continuous_ofReal.comp hv.norm)
        fun ζ => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ζ.2)

/-- The collar of the boundary circle of the closed unit disc is an open embedding. -/
theorem isOpenEmbedding_discCollar : IsOpenEmbedding discCollar := by
  have ho : IsOpen {ζ : closedBall (0 : ℂ) 1 | (ζ : ℂ) ≠ 0} :=
    isOpen_ne_fun continuous_subtype_val continuous_const
  exact ho.isOpenEmbedding_subtypeVal.comp discCollarHomeomorph.isOpenEmbedding

/-- The collar of the disc covers the punctured disc. -/
theorem range_discCollar : range discCollar = {ζ : closedBall (0 : ℂ) 1 | (ζ : ℂ) ≠ 0} := by
  ext ζ
  constructor
  · rintro ⟨p, rfl⟩
    exact (discCollarHomeomorph p).2
  · intro h
    exact ⟨discCollarHomeomorph.symm ⟨ζ, h⟩,
      congrArg Subtype.val (discCollarHomeomorph.apply_symm_apply ⟨ζ, h⟩)⟩

/-- The collar of the level `2` in the ray `[1, ∞)`: the height `1 + e^{-s}` for `s ≥ 0`. -/
def rayCollar (s : ℝ≥0) : Ici (1 : ℝ) :=
  ⟨1 + Real.exp (-(s : ℝ)), mem_Ici.2 (le_add_of_nonneg_right (Real.exp_pos _).le)⟩

/-- The height of a point of the collar of the ray. -/
theorem coe_rayCollar (s : ℝ≥0) : (rayCollar s : ℝ) = 1 + Real.exp (-(s : ℝ)) :=
  rfl

/-- The collar of the ray starts at height `2`. -/
theorem rayCollar_zero : rayCollar 0 = rayTwo := by
  apply Subtype.ext
  simp [coe_rayCollar, rayTwo]
  norm_num

/-- The heights of the collar of the ray lie in `(1, 2]`. -/
theorem rayCollar_mem (s : ℝ≥0) : 1 < (rayCollar s : ℝ) ∧ (rayCollar s : ℝ) ≤ 2 := by
  rw [coe_rayCollar]
  have h1 := Real.exp_pos (-(s : ℝ))
  have h2 : Real.exp (-(s : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 s.2)
  constructor <;> linarith

/-- Every height in `(1, 2]` is a height of the collar of the ray. -/
theorem exists_rayCollar_eq {t : Ici (1 : ℝ)} (h1 : 1 < (t : ℝ)) (h2 : (t : ℝ) ≤ 2) :
    ∃ s, rayCollar s = t := by
  refine ⟨⟨-Real.log ((t : ℝ) - 1), neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))⟩,
    Subtype.ext ?_⟩
  show 1 + Real.exp (-(-Real.log ((t : ℝ) - 1))) = t
  rw [neg_neg, Real.exp_log (by linarith)]
  ring

/-- The collar of the ray is an embedding. -/
theorem isEmbedding_rayCollar : IsEmbedding rayCollar := by
  have h1 : IsEmbedding Real.exp := by
    have : Real.exp = Subtype.val ∘ Real.expOrderIso := by
      funext x
      rfl
    rw [this]
    exact IsEmbedding.subtypeVal.comp Real.expOrderIso.toHomeomorph.isEmbedding
  have h2 : IsEmbedding fun s : ℝ≥0 => 1 + Real.exp (-(s : ℝ)) :=
    ((Homeomorph.addLeft (1 : ℝ)).isEmbedding.comp h1).comp
      ((Homeomorph.neg ℝ).isEmbedding.comp IsEmbedding.subtypeVal)
  exact IsEmbedding.of_comp (Continuous.subtype_mk h2.continuous _) continuous_subtype_val h2

/-- The coordinate across the seam of a tube of radius `R + log 2` whose seam is at radius `R`:
it is `log (R / r) ≥ 0` for `r ≤ R` and `log (2 e^{R - r} - 1) ≤ 0` for `r ≥ R`, a decreasing
bijection from `(0, R + log 2)` onto the line. -/
def seamCoord (R r : ℝ) : ℝ :=
  max (Real.log (R / r)) 0 + min (Real.log (2 * Real.exp (R - r) - 1)) 0

/-- The radius of the point with a given coordinate across the seam: `R e^{-s}` for `s ≥ 0` and
`R + log 2 - log (1 + e^s)` for `s ≤ 0`. -/
def seamRadius (R s : ℝ) : ℝ :=
  R * Real.exp (-max s 0) - Real.log ((1 + Real.exp (min s 0)) / 2)

variable {R : ℝ}

/-- The coordinate across the seam inside the seam. -/
theorem seamCoord_of_le {r : ℝ} (h0 : 0 < r) (h : r ≤ R) :
    seamCoord R r = Real.log (R / r) := by
  have h1 : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div h0).2 h)
  have h2 : 0 ≤ Real.log (2 * Real.exp (R - r) - 1) := by
    refine Real.log_nonneg ?_
    have : 1 ≤ Real.exp (R - r) := Real.one_le_exp (by linarith)
    linarith
  rw [seamCoord, max_eq_left h1, min_eq_right h2, add_zero]

/-- The coordinate across the seam outside the seam. -/
theorem seamCoord_of_ge (hR : 0 < R) {r : ℝ} (h : R ≤ r) :
    seamCoord R r = Real.log (2 * Real.exp (R - r) - 1) := by
  have h0 : 0 < r := lt_of_lt_of_le hR h
  have h1 : Real.log (R / r) ≤ 0 :=
    Real.log_nonpos (div_nonneg hR.le h0.le) ((div_le_one h0).2 h)
  have h2 : Real.log (2 * Real.exp (R - r) - 1) ≤ 0 := by
    have h3 : Real.exp (R - r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [← Real.log_abs]
    refine Real.log_nonpos (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [Real.exp_pos (R - r)]
  rw [seamCoord, max_eq_right h1, min_eq_left h2, zero_add]

/-- Inside the seam the coordinate is non-negative. -/
theorem seamCoord_nonneg {r : ℝ} (h0 : 0 < r) (h : r ≤ R) : 0 ≤ seamCoord R r := by
  rw [seamCoord_of_le h0 h]
  exact Real.log_nonneg ((one_le_div h0).2 h)

/-- Outside the seam the coordinate is non-positive. -/
theorem seamCoord_nonpos (hR : 0 < R) {r : ℝ} (h : R ≤ r) (h' : r < R + Real.log 2) :
    seamCoord R r ≤ 0 := by
  rw [seamCoord_of_ge hR h]
  have h3 : Real.exp (R - r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : Real.exp (-Real.log 2) < Real.exp (R - r) := Real.exp_lt_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log two_pos] at h4
  exact Real.log_nonpos (by linarith) (by linarith)

/-- The radius of a point lies in `(0, R + log 2)`. -/
theorem seamRadius_mem (hR : 0 < R) (s : ℝ) : seamRadius R s ∈ Ioo 0 (R + Real.log 2) := by
  have h1 : 0 < Real.exp (-max s 0) := Real.exp_pos _
  have h2 : Real.exp (-max s 0) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right _ _))
  have h3 : 0 < Real.exp (min s 0) := Real.exp_pos _
  have h4 : Real.exp (min s 0) ≤ 1 := Real.exp_le_one_iff.2 (min_le_right _ _)
  have h5 : Real.log ((1 + Real.exp (min s 0)) / 2) ≤ 0 :=
    Real.log_nonpos (by positivity) (by linarith)
  have h6 : -Real.log 2 < Real.log ((1 + Real.exp (min s 0)) / 2) := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (by positivity) (by linarith)
  rw [seamRadius]
  constructor
  · have := mul_pos hR h1
    linarith
  · have : R * Real.exp (-max s 0) ≤ R := by nlinarith
    linarith

/-- The radius of the point with coordinate `s ≥ 0`. -/
theorem seamRadius_of_nonneg {s : ℝ} (hs : 0 ≤ s) : seamRadius R s = R * Real.exp (-s) := by
  rw [seamRadius, max_eq_left hs, min_eq_right hs]
  norm_num

/-- The radius of the point with coordinate `s ≤ 0`. -/
theorem seamRadius_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    seamRadius R s = R - Real.log ((1 + Real.exp s) / 2) := by
  rw [seamRadius, max_eq_right hs, min_eq_left hs]
  norm_num

/-- The coordinate across the seam of the point of radius `seamRadius R s` is `s`. -/
theorem seamCoord_seamRadius (hR : 0 < R) (s : ℝ) : seamCoord R (seamRadius R s) = s := by
  rcases le_total 0 s with hs | hs
  · rw [seamRadius_of_nonneg hs]
    have h1 : 0 < Real.exp (-s) := Real.exp_pos _
    have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hs)
    rw [seamCoord_of_le (mul_pos hR h1) (by nlinarith), div_mul_cancel_left₀ hR.ne',
      Real.log_inv, Real.log_exp, neg_neg]
  · rw [seamRadius_of_nonpos hs]
    have h1 : 0 < Real.exp s := Real.exp_pos _
    have h2 : Real.exp s ≤ 1 := Real.exp_le_one_iff.2 hs
    have h5 : Real.log ((1 + Real.exp s) / 2) ≤ 0 :=
      Real.log_nonpos (by positivity) (by linarith)
    rw [seamCoord_of_ge hR (by linarith), sub_sub_cancel, Real.exp_log (by positivity)]
    have : 2 * ((1 + Real.exp s) / 2) - 1 = Real.exp s := by ring
    rw [this, Real.log_exp]

/-- The point with coordinate `seamCoord R r` across the seam has radius `r`. -/
theorem seamRadius_seamCoord (hR : 0 < R) {r : ℝ} (h0 : 0 < r) (h : r < R + Real.log 2) :
    seamRadius R (seamCoord R r) = r := by
  rcases le_total r R with hr | hr
  · rw [seamRadius_of_nonneg (seamCoord_nonneg h0 hr), seamCoord_of_le h0 hr,
      Real.exp_neg, Real.exp_log (div_pos hR h0), inv_div, mul_div_cancel₀ _ hR.ne']
  · rw [seamRadius_of_nonpos (seamCoord_nonpos hR hr h), seamCoord_of_ge hR hr]
    have h4 : Real.exp (-Real.log 2) < Real.exp (R - r) := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_neg, Real.exp_log two_pos] at h4
    rw [Real.exp_log (by linarith)]
    have : (1 + (2 * Real.exp (R - r) - 1)) / 2 = Real.exp (R - r) := by ring
    rw [this, Real.log_exp]
    ring

/-- The coordinate across the seam is continuous on `(0, R + log 2)`. -/
theorem continuousOn_seamCoord (hR : 0 < R) :
    ContinuousOn (seamCoord R) (Ioo 0 (R + Real.log 2)) := by
  unfold seamCoord
  refine ContinuousOn.add (ContinuousOn.sup ?_ continuousOn_const)
    (ContinuousOn.inf ?_ continuousOn_const)
  · exact ContinuousOn.log (continuousOn_const.div continuousOn_id fun r hr => hr.1.ne')
      fun r hr => (div_pos hR hr.1).ne'
  · refine ContinuousOn.log (by fun_prop) fun r hr => ?_
    have h4 : Real.exp (-Real.log 2) < Real.exp (R - r) := Real.exp_lt_exp.2 (by linarith [hr.2])
    rw [Real.exp_neg, Real.exp_log two_pos] at h4
    linarith

/-- The radius is a continuous function of the coordinate across the seam. -/
theorem continuous_seamRadius : Continuous (seamRadius R) := by
  unfold seamRadius
  refine Continuous.sub (by fun_prop) (Continuous.log (by fun_prop) fun s => ?_)
  have := Real.exp_pos (min s 0)
  positivity

/-- The coordinate across the seam, as a homeomorphism from the interval `(0, R + log 2)` of
radii onto the line. -/
def seamPartialHomeomorph (hR : 0 < R) : OpenPartialHomeomorph ℝ ℝ where
  toFun := seamCoord R
  invFun := seamRadius R
  source := Ioo 0 (R + Real.log 2)
  target := univ
  map_source' _ _ := mem_univ _
  map_target' s _ := seamRadius_mem hR s
  left_inv' _ hr := seamRadius_seamCoord hR hr.1 hr.2
  right_inv' s _ := seamCoord_seamRadius hR s
  open_source := isOpen_Ioo
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_seamCoord hR
  continuousOn_invFun := continuous_seamRadius.continuousOn

end PinchedFilling

end Hyperbolic
