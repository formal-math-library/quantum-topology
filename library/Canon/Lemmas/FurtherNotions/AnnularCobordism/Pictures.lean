/-
Surfaces of revolution in the thickened annulus.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Category
import Canon.Lemmas.FurtherNotions.AnnularCobordism.RoundCurve
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Surfaces of revolution

The points `r + t i` with `0 < r` form a half-plane, and the points `(z, t)` of `ℂ × ℝ` with
`z ≠ 0` revolve around it.  A picture from `n` to `m` points is a smooth curve in the half-plane,
with finitely many components, which is vertical near and below the level `0`, at the radii
`1, …, n`, and near and above the level `1`, at the radii `1, …, m`.  It revolves to a surface
from `n` concentric circles to `m` of them in the thickened annulus.

## Main definitions

* `FurtherNotions.AnnularCobordism.revolveHomeomorph`: off the axis a surface of revolution is the
  product of a circle and its picture.
* `FurtherNotions.AnnularCobordism.annulus`: the plane without the origin.
* `FurtherNotions.AnnularCobordism.roundCurve n`: the circles of radii `1, …, n`.
* `FurtherNotions.AnnularCobordism.Picture n m`: the pictures.
* `FurtherNotions.AnnularCobordism.Picture.surface`: the surface of revolution.

## Main results

* `FurtherNotions.AnnularCobordism.Picture.cls_eq_of_isotopy`: isotopic pictures give the same class.
* `FurtherNotions.AnnularCobordism.Picture.comp_eq_of_cut`: a picture that is vertical near a level is
  the composition of its parts.
-/

open Set TopologicalSpace Function Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- The plane without the origin, an open annulus. -/
def annulus : Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-! ### Revolving -/

/-- The point `r + t i` of the half-plane that revolves through the point `(z, t)`, where
`r = ‖z‖`. -/
def profile (q : ℂ × ℝ) : ℂ := ⟨‖q.1‖, q.2⟩

/-- The radius of a profile is the distance of the point from the axis. -/
@[simp] theorem profile_re (q : ℂ × ℝ) : (profile q).re = ‖q.1‖ := rfl

/-- The level of a profile is the level of the point. -/
@[simp] theorem profile_im (q : ℂ × ℝ) : (profile q).im = q.2 := rfl

/-- A profile is the distance from the axis plus the level times the imaginary unit. -/
theorem profile_eq (q : ℂ × ℝ) : profile q = (‖q.1‖ : ℂ) + q.2 * Complex.I := by
  apply Complex.ext <;> simp

/-- The profile depends continuously on the point. -/
theorem continuous_profile : Continuous profile := by
  have : profile = fun q : ℂ × ℝ => (‖q.1‖ : ℂ) + q.2 * Complex.I := funext profile_eq
  rw [this]
  fun_prop

/-- Off the axis the profile depends smoothly on the point. -/
theorem contDiffAt_profile {q : ℂ × ℝ} (hq : q.1 ≠ 0) : ContDiffAt ℝ ∞ profile q := by
  have : profile = fun q : ℂ × ℝ => (‖q.1‖ : ℂ) + q.2 * Complex.I := funext profile_eq
  rw [this]
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => ‖q.1‖) q := contDiffAt_fst.norm ℝ hq
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q h1).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp q contDiffAt_snd).mul contDiffAt_const)

/-- The surface of revolution of a subset of the half-plane. -/
def revolve (P : Set ℂ) : Set (ℂ × ℝ) := profile ⁻¹' P

/-- A point lies on a surface of revolution exactly if its profile lies in the subset of the
half-plane. -/
theorem mem_revolve {P : Set ℂ} {q : ℂ × ℝ} : q ∈ revolve P ↔ (⟨‖q.1‖, q.2⟩ : ℂ) ∈ P := Iff.rfl

/-- A smooth curve revolves to a smooth surface off the axis. -/
theorem isSurfaceAt_revolve {P : Set ℂ} {q : ℂ × ℝ} (hq : q.1 ≠ 0)
    (h : PlaneCurve.IsCurveAt P (profile q)) : IsSurfaceAt (revolve P) q := by
  obtain ⟨U, f, hU, hqU, hf, hdf, hP⟩ := h
  have hV : IsOpen ({q : ℂ × ℝ | q.1 ≠ 0} ∩ profile ⁻¹' U) :=
    (isOpen_ne_fun continuous_fst continuous_const).inter (hU.preimage continuous_profile)
  refine ⟨_, f ∘ profile, hV, ⟨hq, hqU⟩, fun x hx => ?_, fun x hx => ?_, fun h0 => hdf ?_⟩
  · exact ((hf.contDiffAt (hU.mem_nhds hx.2)).comp x (contDiffAt_profile hx.1)).contDiffWithinAt
  · have := Set.ext_iff.1 hP (profile x)
    simp only [mem_inter_iff, mem_ofPred_eq] at this
    have hx2 : profile x ∈ U := hx.2
    simpa [revolve, hx2] using this
  · -- the ray through the point is a section
    let σ : ℂ → ℂ × ℝ := fun p => (p.re • (‖q.1‖⁻¹ • q.1), p.im)
    have hn : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
    have hσq : σ (profile q) = q := by
      refine Prod.ext ?_ rfl
      show ‖q.1‖ • (‖q.1‖⁻¹ • q.1) = q.1
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hσ : ContDiff ℝ ∞ σ :=
      (Complex.reCLM.contDiff.smul contDiff_const).prodMk Complex.imCLM.contDiff
    have hsec : (fun p => f (profile (σ p))) =ᶠ[𝓝 (profile q)] f := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (0 : ℝ) < (profile q).re from norm_pos_iff.2 hq)] with p hp
      congr 1
      apply Complex.ext
      · show ‖p.re • (‖q.1‖⁻¹ • q.1)‖ = p.re
        rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn, mul_one,
          Real.norm_of_nonneg (le_of_lt hp)]
      · rfl
    rw [← hsec.fderiv_eq]
    have hd : DifferentiableAt ℝ (f ∘ profile) (σ (profile q)) := by
      rw [hσq]
      exact ((hf.contDiffAt (hU.mem_nhds hqU)).comp q (contDiffAt_profile hq)).differentiableAt
        (by simp)
    have := (hd.hasFDerivAt.comp (profile q)
      (hσ.differentiable (by simp) _).hasFDerivAt).fderiv
    rw [hσq, h0] at this
    exact this.trans (ContinuousLinearMap.zero_comp _)

/-- A surface of revolution of points of positive radius misses the axis. -/
theorem norm_ne_zero_of_mem_revolve {P : Set ℂ} (hP : ∀ p ∈ P, 0 < p.re) {q : ℂ × ℝ}
    (hq : q ∈ revolve P) : (‖q.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hP _ hq).ne'

/-- Off the axis a surface of revolution is the product of a circle and its picture. -/
def revolveHomeomorph {P : Set ℂ} (hP : ∀ p ∈ P, 0 < p.re) : revolve P ≃ₜ Circle × P :=
  have h : ∀ (u : Circle) (p : P), ‖(p.1.re : ℂ) * u‖ = p.1.re := fun u p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hP _ p.2).le]
  { toFun := fun q => (⟨q.1.1 / ‖q.1.1‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm]
      exact div_self (hP _ q.2).ne')⟩, ⟨profile q.1, q.2⟩)
    invFun := fun p => ⟨((p.2.1.re : ℂ) * p.1, p.2.1.im), by
      rw [mem_revolve, h]
      exact p.2.2⟩
    left_inv := fun q =>
      Subtype.ext (Prod.ext (mul_div_cancel₀ _ (norm_ne_zero_of_mem_revolve hP q.2)) rfl)
    right_inv := fun p => by
      refine Prod.ext (Circle.ext ?_) (Subtype.ext (Complex.ext (h _ _) rfl))
      show (p.2.1.re : ℂ) * p.1 / ‖(p.2.1.re : ℂ) * p.1‖ = p.1
      rw [h, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (hP _ p.2.2).ne')]
    continuous_toFun := by
      have h1 : Continuous fun q : revolve P => q.1.1 / (‖q.1.1‖ : ℂ) :=
        Continuous.div (by fun_prop) (by fun_prop) fun q => norm_ne_zero_of_mem_revolve hP q.2
      exact (h1.subtype_mk _).prodMk ((continuous_profile.comp continuous_subtype_val).subtype_mk _)
    continuous_invFun := by fun_prop }

/-- The map of space given by a map of the half-plane. -/
def revolveMap (f : ℂ → ℂ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (((f (profile q)).re / ‖q.1‖) • q.1, (f (profile q)).im)

/-- Off the axis the map of space covers the map of the half-plane. -/
theorem profile_revolveMap {f : ℂ → ℂ} {q : ℂ × ℝ} (hq : q.1 ≠ 0)
    (hf : 0 ≤ (f (profile q)).re) : profile (revolveMap f q) = f (profile q) := by
  apply Complex.ext
  · show ‖((f (profile q)).re / ‖q.1‖) • q.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hf (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hq)]
  · rfl

/-- A point of space stays fixed if its profile does. -/
theorem revolveMap_eq_self {f : ℂ → ℂ} {q : ℂ × ℝ} (hf : f (profile q) = profile q) :
    revolveMap f q = q := by
  refine Prod.ext ?_ ?_
  · show ((f (profile q)).re / ‖q.1‖) • q.1 = q.1
    rw [hf, profile_re]
    rcases eq_or_ne q.1 0 with h | h
    · rw [h, smul_zero]
    · rw [div_self (norm_ne_zero_iff.2 h), one_smul]
  · show (f (profile q)).im = q.2
    rw [hf, profile_im]

/-- The half-plane between the levels `0` and `1`. -/
def halfSlab : Set ℂ := {p | 0 < p.re ∧ 0 < p.im ∧ p.im < 1}

/-- A profile lies in the open half-slab exactly if its point lies in the slab over the annulus. -/
theorem profile_mem_halfSlab {q : ℂ × ℝ} : profile q ∈ halfSlab ↔ q ∈ slab annulus := by
  simp [halfSlab, slab, annulus]

/-- A smooth family of maps of the half-plane that are the identity outside a compact part of the
half-slab gives a smooth family of maps of space. -/
theorem contDiff_revolveMap {Θ : ℝ → ℂ → ℂ} (hΘ : ContDiff ℝ ∞ (uncurry Θ)) {K : Set ℂ}
    (hK : IsCompact K) (hKO : K ⊆ halfSlab) (hid : ∀ t, ∀ x ∉ K, Θ t x = x) :
    ContDiff ℝ ∞ (uncurry fun t => revolveMap (Θ t)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, q⟩
  by_cases hq : profile q ∈ K
  · have hq0 : q.1 ≠ 0 := norm_pos_iff.1 (hKO hq).1
    have h0 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => (p.1, profile p.2)) (t, q) :=
      contDiffAt_fst.prodMk (ContDiffAt.comp (g := profile) (t, q) (contDiffAt_profile hq0)
        contDiffAt_snd)
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => Θ p.1 (profile p.2)) (t, q) :=
      ContDiffAt.comp (g := uncurry Θ) (t, q) hΘ.contDiffAt h0
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => p.2.1) (t, q) :=
      contDiffAt_fst.comp (t, q) contDiffAt_snd
    refine ContDiffAt.prodMk (ContDiffAt.smul (ContDiffAt.div
      (Complex.reCLM.contDiff.contDiffAt.comp (t, q) h1) (h2.norm ℝ hq0)
        (norm_ne_zero_iff.2 hq0)) h2) (Complex.imCLM.contDiff.contDiffAt.comp (t, q) h1)
  · refine (contDiff_snd.contDiffAt (x := (t, q))).congr_of_eventuallyEq ?_
    have : IsOpen {p : ℝ × ℂ × ℝ | profile p.2 ∉ K} :=
      hK.isClosed.isOpen_compl.preimage (continuous_profile.comp continuous_snd)
    filter_upwards [this.mem_nhds hq] with p hp
    exact revolveMap_eq_self (hid p.1 _ hp)

/-- **Isotopies of the half-plane revolve.** -/
theorem isSupportedFamily_revolveMap {O : Set ℂ} (hO : O ⊆ halfSlab) {Θ : ℝ → ℂ → ℂ}
    (hΘ : IsSupportedFamily O Θ) :
    IsSupportedFamily (profile ⁻¹' O) fun t => revolveMap (Θ t) := by
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, K, hK, hKO, hid⟩ := hΘ
  have hid' : ∀ t, ∀ x ∉ K, Θ' t x = x := fun t x hx => by
    conv_lhs => rw [← hid t x hx]
    exact (h4 t x).1
  have hre : ∀ {f g : ℂ → ℂ}, (∀ x ∉ K, f x = x) → (∀ x ∉ K, g x = x) →
      (∀ x, f (g x) = x) → (∀ x, g (f x) = x) → ∀ q, revolveMap f (revolveMap g q) = q := by
    intro f g hf hg hfg hgf q
    by_cases hq : profile q ∈ K
    · have hq0 : q.1 ≠ 0 := norm_pos_iff.1 (hO (hKO hq)).1
      have hgK : g (profile q) ∈ K := by
        by_contra h
        have := hf _ h
        rw [hfg] at this
        exact h (this ▸ hq)
      have hg0 : 0 < (g (profile q)).re := (hO (hKO hgK)).1
      have hp := profile_revolveMap hq0 hg0.le
      refine Prod.ext ?_ ?_
      · show ((f (profile (revolveMap g q))).re / ‖(revolveMap g q).1‖) • (revolveMap g q).1 = q.1
        have hn : ‖(revolveMap g q).1‖ = (g (profile q)).re := congrArg Complex.re hp
        rw [hp, hfg, hn, profile_re]
        show (‖q.1‖ / (g (profile q)).re) • ((g (profile q)).re / ‖q.1‖) • q.1 = q.1
        rw [smul_smul, div_mul_div_cancel₀ hg0.ne', div_self (norm_ne_zero_iff.2 hq0), one_smul]
      · show (f (profile (revolveMap g q))).im = q.2
        rw [hp, hfg, profile_im]
    · rw [revolveMap_eq_self (hg _ hq), revolveMap_eq_self (hf _ hq)]
  refine ⟨contDiff_revolveMap h1 hK (hKO.trans hO) hid, fun q => revolveMap_eq_self (h2 _),
    ⟨fun t => revolveMap (Θ' t), contDiff_revolveMap h3 hK (hKO.trans hO) hid', fun t q =>
      ⟨hre (hid' t) (hid t) (fun x => (h4 t x).1) (fun x => (h4 t x).2) q,
        hre (hid t) (hid' t) (fun x => (h4 t x).2) (fun x => (h4 t x).1) q⟩⟩,
    profile ⁻¹' K, ?_, preimage_mono hKO, fun t q hq => revolveMap_eq_self (hid t _ hq)⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ((isCompact_closedBall 0 R).prod (isCompact_Icc (a := 0) (b := 1))).of_isClosed_subset
      (hK.isClosed.preimage continuous_profile) fun q hq => ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    have := (Complex.abs_re_le_norm (profile q)).trans (hR _ hq)
    rwa [profile_re, abs_of_nonneg (norm_nonneg _)] at this
  · exact ⟨(hO (hKO hq)).2.1.le, (hO (hKO hq)).2.2.le⟩

/-- The map of space carries surfaces of revolution to surfaces of revolution. -/
theorem image_revolve {O : Set ℂ} (hO : O ⊆ halfSlab) {Θ : ℝ → ℂ → ℂ}
    (hΘ : IsSupportedFamily O Θ) (t : ℝ) (P : Set ℂ) :
    revolveMap (Θ t) '' revolve P = revolve (Θ t '' P) := by
  have hb := (isSupportedFamily_revolveMap hO hΘ).bijective t
  have hcov : ∀ q, profile (revolveMap (Θ t) q) = Θ t (profile q) := fun q => by
    by_cases hq : profile q ∈ O
    · have hq' : Θ t (profile q) ∈ halfSlab := hO ((hΘ.mem_iff t _).2 hq)
      exact profile_revolveMap (norm_pos_iff.1 (hO hq).1) hq'.1.le
    · rw [revolveMap_eq_self (hΘ.eq_of_notMem t hq), hΘ.eq_of_notMem t hq]
  ext q
  obtain ⟨x, rfl⟩ := hb.2 q
  rw [hb.1.mem_set_image]
  show x ∈ revolve P ↔ profile (revolveMap (Θ t) x) ∈ Θ t '' P
  rw [hcov, (hΘ.bijective t).1.mem_set_image]
  rfl

/-! ### Round curves -/

/-- The distinct circles of integral radius have distance one. -/
theorem isCurveAt_circles {n : ℕ} {p : ℂ} (hp : p ∈ circles n) :
    PlaneCurve.IsCurveAt (circles n) p := by
  obtain ⟨i, hi, hpi⟩ := hp
  have hi0 : (0 : ℝ) < i + 1 := by positivity
  have hp0 : p ≠ 0 := norm_pos_iff.1 (hpi ▸ hi0)
  refine ⟨{z | |‖z‖ - (i + 1)| < 1}, fun z => ‖z‖ ^ 2 - (i + 1) ^ 2,
    isOpen_lt (by fun_prop) continuous_const, by simp [hpi],
    ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn, fun h0 => ?_, ?_⟩
  · have h1 : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2 - (i + 1 : ℝ) ^ 2) (2 • innerSL ℝ p) p :=
      (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const _
    rw [h1.fderiv] at h0
    have h2 := DFunLike.congr_fun h0 p
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      zero_apply, hpi, nsmul_eq_mul, Nat.cast_ofNat] at h2
    exact (by positivity : (0 : ℝ) < 2 * (i + 1) ^ 2).ne' h2
  · ext z
    simp only [mem_inter_iff, mem_ofPred_eq, circles, and_congr_left_iff]
    intro hz
    constructor
    · rintro ⟨j, hj, hzj⟩
      rw [hzj, abs_lt] at hz
      have h1 : (j : ℝ) < i + 1 := by linarith
      have h2 : (i : ℝ) < j + 1 := by linarith
      have : j = i := by
        have h1 : j < i + 1 := by exact_mod_cast h1
        have h2 : i < j + 1 := by exact_mod_cast h2
        omega
      rw [hzj, this, sub_self]
    · intro h
      refine ⟨i, hi, ?_⟩
      exact (sq_eq_sq₀ (norm_nonneg z) hi0.le).1 (sub_eq_zero.1 h)

/-- The concentric circles of radii `1, …, n`. -/
def roundCurve (n : ℕ) : Curve annulus where
  carrier := circles n
  isCompact := by
    have : circles n = ⋃ i ∈ Finset.range n, Metric.sphere (0 : ℂ) (i + 1) := by
      ext z
      simp [circles]
    rw [this]
    exact (Finset.range n).isCompact_biUnion fun i _ => isCompact_sphere _ _
  subset z hz := by
    obtain ⟨i, -, hi⟩ := hz
    exact norm_pos_iff.1 (hi ▸ by positivity)
  isCurveAt _ hp := isCurveAt_circles hp

/-! ### Pictures -/

/-- A smooth curve in the half-plane of the points `r + t i` with `0 < r`, which is vertical near
and below the level `0`, at the radii `1, …, n`, and near and above the level `1`, at the radii
`1, …, m`. -/
@[ext]
structure Picture (n m : ℕ) where
  /-- The points of the curve. -/
  carrier : Set ℂ
  isClosed : IsClosed carrier
  isCurveAt : ∀ p ∈ carrier, PlaneCurve.IsCurveAt carrier p
  exists_bound : ∃ a b : ℝ, 0 < a ∧ ∀ p ∈ carrier, a ≤ p.re ∧ p.re ≤ b
  exists_collar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℂ,
    (p.im < ε → (p ∈ carrier ↔ ∃ i < n, p.re = i + 1)) ∧
      (1 - ε < p.im → (p ∈ carrier ↔ ∃ i < m, p.re = i + 1))

namespace Picture

variable {n m l : ℕ} {k : Type*} [CommRing k]

/-- The surface of revolution of a picture, without dots. -/
def surface (α : Picture n m) : DottedSurface (roundCurve n) (roundCurve m) where
  carrier := revolve α.carrier
  dots := ∅
  isClosed := α.isClosed.preimage continuous_profile
  isSurfaceAt q hq := by
    obtain ⟨a, b, ha, hab⟩ := α.exists_bound
    exact isSurfaceAt_revolve (norm_pos_iff.1 (ha.trans_le (hab _ hq).1)) (α.isCurveAt _ hq)
  exists_isCompact := by
    obtain ⟨a, b, ha, hab⟩ := α.exists_bound
    refine ⟨Metric.closedBall 0 b ∩ {z | a ≤ ‖z‖}, (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm), fun z hz => norm_pos_iff.1 (ha.trans_le hz.2),
      fun q hq => ⟨⟨?_, (hab _ hq).1⟩, mem_univ _⟩⟩
    rw [mem_closedBall_zero_iff]
    exact (hab _ hq).2
  exists_collar := by
    obtain ⟨ε, hε, h⟩ := α.exists_collar
    exact ⟨ε, hε, fun z t => h (profile (z, t))⟩
  finite_dots := finite_empty
  dots_subset := empty_subset _

/-- **Isotopic pictures give the same class.** -/
theorem cls_eq_of_isotopy {α β : Picture n m} {Θ : ℝ → ℂ → ℂ} (hΘ : IsSupportedFamily halfSlab Θ)
    (h : Θ 1 '' α.carrier = β.carrier) : cls k α.surface = cls k β.surface := by
  have h1 := linearCombination_cls_eq_zero (k := k) (.isotopy α.surface β.surface _
    ((isSupportedFamily_revolveMap subset_rfl hΘ).mono fun q => profile_mem_halfSlab.1)
    ((image_revolve subset_rfl hΘ 1 α.carrier).trans (by rw [h]; rfl)) (image_empty _))
  rwa [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
    one_smul, sub_eq_zero] at h1

/-- **Cutting a picture.**  If the picture is vertical near the level `c`, at the radii
`1, …, m`, then its surface is the composition of the surfaces of the parts below and above. -/
theorem comp_eq_of_cut {α : Picture n l} {β : Picture n m} {γ : Picture m l} {c δ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ)
    (hβ : ∀ p : ℂ, p.im < c + δ → (p ∈ β.carrier ↔ p ∈ α.carrier))
    (hβ' : ∀ p : ℂ, c - δ < p.im → (p ∈ β.carrier ↔ ∃ i < m, p.re = i + 1))
    (hγ : ∀ p : ℂ, c - δ < p.im → (p ∈ γ.carrier ↔ p ∈ α.carrier))
    (hγ' : ∀ p : ℂ, p.im < c + δ → (p ∈ γ.carrier ↔ ∃ i < m, p.re = i + 1)) :
    comp _ _ _ (cls k β.surface) (cls k γ.surface) = cls k α.surface := by
  rw [comp_cls]
  exact cls_stack_eq hc0 hc1 hδ (fun z t => hβ (profile (z, t))) (fun z t => hβ' (profile (z, t)))
    (fun z t => hγ (profile (z, t))) (fun z t => hγ' (profile (z, t))) (by simp [surface])
    (by simp [surface]) (by simp [surface])

/-- A strand that turns: at the level `t` it has the radii `c t ± √(v t)`. -/
def turn (c v : ℝ → ℝ) : Set ℂ := {p | (p.re - c p.im) ^ 2 = v p.im}

end Picture

end FurtherNotions.AnnularCobordism
