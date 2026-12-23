/-
Charts of a disc, squeezed to charts of all of space.
-/
import Canon.Lemmas.Lasagna.Twist.Saddle.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Squeezed charts

A chart of the sphere about the closed unit disc of the plane, composed with a diffeomorphism of
space onto a flat neighbourhood of this disc, is a chart on all of space.  The unit circle is there
the circle of radius `3 / 5`, with the same directions and the same vertical.

## Main definitions and results

* `StatementNotions.squeeze`: the diffeomorphisms onto balls.
* `StatementNotions.exists_squeezedChart`: the chart on all of space.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Metric Filter Function
open Lasagna
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace StatementNotions

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

section Squeeze

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R κ : ℝ}

/-- The space squeezed into the ball of radius `R`, with the slope `R / κ` in the middle. -/
def squeeze (R κ : ℝ) (x : E) : E := R • OpenPartialHomeomorph.univUnitBall (κ⁻¹ • x)

theorem squeeze_apply (hκ : 0 < κ) (x : E) : squeeze R κ x = (R / √(κ ^ 2 + ‖x‖ ^ 2)) • x := by
  rw [squeeze, OpenPartialHomeomorph.univUnitBall_apply, smul_smul, smul_smul, norm_smul, norm_inv,
    Real.norm_of_nonneg hκ.le, mul_assoc, ← mul_inv, mul_comm _ κ, div_eq_mul_inv]
  congr 3
  rw [show κ ^ 2 + ‖x‖ ^ 2 = κ ^ 2 * (1 + (κ⁻¹ * ‖x‖) ^ 2) by field_simp,
    Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le]

theorem contDiff_squeeze (R κ : ℝ) : ContDiff ℝ ∞ (squeeze R κ : E → E) :=
  (OpenPartialHomeomorph.contDiff_univUnitBall.comp (contDiff_id.const_smul κ⁻¹)).const_smul R

theorem norm_squeeze_lt (hR : 0 < R) (κ : ℝ) (x : E) : ‖squeeze R κ x‖ < R := by
  have h := OpenPartialHomeomorph.univUnitBall.map_source (mem_univ (κ⁻¹ • x))
  rw [squeeze, norm_smul, Real.norm_of_nonneg hR.le]
  exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 h)

theorem injective_squeeze (hR : 0 < R) (hκ : 0 < κ) : Injective (squeeze R κ : E → E) :=
  fun _ _ h => smul_right_injective E (inv_ne_zero hκ.ne')
    (OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
      (smul_right_injective E hR.ne' h))

/-- The squeezed space is immersed. -/
theorem injective_fderiv_squeeze (hR : 0 < R) (hκ : 0 < κ) (x : E) :
    Injective (fderiv ℝ (squeeze R κ : E → E) x) := by
  set u : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univUnitBall with hu
  have hb : κ⁻¹ • x ∈ u.source := mem_univ _
  have h1 : HasFDerivAt (squeeze R κ : E → E) _ x :=
    ((contDiff_squeeze R κ).differentiable (by simp) x).hasFDerivAt
  have h2 : DifferentiableAt ℝ (fun y : E => κ • u.symm (R⁻¹ • y)) (squeeze R κ x) := by
    refine DifferentiableAt.const_smul (DifferentiableAt.comp _ ?_ (by fun_prop)) κ
    rw [squeeze, inv_smul_smul₀ hR.ne']
    exact ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
      (isOpen_ball.mem_nhds (u.map_source hb))).differentiableAt (by simp)
  have h3 : (fun y : E => κ • u.symm (R⁻¹ • y)) ∘ squeeze R κ = id := funext fun y => by
    rw [comp_apply, squeeze, inv_smul_smul₀ hR.ne', ← hu, u.left_inv (mem_univ _),
      smul_inv_smul₀ hκ.ne', id]
  have h4 := h2.hasFDerivAt.comp x h1
  rw [h3] at h4
  exact LeftInverse.injective (g := fderiv ℝ (fun y : E => κ • u.symm (R⁻¹ • y)) (squeeze R κ x))
    fun v => DFunLike.congr_fun (h4.unique (hasFDerivAt_id x)) v

/-- Directions orthogonal to the radius are scaled. -/
theorem fderiv_squeeze_of_inner (hκ : 0 < κ) {x v : E} (h : ⟪x, v⟫ = 0) :
    fderiv ℝ (squeeze R κ : E → E) x v = (R / √(κ ^ 2 + ‖x‖ ^ 2)) • v := by
  have hpos : ∀ y : E, 0 < κ ^ 2 + ‖y‖ ^ 2 := fun y => by positivity
  have hs : HasDerivAt (fun t : ℝ => R / √(κ ^ 2 + t)) _ (‖x‖ ^ 2) :=
    (((hasDerivAt_id (‖x‖ ^ 2)).const_add (κ ^ 2)).sqrt (hpos x).ne').inv
      (Real.sqrt_pos.2 (hpos x)).ne' |>.const_mul R
  have h1 : HasFDerivAt (fun y : E => (R / √(κ ^ 2 + ‖y‖ ^ 2)) • y) _ x :=
    ((hs.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).smul (hasFDerivAt_id x) :)
  rw [show (squeeze R κ : E → E) = fun y => (R / √(κ ^ 2 + ‖y‖ ^ 2)) • y from
    funext (squeeze_apply hκ), h1.fderiv]
  simp [h]

end Squeeze

/-- The tangent vectors of a chart composed with a map. -/
theorem tangentMap_comp_slice {q : Slice → S3} {Φ : Slice → Slice} {p : Slice}
    (hq : MDifferentiableAt 𝓘(ℝ, Slice) (𝓡 3) q (Φ p)) (hΦ : DifferentiableAt ℝ Φ p) (v : Slice) :
    tangentMap 𝓘(ℝ, Slice) (𝓡 3) (q ∘ Φ) (⟨p, v⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) =
      tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨Φ p, fderiv ℝ Φ p v⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) := by
  rw [tangentMap_comp_at _ hq hΦ.mdifferentiableAt]
  congr 1
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  simp only [tangentMap, mfderiv_eq_fderiv]
  rfl

/-- The differential of a level of the square of the norm. -/
theorem fderiv_normLevel (σ c : ℝ) (w u : ℂ) :
    fderiv ℝ (fun w : ℂ => σ * (‖w‖ ^ 2 - c)) w u = σ * (2 * ⟪w, u⟫) := by
  rw [(((hasStrictFDerivAt_norm_sq w).hasFDerivAt.sub_const c).const_mul σ).fderiv]
  show σ * (2 • ⟪w, u⟫) = _
  rw [nsmul_eq_mul, Nat.cast_ofNat]

/-- **The chart on all of space.**  A chart about the closed unit disc of the plane has a
restriction to a flat neighbourhood of the disc that is squeezed to a chart on all of space. -/
theorem exists_squeezedChart {q : Slice → S3} {V : Set Slice} (hV : IsOpen V)
    (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V) (hinj : InjOn q V)
    (himm : ∀ p ∈ V, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p))
    (hVd : ∀ w : ℂ, ‖w‖ ≤ 1 → ((w, 0) : Slice) ∈ V) :
    ∃ Q : Slice → S3, ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ Q ∧ Injective Q ∧
      (∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) Q p)) ∧ range Q ⊆ q '' V ∧
      (∀ w : ℂ, ‖w‖ = 1 → Q ((3 / 5 : ℝ) • w, 0) = q (w, 0)) ∧
      ∀ (K : SphereLink) (σ : ℝ), σ ≠ 0 → K.IsPlanarLevel q V (fun w => σ * (‖w‖ ^ 2 - 1)) →
        K.IsPlanarLevel Q univ fun w => σ * (‖w‖ ^ 2 - 9 / 25) := by
  -- a flat neighbourhood
  obtain ⟨u, v, hu, hv, hsu, hsv, huv⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1)
    (isCompact_singleton (x := (0 : ℝ))) hV (by
      rintro ⟨w, z⟩ ⟨hw, rfl⟩
      exact hVd w (mem_closedBall_zero_iff.1 hw))
  obtain ⟨δ, hδ, hδu⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hu hsu
  rw [thickening_closedBall hδ zero_le_one] at hδu
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (hsv rfl)
  set R := δ + 1 with hR
  have hR1 : 1 < R := by linarith
  have hR0 : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 - 1 := by nlinarith
  set κ := 3 / 5 * √(R ^ 2 - 1) with hκdef
  have hκ : 0 < κ := by positivity
  have hκ2 : κ ^ 2 = 9 / 25 * (R ^ 2 - 1) := by
    rw [hκdef, mul_pow, Real.sq_sqrt hR2.le]
    norm_num
  let Φ : Slice → Slice := fun s => (squeeze R κ s.1, squeeze ε ε s.2)
  have hΦV : ∀ s, Φ s ∈ V := fun s => huv ⟨hδu (mem_ball_zero_iff.2 (norm_squeeze_lt hR0 κ _)),
    hεv (mem_ball_zero_iff.2 (norm_squeeze_lt hε ε _))⟩
  have hΦ : ContDiff ℝ ∞ Φ := ((contDiff_squeeze R κ).comp contDiff_fst).prodMk
    ((contDiff_squeeze ε ε).comp contDiff_snd)
  have hΦd : ∀ s, DifferentiableAt ℝ Φ s := fun s => hΦ.differentiable (by simp) s
  have hΦf : ∀ s a : Slice, fderiv ℝ Φ s a =
      (fderiv ℝ (squeeze R κ) s.1 a.1, fderiv ℝ (squeeze ε ε) s.2 a.2) := fun s a => by
    have h1 := ((contDiff_squeeze R κ).differentiable (by simp) s.1).hasFDerivAt
    have h2 := ((contDiff_squeeze ε ε).differentiable (by simp) s.2).hasFDerivAt
    have h : HasFDerivAt Φ _ s := (h1.comp s hasFDerivAt_fst).prodMk (h2.comp s hasFDerivAt_snd)
    rw [h.fderiv]
    rfl
  have hqd : ∀ s, MDifferentiableAt 𝓘(ℝ, Slice) (𝓡 3) q (Φ s) := fun s =>
    (hq.contMDiffAt (hV.mem_nhds (hΦV s))).mdifferentiableAt (by simp)
  -- on the circle the squeezing is a homothety
  have hroot : ∀ {w : ℂ}, ‖w‖ ^ 2 = 9 / 25 → R / √(κ ^ 2 + ‖w‖ ^ 2) = 5 / 3 := fun {w} hw => by
    rw [hw, hκ2, show 9 / 25 * (R ^ 2 - 1) + 9 / 25 = (3 / 5 * R) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    field_simp
  have hΦc : ∀ {w : ℂ}, ‖w‖ ^ 2 = 9 / 25 → Φ (w, 0) = ((5 / 3 : ℝ) • w, 0) := fun {w} hw =>
    Prod.ext ((squeeze_apply hκ w).trans (by rw [hroot hw]))
      ((squeeze_apply hε 0).trans (smul_zero _))
  have hΦt : ∀ {w u : ℂ}, ‖w‖ ^ 2 = 9 / 25 → ⟪w, u⟫ = 0 → ∀ t : ℝ,
      fderiv ℝ Φ (w, 0) (u, t) = ((5 / 3 : ℝ) • u, t) := fun {w u} hw hu t => by
    rw [hΦf, fderiv_squeeze_of_inner hκ hu, fderiv_squeeze_of_inner hε (inner_zero_left t),
      hroot hw, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hε.le, div_self hε.ne',
      one_smul]
  have hscale : ∀ {w : ℂ}, ‖w‖ ^ 2 = 1 → ‖(3 / 5 : ℝ) • w‖ ^ 2 = 9 / 25 := fun {w} hw => by
    rw [norm_smul, mul_pow, hw]
    norm_num
  have hback : ∀ w : ℂ, (5 / 3 : ℝ) • (3 / 5 : ℝ) • w = w := fun w => by
    rw [smul_smul]
    norm_num
  have hin : ∀ (c : ℝ) (w u : ℂ), ⟪c • w, c • u⟫ = c ^ 2 * ⟪w, u⟫ := fun c w u => by
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  refine ⟨q ∘ Φ, fun s => (hq.contMDiffAt (hV.mem_nhds (hΦV s))).comp s hΦ.contMDiff.contMDiffAt,
    fun s t h => ?_, fun s => ?_, ?_, fun w hw => ?_, fun K σ hσ hK => ⟨fun s _ => ?_,
      fun v hv => ?_, fun v hv => ?_⟩⟩
  · have h' := hinj (hΦV s) (hΦV t) h
    exact Prod.ext (injective_squeeze hR0 hκ (congrArg Prod.fst h'))
      (injective_squeeze hε hε (congrArg Prod.snd h'))
  · rw [mfderiv_comp s (hqd s) (hΦd s).mdifferentiableAt, mfderiv_eq_fderiv]
    refine (himm _ (hΦV s)).comp fun a b h => ?_
    have h' := ((hΦf s a).symm.trans h).trans (hΦf s b)
    exact Prod.ext (injective_fderiv_squeeze hR0 hκ _ (congrArg Prod.fst h'))
      (injective_fderiv_squeeze hε hε _ (congrArg Prod.snd h'))
  · rintro _ ⟨s, rfl⟩
    exact mem_image_of_mem q (hΦV s)
  · rw [comp_apply, hΦc (hscale (by rw [hw, one_pow])), hback]
  · rw [comp_apply, hK.mem_carrier _ (hΦV s)]
    refine and_congr ⟨fun h => injective_squeeze hε hε (h.trans ?_), fun h => ?_⟩ ?_
    · rw [squeeze_apply hε, smul_zero]
    · show squeeze ε ε s.2 = 0
      rw [h, squeeze_apply hε, smul_zero]
    · have hp : 0 < κ ^ 2 + ‖s.1‖ ^ 2 := by positivity
      have hsq : ‖squeeze R κ s.1‖ ^ 2 = R ^ 2 * ‖s.1‖ ^ 2 / (κ ^ 2 + ‖s.1‖ ^ 2) := by
        rw [squeeze_apply hκ, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
          Real.sq_sqrt hp.le]
        ring
      show σ * (‖squeeze R κ s.1‖ ^ 2 - 1) = 0 ↔ _
      rw [mul_eq_zero, mul_eq_zero, or_iff_right hσ, or_iff_right hσ, hsq, sub_eq_zero, sub_eq_zero,
        div_eq_one_iff_eq hp.ne', hκ2]
      constructor <;> intro h
      · exact mul_left_cancel₀ hR2.ne' (by linear_combination h)
      · rw [h]
        ring
  · have hv' : v.proj ∈ q '' V := by
      obtain ⟨s, -, e⟩ := hv
      exact ⟨_, hΦV s, e⟩
    rw [hK.mem_tangents v hv']
    constructor
    · rintro ⟨w, u, -, h0, h1, h2, rfl⟩
      rw [fderiv_normLevel] at h1 h2
      have hw := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ)
      have hu := (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hσ)).resolve_left two_ne_zero
      refine ⟨(3 / 5 : ℝ) • w, (3 / 5 : ℝ) • u, mem_univ _, ?_, ?_, ?_, ?_⟩
      · rw [hscale hw, sub_self, mul_zero]
      · rw [fderiv_normLevel, hin, hu]
        ring
      · rw [fderiv_normLevel, mul_smul_comm, hin]
        linear_combination 9 / 25 * h2
      · rw [tangentMap_comp_slice (hqd _) (hΦd _), hΦt (hscale hw) (by rw [hin, hu, mul_zero]),
          hΦc (hscale hw), hback, hback]
    · rintro ⟨w, u, -, h0, h1, h2, rfl⟩
      rw [fderiv_normLevel] at h1 h2
      have hw := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ)
      have hu := (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hσ)).resolve_left two_ne_zero
      have hw' : ‖(5 / 3 : ℝ) • w‖ ^ 2 = 1 := by
        rw [norm_smul, mul_pow, hw]
        norm_num
      refine ⟨(5 / 3 : ℝ) • w, (5 / 3 : ℝ) • u, ?_, ?_, ?_, ?_, ?_⟩
      · have := hΦV (w, 0)
        rwa [hΦc hw] at this
      · rw [hw', sub_self, mul_zero]
      · rw [fderiv_normLevel, hin, hu]
        ring
      · rw [fderiv_normLevel, mul_smul_comm, hin]
        linear_combination 25 / 9 * h2
      · rw [tangentMap_comp_slice (hqd _) (hΦd _), hΦt hw hu, hΦc hw]
  · have hv' : v.proj ∈ q '' V := by
      obtain ⟨s, -, e⟩ := hv
      exact ⟨_, hΦV s, e⟩
    rw [hK.mem_framing v hv']
    constructor
    · rintro ⟨w, -, h0, rfl⟩
      have hw := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ)
      refine ⟨(3 / 5 : ℝ) • w, mem_univ _, by rw [hscale hw, sub_self, mul_zero], ?_⟩
      rw [tangentMap_comp_slice (hqd _) (hΦd _), hΦt (hscale hw) (inner_zero_right _),
        hΦc (hscale hw), hback, smul_zero]
    · rintro ⟨w, -, h0, rfl⟩
      have hw := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ)
      refine ⟨(5 / 3 : ℝ) • w, ?_, ?_, ?_⟩
      · have := hΦV (w, 0)
        rwa [hΦc hw] at this
      · rw [norm_smul, mul_pow, hw]
        norm_num
      · rw [tangentMap_comp_slice (hqd _) (hΦd _), hΦt hw (inner_zero_right _), hΦc hw, smul_zero]

end StatementNotions

end
