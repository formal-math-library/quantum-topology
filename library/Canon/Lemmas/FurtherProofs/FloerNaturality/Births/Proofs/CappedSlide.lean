/-
A handleslide over a circle is an isotopy of the surface cut along the circle and capped.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves
import Canon.Lemmas.FloerAnalysis.MOV.PlanePants
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HomotopicCircles

/-!
# Handleslides on the capped surface

Let one boundary circle of a pair of pants be the circle of a cut. On the capped surface the pair of
pants lies in an annulus, so that the other two boundary circles are carried to each other by a
diffeomorphism that is isotopic to the identity and fixes what is off the pair of pants.

Route: the pair of pants is the disc of radius `3` with two holes; with one rim filled by a foot of
the cut, round circles of the plane lead from one of the other rims to the last one.

## Main results

* `FurtherProofs.FloerNaturality.Cut.isPreconnected_compl_image`: circles that do not separate.
* `FurtherProofs.FloerNaturality.Cut.exists_isTrivial_of_pants`: handleslides as isotopies.
-/

noncomputable section

open Set Function Topology Metric Filter Canon FloerAnalysis
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality

/-- The centres of the three rims of the pair of pants. -/
private def rimCentre : Fin 3 → ℂ := ![0, 0, 1]

/-- The radii of the three rims. -/
private def rimRadius : Fin 3 → ℝ := ![3, 1 / 4, 1 / 4]

/-- The depth of a point inside a rim of the pair of pants. -/
private def depth (k : Fin 3) (z : ℂ) : ℝ :=
  ![-1, 1, 1] k * (‖z - rimCentre k‖ - rimRadius k)

/-- The depth is continuous. -/
private theorem continuous_depth (k : Fin 3) : Continuous (depth k) := by
  unfold depth
  fun_prop

/-- The pair of pants is where no depth is negative. -/
private theorem mem_pants {z : ℂ} : z ∈ Manifold3.discWithHoles 2 ↔ ∀ k, 0 ≤ depth k z := by
  rw [mem_discWithHoles_two]
  simp [Fin.forall_fin_succ, depth, rimCentre, rimRadius]

/-- The depth vanishes on the rim. -/
private theorem depth_eq_zero {k : Fin 3} {z : ℂ} :
    depth k z = 0 ↔ z ∈ sphere (rimCentre k) (rimRadius k) := by
  rw [mem_sphere_iff_norm]
  fin_cases k <;> simp [depth, sub_eq_zero, eq_comm (a := rimRadius 0)]

/-- A circle run once. -/
private theorem range_round (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (range fun u : Circle => c + r * u) = sphere c r := by
  ext z
  rw [mem_sphere_iff_norm]
  constructor
  · rintro ⟨u, rfl⟩
    simp [abs_of_pos hr, Circle.norm_coe]
  · intro h
    refine ⟨⟨(z - c) / r, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_div, h]
      simp [abs_of_pos hr, hr.ne']
    · have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      show c + r * ((z - c) / r) = z
      field_simp
      ring

/-- A circle run once is run injectively. -/
private theorem injective_round (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Injective fun u : Circle => c + r * u := fun u v h =>
  Circle.ext (mul_left_cancel₀ (by exact_mod_cast hr.ne') (add_left_cancel h))

variable {Y : Type*} [TopologicalSpace Y] {R : ℂ → Y} {y : Y}

/-- The pair of pants with one rim filled. -/
private def filled (k : Fin 3) : Set ℂ := {z | ∀ l ≠ k, 0 ≤ depth l z}

/-- One rim. -/
private def rim (k : Fin 3) : Set ℂ := sphere (rimCentre k) (rimRadius k)

/-- The images of two rims are homotopic in the image of the filled pair of pants. -/
private def RimHomotopic (R : ℂ → Y) (k p q : Fin 3) : Prop :=
  ∃ H : I × Circle → Y, Continuous H ∧ (Injective fun u => H (0, u)) ∧
    (Injective fun u => H (1, u)) ∧ (range fun u => H (0, u)) = R '' rim p ∧
    (range fun u => H (1, u)) = R '' rim q ∧ ∀ x, H x ∈ R '' filled k

/-- Homotopies of rims can be reversed. -/
private theorem RimHomotopic.symm {k p q : Fin 3} (h : RimHomotopic R k p q) :
    RimHomotopic R k q p := by
  obtain ⟨H, hH, h0, h1, hr0, hr1, hm⟩ := h
  exact ⟨fun x => H (σ x.1, x.2), hH.comp (by fun_prop), by simpa using h1, by simpa using h0,
    by simpa using hr1, by simpa using hr0, fun x => hm _⟩

/-- The radii are positive. -/
private theorem rimRadius_pos (k : Fin 3) : 0 < rimRadius k := by
  fin_cases k <;> norm_num [rimRadius]

/-- A family of loops of the filled pair of pants from one rim to another. -/
private theorem rimHomotopic_of_family {k p q : Fin 3} (hR : ContinuousOn R (filled k))
    (hp : InjOn R (rim p)) (hq : InjOn R (rim q)) {e : I × Circle → ℂ} (he : Continuous e)
    (hm : ∀ x, e x ∈ filled k) (h0 : ∀ u : Circle, e (0, u) = rimCentre p + rimRadius p * u)
    (h1 : ∀ u : Circle, e (1, u) = rimCentre q + rimRadius q * u) : RimHomotopic R k p q := by
  have key : ∀ (l : Fin 3) (r : I), InjOn R (rim l) →
      (∀ u : Circle, e (r, u) = rimCentre l + rimRadius l * u) →
      (Injective fun u => R (e (r, u))) ∧ (range fun u => R (e (r, u))) = R '' rim l := by
    intro l r hl h
    have hr := range_round (rimCentre l) (rimRadius_pos l)
    refine ⟨fun u v huv => injective_round (rimCentre l) (rimRadius_pos l) (hl ?_ ?_ ?_), ?_⟩
    · exact hr.subset (mem_range_self u)
    · exact hr.subset (mem_range_self v)
    · simpa only [h] using huv
    · rw [rim, ← hr, ← range_comp]
      exact congrArg range (funext fun u => congrArg R (h u))
  exact ⟨fun x => R (e x), hR.comp_continuous he hm, (key p 0 hp h0).1, (key q 1 hq h1).1,
    (key p 0 hp h0).2, (key q 1 hq h1).2, fun x => mem_image_of_mem _ (hm x)⟩

/-- The pair of pants with the first inner rim filled. -/
private theorem mem_filled_one {z : ℂ} (h : ‖z‖ ≤ 3) (h' : 1 / 4 ≤ ‖z - 1‖) : z ∈ filled 1 := by
  intro l hl
  fin_cases l
  · simpa [depth, rimCentre, rimRadius] using h
  · exact absurd rfl hl
  · simpa [depth, rimCentre, rimRadius] using h'

/-- The pair of pants with the second inner rim filled. -/
private theorem mem_filled_two {z : ℂ} (h : ‖z‖ ≤ 3) (h' : 1 / 4 ≤ ‖z‖) : z ∈ filled 2 := by
  intro l hl
  fin_cases l
  · simpa [depth, rimCentre, rimRadius] using h
  · simpa [depth, rimCentre, rimRadius] using h'
  · exact absurd rfl hl

/-- The pair of pants with the outer rim filled. -/
private theorem mem_filled_zero {z : ℂ} (h : 1 / 4 ≤ ‖z‖) (h' : 1 / 4 ≤ ‖z - 1‖) :
    z ∈ filled 0 := by
  intro l hl
  fin_cases l
  · exact absurd rfl hl
  · simpa [depth, rimCentre, rimRadius] using h
  · simpa [depth, rimCentre, rimRadius] using h'

/-- The first inner rim is filled. -/
private theorem rimHomotopic_one (hR : ContinuousOn R (filled 1)) (hp : InjOn R (rim 2))
    (hq : InjOn R (rim 0)) : RimHomotopic R 1 2 0 := by
  refine rimHomotopic_of_family hR hp hq
    (e := fun x => ((1 - (x.1 : ℝ) : ℝ) : ℂ) + (((1 - (x.1 : ℝ)) / 4 + 3 * x.1 : ℝ) : ℂ) * x.2)
    (by fun_prop) (fun x => ?_) (fun u => by simp [rimCentre, rimRadius])
    (fun u => by simp [rimCentre, rimRadius])
  obtain ⟨⟨t, h0, h1⟩, u⟩ := x
  refine mem_filled_one ((norm_add_le _ _).trans ?_) ?_
  · rw [norm_mul, Circle.norm_coe, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by simpa using h1),
      abs_of_nonneg (by dsimp only; linarith)]
    dsimp only
    linarith
  · have h := norm_sub_norm_le ((((1 - t) / 4 + 3 * t : ℝ) : ℂ) * u) (t : ℂ)
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (by linarith)] at h
    have e : (((1 - t : ℝ) : ℂ) + (((1 - t) / 4 + 3 * t : ℝ) : ℂ) * u) - 1 =
        (((1 - t) / 4 + 3 * t : ℝ) : ℂ) * u - (t : ℂ) := by push_cast; ring
    rw [e]
    linarith

/-- The second inner rim is filled. -/
private theorem rimHomotopic_two (hR : ContinuousOn R (filled 2)) (hp : InjOn R (rim 1))
    (hq : InjOn R (rim 0)) : RimHomotopic R 2 1 0 := by
  refine rimHomotopic_of_family hR hp hq
    (e := fun x => (((1 - (x.1 : ℝ)) / 4 + 3 * x.1 : ℝ) : ℂ) * x.2)
    (by fun_prop) (fun x => ?_) (fun u => by simp [rimCentre, rimRadius])
    (fun u => by simp [rimCentre, rimRadius])
  obtain ⟨⟨t, h0, h1⟩, u⟩ := x
  have e : ‖(((1 - t) / 4 + 3 * t : ℝ) : ℂ) * u‖ = (1 - t) / 4 + 3 * t := by
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), mul_one]
  exact mem_filled_two (by rw [e]; linarith) (by rw [e]; linarith)

/-- The outer rim is filled by one point: the loops pass through it. -/
private theorem rimHomotopic_zero (hR : ContinuousOn R (filled 0)) (hy : ∀ z, 3 ≤ ‖z‖ → R z = y)
    (hp : InjOn R (rim 1)) (hq : InjOn R (rim 2)) : RimHomotopic R 0 1 2 := by
  -- the circles in the coordinate `v = z / (1 - z)`
  set v : I × Circle → ℂ := fun x =>
    ((((1 - (x.1 : ℝ)) / 15 - x.1 : ℝ) : ℂ) +
      ((4 * (1 - (x.1 : ℝ)) / 15 + 4 * x.1 : ℝ) : ℂ) * x.2)
  have hv : Continuous v := by fun_prop
  have hv1 : ∀ x, ‖1 + v x‖ ≤ 4 := by
    rintro ⟨⟨t, h0, h1⟩, u⟩
    have e : 1 + v (⟨t, h0, h1⟩, u) = ((16 / 15 * (1 - t) : ℝ) : ℂ) +
        ((4 * (1 - t) / 15 + 4 * t : ℝ) : ℂ) * u := by
      simp only [v]
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have hv0 : ∀ x, ‖1 + v x‖ ≤ 4 * ‖v x‖ := by
    rintro ⟨⟨t, h0, h1⟩, u⟩
    set w : ℂ := ((4 * (1 - t) / 15 + 4 * t : ℝ) : ℂ) * u - ((16 / 15 * t : ℝ) : ℂ) with hw
    have e : v (⟨t, h0, h1⟩, u) = w + ((1 / 15 : ℝ) : ℂ) := by
      simp only [v, hw]
      push_cast
      ring
    have hn : (4 / 15 : ℝ) ≤ ‖w‖ := by
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [norm_mul, Circle.norm_coe, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    have hn2 : (4 / 15 : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hn 2
    rw [e, ← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at hn2 ⊢
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im]
    nlinarith
  have hv00 : ∀ x, v x ≠ 0 := fun x h => by
    have := hv0 x
    rw [h] at this
    norm_num at this
  set R' : ℂ → Y := fun w => if 1 + w = 0 then y else R (w / (1 + w))
  have hmem : ∀ x, 1 + v x ≠ 0 → v x / (1 + v x) ∈ filled 0 := fun x hx => by
    have hp' := norm_pos_iff.2 hx
    refine mem_filled_zero ?_ ?_
    · rw [norm_div, le_div_iff₀ hp']
      linarith [hv0 x]
    · rw [show v x / (1 + v x) - 1 = -1 / (1 + v x) by field_simp; ring, norm_div, norm_neg,
        norm_one, div_le_div_iff₀ (by norm_num) hp']
      linarith [hv1 x]
  have hfar : ∀ w : ℂ, ‖1 + w‖ < 1 / 4 → R' w = y := fun w hw => by
    by_cases h : 1 + w = 0
    · exact if_pos h
    · have h3 : 3 / 4 < ‖w‖ := by
        have := norm_sub_norm_le (1 + w) 1
        have h' := norm_sub_norm_le (1 : ℂ) (1 + w)
        rw [norm_one, show (1 : ℂ) - (1 + w) = -w by ring, norm_neg] at h'
        linarith
      rw [show R' w = R (w / (1 + w)) from if_neg h, hy]
      rw [norm_div, le_div_iff₀ (norm_pos_iff.2 h)]
      linarith
  have hcont : Continuous fun x => R' (v x) := continuous_iff_continuousAt.2 fun x => by
    by_cases h : 1 + v x = 0
    · refine (continuousAt_const (y := y)).congr ?_
      have h' : ∀ᶠ x' in 𝓝 x, ‖1 + v x'‖ < 1 / 4 :=
        (continuous_const.add hv).norm.continuousAt.eventually_lt continuousAt_const
          (by simp [h])
      exact h'.mono fun x' hx' => (hfar _ hx').symm
    · have h' : ∀ᶠ x' in 𝓝 x, 1 + v x' ≠ 0 := (continuous_const.add hv).continuousAt.eventually_ne h
      refine ContinuousAt.congr (f := fun x' => R (v x' / (1 + v x'))) ?_
        (h'.mono fun x' hx' => (if_neg hx').symm)
      exact (hR _ (hmem x h)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hv.continuousAt.div (continuous_const.add hv).continuousAt h, h'.mono fun x' => hmem x'⟩)
  -- the two ends
  have key : ∀ (r : I) (c : ℂ) (ρ : ℝ) (l : Fin 3), 0 < ρ → (∀ u : Circle, v (r, u) = c + ρ * u) →
      (∀ w ∈ sphere c ρ, 1 + w ≠ 0) → (fun w => w / (1 + w)) '' sphere c ρ = rim l →
      InjOn R (rim l) → (Injective fun u => R' (v (r, u))) ∧
        (range fun u => R' (v (r, u))) = R '' rim l := by
    intro r c ρ l hρ h hne him hl
    have hr := range_round c hρ
    have hR' : ∀ u : Circle, R' (v (r, u)) = R ((c + ρ * u) / (1 + (c + ρ * u))) := fun u => by
      rw [h]
      exact if_neg (hne _ (hr.subset (mem_range_self u)))
    refine ⟨fun u u' huu => injective_round c hρ ?_, ?_⟩
    · have hu := hr.subset (mem_range_self u)
      have hu' := hr.subset (mem_range_self u')
      have h1 : (c + ρ * u) / (1 + (c + ρ * u)) = (c + ρ * u') / (1 + (c + ρ * u')) :=
        hl (him.subset (mem_image_of_mem _ hu)) (him.subset (mem_image_of_mem _ hu'))
          ((hR' u).symm.trans (huu.trans (hR' u')))
      rw [div_eq_div_iff (hne _ hu) (hne _ hu')] at h1
      show c + ρ * u = c + ρ * u'
      linear_combination h1
    · rw [← him, ← hr, ← range_comp, ← range_comp]
      exact congrArg range (funext hR')
  have hsub : ∀ z : ℂ, z ≠ 1 → 1 + z / (1 - z) = 1 / (1 - z) ∧
      z / (1 - z) / (1 + z / (1 - z)) = z := fun z hz => by
    have h1 : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
    have h2 : 1 + z / (1 - z) = 1 / (1 - z) := by field_simp; ring
    exact ⟨h2, by rw [h2]; field_simp⟩
  have hround : ∀ w : ℂ, w ∈ sphere (1 / 15 : ℂ) (4 / 15) ↔ ‖1 + w‖ = 4 * ‖w‖ := fun w => by
    rw [mem_sphere_iff_norm, ← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero,
      ← pow_left_inj₀ (norm_nonneg (1 + w)) (by positivity) two_ne_zero, mul_pow,
      Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply, Complex.normSq_apply,
      show (1 / 15 : ℂ) = ((1 / 15 : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    constructor <;> intro h <;> linarith
  have hne0 : ∀ w ∈ sphere (1 / 15 : ℂ) (4 / 15), 1 + w ≠ 0 := fun w hw h => by
    have := (hround w).1 hw
    rw [h, norm_zero] at this
    have hw0 : w = 0 := norm_eq_zero.1 (by linarith)
    simp [hw0] at h
  have hne1 : ∀ w ∈ sphere (-1 : ℂ) 4, 1 + w ≠ 0 := fun w hw h => by
    rw [mem_sphere_iff_norm, sub_neg_eq_add, add_comm, h] at hw
    norm_num at hw
  have him0 : (fun w : ℂ => w / (1 + w)) '' sphere (1 / 15) (4 / 15) = rim 1 := by
    ext z
    rw [rim, mem_sphere_iff_norm]
    simp only [rimCentre, rimRadius, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hp' := norm_pos_iff.2 (hne0 w hw)
      rw [norm_div, div_eq_iff hp'.ne', (hround w).1 hw]
      ring
    · intro hz
      have hz1 : z ≠ 1 := fun h => by norm_num [h] at hz
      refine ⟨z / (1 - z), (hround _).2 ?_, (hsub z hz1).2⟩
      rw [(hsub z hz1).1, norm_div, norm_div, hz, norm_one]
      ring
  have him1 : (fun w : ℂ => w / (1 + w)) '' sphere (-1) 4 = rim 2 := by
    ext z
    rw [rim, mem_sphere_iff_norm]
    simp only [rimCentre, rimRadius, Matrix.cons_val]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 := hne1 w hw
      rw [mem_sphere_iff_norm, sub_neg_eq_add, add_comm] at hw
      rw [show w / (1 + w) - 1 = -1 / (1 + w) by field_simp; ring, norm_div, hw, norm_neg,
        norm_one]
    · intro hz
      have hz1 : z ≠ 1 := fun h => by norm_num [h] at hz
      refine ⟨z / (1 - z), ?_, (hsub z hz1).2⟩
      rw [mem_sphere_iff_norm, sub_neg_eq_add, add_comm, (hsub z hz1).1, norm_div, norm_sub_rev,
        hz, norm_one]
      norm_num
  have h0 := key 0 (1 / 15) (4 / 15) 1 (by norm_num) (fun u => by
      simp only [v]
      push_cast
      simp) hne0 him0 hp
  have h1 := key 1 (-1) 4 2 (by norm_num) (fun u => by
      simp only [v]
      push_cast
      simp) hne1 him1 hq
  refine ⟨fun x => R' (v x), hcont, h0.1, h1.1, h0.2, h1.2, fun x => ?_⟩
  by_cases h : 1 + v x = 0
  · refine ⟨3, mem_filled_zero (by norm_num) (by norm_num), ?_⟩
    rw [hy _ (by norm_num)]
    exact (if_pos h).symm
  · exact ⟨_, hmem x h, (if_neg h).symm⟩

/-- The orders of the three rims. -/
private theorem rim_cases : ∀ {k p q : Fin 3}, k ≠ p → k ≠ q → p ≠ q →
    (k = 0 ∧ p = 1 ∧ q = 2) ∨ (k = 0 ∧ p = 2 ∧ q = 1) ∨ (k = 1 ∧ p = 2 ∧ q = 0) ∨
      (k = 1 ∧ p = 0 ∧ q = 2) ∨ (k = 2 ∧ p = 1 ∧ q = 0) ∨ (k = 2 ∧ p = 0 ∧ q = 1) := by
  decide

/-- Two rims are homotopic when the third one is filled by one point. -/
private theorem rimHomotopic {k p q : Fin 3} (hkp : k ≠ p) (hkq : k ≠ q) (hpq : p ≠ q)
    (hR : ContinuousOn R (filled k)) (hy : ∀ z, depth k z ≤ 0 → R z = y) (hp : InjOn R (rim p))
    (hq : InjOn R (rim q)) : RimHomotopic R k p q := by
  have hy0 : k = 0 → ∀ z : ℂ, 3 ≤ ‖z‖ → R z = y := by
    rintro rfl z hz
    exact hy z (by simpa [depth, rimCentre, rimRadius] using hz)
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ := rim_cases hkp hkq hpq
  · exact rimHomotopic_zero hR (hy0 rfl) hp hq
  · exact (rimHomotopic_zero hR (hy0 rfl) hq hp).symm
  · exact rimHomotopic_one hR hp hq
  · exact (rimHomotopic_one hR hq hp).symm
  · exact rimHomotopic_two hR hp hq
  · exact (rimHomotopic_two hR hq hp).symm

/-- Near a rim the points of depth at least zero lie in the pair of pants. -/
private theorem mem_pants_of_depth {k : Fin 3} {z : ℂ} (h : 0 ≤ depth k z)
    (h' : depth k z < 1 / 4) : z ∈ Manifold3.discWithHoles 2 := by
  have h1 := norm_sub_norm_le z 1
  have h2 := norm_sub_norm_le (1 : ℂ) z
  rw [norm_sub_rev] at h2
  rw [norm_one] at h1 h2
  have h3 := norm_nonneg z
  rw [mem_discWithHoles_two]
  fin_cases k <;> simp [depth, rimCentre, rimRadius] at h h' <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A thin annulus inside a rim is connected. -/
private theorem isPreconnected_annulus (k : Fin 3) {ε : ℝ} (hε : ε ≤ 1 / 4) :
    IsPreconnected {z | 0 < depth k z ∧ depth k z < ε} := by
  set τ : ℝ := ![-1, 1, 1] k
  have hτ : τ = 1 ∨ τ = -1 := by fin_cases k <;> simp [τ]
  have hτ2 : τ * τ = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  have hr : 1 / 4 ≤ rimRadius k := by fin_cases k <;> norm_num [rimRadius]
  have hpos : ∀ s : ℝ, 0 < s → s < ε → 0 < rimRadius k + τ * s := fun s h0 h1 => by
    rcases hτ with h | h <;> rw [h] <;> linarith
  have himage : {z | 0 < depth k z ∧ depth k z < ε} =
      (fun q : ℝ × Circle => rimCentre k + ((rimRadius k + τ * q.1 : ℝ) : ℂ) * q.2) ''
        (Ioo 0 ε ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h0, h1⟩
      have hz : ‖z - rimCentre k‖ = rimRadius k + τ * depth k z := by
        show _ = rimRadius k + τ * (τ * (‖z - rimCentre k‖ - rimRadius k))
        rw [← mul_assoc, hτ2]
        ring
      obtain ⟨u, hu⟩ := (range_round (rimCentre k) (hpos _ h0 h1)).symm.subset
        (mem_sphere_iff_norm.2 hz)
      exact ⟨(depth k z, u), ⟨⟨h0, h1⟩, mem_univ _⟩, hu⟩
    · rintro ⟨⟨s, u⟩, ⟨⟨h0, h1⟩, -⟩, rfl⟩
      have hd : depth k (rimCentre k + ((rimRadius k + τ * s : ℝ) : ℂ) * u) = s := by
        show τ * (‖rimCentre k + ((rimRadius k + τ * s : ℝ) : ℂ) * u - rimCentre k‖ -
          rimRadius k) = s
        rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hpos s h0 h1), mul_one, add_sub_cancel_left, ← mul_assoc, hτ2, one_mul]
      exact ⟨hd.symm ▸ h0, hd.symm ▸ h1⟩
  rw [himage]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

variable {F : BasedSurface} (K : Cut F)

/-- Near the circle of a cut the capped surface is near the two feet. -/
private theorem exists_nhds_feet {δ : ℝ} (hδ : 0 < δ) :
    ∃ O : Set F, IsOpen O ∧ K.curve.range ⊆ O ∧ ∀ x ∈ O, x ∉ K.curve.range →
      K.cap.toFun x ∈ K.cap.disc₁ '' ball 0 δ ∪ K.cap.disc₂ '' ball 0 δ := by
  refine ⟨K.cap.band '' strip δ, (K.cap.isAnnularBand_band.isBandOn hδ).isOpen_image
    (isOpen_strip δ) Subset.rfl, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨(t, 0), mk_zero_mem_strip hδ t, K.cap.band_core t⟩
  · rintro _ ⟨q, hq, rfl⟩ hx
    have hq' : |q.2| < δ := hq
    rcases lt_trichotomy q.2 0 with h | h | h
    · exact .inr ⟨_, by simpa [norm_turnPolar] using hq', (K.cap.toFun_band_neg q h).symm⟩
    · exact absurd ⟨q.1, ((K.cap.band_core q.1).symm.trans (by rw [← h]))⟩ hx
    · exact .inl ⟨_, by simpa [norm_turnPolar] using hq', (K.cap.toFun_band_pos q h).symm⟩

/-- A pair of pants with a rim on the circle of a cut lies on one side of the circle near it. -/
private theorem exists_side {P : ℂ → F} {k : Fin 3}
    (hP : ContinuousOn P (Manifold3.discWithHoles 2))
    (hoff : ∀ z ∈ Manifold3.discWithHoles 2, 0 < depth k z → P z ∉ K.curve.range)
    (hk : ∀ z ∈ rim k, P z ∈ K.curve.range) :
    ∃ d : EuclideanSpace ℝ (Fin 2) → K.cap.surface.carrier, Continuous d ∧ d 0 ∈ K.cap.centres ∧
      ∃ ε > 0,
      ∀ δ > 0, ∃ O : Set F, IsOpen O ∧ K.curve.range ⊆ O ∧ ∀ z, 0 < depth k z → depth k z < ε →
        P z ∈ O → K.cap.toFun (P z) ∈ d '' ball 0 δ := by
  obtain ⟨O, hO, hcO, hOd⟩ := exists_nhds_feet K one_pos
  have hD : IsCompact (Manifold3.discWithHoles 2) := isCompact_discWithHoles_two
  have hC : IsCompact (Manifold3.discWithHoles 2 ∩ P ⁻¹' Oᶜ) :=
    hD.of_isClosed_subset (hP.preimage_isClosed_of_isClosed hD.isClosed hO.isClosed_compl)
      inter_subset_left
  obtain ⟨ε₀, hε₀, hmin⟩ := hC.exists_forall_le' (continuous_depth k).continuousOn (a := 0)
    fun z hz => (mem_pants.1 hz.1 k).lt_of_ne fun h => hz.2 (hcO (hk z (depth_eq_zero.1 h.symm)))
  set ε : ℝ := min ε₀ (1 / 4)
  set A : Set ℂ := {z | 0 < depth k z ∧ depth k z < ε}
  have hAD : ∀ z ∈ A, z ∈ Manifold3.discWithHoles 2 := fun z hz =>
    mem_pants_of_depth hz.1.le (hz.2.trans_le (min_le_right _ _))
  have hAO : ∀ z ∈ A, P z ∈ O := fun z hz => by
    by_contra h
    exact absurd (hmin z ⟨hAD z hz, h⟩) (not_le.2 (hz.2.trans_le (min_le_left _ _)))
  have hcon : IsPreconnected ((fun z => K.cap.toFun (P z)) '' A) :=
    (isPreconnected_annulus k (min_le_right _ _)).image _
      (K.cap.contMDiffOn_toFun.continuousOn.comp (hP.mono hAD) fun z hz =>
        hoff z (hAD z hz) hz.1)
  have ho₁ : IsOpen (range K.cap.disc₁) :=
    K.cap.isLocalDiffeomorph_disc₁.isLocalHomeomorph.isOpenMap.isOpen_range
  have ho₂ : IsOpen (range K.cap.disc₂) :=
    K.cap.isLocalDiffeomorph_disc₂.isLocalHomeomorph.isOpenMap.isOpen_range
  have hside := IsPreconnected.subset_or_subset ho₁ ho₂ K.cap.disjoint_discs (by
    rintro _ ⟨z, hz, rfl⟩
    exact (hOd _ (hAO z hz) (hoff z (hAD z hz) hz.1)).imp (fun h => image_subset_range _ _ h)
      fun h => image_subset_range _ _ h) hcon
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  rcases hside with h | h
  · refine ⟨K.cap.disc₁, K.cap.isLocalDiffeomorph_disc₁.contMDiff.continuous, .inl rfl, ε, hε,
      fun δ hδ => ?_⟩
    obtain ⟨O', hO', hcO', hOd'⟩ := exists_nhds_feet K hδ
    refine ⟨O', hO', hcO', fun z h0 h1 hz => (hOd' _ hz (hoff z (hAD z ⟨h0, h1⟩) h0)).resolve_right
      fun h' => ?_⟩
    exact disjoint_left.1 K.cap.disjoint_discs (h (mem_image_of_mem _ ⟨h0, h1⟩))
      (image_subset_range _ _ h')
  · refine ⟨K.cap.disc₂, K.cap.isLocalDiffeomorph_disc₂.contMDiff.continuous, .inr rfl, ε, hε,
      fun δ hδ => ?_⟩
    obtain ⟨O', hO', hcO', hOd'⟩ := exists_nhds_feet K hδ
    refine ⟨O', hO', hcO', fun z h0 h1 hz => (hOd' _ hz (hoff z (hAD z ⟨h0, h1⟩) h0)).resolve_left
      fun h' => ?_⟩
    exact disjoint_right.1 K.cap.disjoint_discs (h (mem_image_of_mem _ ⟨h0, h1⟩))
      (image_subset_range _ _ h')

/-- A pair of pants with a rim on the circle of a cut, read on the capped surface with this rim
filled by a foot. -/
private theorem exists_filling {P : ℂ → F} {k : Fin 3}
    (hP : ContinuousOn P (Manifold3.discWithHoles 2))
    (hoff : ∀ z ∈ Manifold3.discWithHoles 2, 0 < depth k z → P z ∉ K.curve.range)
    (hk : ∀ z ∈ rim k, P z ∈ K.curve.range) :
    ∃ y ∈ K.cap.centres,
      ContinuousOn (fun z => if depth k z ≤ 0 then y else K.cap.toFun (P z)) (filled k) := by
  obtain ⟨d, hd, hd0, ε, hε, hside⟩ := exists_side K hP hoff hk
  have hmem : ∀ z ∈ filled k, 0 ≤ depth k z → z ∈ Manifold3.discWithHoles 2 := fun z hz h =>
    mem_pants.2 fun l => (eq_or_ne l k).elim (fun e => e ▸ h) (hz l)
  refine ⟨d 0, hd0, fun z₀ hz₀ => ?_⟩
  rcases lt_or_ge 0 (depth k z₀) with h0 | h0
  · have hev : ∀ᶠ z in 𝓝[filled k] z₀, 0 < depth k z :=
      nhdsWithin_le_nhds ((continuous_depth k).continuousAt.eventually_const_lt h0)
    have hcap := K.cap.contMDiffOn_toFun.continuousOn.continuousAt
      (K.curve.isCompact_range.isClosed.isOpen_compl.mem_nhds (hoff z₀ (hmem z₀ hz₀ h0.le) h0))
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun z => K.cap.toFun (P z))
      (hcap.comp_continuousWithinAt ((hP z₀ (hmem z₀ hz₀ h0.le)).mono_of_mem_nhdsWithin ?_))
      (hev.mono fun z hz => if_neg (not_le.2 hz)) (if_neg (not_le.2 h0))
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hz' using hmem z hz' hz.le
  · rw [ContinuousWithinAt, if_pos h0]
    intro N hN
    obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 (hd.continuousAt.preimage_mem_nhds hN)
    obtain ⟨O, hO, hcO, hOd⟩ := hside δ hδ
    have hPO : ∀ᶠ z in 𝓝 z₀, z ∈ Manifold3.discWithHoles 2 → P z ∈ O := by
      by_cases hD : z₀ ∈ Manifold3.discWithHoles 2
      · have hz : depth k z₀ = 0 := le_antisymm h0 (mem_pants.1 hD k)
        exact eventually_nhdsWithin_iff.1 ((hP z₀ hD).eventually (hO.mem_nhds
          (hcO (hk z₀ (depth_eq_zero.1 hz)))))
      · filter_upwards [isCompact_discWithHoles_two.isClosed.isOpen_compl.mem_nhds hD]
          with z hz h using absurd h hz
    have hsmall : ∀ᶠ z in 𝓝 z₀, depth k z < ε :=
      (continuous_depth k).continuousAt.eventually_lt_const (h0.trans_lt hε)
    rw [mem_map]
    filter_upwards [nhdsWithin_le_nhds hPO, nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin]
      with z h1 h2 h3
    show (if depth k z ≤ 0 then d 0 else K.cap.toFun (P z)) ∈ N
    split_ifs with h
    · exact mem_of_mem_nhds hN
    · obtain ⟨v, hv, hvz⟩ := hOd z (not_le.1 h) h2 (h1 (hmem z h3 (not_le.1 h).le))
      exact hvz ▸ hδN hv

/-- A circle that does not separate the surface together with the circle of a cut does not separate
the capped surface. -/
theorem Cut.isPreconnected_compl_image {A : Set F} (hA : IsCompact A)
    (hd : Disjoint A K.curve.range) (h : IsPreconnected (K.curve.range ∪ A)ᶜ) :
    IsPreconnected (K.cap.toFun '' A)ᶜ := by
  have hc := K.cap.contMDiffOn_toFun.continuousOn
  have hsub : (K.curve.range ∪ A)ᶜ ⊆ K.curve.rangeᶜ := compl_subset_compl.2 subset_union_left
  have hAc : A ⊆ K.curve.rangeᶜ := disjoint_left.1 hd
  have hmem : ∀ y ∉ K.cap.toFun '' A, y ∉ K.cap.centres →
      y ∈ K.cap.toFun '' (K.curve.range ∪ A)ᶜ := fun y hy hyc =>
    ⟨K.cap.invFun y, fun h' => h'.elim (K.cap.mapsTo_invFun hyc) fun h'' =>
      hy ⟨_, h'', K.cap.rightInvOn hyc⟩, K.cap.rightInvOn hyc⟩
  refine (h.image _ (hc.mono hsub)).subset_closure ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩ ⟨a, ha, hax⟩
    exact hx (.inr (K.cap.leftInvOn.injOn (hAc ha) (hsub hx) hax ▸ ha))
  by_cases hyc : y ∈ K.cap.centres
  · have hcl : IsClosed (K.cap.toFun '' A) := (hA.image_of_continuousOn (hc.mono hAc)).isClosed
    have key : ∀ d : EuclideanSpace ℝ (Fin 2) → K.cap.surface.carrier, Continuous d → d 0 = y →
        (∀ v, v ≠ 0 → d v ∉ K.cap.centres) → y ∈ closure (K.cap.toFun '' (K.curve.range ∪ A)ᶜ) :=
      fun d hd h0 hoff => by
        subst h0
        refine mem_closure_of_tendsto (b := 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)))
          ((hd.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (hd.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hy))] with v hv hv'
          using hmem _ hv' (hoff v hv)
    rcases hyc with rfl | rfl
    · refine key _ K.cap.isLocalDiffeomorph_disc₁.contMDiff.continuous rfl fun v hv h => ?_
      rcases h with h | h
      · exact hv (K.cap.injective_disc₁ h)
      · exact disjoint_iff_forall_ne.1 K.cap.disjoint_discs ⟨v, rfl⟩ ⟨0, rfl⟩ h
    · refine key _ K.cap.isLocalDiffeomorph_disc₂.contMDiff.continuous rfl fun v hv h => ?_
      rcases h with h | h
      · exact disjoint_iff_forall_ne.1 K.cap.disjoint_discs ⟨0, rfl⟩ ⟨v, rfl⟩ h.symm
      · exact hv (K.cap.injective_disc₂ h)
  · exact subset_closure (hmem y hy hyc)

/-- The rims lie in the pair of pants. -/
private theorem rim_subset (k : Fin 3) : rim k ⊆ Manifold3.discWithHoles 2 := fun z hz => by
  have h : depth k z = 0 := depth_eq_zero.2 hz
  exact mem_pants_of_depth h.ge (by rw [h]; norm_num)

/-- The rims are disjoint. -/
private theorem depth_pos {k l : Fin 3} (h : k ≠ l) {z : ℂ} (hz : z ∈ rim l) : 0 < depth k z := by
  refine (mem_pants.1 (rim_subset l hz) k).lt_of_ne fun h0 => ?_
  have h0' := depth_eq_zero.2 hz
  have h1 := norm_sub_norm_le z 1
  have h2 := norm_sub_norm_le (1 : ℂ) z
  rw [norm_sub_rev] at h2
  rw [norm_one] at h1 h2
  fin_cases k <;> fin_cases l <;> simp [depth, rimCentre, rimRadius] at h h0 h0' <;> linarith

/-- Three rims that are all rims are different. -/
private theorem ne_of_cover : ∀ {k p q : Fin 3}, (∀ r, r = k ∨ r = p ∨ r = q) →
    k ≠ p ∧ k ≠ q ∧ p ≠ q := by
  decide

/-- Three sets that are, in some order, the images of the three rims. -/
private theorem exists_rims {X : Type*} {P : ℂ → X} (hi : InjOn P (Manifold3.discWithHoles 2))
    {C A B : Set X}
    (h : ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} : Set (Set X)) =
      {C, A, B}) :
    ∃ k p q : Fin 3, k ≠ p ∧ k ≠ q ∧ p ≠ q ∧ P '' rim k = C ∧ P '' rim p = A ∧ P '' rim q = B := by
  have hr : range (fun k => P '' rim k) = {C, A, B} := by
    rw [← h]
    ext S
    simp [Fin.exists_fin_succ, rim, rimCentre, rimRadius, eq_comm]
  have hinj : Injective fun k => P '' rim k := fun k l hkl => by
    by_contra hne
    obtain ⟨z, hz⟩ : (rim l).Nonempty := NormedSpace.sphere_nonempty.2 (rimRadius_pos l).le
    obtain ⟨z', hz', he⟩ := hkl.symm.subset (mem_image_of_mem P hz)
    obtain rfl := hi (rim_subset k hz') (rim_subset l hz) he
    exact (depth_pos hne hz).ne' (depth_eq_zero.2 hz')
  obtain ⟨k, hk⟩ := hr.symm.subset (.inl rfl)
  obtain ⟨p, hp⟩ := hr.symm.subset (.inr (.inl rfl))
  obtain ⟨q, hq⟩ := hr.symm.subset (.inr (.inr rfl))
  obtain ⟨h1, h2, h3⟩ := ne_of_cover (k := k) (p := p) (q := q) fun r =>
    (hr.subset (mem_range_self r)).imp (fun e => hinj (e.trans hk.symm)) fun e =>
      e.imp (fun e => hinj (e.trans hp.symm)) fun e => hinj (e.trans hq.symm)
  exact ⟨k, p, q, h1, h2, h3, hk, hp, hq⟩

/-- **A handleslide over the circle of a cut** is an isotopy of the capped surface: a pair of pants
with the circle of the cut as one rim gives a trivial diffeomorphism that carries the second rim to
the third one and fixes what is off the pair of pants. -/
theorem Cut.exists_isTrivial_of_pants {P : ℂ → F} (hP : ContinuousOn P (Manifold3.discWithHoles 2))
    (hi : InjOn P (Manifold3.discWithHoles 2)) {a b : SimpleClosedCurve (𝓡 2) F}
    (hrims : ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} : Set (Set F)) =
      {K.curve.range, a.range, b.range}) (ha : IsPreconnected (K.curve.range ∪ a.range)ᶜ)
    {W : Set F} (hW : IsClosed W) (hw : F.point ∈ W)
    (hPW : Disjoint (P '' Manifold3.discWithHoles 2) W) :
    ∃ h : K.base.Diffeo K.base, h.IsTrivial ∧
      h '' (K.cap.toFun '' a.range) = K.cap.toFun '' b.range ∧
      ∀ x ∈ W, h (K.cap.toFun x) = K.cap.toFun x := by
  obtain ⟨k, p, q, hkp, hkq, hpq, hk, hp, hq⟩ := exists_rims hi hrims
  have hoff : ∀ z ∈ Manifold3.discWithHoles 2, 0 < depth k z → P z ∉ K.curve.range :=
    fun z hz h h' => by
      obtain ⟨z', hz', he⟩ := hk.symm.subset h'
      obtain rfl := hi (rim_subset k hz') hz he
      exact h.ne' (depth_eq_zero.2 hz')
  obtain ⟨y, hy, hR⟩ := exists_filling K hP hoff fun z hz => hk.subset (mem_image_of_mem P hz)
  set R : ℂ → K.base := fun z => if depth k z ≤ 0 then y else K.cap.toFun (P z)
  have hR0 : ∀ z, 0 < depth k z → R z = K.cap.toFun (P z) := fun z hz => if_neg (not_le.2 hz)
  have hRinj : ∀ l, k ≠ l → InjOn R (rim l) := fun l hl z hz z' hz' he => by
    rw [hR0 z (depth_pos hl hz), hR0 z' (depth_pos hl hz')] at he
    exact hi (rim_subset l hz) (rim_subset l hz') (K.cap.leftInvOn.injOn
      (hoff z (rim_subset l hz) (depth_pos hl hz)) (hoff z' (rim_subset l hz') (depth_pos hl hz'))
      he)
  have himage : ∀ l, k ≠ l → R '' rim l = K.cap.toFun '' (P '' rim l) := fun l hl => by
    rw [image_image]
    exact image_congr fun z hz => hR0 z (depth_pos hl hz)
  have hdis : ∀ l, k ≠ l → P '' rim l ⊆ K.curve.rangeᶜ := fun l hl => by
    rintro _ ⟨z, hz, rfl⟩
    exact hoff z (rim_subset l hz) (depth_pos hl hz)
  have hWc : W ⊆ K.curve.rangeᶜ := fun x hx hx' => by
    obtain ⟨z, hz, rfl⟩ := hk.symm.subset hx'
    exact disjoint_left.1 hPW (mem_image_of_mem P (rim_subset k hz)) hx
  obtain ⟨a', -, ha'⟩ := K.cap.exists_curve_toFun a (hp ▸ hdis p hkp)
  obtain ⟨b', -, hb'⟩ := K.cap.exists_curve_toFun b (hq ▸ hdis q hkq)
  obtain ⟨H, hH, h0, h1, hr0, hr1, hm⟩ := rimHomotopic hkp hkq hpq hR (fun z hz => if_pos hz)
    (hRinj p hkp) (hRinj q hkq)
  have hav : ∀ x, H x ∉ K.cap.toFun '' W := fun x hx => by
    obtain ⟨z, hz, hzx⟩ := hm x
    obtain ⟨w, hw', hwx⟩ := hx
    rw [← hzx] at hwx
    by_cases hd : depth k z ≤ 0
    · exact K.cap.mapsTo_toFun (hWc hw') (show K.cap.toFun w ∈ K.cap.centres from
        hwx.trans (if_pos hd) ▸ hy)
    · have hzD : z ∈ Manifold3.discWithHoles 2 := mem_pants.2 fun l =>
        (eq_or_ne l k).elim (fun e => e ▸ (not_le.1 hd).le) (hz l)
      exact disjoint_right.1 hPW hw' (K.cap.leftInvOn.injOn (hWc hw')
        (hoff z hzD (not_le.1 hd)) (hwx.trans (if_neg hd)) ▸ mem_image_of_mem P hzD)
  obtain ⟨h, hh, hab, hfix⟩ := BasedSurface.exists_isTrivial_of_homotopic (F := K.base) (c := a')
    (c' := b') (W := K.cap.toFun '' W)
    (hW.isCompact.image_of_continuousOn (K.cap.contMDiffOn_toFun.continuousOn.mono hWc)).isClosed
    ⟨F.point, hw, rfl⟩
    (ha' ▸ K.isPreconnected_compl_image a.isCompact_range
      (disjoint_left.2 (hp ▸ hdis p hkp)) ha) hH h0 h1
    (hr0.trans ((himage p hkp).trans ((congrArg (image K.cap.toFun) hp).trans ha'.symm)))
    (hr1.trans ((himage q hkq).trans ((congrArg (image K.cap.toFun) hq).trans hb'.symm))) hav
  exact ⟨h, hh, (congrArg (image h) ha'.symm).trans (hab.trans hb'),
    fun x hx => hfix _ (mem_image_of_mem _ hx)⟩

end FurtherProofs.FloerNaturality
