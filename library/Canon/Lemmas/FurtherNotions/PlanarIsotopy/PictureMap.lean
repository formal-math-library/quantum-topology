/-
Diffeomorphic tangles of pictures.
-/
import Canon.Lemmas.Planar.MarkOrder
import Canon.Lemmas.Planar.NetworkUnion
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Drawing
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Diffeomorphic tangles of pictures

A diffeomorphism that carries the tangle of one picture onto the tangle of another one carries
discs, marked points and intervals of the drawings to corresponding ones.

## Main results

* `FurtherNotions.PlanarIsotopy.mem_connectedComponentIn_of_fixed`: the intervals are kept.
* `FurtherNotions.PlanarIsotopy.coe_marks`: the marked points of a disc.
* `FurtherNotions.PlanarIsotopy.star_eq`: the star is the interval of any of its points.
* `FurtherNotions.PlanarIsotopy.mem_connectedComponentIn_of_card_eq`: intervals on the upper half.
* `FurtherNotions.PlanarIsotopy.IsSameDisc.apply_mark`, `FurtherNotions.PlanarIsotopy.IsSameDisc.apply_gap`:
  marked points and intervals go to the corresponding ones.
* `FurtherNotions.PlanarIsotopy.IsCutOut.exists_isPictureMap`: a diffeomorphism of tangles identifies
  the drawings of their pictures.
-/

open Set Metric ShadedPlanar PlanarAlgebra.StarTensor
open PlanarAlgebra hiding Colour

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Maps of the circle with fixed points

A homeomorphism of the plane which preserves the unit disc, fixes some points of the unit circle and
preserves the orientation at one of them maps every interval between these points to itself. -/

section Circle

open PlanarAlgebra

/-- **A homeomorphism keeps the intervals between its fixed points on the circle**, if it preserves
the orientation at one of them. -/
theorem mem_connectedComponentIn_of_fixed {ψ : ℂ ≃ₜ ℂ} (hb : ψ '' closedBall 0 1 = closedBall 0 1)
    {M : Set ℂ} (hψ : M.Nonempty → ∃ m ∈ M, DifferentiableAt ℝ ψ m ∧
      0 < LinearMap.det (fderiv ℝ ψ m : ℂ →ₗ[ℝ] ℂ))
    (hM : M ⊆ sphere 0 1) (hfix : ∀ z ∈ M, ψ z = z) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1 \ M) : ψ z ∈ connectedComponentIn (sphere 0 1 \ M) z := by
  have hnorm : ∀ {q : ℂ}, q ∈ sphere (0 : ℂ) 1 → ‖q‖ = 1 := fun h => by simpa using h
  have hψz : ψ z ∈ sphere (0 : ℂ) 1 := by
    simpa using norm_map_of_norm_eq_one hb (hnorm hz.1)
  rcases M.eq_empty_or_nonempty with rfl | hM0
  · rw [sdiff_empty]
    exact (isPreconnected_sphere (by simp) (0 : ℂ) 1).subset_connectedComponentIn
      (by simpa using hz.1) subset_rfl hψz
  obtain ⟨m, hm, hd, hdet⟩ := hψ hM0
  have hm1 := hnorm (hM hm)
  have hmono := cw_strictMonoOn hb hd hdet hm1
  -- the clockwise angle from `m`
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ → ℝ, ∀ q, θ q = toIcoMod Real.two_pi_pos 0 (Complex.arg (m / q)) :=
    ⟨_, fun _ => rfl⟩
  have hrot : ∀ q ∈ sphere (0 : ℂ) 1, q ≠ m → θ q ∈ Ioo 0 (2 * Real.pi) ∧
      q = m * Complex.exp (θ q * -Complex.I) := fun q hq hqm => by
    rw [hθ]
    exact rot_of_norm hm1 (hnorm hq) hqm
  have hcw : ∀ q ∈ sphere (0 : ℂ) 1, q ≠ m → cw ψ m (θ q) = θ (ψ q) := fun q hq hqm => by
    rw [cw, quot, ← (hrot q hq hqm).2, hfix m hm, hθ]
  have harc : ∀ s ∈ Ioo 0 (2 * Real.pi), ∀ q ∈ sphere (0 : ℂ) 1,
      m * Complex.exp (s * -Complex.I) = q → q ≠ m ∧ θ q = s := by
    intro s hs q hq h
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hm1
    have hqm : q ≠ m := by
      rintro rfl
      have h1 : Complex.exp ((s : ℂ) * -Complex.I) = 1 := by
        have h2 := h.trans (mul_one _).symm
        exact mul_left_cancel₀ hm0 h2
      have h2 : Complex.exp (((-s : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← h1]
        push_cast
        ring_nf
      have := eq_zero_of_exp_mul_I h2 (by linarith [hs.2]) (by linarith [hs.1, Real.pi_pos])
      linarith [hs.1]
    refine ⟨hqm, ?_⟩
    obtain ⟨h1, h2⟩ := hrot q hq hqm
    have h3 := mul_left_cancel₀ hm0 (h2.symm.trans h.symm)
    have h4 : Complex.exp (((s - θ q : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show (((s - θ q : ℝ) : ℂ) * Complex.I) = θ q * -Complex.I - s * -Complex.I by
        push_cast; ring, Complex.exp_sub, h3, div_self (Complex.exp_ne_zero _)]
    have := eq_zero_of_exp_mul_I h4 (by linarith [hs.1, h1.2]) (by linarith [hs.2, h1.1])
    linarith
  have hzm : z ≠ m := fun h => hz.2 (h ▸ hm)
  have hψzm : ψ z ≠ m := fun h => hzm (ψ.injective (h.trans (hfix m hm).symm))
  obtain ⟨h1, h2⟩ := hrot z hz.1 hzm
  obtain ⟨h1', h2'⟩ := hrot (ψ z) hψz hψzm
  have hsub : uIcc (θ z) (θ (ψ z)) ⊆ Ioo 0 (2 * Real.pi) := (ordConnected_Ioo.uIcc_subset h1 h1')
  have hc : Continuous fun s : ℝ => m * Complex.exp (s * -Complex.I) := by fun_prop
  have hpre : IsPreconnected ((fun s : ℝ => m * Complex.exp (s * -Complex.I)) ''
      uIcc (θ z) (θ (ψ z))) := isPreconnected_uIcc.image _ hc.continuousOn
  refine hpre.subset_connectedComponentIn ⟨θ z, left_mem_uIcc, h2.symm⟩ ?_
    ⟨θ (ψ z), right_mem_uIcc, h2'.symm⟩
  rintro _ ⟨s, hs, rfl⟩
  have hq : m * Complex.exp (s * -Complex.I) ∈ sphere (0 : ℂ) 1 := by
    simpa using norm_rot hm1 s
  refine ⟨hq, fun ha => ?_⟩
  obtain ⟨h3, h4⟩ := harc s (hsub hs) _ hq rfl
  have h5 : cw ψ m s = s := by
    have := hcw _ hq h3
    rwa [hfix _ ha, h4] at this
  have h6 : cw ψ m (θ z) = θ (ψ z) := hcw z hz.1 hzm
  rcases lt_trichotomy s (θ z) with h | h | h
  · have h7 := hmono (hsub hs) h1 h
    rw [h5, h6] at h7
    rcases mem_uIcc.1 hs with h8 | h8 <;> linarith
  · refine hz.2 ?_
    rw [h2, ← h]
    exact ha
  · have h7 := hmono h1 (hsub hs) h
    rw [h5, h6] at h7
    rcases mem_uIcc.1 hs with h8 | h8 <;> linarith

end Circle

/-! ### Marked points and stars

The marked points of a disc are the points at which its boundary circle meets the strings, and its
star is one of the intervals between them. On the upper half of a round circle an interval is known
by the number of marked points on its left. -/

section Marks

open PlanarAlgebra

/-- The marked points of a disc are the points of its boundary circle on the strings. -/
theorem coe_marks (D : PlanarDiagram) (j : Fin (D.n + 1)) :
    (D.marks j : Set ℂ) = D.curves.support ∩ D.chart j '' sphere 0 1 := by
  have hsub : ∀ k, D.chart k '' sphere 0 1 ⊆ D.chart k '' closedBall 0 1 := fun k =>
    image_mono sphere_subset_closedBall
  have hball : ∀ p ∈ ball (0 : ℂ) 1, p ∉ D.chart 0 '' sphere 0 1 := fun p hp h => by
    rw [D.chart_zero] at h
    obtain ⟨q, hq, rfl⟩ := h
    simp only [Homeomorph.refl_apply, id_eq, mem_ball_zero_iff, mem_sphere_zero_iff_norm] at hp hq
    exact hp.ne hq
  ext p
  constructor
  · intro hp
    obtain ⟨x, -, rfl⟩ := D.ends.surjOn ⟨j, hp⟩
    exact ⟨D.curves.endpoint_mem_support x, D.marks_sub j hp⟩
  · rintro ⟨hp, hpj⟩
    have hend : p ∈ range D.curves.endpoint := by
      by_contra hend
      obtain ⟨h1, h2⟩ := D.interior ⟨hp, hend⟩
      cases j using Fin.cases with
      | zero => exact hball p h1 hpj
      | succ j => exact h2 (mem_iUnion.2 ⟨j, hsub _ hpj⟩)
    obtain ⟨x, rfl⟩ := hend
    obtain ⟨k, hk⟩ := D.ends.mapsTo (mem_univ x)
    have hpk := D.marks_sub k hk
    suffices h : k = j from h ▸ hk
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact absurd hpj (hball _ (D.inside k (hsub _ hpk)))
    | succ j =>
      cases k using Fin.cases with
      | zero => exact absurd hpk (hball _ (D.inside j (hsub _ hpj)))
      | succ k =>
        by_contra hne
        exact disjoint_left.1 (D.disjoint fun h => hne (congrArg _ h)) (hsub _ hpk) (hsub _ hpj)

/-- The star of a disc is the interval of any of its points. -/
theorem star_eq (R : PlanarTangle) {j : Fin (R.diagram.n + 1)} {z : ℂ} (hz : z ∈ R.star j) :
    z ∈ R.diagram.chart j '' sphere 0 1 \ ↑(R.diagram.marks j) ∧ R.star j =
      connectedComponentIn (R.diagram.chart j '' sphere 0 1 \ ↑(R.diagram.marks j)) z := by
  have hc : R.diagram.colour j ≠ 0 := fun h => by
    rw [R.star_zero j h] at hz
    exact hz
  obtain ⟨⟨w, -, hw⟩, -⟩ := R.star_spec j hc
  rw [hw] at hz ⊢
  exact ⟨connectedComponentIn_subset _ _ hz, connectedComponentIn_eq hz⟩

/-- Two points of the upper half of a circle with equally many marked points on their left lie in
one interval between the marked points. -/
theorem mem_connectedComponentIn_of_card_eq {c : ℂ} {r : ℝ} {M : Finset ℂ} {z z' : ℂ}
    (hz : z ∈ sphere c r \ ↑M) (hz' : z' ∈ sphere c r \ ↑M) (him : c.im < z.im)
    (him' : c.im < z'.im)
    (h : {a ∈ M | a.re < z.re}.card = {a ∈ M | a.re < z'.re}.card) :
    z' ∈ connectedComponentIn (sphere c r \ ↑M) z := by
  wlog hle : z.re ≤ z'.re generalizing z z'
  · have h1 := this hz' hz him' him h.symm (le_of_not_ge hle)
    rw [← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn hz'
  have hsq : ∀ {w : ℂ}, w ∈ sphere c r → (w.re - c.re) ^ 2 + (w.im - c.im) ^ 2 = r ^ 2 := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    rw [← hw, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hr : 0 ≤ r := dist_nonneg.trans_eq (mem_sphere.1 hz.1)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun x => ⟨x, c.im + √(r ^ 2 - (x - c.re) ^ 2)⟩ := ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hf]
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk (by fun_prop))
  have hfw : ∀ {w : ℂ}, w ∈ sphere c r → c.im < w.im → f w.re = w := fun hw h => by
    rw [hf]
    refine Complex.ext rfl ?_
    simp only
    rw [← hsq hw, add_sub_cancel_left, Real.sqrt_sq (by linarith)]
    ring
  have hpre : IsPreconnected (f '' Icc z.re z'.re) := isPreconnected_Icc.image _ hfc.continuousOn
  refine hpre.subset_connectedComponentIn ⟨z.re, left_mem_Icc.2 hle, hfw hz.1 him⟩ ?_
    ⟨z'.re, right_mem_Icc.2 hle, hfw hz'.1 him'⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxr : (x - c.re) ^ 2 ≤ r ^ 2 := by
    have h1 := hsq hz.1
    have h2 := hsq hz'.1
    rcases le_total x c.re with h3 | h3 <;> nlinarith [hx.1, hx.2]
  refine ⟨?_, fun ha => ?_⟩
  · rw [mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr, Complex.sq_norm,
      Complex.normSq_apply, hf]
    simp only [Complex.sub_re, Complex.sub_im, add_sub_cancel_left]
    rw [← sq, ← sq, Real.sq_sqrt (by linarith)]
    ring
  · have hre : (f x).re = x := by rw [hf]
    have h1 : z.re < x := lt_of_le_of_ne hx.1 fun h1 => hz.2 (by rw [← hfw hz.1 him, h1]; exact ha)
    have h2 : x < z'.re := lt_of_le_of_ne hx.2 fun h2 => hz'.2 (by
      rw [← hfw hz'.1 him', ← h2]
      exact ha)
    refine absurd h (Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩).ne
    · rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.trans_le hle⟩
    · have h3 := (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨ha, by rwa [hre]⟩))).2
      rw [hre] at h3
      linarith

end Marks

/-! ### Discs carried onto discs

Let two tangles have round discs with marked points and stars at corresponding places. An
orientation-preserving diffeomorphism of the plane which carries the one disc with its marked points
and its star onto the other one carries every marked point to the corresponding one, and every
interval between marked points onto the corresponding one. -/

section Transport

open PlanarAlgebra

/-- The disc `j` of the tangle `R` and the disc `j'` of the tangle `R'` are round discs with centres
`c`, `c'` and radii `r`, `r'`, and their marked points and stars are at corresponding places. -/
structure IsSameDisc (R R' : PlanarTangle) (j : Fin (R.diagram.n + 1)) (j' : Fin (R'.diagram.n + 1))
    (c c' : ℂ) (r r' : ℝ) : Prop where
  pos : 0 < r
  pos' : 0 < r'
  disc_eq : R.diagram.disc j = closedBall c r
  disc_eq' : R'.diagram.disc j' = closedBall c' r'
  mark_iff : ∀ z ∈ sphere (0 : ℂ) 1,
    c + r * z ∈ R.diagram.marks j ↔ c' + r' * z ∈ R'.diagram.marks j'
  star : R.diagram.colour j ≠ 0 → ∃ z ∈ R.star j, ∃ z' ∈ R'.star j', c.im < z.im ∧ c'.im < z'.im ∧
    {a ∈ R.diagram.marks j | a.re < z.re}.card = {a ∈ R'.diagram.marks j' | a.re < z'.re}.card

namespace IsSameDisc

variable {R R' : PlanarTangle} {j : Fin (R.diagram.n + 1)} {j' : Fin (R'.diagram.n + 1)} {c c' : ℂ}
  {r r' : ℝ}

/-- The boundary circle of a round disc. -/
theorem image_sphere {D : PlanarDiagram} {j : Fin (D.n + 1)} (hr : 0 < r)
    (h : D.disc j = closedBall c r) : D.chart j '' sphere 0 1 = sphere c r := by
  rw [← frontier_closedBall c hr.ne', ← h, PlanarDiagram.disc, ← Homeomorph.image_frontier,
    frontier_closedBall (0 : ℂ) one_ne_zero]

/-- Coordinates in a disc. -/
theorem exists_eq (hr : 0 < r) (c p : ℂ) : ∃ z : ℂ, c + r * z = p ∧ dist p c = r * ‖z‖ := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨(p - c) / r, by rw [mul_div_cancel₀ _ hr', add_sub_cancel], ?_⟩
  rw [dist_eq_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
    mul_div_cancel₀ _ hr.ne']

/-- The distance of the point `c + r z` from `c` is `r` times the norm of `z`. -/
theorem dist_eq (hr : 0 < r) (c z : ℂ) : dist (c + r * z) c = r * ‖z‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- The point `c + r z` lies on the circle of radius `r` about `c` exactly when `z` lies on the unit
circle. -/
theorem mem_sphere_iff (hr : 0 < r) {c z : ℂ} :
    c + r * z ∈ sphere c r ↔ z ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere, dist_eq hr, mem_sphere_zero_iff_norm, mul_eq_left₀ hr.ne']

/-- The similarity between two discs. -/
theorem exists_similarity (h : IsSameDisc R R' j j' c c' r r') :
    ∃ σ : ℂ ≃ₜ ℂ, IsOrientedDiffeo σ ∧ (∀ z : ℂ, σ (c + r * z) = c' + r' * z) ∧
      (∀ z, c.im < z.im → c'.im < (σ z).im) ∧ ∀ z w, (σ z).re < (σ w).re ↔ z.re < w.re := by
  have hl : 0 < r' / r := div_pos h.pos' h.pos
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
  refine ⟨PlaneDiffeo.affineHomeomorph c c' (r' / r) hl.ne',
    isOrientedDiffeo_iff.2 (PlaneDiffeo.isOrientedDiffeo_affineHomeomorph c c' hl), fun z => ?_,
    fun z hz => ?_, fun z w => ?_⟩
  · rw [PlaneDiffeo.affineHomeomorph_apply, add_sub_cancel_left, Complex.real_smul]
    push_cast
    field_simp
  · rw [PlaneDiffeo.affineHomeomorph_apply, Complex.add_im, Complex.smul_im, smul_eq_mul,
      Complex.sub_im]
    have := mul_pos hl (sub_pos.2 hz)
    linarith
  · simp only [PlaneDiffeo.affineHomeomorph_apply, Complex.add_re, Complex.smul_re, smul_eq_mul,
      Complex.sub_re]
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hl, sub_lt_sub_iff_right]

/-- The similarity carries the marked points and the star onto the corresponding ones. -/
theorem exists_similarity_image (h : IsSameDisc R R' j j' c c' r r')
    (hcol : R.diagram.colour j = R'.diagram.colour j') :
    ∃ σ : ℂ ≃ₜ ℂ, IsOrientedDiffeo σ ∧ (∀ z : ℂ, σ (c + r * z) = c' + r' * z) ∧
      σ '' R.diagram.disc j = R'.diagram.disc j' ∧
      σ '' ↑(R.diagram.marks j) = ↑(R'.diagram.marks j') ∧ σ '' R.star j = R'.star j' := by
  obtain ⟨σ, hσ, hσz, hσi, hσr⟩ := h.exists_similarity
  have hs := image_sphere h.pos h.disc_eq
  have hs' := image_sphere h.pos' h.disc_eq'
  -- sets that correspond in the coordinates of the discs
  have key : ∀ {A A' : Set ℂ}, (∀ z : ℂ, c + r * z ∈ A ↔ c' + r' * z ∈ A') → σ '' A = A' := by
    intro A A' hA
    ext p
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨z, rfl, -⟩ := exists_eq h.pos c p
      rw [hσz]
      exact (hA z).1 hp
    · intro hp
      obtain ⟨z, rfl, -⟩ := exists_eq h.pos' c' p
      exact ⟨_, (hA z).2 hp, hσz z⟩
  have hsphere : σ '' sphere c r = sphere c' r' := key fun z => by
    rw [mem_sphere_iff h.pos, mem_sphere_iff h.pos']
  have hmarks : σ '' ↑(R.diagram.marks j) = ↑(R'.diagram.marks j') := key fun z => by
    by_cases hz : z ∈ sphere (0 : ℂ) 1
    · exact h.mark_iff z hz
    · refine iff_of_false (fun h1 => hz ?_) fun h1 => hz ?_
      · exact (mem_sphere_iff h.pos).1 (hs ▸ R.diagram.marks_sub j h1)
      · exact (mem_sphere_iff h.pos').1 (hs' ▸ R'.diagram.marks_sub j' h1)
  refine ⟨σ, hσ, hσz, ?_, hmarks, ?_⟩
  · rw [h.disc_eq, h.disc_eq']
    exact key fun z => by
      rw [mem_closedBall, mem_closedBall, dist_eq h.pos, dist_eq h.pos', mul_le_iff_le_one_right
        h.pos, mul_le_iff_le_one_right h.pos']
  by_cases hc : R.diagram.colour j = 0
  · rw [R.star_zero j hc, R'.star_zero j' (hcol ▸ hc), image_empty]
  obtain ⟨z, hz, z', hz', him, him', hcard⟩ := h.star hc
  obtain ⟨h1, h2⟩ := star_eq R hz
  obtain ⟨h1', h2'⟩ := star_eq R' hz'
  have hcard' : {a ∈ R.diagram.marks j | a.re < z.re}.card =
      {a ∈ R'.diagram.marks j' | a.re < (σ z).re}.card := by
    rw [← Finset.card_image_of_injective _ σ.injective]
    congr 1
    ext p
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Finset.mem_filter] at ha
      exact ⟨hmarks.le (mem_image_of_mem σ ha.1), (hσr _ _).2 ha.2⟩
    · rintro ⟨hp, hpz⟩
      obtain ⟨a, ha, rfl⟩ := hmarks.ge hp
      exact ⟨a, Finset.mem_filter.2 ⟨ha, (hσr _ _).1 hpz⟩, rfl⟩
  have h3 : σ z ∈ sphere c' r' \ ↑(R'.diagram.marks j') := by
    rw [← hsphere, ← hmarks, ← image_sdiff σ.injective, ← hs]
    exact mem_image_of_mem σ h1
  rw [h2, σ.image_connectedComponentIn h1, image_sdiff σ.injective, hs, hsphere, hmarks, h2', hs']
  rw [hs'] at h1'
  exact connectedComponentIn_eq (mem_connectedComponentIn_of_card_eq h3 h1' (hσi z him) him'
    (hcard'.symm.trans hcard))

variable {φ : ℂ ≃ₜ ℂ}

/-- **Marked points are carried to the corresponding ones.** -/
theorem apply_mark (h : IsSameDisc R R' j j' c c' r r') (hφ : IsOrientedDiffeo φ)
    (hd : φ '' R.diagram.disc j = R'.diagram.disc j')
    (hm : φ '' ↑(R.diagram.marks j) = ↑(R'.diagram.marks j')) (hs : φ '' R.star j = R'.star j')
    {z : ℂ} (hz : c + r * z ∈ R.diagram.marks j) : φ (c + r * z) = c' + r' * z := by
  obtain ⟨σ, hσ, hσz, hσd, hσm, hσs⟩ := h.exists_similarity_image (colour_eq_of_marks hm)
  obtain ⟨a, ha, hap⟩ := exists_markPt hz
  rw [← hσz, ← hap, markPt_transport hφ hd hm hs ha, markPt_transport hσ hσd hσm hσs ha]

/-- **Intervals are carried to the corresponding ones.** -/
theorem apply_gap (h : IsSameDisc R R' j j' c c' r r') (hφ : IsOrientedDiffeo φ)
    (hd : φ '' R.diagram.disc j = R'.diagram.disc j')
    (hm : φ '' ↑(R.diagram.marks j) = ↑(R'.diagram.marks j')) (hs : φ '' R.star j = R'.star j')
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (hzm : c + r * z ∉ R.diagram.marks j) :
    φ (c + r * z) ∈ connectedComponentIn (sphere c' r' \ ↑(R'.diagram.marks j')) (c' + r' * z) := by
  -- coordinates in the two discs
  have hco : ∀ {D : PlanarDiagram} {k : Fin (D.n + 1)} {c : ℂ} {r : ℝ}, 0 < r →
      D.disc k = closedBall c r → ∃ A : ℂ ≃ₜ ℂ, IsOrientedDiffeo A ∧ (∀ z : ℂ, A z = c + r * z) ∧
        A '' closedBall 0 1 = D.disc k ∧ A '' sphere 0 1 = sphere c r := by
    intro D k c r hr hk
    refine ⟨PlaneDiffeo.affineHomeomorph 0 c r hr.ne',
      isOrientedDiffeo_iff.2 (PlaneDiffeo.isOrientedDiffeo_affineHomeomorph 0 c hr), ?_⟩
    have hA : ∀ z : ℂ, PlaneDiffeo.affineHomeomorph 0 c r hr.ne' z = c + r * z := fun z => by
      rw [PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]
    refine ⟨hA, ?_, ?_⟩
    · rw [hk]
      ext p
      obtain ⟨z, rfl, hz⟩ := exists_eq hr c p
      rw [← hA, (PlaneDiffeo.affineHomeomorph 0 c r hr.ne').injective.mem_set_image, hA,
        mem_closedBall_zero_iff, mem_closedBall, hz, mul_le_iff_le_one_right hr]
    · ext p
      obtain ⟨z, rfl, -⟩ := exists_eq hr c p
      rw [← hA, (PlaneDiffeo.affineHomeomorph 0 c r hr.ne').injective.mem_set_image, hA,
        mem_sphere_iff hr]
  obtain ⟨A, hA, hAz, hAd, hAs⟩ := hco h.pos h.disc_eq
  obtain ⟨B, hB, hBz, hBd, hBs⟩ := hco h.pos' h.disc_eq'
  have hψ : IsOrientedDiffeo ((A.trans φ).trans B.symm) := by
    rw [isOrientedDiffeo_iff] at hA hφ hB ⊢
    exact (hA.trans hφ).trans hB.symm
  have hM : B '' {z ∈ sphere (0 : ℂ) 1 | c + r * z ∈ R.diagram.marks j} =
      ↑(R'.diagram.marks j') := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hBz]
      exact (h.mark_iff z hz.1).1 hz.2
    · intro hp
      have hp' := R'.diagram.marks_sub j' hp
      rw [image_sphere h.pos' h.disc_eq', ← hBs] at hp'
      obtain ⟨z, hz, rfl⟩ := hp'
      rw [hBz] at hp
      exact ⟨z, ⟨hz, (h.mark_iff z hz).2 hp⟩, rfl⟩
  have hz' : z ∈ sphere (0 : ℂ) 1 \ {z ∈ sphere (0 : ℂ) 1 | c + r * z ∈ R.diagram.marks j} :=
    ⟨hz, fun h => hzm h.2⟩
  have h1 := mem_connectedComponentIn_of_fixed (ψ := (A.trans φ).trans B.symm) (by
    change B.symm ∘ φ ∘ A '' closedBall 0 1 = closedBall 0 1
    rw [image_comp, image_comp, hAd, hd, ← hBd, ← image_comp, B.symm_comp_self, image_id])
    (fun ⟨m, hm⟩ => ⟨m, hm, diffeo_differentiableAt hψ m, hψ.2.2 m⟩) (fun z hz => hz.1)
      (fun z hz => by
      rw [Homeomorph.trans_apply, B.symm_apply_eq, Homeomorph.trans_apply, hAz, hBz]
      exact h.apply_mark hφ hd hm hs hz.2) hz'
  have h2 := mem_image_of_mem B h1
  rw [B.image_connectedComponentIn hz', image_sdiff B.injective, hBs, hM, hBz,
    Homeomorph.trans_apply, B.apply_symm_apply, Homeomorph.trans_apply, hAz] at h2
  exact h2

end IsSameDisc

end Transport

/-! ### Diffeomorphic tangles of pictures

Let two tangles of the planar operad be cut out of drawings of pictures, and let a diffeomorphism
carry the one tangle onto the other. Then it carries the discs of the one drawing, their marked
points and the intervals between these onto the corresponding ones of the other drawing. -/

section PictureMap

variable {ι : Type} {X : ι → Colour} {Y : Colour} {n : ℕ} {T T' : Picture X Y} {e : ι ≃ Fin n}
  {v v' : ι → ℂ} {ρ ρ' : ι → ℝ} {S S' : Set ℂ} {R R' : PlanarTangle}

/-- The outer disc of a diagram is the closed unit disc. -/
theorem disc_zero (D : PlanarDiagram) : D.disc 0 = closedBall 0 1 := by
  rw [PlanarDiagram.disc, D.chart_zero]
  exact image_id _

/-- The rays to the marked points are kept by dilations. -/
theorem mul_mem_cone_iff {r : ℝ} (hr : 0 < r) {m : ℕ} {z : ℂ} : r * z ∈ cone m ↔ z ∈ cone m := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine or_congr (mul_eq_zero_iff_left hr') (exists_congr fun j => and_congr_right fun _ =>
    ⟨?_, ?_⟩)
  · rintro ⟨t, ht, h⟩
    refine ⟨r⁻¹ * t, by positivity, ?_⟩
    rw [Complex.ofReal_mul, mul_assoc, ← h, Complex.ofReal_inv, inv_mul_cancel_left₀ hr']
  · rintro ⟨t, ht, h⟩
    exact ⟨r * t, by positivity, by rw [h, Complex.ofReal_mul, mul_assoc]⟩

/-- A homeomorphism that carries discs onto discs carries what is left of the unit disc onto what is
left of it. -/
theorem HasRoundDiscs.image_holed {X' : ι → Colour} (h : HasRoundDiscs X v ρ S)
    (h' : HasRoundDiscs X' v' ρ' S') {φ : ℂ ≃ₜ ℂ} (hB : φ '' closedBall 0 1 = closedBall 0 1)
    (hd : ∀ i, φ '' closedBall (v i) (ρ i) = closedBall (v' i) (ρ' i)) :
    φ '' holed v ρ = holed v' ρ' := by
  have h1 : ∀ i, φ '' ball (v i) (ρ i) = ball (v' i) (ρ' i) := fun i => by
    rw [← interior_closedBall _ (h.pos i).ne', ← interior_closedBall _ (h'.pos i).ne', ← hd,
      φ.image_interior]
  rw [holed, holed, image_sdiff φ.injective, hB, image_iUnion]
  simp_rw [h1]

/-- A homeomorphism that fixes all points outside the unit disc keeps the unit disc. -/
theorem image_ball_of_forall_eq {φ : ℂ ≃ₜ ℂ} (hφ : ∀ z, 1 ≤ ‖z‖ → φ z = z) :
    φ '' ball 0 1 = ball 0 1 ∧ φ '' closedBall 0 1 = closedBall 0 1 := by
  have h1 : φ '' ball 0 1 = ball 0 1 := by
    ext p
    obtain ⟨p, rfl⟩ := φ.surjective p
    rw [φ.injective.mem_set_image, mem_ball_zero_iff, mem_ball_zero_iff, ← not_le, ← not_le]
    exact not_congr ⟨fun hp => by rwa [hφ p hp], fun hp => by rwa [φ.injective (hφ _ hp)] at hp⟩
  exact ⟨h1, by rw [← closure_ball (0 : ℂ) one_ne_zero, φ.image_closure, h1]⟩

namespace IsRoundDrawing

/-- The points of a drawing on the boundary circle of the disc of a vertex. -/
theorem add_mul_mem_iff (h : IsRoundDrawing T v ρ S) (i : ι) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    v i + ρ i * z ∈ S ↔ z ∈ cone (2 * (X i).2) := by
  rw [h.mem_iff i, add_sub_cancel_left, mul_mem_cone_iff (h.pos i)]
  rw [mem_closedBall, IsSameDisc.dist_eq (h.pos i), mem_sphere_zero_iff_norm.1 hz]
  linarith [h.pos i]

/-- The points of a drawing on the unit circle. -/
theorem mem_iff_of_mem_sphere (h : IsRoundDrawing T v ρ S) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    z ∈ S ↔ 1 / 2 ≤ z.im ∧ z.re ∈ ends (2 * Y.2) := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 := Complex.sq_norm z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.normSq_apply] at h1
    linarith
  constructor
  · intro hzS
    have h1 := abs_lt.1 (h.isDrawing.abs_re_lt z hzS)
    rcases le_or_gt (1 / 2) z.im with h2 | h2
    · exact ⟨h2, (h.isDrawing.above z h2).1 hzS⟩
    · refine absurd ((h.isDrawing.below z ?_).1 hzS) (notMem_empty _)
      nlinarith
  · rintro ⟨h1, h2⟩
    exact (h.isDrawing.above z h1).2 h2

end IsRoundDrawing

namespace IsCutOut

/-- The boundary circles of the discs about the vertices belong to the rest of the unit disc. -/
theorem sphere_subset (h : IsRoundDrawing T v ρ S) (i : ι) : sphere (v i) (ρ i) ⊆ holed v ρ := by
  have h2 : ∀ i, ρ i ≤ 2 * ρ i := fun i => by linarith [h.pos i]
  intro z hz
  have hz' : z ∈ closedBall (v i) (2 * ρ i) := closedBall_subset_closedBall (h2 i)
    (sphere_subset_closedBall hz)
  refine ⟨ball_subset_closedBall (h.subset_ball i hz'), fun hz₀ => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz₀
  by_cases hki : k = i
  · subst hki
    exact (mem_ball.1 hk).ne (mem_sphere.1 hz)
  · exact disjoint_left.1 (h.disjoint hki) (closedBall_subset_closedBall (h2 k)
      (ball_subset_closedBall hk)) hz'

end IsCutOut

namespace IsDiagramCutOut

variable {D : PlanarDiagram} {B : Set ℂ}

/-- The marked points of the disc of a vertex. -/
theorem marks_eq (h : IsDiagramCutOut T e v ρ S D B) {i : ι} {j : Fin (D.n + 1)}
    (hj : (j : ℕ) = e i + 1) : (D.marks j : Set ℂ) = S ∩ sphere (v i) (ρ i) := by
  rw [coe_marks, IsSameDisc.image_sphere (h.pos i) (h.disc_eq i j hj), h.support_eq, inter_assoc,
    inter_eq_right.2 (IsCutOut.sphere_subset h.toIsRoundDrawing i)]

/-- The marked points of the unit disc. -/
theorem outer_marks_eq (h : IsDiagramCutOut T e v ρ S D B) :
    (D.marks 0 : Set ℂ) = S ∩ sphere 0 1 := by
  have h1 : sphere (0 : ℂ) 1 ⊆ holed v ρ := fun z hz => by
    refine ⟨sphere_subset_closedBall hz, fun hz' => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
    have h2 := h.subset_ball i (closedBall_subset_closedBall (by linarith [h.pos i])
      (ball_subset_closedBall hi))
    exact (mem_ball_zero_iff.1 h2).ne (mem_sphere_zero_iff_norm.1 hz)
  rw [coe_marks, IsSameDisc.image_sphere one_pos (disc_zero _), h.support_eq, inter_assoc,
    inter_eq_right.2 h1]

end IsDiagramCutOut

namespace IsCutOut

/-- The marked points of the discs of a vertex in two drawings correspond. -/
theorem isSameDisc {Y' : Colour} {n' : ℕ} {T' : Picture X Y'} {e' : ι ≃ Fin n'}
    (h : IsCutOut T e v ρ S R) (h' : IsCutOut T' e' v' ρ' S' R') {i : ι}
    {j : Fin (R.diagram.n + 1)} {j' : Fin (R'.diagram.n + 1)} (hj : (j : ℕ) = e i + 1)
    (hj' : (j' : ℕ) = e' i + 1) : IsSameDisc R R' j j' (v i) (v' i) (ρ i) (ρ' i) where
  pos := h.pos i
  pos' := h'.pos i
  disc_eq := h.disc_eq i j hj
  disc_eq' := h'.disc_eq i j' hj'
  mark_iff z hz := by
    rw [← Finset.mem_coe, ← Finset.mem_coe, h.marks_eq hj, h'.marks_eq hj', mem_inter_iff,
      mem_inter_iff, h.add_mul_mem_iff i hz, h'.add_mul_mem_iff i hz,
      IsSameDisc.mem_sphere_iff (h.pos i), IsSameDisc.mem_sphere_iff (h'.pos i)]
  star hc := by
    have hX : (X i).2 ≠ 0 := fun hX => by
      have h1 : R.diagram.marks j = ∅ := by
        rw [← Finset.coe_eq_empty, h.marks_eq hj]
        refine eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨z, rfl, -⟩ := IsSameDisc.exists_eq (h.pos i) (v i) p
        have hz := (IsSameDisc.mem_sphere_iff (h.pos i)).1 hp.2
        rcases (h.add_mul_mem_iff i hz).1 hp.1 with rfl | ⟨k, hk, -⟩
        · simp at hz
        · rw [hX] at hk
          exact Nat.not_lt_zero k hk
      have h2 := R.diagram.card_marks j
      rw [h1, Finset.card_empty] at h2
      omega
    obtain ⟨z, hz, him, hcard⟩ := h.star i j hj hX
    obtain ⟨z', hz', him', hcard'⟩ := h'.star i j' hj' hX
    exact ⟨z, hz, z', hz', him, him', hcard.trans hcard'.symm⟩

/-- The marked points of the unit disc in two drawings correspond. -/
theorem isSameDisc_zero (h : IsCutOut T e v ρ S R) (h' : IsCutOut T' e v' ρ' S' R') :
    IsSameDisc R R' 0 0 0 0 1 1 where
  pos := one_pos
  pos' := one_pos
  disc_eq := disc_zero _
  disc_eq' := disc_zero _
  mark_iff z hz := by
    rw [Complex.ofReal_one, one_mul, zero_add, ← Finset.mem_coe, ← Finset.mem_coe,
      h.outer_marks_eq, h'.outer_marks_eq, mem_inter_iff, mem_inter_iff, h.mem_iff_of_mem_sphere hz,
      h'.mem_iff_of_mem_sphere hz]
  star hc := by
    have hY : Y.2 ≠ 0 := fun hY => by
      have h1 : R.diagram.marks 0 = ∅ := by
        rw [← Finset.coe_eq_empty, h.outer_marks_eq]
        refine eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨-, k, hk, -⟩ := (h.mem_iff_of_mem_sphere hp.2).1 hp.1
        rw [hY] at hk
        exact Nat.not_lt_zero k hk
      have h2 := R.diagram.card_marks 0
      rw [h1, Finset.card_empty] at h2
      omega
    obtain ⟨z, hz, him, hcard⟩ := h.outer_star hY
    obtain ⟨z', hz', him', hcard'⟩ := h'.outer_star hY
    exact ⟨z, hz, z', hz', him, him', hcard.trans hcard'.symm⟩

/-- **A diffeomorphism between the tangles of two pictures identifies their drawings.** -/
theorem exists_isPictureMap (h : IsCutOut T e v ρ S R) (h' : IsCutOut T' e v' ρ' S' R')
    (hE : R.Equiv R') : ∃ φ, IsPictureMap v ρ S v' ρ' S' φ := by
  obtain ⟨φ, hφ, hB, hn, hi, hs, -⟩ := hE
  have hlt : ∀ i, (e i : ℕ) + 1 < R.diagram.n + 1 := fun i => by
    rw [h.card_eq]
    exact Nat.succ_lt_succ (e i).2
  have hlt' : ∀ i, (e i : ℕ) + 1 < R'.diagram.n + 1 := fun i => by
    rw [h'.card_eq]
    exact Nat.succ_lt_succ (e i).2
  have hdisc : ∀ i, φ '' closedBall (v i) (ρ i) = closedBall (v' i) (ρ' i) := fun i => by
    rw [← h.disc_eq i ⟨_, hlt i⟩ rfl, ← h'.disc_eq i ⟨_, hlt' i⟩ rfl]
    exact (hi _ _ rfl).1
  have hholed : φ '' holed v ρ = holed v' ρ' := h.image_holed h'.toHasRoundDiscs hB hdisc
  refine ⟨φ, hB, hdisc, fun z hz => ?_, fun z hz hzS => ?_, fun z hz hzS => ?_,
    fun i z hz hzS => ?_, fun i z hz hzS => ?_⟩
  · rw [← and_iff_left (a := z ∈ S) hz,
      ← and_iff_left (a := φ z ∈ S') (hholed ▸ mem_image_of_mem φ hz),
      ← mem_inter_iff, ← mem_inter_iff, ← h.support_eq, ← h'.support_eq, ← hs,
      φ.injective.mem_set_image]
  · have h1 := (h.isSameDisc_zero h').apply_mark hφ (hi 0 0 rfl).1 (hi 0 0 rfl).2.2.1
      (hi 0 0 rfl).2.2.2 (z := z) (by
        rw [Complex.ofReal_one, one_mul, zero_add, ← Finset.mem_coe, h.outer_marks_eq]
        exact ⟨hzS, hz⟩)
    simpa using h1
  · have h1 := (h.isSameDisc_zero h').apply_gap hφ (hi 0 0 rfl).1 (hi 0 0 rfl).2.2.1
      (hi 0 0 rfl).2.2.2 hz (by
        rw [Complex.ofReal_one, one_mul, zero_add, ← Finset.mem_coe, h.outer_marks_eq]
        exact fun h => hzS h.1)
    rw [h'.outer_marks_eq, sdiff_inter_self_eq_sdiff] at h1
    simpa using h1
  · have h1 := hi ⟨_, hlt i⟩ ⟨_, hlt' i⟩ rfl
    refine (h.isSameDisc h' rfl rfl).apply_mark hφ h1.1 h1.2.2.1 h1.2.2.2 ?_
    rw [← Finset.mem_coe, h.marks_eq rfl]
    exact ⟨hzS, (IsSameDisc.mem_sphere_iff (h.pos i)).2 hz⟩
  · have h1 := hi ⟨_, hlt i⟩ ⟨_, hlt' i⟩ rfl
    have h2 := (h.isSameDisc h' rfl rfl).apply_gap hφ h1.1 h1.2.2.1 h1.2.2.2 hz (by
      rw [← Finset.mem_coe, h.marks_eq rfl]
      exact fun h => hzS h.1)
    rwa [h'.marks_eq rfl, sdiff_inter_self_eq_sdiff] at h2

end IsCutOut

end PictureMap

end FurtherNotions.PlanarIsotopy
