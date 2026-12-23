/-
A map that describes the Hopf link of two great circles with its arc.
-/
import Canon.Lemmas.InstantonFloer.GreatDisk
import Canon.Lemmas.Lasagna.SphereSquare.UnitPoint
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.FurtherProofs.SingularDetection.HopfMap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The Hopf map of two great circles

In complex coordinates `(z, z')` the Hopf link of two great circles is where one coordinate is `0`
and its arc is where both are real and not negative, so the coordinates describe it.  Scaled, they
are on the circle on a collar of the torus between the two great circles.

## Main results

* `FurtherProofs.InstantonKnot.isHopfMap_greatDisk`: complex coordinates are a Hopf map of the
  Hopf link with its arc.
* `FurtherProofs.InstantonKnot.exists_isHopfMap_greatDisk`: a Hopf map of the Hopf link with its
  arc that is the identity of the torus on the collar.
-/

open scoped Manifold ContDiff ComplexOrder
open Set Metric Lasagna.SphereSquare

noncomputable section

namespace FurtherProofs.InstantonKnot

open FarTopology.Excision
open SingularInstanton (greatDisk)

/-- A positive smooth function that is the inverse of the square root away from `0`. -/
theorem exists_contDiff_eq_inv_sqrt : ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ s, 0 < r s) ∧
    ∀ s, 1 / 10 ≤ s → r s = (√s)⁻¹ := by
  let h : ℝ → ℝ := fun s => Real.smoothTransition (10 * s)
  have hh : ContDiff ℝ ∞ h := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hu : ∀ s, 0 < h s * s + (1 - h s) := by
    intro s
    rcases le_or_gt s 0 with hs | hs
    · rw [show h s = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    · have h0 : 0 < h s := Real.smoothTransition.pos_of_pos (by linarith)
      have h1 : h s ≤ 1 := Real.smoothTransition.le_one _
      nlinarith [mul_pos h0 hs]
  refine ⟨fun s => (√(h s * s + (1 - h s)))⁻¹,
    (ContDiff.sqrt ((hh.mul contDiff_id).add (contDiff_const.sub hh)) fun s => (hu s).ne').inv
      fun s => (Real.sqrt_pos.2 (hu s)).ne', fun s => inv_pos.2 (Real.sqrt_pos.2 (hu s)),
    fun s hs => ?_⟩
  simp [show h s = 1 from Real.smoothTransition.one_of_one_le (by linarith)]

section Surjective

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A function with surjective derivative that vanishes on the radius has surjective derivative on
the sphere. -/
theorem surjective_mfderiv_sphere {F : EuclideanSpace ℝ (Fin 4) → V}
    {F' : EuclideanSpace ℝ (Fin 4) →L[ℝ] V} (h : HasFDerivAt F F' x) (hx : F' x = 0)
    (hs : Function.Surjective F') : Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V)
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => F y) x) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  intro w
  obtain ⟨v, rfl⟩ := hs w
  have h0 : inner ℝ (x : EuclideanSpace ℝ (Fin 4))
      (v - inner ℝ (x : EuclideanSpace ℝ (Fin 4)) v • (x : EuclideanSpace ℝ (Fin 4))) = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    ring
  obtain ⟨u, hu⟩ := Manifold.exists_mfderiv_comp_coe_sphere_eq (n := 3) F x h.differentiableAt h0
  refine ⟨u, hu.trans ?_⟩
  rw [h.fderiv, map_sub, map_smul, hx, smul_zero, sub_zero]

/-- The derivative of a multiple of a linear map at a point that this map kills. -/
theorem hasFDerivAt_smul_of_eq_zero {ρ : EuclideanSpace ℝ (Fin 4) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] V} {p : EuclideanSpace ℝ (Fin 4)} (hp : L p = 0) :
    HasFDerivAt (fun q => ρ q • L q) (ρ p • L) p := by
  have h := ((hρ.differentiable (by simp)) p).hasFDerivAt.smul (L.hasFDerivAt (x := p))
  rwa [hp, ContinuousLinearMap.smulRight_zero, add_zero] at h

end Surjective

/-- The complex coordinates of a point. -/
theorem complexCoords_eq_mk (p : EuclideanSpace ℝ (Fin 4)) :
    complexCoords p = (⟨p 0, p 1⟩, ⟨p 2, p 3⟩) := rfl

/-- The points of the Hopf link in complex coordinates. -/
theorem mem_greatDisk_link_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ greatDisk.arcLink.toTwistedLink.link ↔
      (complexCoords x).2 = 0 ∨ (complexCoords x).1 = 0 := by
  have hx : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
    rw [← Knot.norm_sq_eq_sum_four, norm_eq_of_mem_sphere, one_pow]
  have hp : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∃ t, Real.cos t = a ∧ Real.sin t = b := by
    intro a b h
    have h1 : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      linarith
    have h0 : (⟨a, b⟩ : ℂ) ≠ 0 := fun h => by simp [h] at h1
    exact ⟨Complex.arg ⟨a, b⟩, by rw [Complex.cos_arg h0, h1, div_one],
      by rw [Complex.sin_arg, h1, div_one]⟩
  show x ∈ greatDisk.arcLink.link.carrier ↔ _
  rw [SingularInstanton.greatDisk_arcLink_link, Knot.Link.carrier, mem_iUnion, Fin.exists_fin_two,
    complexCoords_eq_mk, Complex.ext_iff, Complex.ext_iff]
  refine or_congr ⟨?_, fun ⟨h2, h3⟩ => ?_⟩ ⟨?_, fun ⟨h0, h1⟩ => ?_⟩
  · rintro ⟨t, rfl⟩
    rw [SingularInstanton.greatHopf_link_apply, SingularInstanton.greatCircle_zero]
    exact ⟨rfl, rfl⟩
  · simp only [Complex.zero_re, Complex.zero_im] at h2 h3
    obtain ⟨t, h4, h5⟩ := hp ((x : EuclideanSpace ℝ (Fin 4)) 0)
      ((x : EuclideanSpace ℝ (Fin 4)) 1) (by rw [h2, h3] at hx; linarith)
    refine ⟨t, Subtype.ext ?_⟩
    rw [SingularInstanton.greatHopf_link_apply, SingularInstanton.greatCircle_zero]
    ext i
    fin_cases i <;> simp [h2, h3, h4, h5]
  · rintro ⟨t, rfl⟩
    rw [SingularInstanton.greatHopf_link_apply, SingularInstanton.greatCircle_one]
    exact ⟨rfl, rfl⟩
  · simp only [Complex.zero_re, Complex.zero_im] at h0 h1
    obtain ⟨t, h4, h5⟩ := hp ((x : EuclideanSpace ℝ (Fin 4)) 2)
      ((x : EuclideanSpace ℝ (Fin 4)) 3) (by rw [h0, h1] at hx; linarith)
    refine ⟨t, Subtype.ext ?_⟩
    rw [SingularInstanton.greatHopf_link_apply, SingularInstanton.greatCircle_one]
    ext i
    fin_cases i <;> simp [h0, h1, h4, h5]

/-- The points of the arc of the Hopf link in complex coordinates. -/
theorem mem_greatDisk_curve_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ greatDisk.arcLink.toTwistedLink.curve ↔
      0 ≤ (complexCoords x).2 ∧ 0 ≤ (complexCoords x).1 := by
  have hx : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
    rw [← Knot.norm_sq_eq_sum_four, norm_eq_of_mem_sphere, one_pow]
  have hs : ∀ s : ℝ, (greatDisk.arcLink.arc s : EuclideanSpace ℝ (Fin 4)) =
      !₂[(1 - s ^ 2) / (s ^ 2 + 1), 0, 2 * s / (s ^ 2 + 1), 0] := by
    intro s
    refine (SingularInstanton.coe_greatDiskMap (s : ℂ)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re, Complex.ofReal_im]
    simp
  show x ∈ greatDisk.arcLink.arc '' Icc 0 1 ↔ _
  rw [complexCoords_eq_mk, Complex.nonneg_iff, Complex.nonneg_iff]
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    rw [hs]
    have : (0 : ℝ) < s ^ 2 + 1 := by positivity
    exact ⟨⟨div_nonneg (by linarith) this.le, rfl⟩, div_nonneg (by nlinarith) this.le, rfl⟩
  · rintro ⟨⟨h2, h3⟩, h0, h1⟩
    simp only at h0 h1 h2 h3
    rw [← h1, ← h3] at hx
    refine ⟨(x : EuclideanSpace ℝ (Fin 4)) 2 / (1 + (x : EuclideanSpace ℝ (Fin 4)) 0),
      ⟨by positivity, ?_⟩, Subtype.ext ?_⟩
    · rw [div_le_one (by positivity)]
      nlinarith
    · rw [hs]
      set a := (x : EuclideanSpace ℝ (Fin 4)) 0
      set b := (x : EuclideanSpace ℝ (Fin 4)) 2
      have ha : 1 + a ≠ 0 := by positivity
      have hb : (b / (1 + a)) ^ 2 = (1 - a) / (1 + a) := by
        rw [div_pow, div_eq_div_iff (by positivity) ha]
        linear_combination (1 + a) * hx
      rw [hb, show (1 - a) / (1 + a) + 1 = 2 / (1 + a) by field_simp; ring]
      ext i
      fin_cases i
      · simp
        field_simp
        ring
      · exact h1
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        field_simp
        rfl
      · exact h3

/-- Complex coordinates in which the link and the arc are given as usual describe the Hopf link, as
do their products with positive functions. -/
theorem isHopfMap_greatDisk {A B : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ}
    {a b : EuclideanSpace ℝ (Fin 4) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha0 : ∀ p, 0 < a p) (hb0 : ∀ p, 0 < b p) (hAB : ∀ z w, ∃ p, A p = z ∧ B p = w)
    (hl : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x ∈ greatDisk.arcLink.toTwistedLink.link ↔ A x = 0 ∨ B x = 0)
    (hc : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x ∈ greatDisk.arcLink.toTwistedLink.curve ↔ 0 ≤ A x ∧ 0 ≤ B x) :
    greatDisk.arcLink.toTwistedLink.IsHopfMap
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (a x • A x, b x • B x) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  have hz : ∀ {t : ℝ} {z : ℂ}, 0 < t → (t • z = 0 ↔ z = 0) := fun ht => by
    rw [smul_eq_zero, or_iff_right ht.ne']
  have hn : ∀ {t : ℝ} {z : ℂ}, 0 < t → (0 ≤ t • z ↔ 0 ≤ z) := fun {t z} ht => by
    rw [Complex.nonneg_iff, Complex.nonneg_iff, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      smul_eq_mul, mul_nonneg_iff_of_pos_left ht, eq_comm, mul_eq_zero, or_iff_right ht.ne',
      eq_comm (a := (0 : ℝ))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((ha.smul A.contDiff).prodMk (hb.smul B.contDiff)).contMDiff.comp contMDiff_coe_sphere
  · intro (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) h
    have h2 := Prod.ext_iff.1 h
    have h3 : Function.Injective (A.prod B) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (A.prod B).toLinearMap)
        (by simp)).2 fun z => (hAB z.1 z.2).imp fun p hp => Prod.ext hp.1 hp.2
    exact ne_zero_of_mem_unit_sphere x (h3 ((Prod.ext ((hz (ha0 _)).1 h2.1)
      ((hz (hb0 _)).1 h2.2)).trans (map_zero (A.prod B)).symm))
  · exact fun x => (hl x).trans (or_congr (hz (ha0 _)).symm (hz (hb0 _)).symm)
  · exact fun x => (hc x).trans (and_congr (hn (ha0 _)).symm (hn (hb0 _)).symm)
  · intro (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) hx
    have hx' : A x = 0 := (hz (ha0 _)).1 hx
    refine surjective_mfderiv_sphere (hasFDerivAt_smul_of_eq_zero ha hx') ?_ fun w => ?_
    · rw [smul_apply, hx', smul_zero]
    · obtain ⟨p, hp, -⟩ := hAB ((a x)⁻¹ • w) 0
      exact ⟨p, by rw [smul_apply, hp, smul_inv_smul₀ (ha0 _).ne']⟩
  · intro (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) hx
    have hx' : B x = 0 := (hz (hb0 _)).1 hx
    refine surjective_mfderiv_sphere (hasFDerivAt_smul_of_eq_zero hb hx') ?_ fun w => ?_
    · rw [smul_apply, hx', smul_zero]
    · obtain ⟨p, -, hp⟩ := hAB 0 ((b x)⁻¹ • w)
      exact ⟨p, by rw [smul_apply, hp, smul_inv_smul₀ (hb0 _).ne']⟩
  · intro (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) hx _
    have hx' := (hc x).1 hx
    have hA' : (Complex.imCLM.comp A) x = 0 := (Complex.nonneg_iff.1 hx'.1).2.symm
    have hB' : (Complex.imCLM.comp B) x = 0 := (Complex.nonneg_iff.1 hx'.2).2.symm
    have hd : HasFDerivAt (fun p => ((a p • A p).im, (b p • B p).im))
        ((a x • Complex.imCLM.comp A).prod (b x • Complex.imCLM.comp B)) x := by
      simp only [Complex.smul_im]
      exact (hasFDerivAt_smul_of_eq_zero ha hA').prodMk (hasFDerivAt_smul_of_eq_zero hb hB')
    refine surjective_mfderiv_sphere hd ?_ fun w => ?_
    · rw [ContinuousLinearMap.prod_apply, smul_apply, smul_apply, hA', hB', smul_zero, smul_zero]
      rfl
    · obtain ⟨p, h1, h2⟩ := hAB ⟨0, (a x)⁻¹ * w.1⟩ ⟨0, (b x)⁻¹ * w.2⟩
      refine ⟨p, Prod.ext ?_ ?_⟩
      · show a x * (A p).im = w.1
        rw [h1, mul_inv_cancel_left₀ (ha0 _).ne']
      · show b x * (B p).im = w.2
        rw [h2, mul_inv_cancel_left₀ (hb0 _).ne']

/-- The Hopf link is described by its coordinates. -/
theorem exists_isHopfMap_greatDisk : ∃ ψ, greatDisk.arcLink.toTwistedLink.IsHopfMap ψ ∧
    ∀ k : ℝ → ℝ, (∀ s, |k s| ≤ 1) → ∀ q, ψ (hopfCollar k q) = (↑q.1.1, ↑q.1.2) := by
  obtain ⟨r, hr, h0, h1⟩ := exists_contDiff_eq_inv_sqrt
  let A : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (complexCoords : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ)
  let B : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (complexCoords : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ)
  have hA : ContDiff ℝ ∞ fun p => r (‖A p‖ ^ 2) := hr.comp (A.contDiff.norm_sq ℝ)
  have hB : ContDiff ℝ ∞ fun p => r (‖B p‖ ^ 2) := hr.comp (B.contDiff.norm_sq ℝ)
  refine ⟨fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (r (‖B x‖ ^ 2) • B x, r (‖A x‖ ^ 2) • A x), isHopfMap_greatDisk hB hA (fun _ => h0 _)
    (fun _ => h0 _) (fun z w => ⟨complexCoords.symm (w, z),
      congrArg Prod.snd (complexCoords.apply_symm_apply (w, z)),
      congrArg Prod.fst (complexCoords.apply_symm_apply (w, z))⟩) mem_greatDisk_link_iff
    mem_greatDisk_curve_iff, ?_⟩
  intro k hk q
  have hc : ∀ {c : ℝ} {z : ℂ}, ‖z‖ = 1 → 0 < c → 1 / 10 ≤ c ^ 2 →
      r (‖c • z‖ ^ 2) • c • z = z := by
    intro c z hz hc h
    rw [norm_smul, hz, mul_one, Real.norm_of_nonneg hc.le, h1 _ h, Real.sqrt_sq hc.le,
      inv_smul_smul₀ hc.ne']
  have hq : ((q.1.2 : ℂ), Real.exp (k q.2) * (q.1.1 : ℂ)) ≠ 0 := fun h =>
    q.1.2.coe_ne_zero (congrArg Prod.fst h)
  set v := complexCoords.symm ((q.1.2 : ℂ), Real.exp (k q.2) * (q.1.1 : ℂ)) with hv
  have hv2 : ‖v‖ ^ 2 = 1 + Real.exp (k q.2) ^ 2 := by
    have h2 := Complex.normSq_eq_norm_sq (q.1.2 : ℂ)
    have h3 := Complex.normSq_eq_norm_sq (Real.exp (k q.2) * (q.1.1 : ℂ))
    rw [q.1.2.norm_coe, Complex.normSq_apply] at h2
    rw [norm_mul, q.1.1.norm_coe, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.normSq_apply] at h3
    rw [Knot.norm_sq_eq_sum_four]
    show (q.1.2 : ℂ).re ^ 2 + (q.1.2 : ℂ).im ^ 2 + (Real.exp (k q.2) * (q.1.1 : ℂ)).re ^ 2 +
      (Real.exp (k q.2) * (q.1.1 : ℂ)).im ^ 2 = _
    linarith
  have e1 : (hopfCollar k q : EuclideanSpace ℝ (Fin 4)) = ‖v‖⁻¹ • v := coe_unitPoint_eq hq
  have e2 : A (hopfCollar k q) = ‖v‖⁻¹ • (q.1.2 : ℂ) := by
    rw [e1, map_smul]
    exact congrArg (fun z : ℂ × ℂ => ‖v‖⁻¹ • z.1) (complexCoords.apply_symm_apply _)
  have e3 : B (hopfCollar k q) = (‖v‖⁻¹ * Real.exp (k q.2)) • (q.1.1 : ℂ) := by
    rw [e1, map_smul, mul_smul, Complex.real_smul (x := Real.exp (k q.2))]
    exact congrArg (fun z : ℂ × ℂ => ‖v‖⁻¹ • z.2) (complexCoords.apply_symm_apply _)
  have h4 : 1 / 3 < Real.exp (k q.2) := by
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.2 (neg_le_of_abs_le (hk q.2)))
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h5 : Real.exp (k q.2) < 3 :=
    (Real.exp_le_exp.2 (le_of_abs_le (hk q.2))).trans_lt (by linarith [Real.exp_one_lt_d9])
  have h6 : 0 < ‖v‖ := norm_pos_iff.2 fun h => hq (complexCoords.symm.map_eq_zero_iff.1 h)
  refine Prod.ext ?_ ?_
  · show r (‖B (hopfCollar k q)‖ ^ 2) • B (hopfCollar k q) = q.1.1
    rw [e3]
    refine hc q.1.1.norm_coe (by positivity) ?_
    rw [mul_pow, inv_pow, hv2, inv_mul_eq_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · show r (‖A (hopfCollar k q)‖ ^ 2) • A (hopfCollar k q) = q.1.2
    rw [e2]
    refine hc q.1.2.norm_coe (by positivity) ?_
    rw [inv_pow, hv2, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)

end FurtherProofs.InstantonKnot
