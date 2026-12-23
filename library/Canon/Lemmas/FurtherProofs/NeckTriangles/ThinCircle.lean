/-
A circle near the lower circle of the torus.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.TorusModel

/-!
# Thin circles

The graph of `h` times a fixed height over the lower circle of the torus of two angles is, for
`0 < h ≤ 1`, a circle that meets the lower circle transversally at the angles `± π / 2` and the
upper circle once, and misses the disc at which the connected sum is formed.  The height has the
signs of the cosine and is linear near its zeros.  The three circles are curves of a stabilised
triple: no two of one family, pairwise transverse, without triple points and none separating.

## Main definitions

* `FurtherProofs.NeckTriangles.IsTorusSystem`: the curves of a stabilised multi-diagram.
* `FurtherProofs.NeckTriangles.thinLower`: the graph.
* `FurtherProofs.NeckTriangles.thinTriple`: the three circles.

## Main results

* `FurtherProofs.NeckTriangles.isTorusSystem_thinTriple`: they are such curves.
-/

open Set Metric Complex HeegaardFloer Function
open scoped Real Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle AngleTorus

/-- One circle of the torus for each of `n` families: smooth circles off the coordinate at the
puncture with connected complements, pairwise transverse and without triple points. -/
structure IsTorusSystem {n : ℕ} (δ : Fin n → Circle → AngleTorus) : Prop where
  /-- They are smooth. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => δ i (Circle.exp θ)
  /-- They are injective. -/
  injective : ∀ i, Injective (δ i)
  /-- They are regular. -/
  velocity_ne_zero : ∀ i s, velocity (δ i) s ≠ 0
  /-- They avoid the coordinate at the puncture. -/
  notMem : ∀ i t, δ i t ∉ (torusCoordinates.coord 0).source
  /-- None separates the torus. -/
  isPreconnected_compl : ∀ i, IsPreconnected (range (δ i))ᶜ
  /-- They are closed. -/
  isClosed_range : ∀ i, IsClosed (range (δ i))
  /-- Two of them are transverse. -/
  transverse : ∀ i j, i ≠ j → ∀ s t, δ i s = δ j t →
    (conj (velocity (δ i) s) * velocity (δ j) t).im ≠ 0
  /-- No point is on three of them. -/
  no_triple_point : ∀ i j l, i ≠ j → j ≠ l → i ≠ l →
    range (δ i) ∩ range (δ j) ∩ range (δ l) = ∅

/-- The height of the thin circles over an angle: the height of the lenses a quarter turn on. -/
def thinHeight (θ : ℝ) : ℝ := lensHeight (θ + π / 2)

/-- The height is the profile of the cosine. -/
theorem thinHeight_eq (θ : ℝ) : thinHeight θ = profile (Real.cos θ) := by
  rw [thinHeight, lensHeight, Real.sin_add_pi_div_two]

/-- The height is smooth. -/
theorem contDiff_thinHeight : ContDiff ℝ ∞ thinHeight :=
  contDiff_lensHeight.comp (contDiff_id.add contDiff_const)

/-- The height is at most one in absolute value. -/
theorem abs_thinHeight_le_one (θ : ℝ) : |thinHeight θ| ≤ 1 := abs_lensHeight_le_one _

/-- The height at the angle zero. -/
theorem thinHeight_zero : thinHeight 0 = 1 := by
  rw [thinHeight_eq, Real.cos_zero, profile_one]

/-- **The thin circle**: the graph of `h` times the height over the lower circle. -/
def thinLower (h : ℝ) (t : Circle) : AngleTorus :=
  AngleTorus.mk t (Circle.exp (h * profile (t : ℂ).re))

/-- The thin circle along an angle is the projection of the graph. -/
theorem thinLower_exp (h θ : ℝ) :
    thinLower h (Circle.exp θ) = proj ((θ : ℂ) + ((h * thinHeight θ : ℝ) : ℂ) * I) := by
  rw [proj_ofReal_add, thinLower, thinHeight_eq, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The thin circle is continuous. -/
theorem continuous_thinLower (h : ℝ) : Continuous (thinLower h) :=
  AngleTorus.continuous_mk continuous_id
    (Circle.exp.continuous.comp (continuous_const.mul
      (contDiff_profile.continuous.comp (continuous_re.comp continuous_subtype_val))))

/-- The thin circle is a smooth curve. -/
theorem contMDiff_thinLower (h : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => thinLower h (Circle.exp θ) :=
  AngleTorus.contMDiff_of_eq_proj
    (φ := fun θ : ℝ => (θ : ℂ) + ((h * thinHeight θ : ℝ) : ℂ) * I) (thinLower_exp h)
    (Complex.ofRealCLM.contDiff.add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_thinHeight)).mul
        contDiff_const))

/-- The derivative of the graph along the angle. -/
theorem hasDerivAt_thinGraph (h a : ℝ) :
    HasDerivAt (fun θ : ℝ => ((a + θ : ℝ) : ℂ) + ((h * thinHeight (a + θ) : ℝ) : ℂ) * I)
      (1 + ((h * deriv thinHeight a : ℝ) : ℂ) * I) 0 := by
  have h1 : HasDerivAt (fun θ : ℝ => ((a + θ : ℝ) : ℂ)) (1 : ℝ) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add a).ofReal_comp
  have h2 : HasDerivAt (fun θ : ℝ => h * thinHeight (a + θ)) (h * deriv thinHeight a) 0 := by
    have hd : HasDerivAt thinHeight (deriv thinHeight a) (a + 0) := by
      rw [add_zero]
      exact ((contDiff_thinHeight.differentiable (by simp)) a).hasDerivAt
    exact (hd.comp_const_add a 0).const_mul h
  have h12 := h1.fun_add (h2.ofReal_comp.mul_const I)
  rwa [ofReal_one] at h12

/-- The velocity of the thin circle. -/
theorem velocity_thinLower (h : ℝ) (s : Circle) :
    velocity (thinLower h) s = 1 + ((h * deriv thinHeight (s : ℂ).arg : ℝ) : ℂ) * I :=
  AngleTorus.deriv_chartAt_of_eq_proj (fun θ => by
    rw [← thinLower_exp, Circle.exp_add, Circle.exp_arg]) (hasDerivAt_thinGraph h _)

/-- The thin circle lies in the band about the lower circle. -/
theorem thinLower_mem_handleCore {h : ℝ} (hh : |h| ≤ 1) (t : Circle) :
    thinLower h t ∈ handleCore := by
  refine ⟨h * profile (t : ℂ).re, ?_, rfl⟩
  have h1 : |profile (t : ℂ).re| ≤ 1 := by
    have := abs_thinHeight_le_one (t : ℂ).arg
    rwa [thinHeight_eq, Complex.cos_arg (Circle.coe_ne_zero t), Circle.norm_coe, div_one] at this
  refine abs_le.1 ?_
  rw [abs_mul]
  exact mul_le_one₀ hh (abs_nonneg _) h1

/-- The thin circle misses the disc of the sum. -/
theorem thinLower_notMem_torusCoord_source {h : ℝ} (hh : |h| ≤ 1) (t : Circle) :
    thinLower h t ∉ (torusCoordinates.coord 0).source := fun hm =>
  Set.disjoint_left.1 disjoint_torusCoord_source_handleCore hm (thinLower_mem_handleCore hh t)

/-- The torus without the thin circle is connected. -/
theorem isPreconnected_compl_thinLower (h : ℝ) : IsPreconnected (range (thinLower h))ᶜ := by
  have hc : Continuous fun q : Circle × Circle =>
      AngleTorus.mk q.1 (q.2 * Circle.exp (h * profile (q.1 : ℂ).re)) :=
    AngleTorus.continuous_mk _root_.continuous_fst (_root_.continuous_snd.mul
      (Circle.exp.continuous.comp (continuous_const.mul (contDiff_profile.continuous.comp
        (continuous_re.comp (continuous_subtype_val.comp _root_.continuous_fst))))))
  have e : (range (thinLower h))ᶜ =
      (fun q : Circle × Circle => AngleTorus.mk q.1 (q.2 * Circle.exp (h * profile (q.1 : ℂ).re))) ''
        (univ ×ˢ {1}ᶜ) := by
    ext q
    constructor
    · intro hq
      refine ⟨(q.1, q.2 / Circle.exp (h * profile (q.1 : ℂ).re)),
        ⟨mem_univ _, fun h1 => hq ⟨q.1, ?_⟩⟩, ?_⟩
      · exact Prod.ext rfl (div_eq_one.1 (mem_singleton_iff.1 h1)).symm
      · exact Prod.ext rfl (div_mul_cancel _ _)
    · rintro ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩ ⟨t, ht⟩
      obtain rfl : t = a := congrArg Prod.fst ht
      exact hb (mul_eq_right.1 (congrArg Prod.snd ht).symm)
  rw [e]
  exact (isPreconnected_univ.prod isPreconnected_compl_one).image _ hc.continuousOn

/-- Where the thin circle meets the lower one the cosine of the angle vanishes. -/
theorem cos_arg_eq_zero_of_mem {h : ℝ} (h0 : h ≠ 0) (hh : |h| ≤ 1) {s t : Circle}
    (he : torusLower s = thinLower h t) : s = t ∧ Real.cos (t : ℂ).arg = 0 := by
  refine ⟨congrArg Prod.fst he, ?_⟩
  have h1 : h * thinHeight (t : ℂ).arg = 0 := by
    refine eq_zero_of_exp_eq_one ?_ ?_
    · have h2 : (1 : Circle) = Circle.exp (h * profile (t : ℂ).re) := congrArg Prod.snd he
      rw [thinHeight_eq, Complex.cos_arg (Circle.coe_ne_zero t), Circle.norm_coe, div_one, ← h2]
    · rw [abs_mul]
      have := mul_le_one₀ hh (abs_nonneg _) (abs_thinHeight_le_one (t : ℂ).arg)
      linarith [Real.two_le_pi]
  have h2 := (mul_eq_zero.1 h1).resolve_left h0
  rwa [thinHeight, lensHeight_eq_zero_iff, Real.sin_add_pi_div_two] at h2

/-- The slope of the height at a zero of the cosine is one or minus one. -/
theorem deriv_thinHeight_of_cos_eq_zero {θ : ℝ} (hθ : Real.cos θ = 0) :
    deriv thinHeight θ = 1 ∨ deriv thinHeight θ = -1 := by
  have hs : Real.sin (θ + π / 2) = 0 := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 hs
  have e : deriv thinHeight θ = deriv lensHeight (θ + π / 2) :=
    deriv_comp_add_const (f := lensHeight) (π / 2) θ
  rw [e, ← hj, deriv_lensHeight_int_mul_pi]
  rcases Int.even_or_odd j with h | h
  · exact Or.inl h.neg_one_zpow
  · exact Or.inr h.neg_one_zpow

/-- **The three circles of a thin triple**: the lower circle, the thin one and the upper one. -/
def thinTriple (h : ℝ) : Fin 3 → Circle → AngleTorus := ![torusLower, thinLower h, torusUpper]

/-- **The thin triple is a system of curves.** -/
theorem isTorusSystem_thinTriple {h : ℝ} (h0 : h ≠ 0) (hh : |h| ≤ 1) :
    IsTorusSystem (thinTriple h) := by
  have hl : ∀ s, velocity torusLower s = 1 := AngleTorus.deriv_chartAt_fst 1
  have hu : ∀ s, velocity torusUpper s = I := AngleTorus.deriv_chartAt_snd 1
  -- the crossings of two of the circles
  have h01 : ∀ s t, torusLower s = thinLower h t →
      (conj (velocity torusLower s) * velocity (thinLower h) t).im ≠ 0 := fun s t he => by
    rw [hl, velocity_thinLower]
    rcases deriv_thinHeight_of_cos_eq_zero (cos_arg_eq_zero_of_mem h0 hh he).2 with h' | h' <;>
      simpa [h'] using h0
  have hswap : ∀ a b : ℂ, (conj a * b).im ≠ 0 → (conj b * a).im ≠ 0 := fun a b hab => by
    have e : conj b * a = conj (conj a * b) := by simp [mul_comm]
    rw [e, conj_im]
    exact neg_ne_zero.2 hab
  have h02 : ∀ s t, (conj (velocity torusLower s) * velocity torusUpper t).im ≠ 0 := fun s t => by
    rw [hl, hu]
    simp
  have h12 : ∀ s t, (conj (velocity (thinLower h) s) * velocity torusUpper t).im ≠ 0 :=
    fun s t => by
      rw [velocity_thinLower, hu]
      simp
  have htriple : ∀ p, p ∈ range torusLower → p ∈ range (thinLower h) → p ∉ range torusUpper := by
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩ ⟨r, hr⟩
    obtain ⟨rfl, hc⟩ := cos_arg_eq_zero_of_mem h0 hh ht.symm
    have h1 : (1 : Circle) = s := congrArg Prod.fst hr
    rw [← h1] at hc
    simp at hc
  have hall : ∀ p, ¬ ∀ i, p ∈ range (thinTriple h i) := fun p hp => htriple p (hp 0) (hp 1) (hp 2)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i j hij => ?_, fun i j l hij hjl hil => eq_empty_of_forall_notMem fun p hp => hall p
      fun m => ?_⟩
  · fin_cases i
    exacts [AngleTorus.contMDiff_fst 1, contMDiff_thinLower h, AngleTorus.contMDiff_snd 1]
  · fin_cases i
    exacts [fun _ _ h => congrArg Prod.fst h, fun _ _ h => congrArg Prod.fst h,
      fun _ _ h => congrArg Prod.snd h]
  · fin_cases i
    · exact fun s => by
        show velocity torusLower s ≠ 0
        rw [hl]
        exact one_ne_zero
    · exact fun s hs => by
        have hs' : velocity (thinLower h) s = 0 := hs
        rw [velocity_thinLower] at hs'
        simpa using congrArg Complex.re hs'
    · exact fun s => by
        show velocity torusUpper s ≠ 0
        rw [hu]
        exact I_ne_zero
  · fin_cases i
    exacts [fun t => (mk_notMem_torusCoord_source t).1, thinLower_notMem_torusCoord_source hh,
      fun t => (mk_notMem_torusCoord_source t).2]
  · fin_cases i
    exacts [isPreconnected_compl_torusLower.1, isPreconnected_compl_thinLower h,
      isPreconnected_compl_torusLower.2]
  · fin_cases i
    exacts [(isCompact_range (AngleTorus.continuous_mk continuous_id continuous_const)).isClosed,
      (isCompact_range (continuous_thinLower h)).isClosed,
      (isCompact_range (AngleTorus.continuous_mk continuous_const continuous_id)).isClosed]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h01, fun s t _ => h02 s t, fun s t he => hswap _ _ (h01 t s he.symm),
      absurd rfl hij, fun s t _ => h12 s t, fun s t _ => hswap _ _ (h02 t s),
      fun s t _ => hswap _ _ (h12 t s), absurd rfl hij]
  · obtain rfl | rfl | rfl : m = i ∨ m = j ∨ m = l := by omega
    exacts [hp.1.1, hp.1.2, hp.2]

end FurtherProofs.NeckTriangles

end
