/-
Polar coordinates in the thickened annulus.
-/
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Hypersurface
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Pictures
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Polar coordinates in the thickened annulus

The half-planes bounded by the axis sweep out the thickened annulus.  The open strip between the
levels `0` and `1` in each of them is parametrised by the plane, with the logarithm of the radius as
real part; near a half-plane the tangent of half the angle is the third coordinate of a window.
Almost all half-planes are transversal to a given surface and miss given points.

## Main definitions

* `FurtherNotions.AnnularCobordism.level`: the levels between `0` and `1` as a real line.
* `FurtherNotions.AnnularCobordism.polar`: the parametrisation of the half-planes.
* `FurtherNotions.AnnularCobordism.polarWindow θ`: the window around the half-plane at the angle `θ`; it
  misses only the opposite half-plane.

## Main results

* `FurtherNotions.AnnularCobordism.exists_regular_angle`: a half-plane transversal to a surface.
-/

open Set TopologicalSpace Function Manifold MeasureTheory
open scoped ContDiff Topology Real

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-! ### Levels -/

/-- The levels between `0` and `1`, parametrised by the real line. -/
def level (y : ℝ) : ℝ := 1 / 2 + Real.arctan y / π

/-- The derivative of the parametrisation of the levels. -/
theorem hasDerivAt_level (y : ℝ) : HasDerivAt level (1 / (1 + y ^ 2) / π) y :=
  ((Real.hasDerivAt_arctan y).div_const π).const_add _

/-- The parametrisation of the levels is smooth. -/
theorem contDiff_level : ContDiff ℝ ∞ level :=
  contDiff_const.add (Real.contDiff_arctan.div_const π)

/-- The parametrisation of the levels is strictly increasing. -/
theorem strictMono_level : StrictMono level := fun x y h => by
  have := div_lt_div_of_pos_right (Real.arctan_strictMono h) Real.pi_pos
  show 1 / 2 + Real.arctan x / π < 1 / 2 + Real.arctan y / π
  linarith

/-- The parametrised levels lie strictly between `0` and `1`. -/
theorem level_mem (y : ℝ) : level y ∈ Ioo (0 : ℝ) 1 := by
  have h1 : Real.arctan y / π < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two y]
  have h2 : -(1 / 2) < Real.arctan y / π := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.neg_pi_div_two_lt_arctan y]
  exact ⟨by rw [level]; linarith, by rw [level]; linarith⟩

/-- Every number strictly between `0` and `1` is a parametrised level. -/
theorem exists_level {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ y, level y = t := by
  refine ⟨Real.tan (π * (t - 1 / 2)), ?_⟩
  rw [level, Real.arctan_tan]
  · field_simp
    ring
  · nlinarith [Real.pi_pos, ht.1]
  · nlinarith [Real.pi_pos, ht.2]

/-! ### Half-planes -/

/-- The point with logarithm of the radius `x.re` at the level given by `x.im` in the half-plane at
the angle `θ`. -/
def polar (q : ℝ × ℂ) : ℂ × ℝ := (Complex.exp (q.2.re + q.1 * Complex.I), level q.2.im)

/-- Polar coordinates are a smooth map. -/
theorem contDiff_polar : ContDiff ℝ ∞ polar :=
  (((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).cexp).prodMk
      (contDiff_level.comp (Complex.imCLM.contDiff.comp contDiff_snd))

/-- Polar coordinates have a bijective differential. -/
theorem bijective_fderiv_polar (q : ℝ × ℂ) : Bijective (fderiv ℝ polar q) := by
  set L : ℝ × ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (Complex.reCLM.comp (.snd ℝ ℝ ℂ)) +
    (Complex.ofRealCLM.comp (.fst ℝ ℝ ℂ)).smulRight Complex.I with hL
  have h1 : ∀ v : ℝ × ℂ, L v = v.2.re + v.1 * Complex.I := fun v => rfl
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => Complex.exp (L q)) (Complex.exp (L q) • L) q :=
    L.hasFDerivAt.cexp
  have h3 : HasFDerivAt (fun q : ℝ × ℂ => level q.2.im)
      ((1 / (1 + q.2.im ^ 2) / π) • Complex.imCLM.comp (.snd ℝ ℝ ℂ)) q :=
    HasDerivAt.comp_hasFDerivAt (h₂ := level) (f := fun q : ℝ × ℂ => q.2.im) q
      (hasDerivAt_level q.2.im) (Complex.imCLM.comp (.snd ℝ ℝ ℂ)).hasFDerivAt
  have h4 : fderiv ℝ polar q = _ := (h2.prodMk h3).fderiv
  have h5 : 1 / (1 + q.2.im ^ 2) / π ≠ 0 := by positivity
  have h6 := Complex.exp_ne_zero (L q)
  rw [h4]
  constructor
  · intro v w h
    have h7 : Complex.exp (L q) * L v = Complex.exp (L q) * L w := congrArg Prod.fst h
    have h8 : 1 / (1 + q.2.im ^ 2) / π * v.2.im = 1 / (1 + q.2.im ^ 2) / π * w.2.im :=
      congrArg Prod.snd h
    have h9 := mul_left_cancel₀ h6 h7
    rw [h1, h1] at h9
    refine Prod.ext ?_ (Complex.ext ?_ (mul_left_cancel₀ h5 h8))
    · simpa using congrArg Complex.im h9
    · simpa using congrArg Complex.re h9
  · rintro ⟨z, t⟩
    have h7 : L ((z / Complex.exp (L q)).im, ⟨(z / Complex.exp (L q)).re,
        t / (1 / (1 + q.2.im ^ 2) / π)⟩) = z / Complex.exp (L q) :=
      (h1 _).trans (Complex.re_add_im (z / Complex.exp (L q)))
    exact ⟨_, Prod.ext ((congrArg (Complex.exp (L q) * ·) h7).trans (mul_div_cancel₀ z h6))
      (mul_div_cancel₀ t h5)⟩

/-- Polar coordinates are unique up to full turns. -/
theorem polar_eq_polar_iff {a b : ℝ} {x y : ℂ} :
    polar (a, x) = polar (b, y) ↔ x = y ∧ ∃ n : ℤ, a = b + n * (2 * π) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    exact ⟨Complex.ext (by simpa using congrArg Complex.re hn) (strictMono_level.injective h2), n,
      by simpa using congrArg Complex.im hn⟩
  · rintro ⟨rfl, n, rfl⟩
    refine Prod.ext (Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩) rfl
    push_cast
    ring

/-- The window around the half-plane at the angle `θ`. -/
def polarWindow (θ : ℝ) (q : ℂ × ℝ) : ℂ × ℝ := polar (θ + 2 * Real.arctan q.2, q.1)

/-- The profile of a point does not depend on its angle: its radius and its level are read off the
second polar coordinate. -/
theorem profile_polar (q : ℝ × ℂ) : profile (polar q) = ⟨Real.exp q.2.re, level q.2.im⟩ := by
  apply Complex.ext
  · simp [polar, Complex.norm_exp]
  · rfl

/-- Polar coordinates parametrise points of the slab over the annulus. -/
theorem polar_mem_slab (q : ℝ × ℂ) : polar q ∈ slab annulus :=
  ⟨Complex.exp_ne_zero _, level_mem _⟩

/-- The window around a half-plane is a window in the slab over the annulus. -/
theorem isWindow_polarWindow (θ : ℝ) : IsWindow (slab annulus) (polarWindow θ) where
  contDiff := contDiff_polar.comp ((contDiff_const.add (contDiff_const.mul
    (Real.contDiff_arctan.comp contDiff_snd))).prodMk contDiff_fst)
  injective := by
    rintro ⟨x, s⟩ ⟨y, t⟩ h
    obtain ⟨h1, n, h4⟩ := polar_eq_polar_iff.1 h
    have h5 : n = 0 := by
      have a1 := Real.arctan_lt_pi_div_two s
      have a2 := Real.neg_pi_div_two_lt_arctan s
      have a3 := Real.arctan_lt_pi_div_two t
      have a4 := Real.neg_pi_div_two_lt_arctan t
      have a5 := Real.pi_pos
      have b1 : (n : ℝ) < 1 := by nlinarith
      have b2 : (-1 : ℝ) < n := by nlinarith
      have b3 : n < 1 := by exact_mod_cast b1
      have b4 : -1 < n := by exact_mod_cast b2
      omega
    rw [h5, Int.cast_zero, zero_mul, add_zero] at h4
    exact Prod.ext h1 (Real.arctan_injective (by linarith))
  bijective_fderiv q := by
    have h1 : HasFDerivAt (fun q : ℂ × ℝ => θ + 2 * Real.arctan q.2)
        ((2 * (1 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℂ ℝ) q := by
      have h2 : HasDerivAt (fun t => θ + 2 * Real.arctan t) (2 * (1 / (1 + q.2 ^ 2))) q.2 :=
        ((Real.hasDerivAt_arctan q.2).const_mul 2).const_add θ
      exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t => θ + 2 * Real.arctan t) (f := Prod.snd)
        q h2 hasFDerivAt_snd
    have h2 : fderiv ℝ (polarWindow θ) q = _ := ((contDiff_polar.differentiable (by simp)
      (θ + 2 * Real.arctan q.2, q.1)).hasFDerivAt.comp q (h1.prodMk hasFDerivAt_fst)).fderiv
    have h3 : 2 * (1 / (1 + q.2 ^ 2)) ≠ 0 := by positivity
    rw [h2]
    refine (bijective_fderiv_polar _).comp ⟨fun v w h => ?_, fun v => ?_⟩
    · have h4 : 2 * (1 / (1 + q.2 ^ 2)) * v.2 = 2 * (1 / (1 + q.2 ^ 2)) * w.2 :=
        congrArg Prod.fst h
      exact Prod.ext (congrArg Prod.snd h) (mul_left_cancel₀ h3 h4)
    · refine ⟨(v.2, v.1 / (2 * (1 / (1 + q.2 ^ 2)))), Prod.ext ?_ rfl⟩
      exact mul_div_cancel₀ v.1 h3
  range_subset := by
    rintro _ ⟨q, rfl⟩
    exact polar_mem_slab _

/-- At the height `0` the window around a half-plane is the half-plane itself. -/
theorem polarWindow_zero (θ : ℝ) (x : ℂ) : polarWindow θ (x, 0) = polar (θ, x) := by
  simp [polarWindow]

/-- Near a half-plane the window around it and the window around the opposite half-plane have
opposite inverse coordinates. -/
theorem polarWindow_add_pi (θ : ℝ) (x : ℂ) {u : ℝ} (hu : u ≠ 0) :
    polarWindow (θ + π) (x, u) = polarWindow θ (x, -u⁻¹) := by
  rcases hu.lt_or_gt with h | h
  · have h1 := Real.arctan_inv_of_neg h
    have h2 : θ + π + 2 * Real.arctan u = θ + 2 * Real.arctan (-u⁻¹) := by
      rw [Real.arctan_neg, h1]
      ring
    simp only [polarWindow, h2]
  · have h1 := Real.arctan_inv_of_pos h
    have h2 : θ + π + 2 * Real.arctan u = θ + 2 * Real.arctan (-u⁻¹) + (1 : ℤ) * (2 * π) := by
      rw [Real.arctan_neg, h1]
      push_cast
      ring
    exact polar_eq_polar_iff.2 ⟨rfl, 1, h2⟩

/-- Every point between the levels lies in a half-plane. -/
theorem exists_polar {q : ℂ × ℝ} (hq : q ∈ slab annulus) : ∃ θ x, polar (θ, x) = q := by
  obtain ⟨y, hy⟩ := exists_level hq.2
  refine ⟨q.1.arg, ⟨Real.log ‖q.1‖, y⟩, Prod.ext ?_ hy⟩
  exact (Complex.exp_log hq.1)

/-- The window around a half-plane misses only the opposite half-plane. -/
theorem exists_polarWindow (θ : ℝ) {q : ℂ × ℝ} (hq : q ∈ slab annulus) :
    (∃ x, polarWindow θ (x, 0) = q) ∨ ∃ x u, polarWindow (θ + π) (x, u) = q := by
  obtain ⟨φ, x, rfl⟩ := exists_polar hq
  -- half the angle, up to half turns
  set n : ℤ := ⌊(φ - θ) / (2 * π)⌋
  have hπ := Real.two_pi_pos
  have h1 : n * (2 * π) ≤ φ - θ := (le_div_iff₀ hπ).1 (Int.floor_le _)
  have h2 : φ - θ < (n + 1) * (2 * π) := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one _)
  rcases h1.eq_or_lt with h | h
  · exact Or.inl ⟨x, by
      rw [polarWindow_zero]
      exact polar_eq_polar_iff.2 ⟨rfl, -n, by push_cast; linarith⟩⟩
  · refine Or.inr ⟨x, Real.tan ((φ - θ - n * (2 * π) - π) / 2),
      polar_eq_polar_iff.2 ⟨rfl, -n, ?_⟩⟩
    rw [Real.arctan_tan (by linarith) (by linarith)]
    push_cast
    ring

/-- **A half-plane transversal to a surface.**  It may be chosen off finitely many points. -/
theorem exists_regular_angle {X P : Set (ℂ × ℝ)} {G : ℂ × ℝ → ℝ} (hG : IsSubmersiveLevelSet X G)
    (hP : P.Finite) : ∃ θ, (∀ x, G (polar (θ, x)) = 0 →
      fderiv ℝ (fun x => G (polar (θ, x))) x ≠ 0) ∧ ∀ x, polar (θ, x) ∉ P := by
  have hF : ContDiff ℝ ∞ (G ∘ polar) := hG.contDiff.comp contDiff_polar
  have hpart : ∀ θ x, fderiv ℝ (fun x => G (polar (θ, x))) x =
      (fderiv ℝ (G ∘ polar) (θ, x)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) := fun θ x =>
    HasFDerivAt.fderiv (HasFDerivAt.comp (g := G ∘ polar) x
      (hF.differentiable (by simp) (θ, x)).hasFDerivAt (hasFDerivAt_prodMk_right θ x))
  -- the angles of the half-planes that are not transversal
  have hloc : ∀ z : {z : ℝ × ℂ | G (polar z) = 0}, ∃ N : Set (ℝ × ℂ), IsOpen N ∧ (z : ℝ × ℂ) ∈ N ∧
      volume (Prod.fst '' {z ∈ N | (G ∘ polar) z = 0 ∧ ¬ Surjective
        ((fderiv ℝ (G ∘ polar) z).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))}) = 0 := fun z => by
    obtain ⟨N, h1, h2, -, h3⟩ := FloerAnalysis.exists_nhds_null_singular_parameters volume
      isOpen_univ hF.contDiffOn (mem_univ (z : ℝ × ℂ)) (by
        rw [fderiv_comp _ (hG.contDiff.differentiable (by simp) _)
          (contDiff_polar.differentiable (by simp) _)]
        exact (hG.surjective_fderiv _ ((hG.mem_iff _).2 z.2)).comp (bijective_fderiv_polar _).2)
    exact ⟨N, h1, h2, h3⟩
  choose N hN hzN hnull using hloc
  obtain ⟨T, hT, hTN⟩ := TopologicalSpace.isOpen_iUnion_countable N hN
  have hbad : volume (⋃ z ∈ T, Prod.fst '' {z' ∈ N z | (G ∘ polar) z' = 0 ∧ ¬ Surjective
      ((fderiv ℝ (G ∘ polar) z').comp (ContinuousLinearMap.inr ℝ ℝ ℂ))}) = 0 :=
    (measure_biUnion_null_iff hT).2 fun z _ => hnull z
  -- the angles of the points
  have hpts : (⋃ p ∈ P, {θ | ∃ x, polar (θ, x) = p}).Countable := by
    refine hP.countable.biUnion fun p _ => ?_
    rcases {θ | ∃ x, polar (θ, x) = p}.eq_empty_or_nonempty with h | ⟨θ, x, hx⟩
    · rw [h]
      exact countable_empty
    · refine (countable_range fun n : ℤ => θ + n * (2 * π)).mono ?_
      rintro φ ⟨y, hy⟩
      obtain ⟨-, n, hn⟩ := polar_eq_polar_iff.1 (hy.trans hx.symm)
      exact ⟨n, hn.symm⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ ∉ _ ∪ _ := by
    by_contra! h
    have := measure_union_null hbad (hpts.measure_zero volume)
    rw [eq_univ_of_forall h] at this
    simp at this
  rw [mem_union, not_or] at hθ
  refine ⟨θ, fun x hx h0 => hθ.1 ?_, fun x hx => hθ.2 (mem_biUnion hx ⟨x, rfl⟩)⟩
  have h1 : ((θ, x) : ℝ × ℂ) ∈ ⋃ z ∈ T, N z := by
    rw [hTN]
    exact mem_iUnion.2 ⟨⟨(θ, x), hx⟩, hzN _⟩
  obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.1 h1
  refine mem_biUnion hz ⟨(θ, x), ⟨hzx, hx, fun hs => ?_⟩, rfl⟩
  rw [← hpart θ x, h0] at hs
  obtain ⟨v, hv⟩ := hs 1
  exact zero_ne_one hv

end FurtherNotions.AnnularCobordism
