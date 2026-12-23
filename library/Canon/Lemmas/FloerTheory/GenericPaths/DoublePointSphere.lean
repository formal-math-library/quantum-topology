/-
A sphere of the positive class that meets a divisor at a tuple with the point twice.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.HeegaardFloer.FirstPowerSphere
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A sphere through a double point

The pairs `{x, -x}` of points of the Riemann sphere are a sphere in its second symmetric product.  It
meets the divisor of `0` only at the pair `{0, 0}`, as the exceptional sphere of a surface of genus
two meets that of a Weierstrass point.  Its class is that of the positive generator: the pairs
`{x + t, -x + t}` with `t` from `0` to `1/2` are a homotopy to a sphere that meets the divisor of `0`
at the pair `{0, 1}`.

## Main results

* `FloerTheory.GenericPaths.exists_isPositiveClass_double`: the sphere.
-/

open Set Metric FloerAnalysis HeegaardFloer
open Canon.Models.RiemannSphereOnePoint
open scoped Topology

noncomputable section

namespace FloerTheory.GenericPaths

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

/-- A square root of a complex number. -/
def root (ζ : ℂ) : ℂ := ζ ^ (1 / 2 : ℂ)

theorem root_sq (ζ : ℂ) : root ζ ^ 2 = ζ := by
  have := Complex.cpow_nat_inv_pow ζ (n := 2) two_ne_zero
  simpa [root] using this

/-- A continuous even function of a number and a parameter is a continuous function of its square. -/
theorem continuous_comp_root {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    {F : T × ℂ → X} (hF : Continuous F) (heven : ∀ t s, F (t, -s) = F (t, s)) :
    Continuous fun a : T × ℂ => F (a.1, root a.2) := by
  have hsq : IsOpenMap fun s : ℂ => s ^ 2 := by
    rcases ((analyticOnNhd_id (𝕜 := ℂ) (s := univ)).pow 2).is_constant_or_isOpen isPreconnected_univ
      with ⟨w, hw⟩ | h
    · have h0 := hw 0 trivial
      have h1 := hw 1 trivial
      simp only [Pi.pow_apply, id] at h0 h1
      rw [← h1] at h0
      norm_num at h0
    · exact fun s hs => h s (subset_univ s) hs
  have hq : Topology.IsQuotientMap (Prod.map id fun s : ℂ => s ^ 2 : T × ℂ → T × ℂ) :=
    (IsOpenMap.id.prodMap hsq).isQuotientMap (by fun_prop)
      (Function.surjective_id.prodMap fun ζ => ⟨root ζ, root_sq ζ⟩)
  refine hq.continuous_iff.2 (hF.congr ?_)
  rintro ⟨t, s⟩
  show F (t, s) = F (t, root (s ^ 2))
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (root_sq (s ^ 2)) with h | h
  · rw [h]
  · rw [h, heven]

/-- The map `s ↦ 1/s + t` of the plane to the Riemann sphere. -/
def shiftInv (t s : ℂ) : OnePoint ℂ := if s = 0 then OnePoint.infty else ((s⁻¹ + t : ℂ) : OnePoint ℂ)

theorem continuous_shiftInv : Continuous fun a : ℂ × ℂ => shiftInv a.1 a.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, s⟩ => ?_
  by_cases hs : s = 0
  · subst hs
    have hc : ContinuousAt (fun a : ℂ × ℂ => a.2 / (1 + a.1 * a.2)) (t, 0) :=
      continuousAt_snd.div (by fun_prop) (by simp)
    refine ((continuous_sphereInv.comp OnePoint.continuous_coe).continuousAt.comp hc).congr ?_
    have hne : ∀ᶠ a : ℂ × ℂ in 𝓝 (t, 0), 1 + a.1 * a.2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by simp)
    filter_upwards [hne] with a ha
    by_cases h0 : a.2 = 0
    · simp [shiftInv, h0]
    · simp only [Function.comp_apply, shiftInv, if_neg h0]
      rw [sphereInv_coe_of_ne (div_ne_zero h0 ha), inv_div]
      congr 1
      field_simp
  · have hc : ContinuousAt (fun a : ℂ × ℂ => a.2⁻¹ + a.1) (t, s) :=
      (continuousAt_snd.inv₀ hs).add continuousAt_fst
    refine (OnePoint.continuous_coe.continuousAt.comp hc).congr ?_
    filter_upwards [continuousAt_snd.eventually_ne (y := (0 : ℂ)) hs] with a ha
    simp [shiftInv, ha]

theorem mk_swap (x y : OnePoint ℂ) :
    SymmetricProductSpace.mk ![x, y] = SymmetricProductSpace.mk ![y, x] :=
  (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨Equiv.swap 0 1, by ext k; fin_cases k <;> rfl⟩

/-- A pair has the entries of any tuple over it. -/
theorem exists_eq_of_mk_eq {x y : OnePoint ℂ} {p : Fin 2 → OnePoint ℂ}
    (h : SymmetricProductSpace.mk p = SymmetricProductSpace.mk ![x, y]) (k : Fin 2) :
    p k = x ∨ p k = y := by
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h.symm
  simp only [Function.comp_apply]
  generalize σ k = j
  fin_cases j <;> simp

/-- **A sphere through a double point.**  The sphere of the pairs `{x, -x}` meets the divisor of `0`
at the pair `{0, 0}` alone and is of the class of the positive generator. -/
theorem exists_isPositiveClass_double :
    ∃ u v : C(ℂ, SymmetricProductSpace (OnePoint ℂ) 2),
      (∀ s : ℂ, v (s ^ 2) = SymmetricProductSpace.mk ![(s : OnePoint ℂ), ((-s : ℂ) : OnePoint ℂ)]) ∧
      FloerAnalysis.GenericPaths.IsPositiveClass SymmetricProductSpace.mk ((0 : ℂ) : OnePoint ℂ)
        u v := by
  have hmk : ∀ {Y : Type} [TopologicalSpace Y] {f g : Y → OnePoint ℂ}, Continuous f → Continuous g →
      Continuous fun y => SymmetricProductSpace.mk ![f y, g y] := fun hf hg =>
    SymmetricProductSpace.isQuotientMap_mk.continuous.comp
      (continuous_pi fun k => by fin_cases k <;> assumption)
  let c : unitInterval → ℂ := fun t => ((t : ℝ) : ℂ) / 2
  have hc : Continuous c := by fun_prop
  have hc' : Continuous fun a : unitInterval × ℂ => c a.1 := hc.comp continuous_fst
  have h1 : Continuous fun a : unitInterval × ℂ => a.2 + c a.1 := continuous_snd.add hc'
  have h2 : Continuous fun a : unitInterval × ℂ => -a.2 + c a.1 := continuous_snd.neg.add hc'
  let V : C(unitInterval × ℂ, SymmetricProductSpace (OnePoint ℂ) 2) :=
    ⟨_, continuous_comp_root (F := fun a : unitInterval × ℂ => SymmetricProductSpace.mk
      ![((a.2 + c a.1 : ℂ) : OnePoint ℂ), ((-a.2 + c a.1 : ℂ) : OnePoint ℂ)])
      (hmk (OnePoint.continuous_coe.comp h1) (OnePoint.continuous_coe.comp h2))
      fun t s => by simp only [neg_neg]; exact mk_swap _ _⟩
  let U : C(unitInterval × ℂ, SymmetricProductSpace (OnePoint ℂ) 2) :=
    ⟨_, continuous_comp_root (F := fun a : unitInterval × ℂ => SymmetricProductSpace.mk
      ![shiftInv (c a.1) a.2, shiftInv (c a.1) (-a.2)])
      (hmk (continuous_shiftInv.comp (hc'.prodMk continuous_snd))
        (continuous_shiftInv.comp (hc'.prodMk continuous_snd.neg)))
      fun t s => by simp only [neg_neg]; exact mk_swap _ _⟩
  have hV : ∀ t s, V (t, s ^ 2) = SymmetricProductSpace.mk
      ![((s + c t : ℂ) : OnePoint ℂ), ((-s + c t : ℂ) : OnePoint ℂ)] := fun t s => by
    show SymmetricProductSpace.mk ![((root (s ^ 2) + c t : ℂ) : OnePoint ℂ),
      ((-root (s ^ 2) + c t : ℂ) : OnePoint ℂ)] = _
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (root_sq (s ^ 2)) with h | h
    · rw [h]
    · rw [h, neg_neg]
      exact mk_swap _ _
  have hc1 : c 1 = 1 / 2 := by simp [c]
  refine ⟨U.curry 0, V.curry 0, fun s => (hV 0 s).trans (by simp [c]), U, V, fun t ζ hζ => ?_, rfl,
    rfl, fun ζ hζ p hp k hk => ?_, ?_⟩
  · have hr : root ζ ≠ 0 := fun h => hζ (by rw [← root_sq ζ, h]; simp)
    have h1 : ζ⁻¹ = (root ζ)⁻¹ ^ 2 := by rw [inv_pow, root_sq]
    rw [h1, hV]
    show SymmetricProductSpace.mk ![shiftInv (c t) (root ζ), shiftInv (c t) (-root ζ)] = _
    simp only [shiftInv, if_neg hr, if_neg (neg_ne_zero.2 hr), inv_neg]
  · -- the first map avoids `0` on the disc
    have key : ∀ s : ℂ, s ^ 2 = ζ → shiftInv (c 1) s ≠ ((0 : ℂ) : OnePoint ℂ) := by
      intro s hs h0
      by_cases h : s = 0
      · rw [shiftInv, if_pos h] at h0
        exact OnePoint.infty_ne_coe _ h0
      · rw [shiftInv, if_neg h, OnePoint.coe_eq_coe, hc1] at h0
        have h2 : s = -2 := by
          field_simp at h0
          linear_combination h0
        rw [← hs, h2] at hζ
        norm_num at hζ
    rcases exists_eq_of_mk_eq hp k with h | h
    · exact key _ (root_sq ζ) (h.symm.trans hk)
    · exact key _ (by rw [neg_sq, root_sq]) (h.symm.trans hk)
  · have hext : ∀ ζ ∈ closedBall (0 : ℂ) 1,
        diskExtension ((V.curry 1).restrict (closedBall (0 : ℂ) 1)) ζ = SymmetricProductSpace.mk
          ![((root ζ + 1 / 2 : ℂ) : OnePoint ℂ), ((-root ζ + 1 / 2 : ℂ) : OnePoint ℂ)] :=
      fun ζ hζ => by
        rw [diskExtension, dif_pos hζ, ← hc1]
        rfl
    have hq : root (1 / 4) = 1 / 2 := by
      have h : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
      have h' : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [root, h, h', ← Complex.ofReal_cpow (by norm_num), ← Real.sqrt_eq_rpow]
      congr 1
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hb : (1 / 4 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      norm_num
    have hd : HasDerivAt root (1 / 2 * (1 / 4 : ℂ) ^ (1 / 2 - 1 : ℂ)) (1 / 4) := by
      have h : HasDerivAt (fun ζ : ℂ => ζ ^ (1 / 2 : ℂ)) (1 / 2 * (1 / 4 : ℂ) ^ (1 / 2 - 1 : ℂ))
          (1 / 4) := by
        simpa using (hasDerivAt_id (1 / 4 : ℂ)).cpow_const (c := 1 / 2)
          (Or.inl (by norm_num : 0 < (1 / 4 : ℂ).re))
      exact h
    have h0 : ((-root (1 / 4) + 1 / 2 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
      congrArg _ (by rw [hq]; norm_num)
    have hd' : HasDerivAt (fun ζ => -root ζ + 1 / 2) (-(1 / 2 * (1 / 4 : ℂ) ^ (1 / 2 - 1 : ℂ)))
        (1 / 4) := hd.neg.add_const _
    refine ⟨{1 / 4}, fun _ => 1, fun ζ hζ => ?_, fun ζ hζ => ?_, by simp⟩
    · rw [Finset.mem_singleton, hext ζ hζ]
      constructor
      · rintro ⟨p, hp, k, hk⟩
        rw [← root_sq ζ]
        rcases exists_eq_of_mk_eq hp k with h | h
        · rw [h, OnePoint.coe_eq_coe] at hk
          rw [show root ζ = -(1 / 2) by linear_combination hk]
          norm_num
        · rw [h, OnePoint.coe_eq_coe] at hk
          rw [show root ζ = 1 / 2 by linear_combination -hk]
          norm_num
      · rintro rfl
        exact ⟨_, rfl, 1, h0⟩
    · obtain rfl := Finset.mem_singleton.1 hζ
      refine ⟨mem_ball_zero_iff.1 hb, fun p hp => ?_,
        fun ζ => ((-root ζ + 1 / 2 : ℂ) : OnePoint ℂ), _, h0,
        OnePoint.continuous_coe.continuousAt.comp hd'.continuousAt, ?_,
        HasFDerivAt.congr_of_eventuallyEq (hd'.hasFDerivAt.restrictScalars ℝ)
          (Filter.Eventually.of_forall fun ζ => chartZero_coe _), Or.inl rfl, ?_⟩
      · rw [hext _ (ball_subset_closedBall hb), hq] at hp
        obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hp.symm
        refine ⟨σ.symm 1, by simp, fun k hk => ?_⟩
        rw [Equiv.eq_symm_apply]
        simp only [Function.comp_apply] at hk
        generalize σ k = j at hk ⊢
        fin_cases j
        · exfalso
          simp only [Fin.zero_eta, Matrix.cons_val_zero, OnePoint.coe_eq_coe] at hk
          norm_num at hk
        · rfl
      · filter_upwards [isOpen_ball.mem_nhds hb] with ζ hζ
        exact ⟨_, (hext ζ (ball_subset_closedBall hζ)).symm, 1, rfl⟩
      · rw [Int.cast_one, one_mul]
        refine det_restrictScalars_pos _ ?_
        have h0 : (1 / 4 : ℂ) ^ (1 / 2 - 1 : ℂ) ≠ 0 := by
          rw [Ne, Complex.cpow_eq_zero_iff]
          norm_num
        simpa using h0

end FloerTheory.GenericPaths
