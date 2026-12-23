/-
Kähler forms of the resolved conifold for which no knot has an exponentially asymptotic Lagrangian.
-/
import Canon.Lemmas.FurtherProofs.Refutations.ConeRate.EndLimit

/-!
# Lagrangians of knots need a rate

A Kähler form of the resolved conifold may be asymptotic to the form of the cone, with all its
derivatives, but only as slowly as one over the logarithm of the radius.  For such a form a knot
need not have a Lagrangian solid torus that is exponentially asymptotic to the cone over its unit
conormal.

## Main results

* `FurtherProofs.exists_isKahlerForm_forall_not_isAsymptoticToCone`: a form without a rate for
  which there is no such Lagrangian.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Filter Real Set
open FurtherProofs.OoguriVafa FurtherProofs.ConeRate
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs

/-- The matrix part of the transition is an immersion of the unit cosphere bundle. -/
theorem ConeRate.eq_zero_of_snd_fderiv_conifoldMap
    {a v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a ∈ cotangentSphere)
    (hp : ‖a.2‖ = 1) (hv : v ∈ cotangentSphereTangent a) (h : (fderiv ℝ conifoldMap a v).2 = 0) :
    v = 0 := by
  obtain ⟨g, hg⟩ := fderiv_conifoldMap_snd a v ha (fun h => by simp [h] at hp) hv
  rw [h, hp, sqrt_one] at hg
  have h1 := congrArg quadricPoint hg
  rw [quadricPoint_quadricMatrix] at h1
  have h2 : ∀ k, g * a.1 k + v.1 k = 0 ∧ v.2 k = a.2 k * g := fun k => by
    have h3 := congrFun h1 k
    have h4 : quadricPoint (0 : Fin 2 → Fin 2 → ℂ) k = 0 := by fin_cases k <;> simp [quadricPoint]
    rw [h4] at h3
    have h5 := congrArg Complex.re h3
    have h6 := congrArg Complex.im h3
    simp at h5 h6
    exact ⟨by linarith, by linarith⟩
  have h3 : g • a.1 + v.1 = 0 := PiLp.ext fun k => by simpa using (h2 k).1
  have h4 : g = 0 := by
    have h5 := congrArg (fun x => ⟪a.1, x⟫) h3
    simpa [inner_add_right, real_inner_smul_right, ha.1, hv.1] using h5
  refine Prod.ext (PiLp.ext fun k => ?_) (PiLp.ext fun k => ?_)
  · simpa [h4] using (h2 k).1
  · simpa [h4] using (h2 k).2

/-- A real linear function that vanishes on one vector, but neither on a second one nor on `i` times
the first. -/
theorem ConeRate.exists_linear {a b : Fin 2 → Fin 2 → ℂ} (ha : a ≠ 0)
    (hb : b ∉ Submodule.span ℝ {a}) :
    ∃ ℓ : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ, ℓ a = 0 ∧ ℓ b * ℓ (Complex.I • a) ≠ 0 := by
  have hI : Complex.I • a ∉ Submodule.span ℝ {a} := fun h => by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
    have h1 : ((r : ℂ) - Complex.I) • a = 0 := by
      rw [sub_smul, ← hr, sub_eq_zero]
      rfl
    have h2 := congrArg Complex.im ((smul_eq_zero.1 h1).resolve_right ha)
    simp at h2
  obtain ⟨f, hf, hfa⟩ := Submodule.exists_le_ker_of_notMem hb
  obtain ⟨g, hg, hga⟩ := Submodule.exists_le_ker_of_notMem hI
  have hfa : f a = 0 := hfa (Submodule.mem_span_singleton_self a)
  have hga : g a = 0 := hga (Submodule.mem_span_singleton_self a)
  by_cases h1 : f (Complex.I • a) = 0
  · by_cases h2 : g b = 0
    · exact ⟨(f + g).toContinuousLinearMap, by simp [hfa, hga], by simp [h1, h2, hf, hg]⟩
    · exact ⟨g.toContinuousLinearMap, hga, mul_ne_zero h2 hg⟩
  · exact ⟨f.toContinuousLinearMap, hfa, mul_ne_zero hf h1⟩

/-- For every set `Λ` there is a slow potential whose form does not vanish on `Λ`, if `Λ` is a
Legendrian torus. -/
theorem ConeRate.exists_linear_ne
    (Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) :
    ∃ ℓ : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ, ∀ Z, IsLegendrianTorus Λ Z → ∃ q u v,
      ℓ (fderiv ℝ retractedMap (Z q) (fderiv ℝ Z q v)).2 *
          ℓ (Complex.I • (fderiv ℝ retractedMap (Z q) (fderiv ℝ Z q u)).2) ≠
        ℓ (fderiv ℝ retractedMap (Z q) (fderiv ℝ Z q u)).2 *
          ℓ (Complex.I • (fderiv ℝ retractedMap (Z q) (fderiv ℝ Z q v)).2) := by
  by_cases h : ∃ Z, IsLegendrianTorus Λ Z
  swap
  · exact ⟨0, fun Z hZ => absurd ⟨Z, hZ⟩ h⟩
  obtain ⟨Z₀, h₀⟩ := h
  have hZ₀ : DifferentiableAt ℝ Z₀ 0 := h₀.contDiff.differentiable (by simp) 0
  have hm := h₀.mem 0
  have hp : (Z₀ 0).2 ≠ 0 := fun h => by simpa [h] using hm.2
  have hD : ∀ w, (fderiv ℝ retractedMap (Z₀ 0) (fderiv ℝ Z₀ 0 w)).2 = 0 → w = 0 := fun w hw => by
    have hT := fderiv_mem_cotangentSphereTangent hZ₀ (Eventually.of_forall fun q => (h₀.mem q).1) w
    have h1 := cotangentRetraction_eq hm.1
    have h2 : fderiv ℝ retractedMap (Z₀ 0) (fderiv ℝ Z₀ 0 w) =
        fderiv ℝ conifoldMap (Z₀ 0) (fderiv ℝ Z₀ 0 w) := by
      have h3 := fderiv_comp (g := conifoldMap) (f := cotangentRetraction) (Z₀ 0) (by
        rw [h1]
        exact (contDiffAt_conifoldMap hm.1 hp).differentiableAt (by simp))
        ((contDiffAt_cotangentRetraction (fst_ne_zero hm.1)).differentiableAt (by simp))
      rw [show retractedMap = conifoldMap ∘ cotangentRetraction from rfl, h3, h1,
        ContinuousLinearMap.comp_apply, fderiv_cotangentRetraction_tangent hm.1 hT]
    rw [h2] at hw
    exact (injective_iff_map_eq_zero _).1 (h₀.injective_fderiv 0) w
      (eq_zero_of_snd_fderiv_conifoldMap hm.1 hm.2 hT hw)
  obtain ⟨ℓ, hℓ, hℓ'⟩ := exists_linear
    (a := (fderiv ℝ retractedMap (Z₀ 0) (fderiv ℝ Z₀ 0 (1, 0))).2)
    (b := (fderiv ℝ retractedMap (Z₀ 0) (fderiv ℝ Z₀ 0 (0, 1))).2)
    (fun h => by simpa using hD _ h) fun h => by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
      have h1 := hD (r • (1, 0) - (0, 1)) (by
        rw [map_sub, map_sub, map_smul, map_smul, Prod.snd_sub, Prod.smul_snd, hr, sub_self])
      simpa using congrArg Prod.snd h1
  refine ⟨ℓ, fun Z hZ => ?_⟩
  obtain ⟨q, hq⟩ : Z₀ 0 ∈ range Z := by
    rw [hZ.range_eq, ← h₀.range_eq]
    exact mem_range_self 0
  have hr : ∀ w, fderiv ℝ Z₀ 0 w ∈ range (fderiv ℝ Z q) := fderiv_mem_range_of_torus hZ.contDiff
    hZ.periodic hZ.injective_fderiv hZ.injective hZ₀ (Eventually.of_forall fun y => by
      rw [hZ.range_eq, ← h₀.range_eq]
      exact mem_range_self y) hq
  obtain ⟨u, hu⟩ := hr (1, 0)
  obtain ⟨v, hv⟩ := hr (0, 1)
  exact ⟨q, u, v, by rwa [hu, hv, hq, hℓ, zero_mul]⟩

/-- **Without a rate a knot need not have a Lagrangian.**  For every set `Λ` of covectors, such as
the unit conormal of a knot, there is a Kähler form `η` of the resolved conifold with the area `a`
of the zero section and the following properties.  It is asymptotic to the form of the cone: its
discrepancy, moved by the Liouville flow from the level `e^s` to the unit cosphere bundle, is small
there in every derivative compared with `e^s`.  But no proper solid torus that is Lagrangian for `η`
is exponentially asymptotic to the cone over `Λ`. -/
theorem exists_isKahlerForm_forall_not_isAsymptoticToCone {a : ℝ} (ha : 0 < a)
    (Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) :
    ∃ η, IsKahlerForm η ∧ zeroSectionArea η = a ∧
      (∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ s₀, ∀ s ≥ s₀, ∀ x ∈ cotangentSphere, ‖x.2‖ = 1 →
        ‖iteratedFDeriv ℝ k (pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η)) x‖ ≤
          ε * exp s) ∧
      ∀ i, IsProperSolidTorus i → IsLagrangianImmersion resolvedConifoldTangent η i →
        ¬ IsAsymptoticToConeInConifold Λ i := by
  obtain ⟨ℓ, hℓ⟩ := exists_linear_ne Λ
  obtain ⟨t, ht, hK⟩ := exists_isKahlerForm_slowForm ℓ
  refine ⟨slowForm ℓ (a / (4 * π)) t, hK _ (by positivity), ?_,
    fun k ε hε => exists_iteratedFDeriv_slowForm_le ℓ _ t k hε, fun i hi hL h => ?_⟩
  · rw [zeroSectionArea_slowForm]
    field_simp
  · obtain ⟨Z, hZ, h1⟩ := exists_isLegendrianTorus ht.ne' hi hL h
    obtain ⟨q, u, v, h2⟩ := hℓ Z hZ
    exact h2 (h1 q u v)

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
