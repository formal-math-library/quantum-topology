import Canon.Lemmas.Links2.FramedFunction.Family
import Canon.Lemmas.Links2.Morse.ElementaryDeath

/-!
# The critical points of a framed function

The critical points of a framed function on a single manifold are isolated.
-/

open CobordismProgram.LongManifold Filter HigherBord
open scoped ContDiff Manifold Topology

namespace Published2.FramedFunction

section Germ

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : V → ℝ}
  {p : V}

/-- Near a non-degenerate critical point there is no other critical point. -/
theorem IsFramedMorsePoint.eventually_fderiv_ne_zero {k : ℕ} {v : Fin k → V}
    (h : IsFramedMorsePoint 𝓘(ℝ, V) f p v) (hf : ContDiffAt ℝ ∞ f p) :
    ∀ᶠ y in 𝓝[≠] p, fderiv ℝ f y ≠ 0 := by
  have h1 := Manifold.isNondegenerateCriticalPoint_iff_fderiv.1 h.1
  exact SecondDerivative.eventually_fderiv_ne_zero (hf.of_le (by norm_cast)) h1.1.2 h1.2

omit [FiniteDimensional ℝ V] in
/-- Near a birth–death singularity there is no other critical point. -/
theorem IsFramedBirthDeathPoint.eventually_fderiv_ne_zero {k : ℕ} {v : Fin (k + 1) → V}
    (h : IsFramedBirthDeathPoint 𝓘(ℝ, V) f p v) : ∀ᶠ y in 𝓝[≠] p, fderiv ℝ f y ≠ 0 := by
  obtain ⟨⟨n, φ, -, hp, hφp, hf⟩, -⟩ := h
  filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds hp), self_mem_nhdsWithin]
    with y hy hyp h0
  have h1 : Manifold.IsCriticalPoint 𝓘(ℝ, V) f y := by
    refine Manifold.isCriticalPoint_iff_fderiv.2 ⟨mdifferentiableAt_iff_differentiableAt.1 ?_, h0⟩
    have h1 : Differentiable ℝ (BirthDeath.unfolding n k 0) :=
      (BirthDeath.contDiff_unfolding.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)
    exact ((((h1 _).const_add (f p)).mdifferentiableAt).comp y
      ((φ.isLocalDiffeomorphAt _ _ _ hy).mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (eventually_of_mem (φ.open_source.mem_nhds hy) hf)
  rw [BirthDeath.isCriticalPoint_iff_unfolding hy hf, BirthDeath.isCriticalPoint_unfolding_zero_iff]
    at h1
  exact hyp (φ.injOn hy hp (h1.trans hφp.symm))

end Germ

variable {r n d : ℕ} {M : Set (Total r d 0)} {f : Total r d 0 → ℝ}
  {v : Total r d 0 → ℕ → (Fin r → ℝ) × (Fin d → ℝ)} {x : Total r d 0}
  {c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)}

/-- Vectors at the critical points of a function with isolated critical points. -/
theorem eventually_eq_zero (hM : IsSubmersed n M)
    (hf : ∀ x ∈ M, ∃ g : Ambient r d 0 → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝[M] x, f y = g y.toAmbient)
    (hv : ∀ y ∈ M, v y = 0 ∨ ∃ c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ),
      IsParametrization M y c ∧ fderiv ℝ (inMember f y c) 0 = 0)
    (hc : IsParametrization M x c) (hx : ∀ᶠ a in 𝓝[≠] 0, fderiv ℝ (inMember f x c) a ≠ 0) :
    ∀ᶠ y in 𝓝[M] x, y ≠ x → v y = 0 := by
  have h1 : ∀ᶠ a in 𝓝 0, (a ≠ 0 → fderiv ℝ (inMember f x c) a ≠ 0) ∧
      (∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ c b) ∧ Function.Injective (fderiv ℝ c a) ∧
      ∀ᶠ b in 𝓝 a, ((c b).1, (c b).2, x.2.2) ∈ M := by
    have h2 : ∀ᶠ a in 𝓝 0, Function.Injective (fderiv ℝ c a) :=
      (hc.contDiffAt.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
        (ContinuousLinearMap.isOpen_injective.mem_nhds hc.injective)
    exact (eventually_nhdsWithin_iff.1 hx).and
      (hc.contDiffAt.eventually_nhds.and (h2.and hc.eventually_mem.eventually_nhds))
  have h2 : Continuous fun y : Total r d 0 => (y.1, y.2.1) := by fun_prop
  filter_upwards [nhdsWithin_le_nhds (h2.continuousAt (hc.eventually_mem_image hM h1)),
    self_mem_nhdsWithin] with y hy hyM hyx
  have hq : y.2.2 = x.2.2 := Subsingleton.elim _ _
  obtain ⟨a, ⟨ha, hac, hai, haM⟩, hay⟩ := hy (hq ▸ hyM)
  refine (hv y hyM).resolve_right ?_
  rintro ⟨c', hc', h0⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [hc.apply_zero] at hay
    exact hyx (Prod.ext (congrArg Prod.fst hay).symm
      (Prod.ext (congrArg Prod.snd hay).symm hq))
  have h3 : Tendsto (fun b => a + b) (𝓝 0) (𝓝 a) :=
    Continuous.tendsto' (by fun_prop) _ _ (add_zero a)
  have h4 : IsParametrization M y fun b => c (a + b) := by
    refine ⟨?_, by simpa using hay, ?_, ?_⟩
    · filter_upwards [h3 hac] with b hb
      exact ContDiffAt.comp b hb (contDiff_const.add contDiff_id).contDiffAt
    · rwa [fderiv_comp_add_left, add_zero]
    · rw [hq]
      exact h3 haM
  obtain ⟨φ, hφs, hφ0, hφ⟩ := hc'.exists_change hM h4
  have h5 : (inMember f y fun b => c (a + b)) =ᶠ[𝓝 0] inMember f y c' ∘ φ :=
    eventually_of_mem (φ.open_source.mem_nhds hφs) fun b hb => by
      simp only [inMember, Function.comp_apply, hφ b hb]
  have h6 : HasFDerivAt (inMember f y c') (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (φ 0) := by
    rw [hφ0, ← h0]
    exact ((hc'.contDiffAt_inMember (hf y hyM)).differentiableAt (by simp)).hasFDerivAt
  have h7 := (h6.comp 0 (((φ.isLocalDiffeomorphAt _ _ _ hφs).mdifferentiableAt
    (by simp)).differentiableAt).hasFDerivAt).congr_of_eventuallyEq h5
  have h8 : (inMember f y fun b => c (a + b)) = fun b => inMember f x c (a + b) :=
    funext fun b => by simp only [inMember, hq]
  refine ha ha0 ?_
  rw [← add_zero a, ← fderiv_comp_add_left, ← h8, h7.fderiv, ContinuousLinearMap.zero_comp]

end Published2.FramedFunction
