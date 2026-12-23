/-
Spinors over half of an open book with given values on a page.
-/
import Canon.HeegaardFloer.Contact
import Canon.Lemmas.FloerAnalysis.SpinClass.LogBeside
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift

/-!
# Spinors over half of an open book

The turning pages sweep out the half of an open book above or below the closed page of angle `0`
and stand still on the binding.  So a lift to spinors of a field over this page extends to a lift
over the half.

## Main results

* `FurtherProofs.ContactClass.exists_continuousOn_of_comp`: maps out of an image.
* `FurtherProofs.ContactClass.exists_lift_halfBook`: the lift.
-/

open Set Function PoleDegree HeegaardFloer FloerAnalysis.SpinClass
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- A continuous map of a compact set which is constant on the fibres of another one factors
through its image. -/
theorem exists_continuousOn_of_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Y] [Nonempty Z] {K : Set X} (hK : IsCompact K) {A : X → Y}
    (hA : ContinuousOn A K) {f : X → Z} (hf : ContinuousOn f K)
    (h : ∀ x ∈ K, ∀ y ∈ K, A x = A y → f x = f y) :
    ∃ F : Y → Z, ContinuousOn F (A '' K) ∧ ∀ x ∈ K, F (A x) = f x := by
  classical
  let F : Y → Z := fun y => if hy : ∃ x ∈ K, A x = y then f hy.choose else Classical.arbitrary Z
  have hF : ∀ x ∈ K, F (A x) = f x := fun x hx => by
    have hy : ∃ x' ∈ K, A x' = A x := ⟨x, hx, rfl⟩
    simp only [F, dif_pos hy]
    exact h _ hy.choose_spec.1 x hx hy.choose_spec.2
  exact ⟨F, continuousOn_image_of_comp hK hA (hf.congr hF), hF⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {θ : M → ℂ}
  {H : ℝ → M ≃ₜ M}

omit [CompactSpace M] in
/-- The closed page of angle `0` is closed. -/
theorem isClosed_page (hθ : ContinuousOn θ (⋃ i, range (L i))ᶜ) :
    IsClosed ((⋃ i, range (L i)) ∪ {q | θ q = 1}) := by
  have hO := hθ.isOpen_inter_preimage L.isClosed_carrier.isOpen_compl
    (isClosed_singleton (x := (1 : ℂ))).isOpen_compl
  rwa [show (⋃ i, range (L i))ᶜ ∩ θ ⁻¹' {1}ᶜ = ((⋃ i, range (L i)) ∪ {q | θ q = 1})ᶜ from
    Set.ext fun q => by simp, isOpen_compl_iff] at hO

/-- **Lifts over half of the book.**  A lift over the closed page of angle `0` extends. -/
theorem exists_lift_halfBook (hH : IsContactDiagram.IsPageTurn L θ H)
    (hθ : ContinuousOn θ (⋃ i, range (L i))ᶜ) (hθ1 : ∀ x ∉ ⋃ i, range (L i), ‖θ x‖ = 1) {η : ℝ}
    (hη : η = 1 ∨ η = -1) {u : M → ℝ × ℂ} (hu : Continuous u) (h0 : ∀ q, u q ≠ 0)
    {σ : M → ℂ × ℂ} (hσ : ContinuousOn σ ((⋃ i, range (L i)) ∪ {q | θ q = 1}))
    (hσu : ∀ q ∈ (⋃ i, range (L i)) ∪ {q | θ q = 1}, IsSpinor (u q) (σ q) ∧ σ q ≠ 0) :
    ∃ s : M → ℂ × ℂ, ContinuousOn s {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ η * (θ q).im} ∧
      (∀ q ∈ {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ η * (θ q).im}, IsSpinor (u q) (s q) ∧ s q ≠ 0) ∧
      ∀ q ∈ (⋃ i, range (L i)) ∪ {q | θ q = 1}, s q = σ q := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  obtain ⟨hHc, hH0, hfix, hang⟩ := hH
  set B := ⋃ i, range (L i) with hB
  set P : Set M := B ∪ {q | θ q = 1} with hP
  have hPc : IsClosed P := isClosed_page hθ
  have hoff : ∀ t, ∀ q ∉ B, H t q ∉ B := fun t q hq h => hq <| by
    rwa [(H t).injective ((hfix t _ h).trans rfl)] at h
  set K : Set (ℝ × M) := Icc 0 π ×ˢ P with hK
  have hKc : IsCompact K := isCompact_Icc.prod hPc.isCompact
  set A : ℝ × M → M := fun x => H (η * x.1) x.2 with hA
  have hAc : Continuous A := hHc.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  obtain ⟨S, hS, hSu, hSσ⟩ := exists_lift_rel hKc
    (f := fun p : ℝ × (ℝ × M) => u (H ((1 - p.1) * (η * p.2.1)) p.2.2))
    (hu.comp (hHc.comp (f := fun p : ℝ × (ℝ × M) => ((1 - p.1) * (η * p.2.1), p.2.2))
      (by fun_prop))).continuousOn (fun _ _ => h0 _) (s₁ := fun x => σ x.2)
    (hσ.comp continuous_snd.continuousOn fun x hx => hx.2) fun x hx => by
      have e : H ((1 - 1) * (η * x.1)) x.2 = x.2 := by rw [sub_self, zero_mul, hH0]
      simp only [e]
      exact hσu _ hx.2
  have hstand : ∀ x ∈ K, x.1 = 0 ∨ x.2 ∈ B → S x = σ x.2 := fun x hx h => by
    refine hSσ x hx fun t _ => ?_
    rcases h with h | h
    · simp [h]
    · simp only [hfix _ _ h]
  have hη2 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hexp : ∀ t : ℝ, (Circle.exp (η * t) : ℂ) = Real.cos t + η * Real.sin t * Complex.I :=
    fun t => by
      rw [Circle.coe_exp, Complex.exp_mul_I]
      rcases hη with rfl | rfl <;> simp
  have himage : A '' K = {q | q ∈ B ∨ 0 ≤ η * (θ q).im} := by
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩
      by_cases hpB : p ∈ B
      · exact Or.inl (by rwa [show A (t, p) = p from hfix _ _ hpB])
      · have hp1 : θ p = 1 := hp.resolve_left hpB
        right
        rw [show θ (A (t, p)) = _ from hang _ _ hpB, hp1, mul_one, hexp]
        have := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im]
        rw [← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc, hη2, one_mul]
        exact this
    · by_cases hqB : q ∈ B
      · exact ⟨(0, q), ⟨left_mem_Icc.2 Real.pi_pos.le, Or.inl hqB⟩, hfix _ _ hqB⟩
      have hq' : 0 ≤ η * (θ q).im := hq.resolve_left hqB
      have h1 := hθ1 q hqB
      have hsq : (θ q).re ^ 2 + (θ q).im ^ 2 = 1 := by
        have := Complex.sq_norm (θ q)
        rw [h1, Complex.normSq_apply] at this
        linarith
      set t := Real.arccos (θ q).re
      have hre : |(θ q).re| ≤ 1 := h1 ▸ Complex.abs_re_le_norm _
      have hcos : Real.cos t = (θ q).re := Real.cos_arccos (abs_le.1 hre).1 (abs_le.1 hre).2
      have hsin : Real.sin t = η * (θ q).im := by
        rw [Real.sin_arccos, show 1 - (θ q).re ^ 2 = (η * (θ q).im) ^ 2 by
          linear_combination -hsq - (θ q).im ^ 2 * hη2, Real.sqrt_sq hq']
      have he : (Circle.exp (η * t) : ℂ) = θ q := by
        rw [hexp, hcos, hsin]
        apply Complex.ext <;> simp [← mul_assoc, hη2]
      set p := (H (η * t)).symm q
      have hpq : H (η * t) p = q := (H (η * t)).apply_symm_apply q
      have hpB : p ∉ B := fun h => hqB (by rwa [← hpq, hfix _ _ h])
      refine ⟨(t, p), ⟨⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, Or.inr ?_⟩, hpq⟩
      have h2 := hang (η * t) p hpB
      rw [hpq, ← he] at h2
      exact (mul_right_eq_self₀.1 h2.symm).resolve_right (Circle.coe_ne_zero _)
  obtain ⟨s, hs, hsA⟩ := exists_continuousOn_of_comp hKc hAc.continuousOn hS fun x hx y hy e => by
    by_cases hxB : x.2 ∈ B
    · have hyB : y.2 ∈ B := by
        by_contra h
        refine hoff (η * y.1) _ h ?_
        rw [← show H (η * x.1) x.2 = H (η * y.1) y.2 from e, hfix _ _ hxB]
        exact hxB
      rw [hstand x hx (Or.inr hxB), hstand y hy (Or.inr hyB)]
      exact congrArg σ ((hfix _ _ hxB).symm.trans (e.trans (hfix _ _ hyB)))
    · have hyB : y.2 ∉ B := fun h => hoff (η * x.1) _ hxB <| by
        rw [show H (η * x.1) x.2 = H (η * y.1) y.2 from e, hfix _ _ h]
        exact h
      have h1 : θ (A x) = Circle.exp (η * x.1) := by
        rw [show θ (A x) = _ from hang _ _ hxB, show θ x.2 = 1 from hx.2.resolve_left hxB, mul_one]
      have h2 : θ (A y) = Circle.exp (η * y.1) := by
        rw [show θ (A y) = _ from hang _ _ hyB, show θ y.2 = 1 from hy.2.resolve_left hyB, mul_one]
      have h3 := congrArg Complex.re (h1.symm.trans ((congrArg θ e).trans h2))
      rw [hexp, hexp] at h3
      have h4 : x.1 = y.1 := Real.injOn_cos hx.1 hy.1
        (by simpa [-Complex.ofReal_cos, -Complex.ofReal_sin] using h3)
      obtain ⟨t, p⟩ := x
      obtain ⟨t', p'⟩ := y
      obtain rfl : t = t' := h4
      exact congrArg (fun p => S (t, p)) ((H (η * t)).injective e)
  refine ⟨s, himage ▸ hs, fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := himage.ge hq
    rw [hsA x hx]
    simpa using hSu x hx
  · have hx : ((0 : ℝ), q) ∈ K := ⟨left_mem_Icc.2 Real.pi_pos.le, hq⟩
    have e : A (0, q) = q := by simp [hA, hH0]
    rw [← e, hsA _ hx, hstand _ hx (Or.inl rfl), e]

end FurtherProofs.ContactClass
