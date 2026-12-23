import Canon.Lemmas.BraidGroup.LoopDegree
import Canon.Lemmas.HeegaardFloer.Winding

/-!
# The number of turns along the unit circle

The proofs say that a complex function `g` winds `n` times around the origin along the unit circle
if a continuous argument of `g`, given along the right and the left half of the circle, increases by
`2 π n` in total.  The official notion is the degree of a loop in the punctured plane, a
homomorphism from its fundamental group to the integers.  They agree: `g` winds `n` times exactly if
its direction `g / |g|`, read along `s ↦ exp (2 π i s)`, is a loop of degree `n`.  When `g` itself
is a loop in the punctured plane, `g` winds `n` times exactly if that loop has degree `n`.

## Main results

* `Published2.Links.Winding.hasWinding_iff`: for every function `g`, by its direction.
* `Published2.Links.Winding.hasWinding_iff_loopDegree`: for a function that is a loop.
-/

open HeegaardFloer.ModelDisk unitInterval Set Complex

open scoped Real

namespace Published2.Links.Winding

/-- A periodic function of a real variable that is continuous on one period is continuous. -/
theorem continuous_of_periodic {X : Type*} [TopologicalSpace X] {F : ℝ → X} {T a : ℝ} (hT : 0 < T)
    (hF : Function.Periodic F T) (hc : ContinuousOn F (Icc a (a + T))) : Continuous F := by
  have : Fact (0 < T) := ⟨hT⟩
  convert (AddCircle.liftIco_continuous (p := T) (hF a).symm hc).comp (AddCircle.continuous_mk' T)
    using 1
  ext t
  have h1 : ((toIcoMod hT a t : ℝ) : AddCircle T) = (t : AddCircle T) := by
    rw [toIcoMod, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
  have h2 := AddCircle.liftIco_coe_apply (f := F) (toIcoMod_mem_Ico hT a t)
  rw [h1] at h2
  exact (hF.sub_zsmul_eq _).symm.trans h2.symm

/-- The direction of a function along the unit circle is periodic in the angle. -/
theorem periodic_direction (g : ℂ → ℂ) : Function.Periodic
    (fun t : ℝ => g (exp (t * Complex.I)) / ‖g (exp (t * Complex.I))‖) (2 * π) := fun t => by
  have : exp (((t + 2 * π : ℝ) : ℂ) * Complex.I) = exp (t * Complex.I) := by
    push_cast
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
  simp only [this]

/-- A function winds `n` times along the unit circle exactly if a loop in the punctured plane with
the same directions has degree `n`. -/
theorem hasWinding_iff_of_div_norm_eq {g : ℂ → ℂ} {n : ℤ} {w : {z : ℂ // z ≠ 0}} (γ : Path w w)
    (h : ∀ s : I, (γ s : ℂ) / ‖(γ s : ℂ)‖ =
      g (exp (2 * π * Complex.I * s)) / ‖g (exp (2 * π * Complex.I * s))‖) :
    HasWinding g n ↔ BraidGroup.loopDegree w
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Multiplicative.ofAdd n := by
  have hpi := Real.pi_pos
  set F : ℝ → ℂ := fun t => g (exp (t * Complex.I)) / ‖g (exp (t * Complex.I))‖ with hF
  have hper : Function.Periodic F (2 * π) := periodic_direction g
  have hγ : ∀ s : I, F (2 * π * s) = (γ s : ℂ) / ‖(γ s : ℂ)‖ := fun s => by
    rw [h s]
    simp only [hF]
    push_cast
    ring_nf
  have hFγ : ∀ t ∈ Icc (0 : ℝ) (0 + 2 * π),
      F t = (γ.extend (t / (2 * π)) : ℂ) / ‖(γ.extend (t / (2 * π)) : ℂ)‖ := fun t ht => by
    have hmem : t / (2 * π) ∈ I :=
      ⟨div_nonneg ht.1 (by positivity), div_le_one_of_le₀ (by linarith [ht.2]) (by positivity)⟩
    rw [γ.extend_apply hmem, ← hγ]
    congr 1
    field_simp
  have hcont : Continuous F := by
    refine continuous_of_periodic (a := 0) (by positivity) hper (ContinuousOn.congr ?_ hFγ)
    have hc : Continuous fun t : ℝ => (γ.extend (t / (2 * π)) : ℂ) := by fun_prop
    exact (hc.div (by fun_prop) fun t => by simpa using (γ.extend (t / (2 * π))).2).continuousOn
  have hnorm : ∀ t, ‖F t‖ = 1 := fun t => by
    obtain ⟨s, hs, e⟩ := hper.exists_mem_Ico₀ (by positivity) t
    rw [e, hFγ s ⟨hs.1, by linarith [hs.2]⟩, norm_div, norm_real, norm_norm, div_self]
    simpa using (γ.extend (s / (2 * π))).2
  obtain ⟨ϑ, hϑ, hexp⟩ := HeegaardFloer.ModelDisk.exists_continuousOn_exp_eq (t₀ := -(π / 2))
    (t₁ := 2 * π) hcont.continuousOn fun t _ => hnorm t
  -- the increases along the two halves of the circle add up to the increase along the loop
  have hsum : ϑ (3 * π / 2) - ϑ (-(π / 2)) = ϑ (2 * π) - ϑ 0 := by
    have key := sub_eq_sub_of_exp_eq (ϑ := ϑ) (ϑ' := fun t => ϑ (t + 2 * π)) (a := -(π / 2)) (b := 0)
      (by linarith) (hϑ.mono (Icc_subset_Icc_right (by positivity)))
      (hϑ.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      fun t ht => by
        rw [← hexp t ⟨ht.1, by linarith [ht.2]⟩, ← hexp (t + 2 * π) ⟨by linarith [ht.1],
          by linarith [ht.2]⟩, hper]
    have e : -(π / 2) + 2 * π = 3 * π / 2 := by ring
    simp only [zero_add, e] at key
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ϑ (2 * π) - ϑ 0 = 2 * π * m := by
    have e : exp (ϑ (2 * π) * Complex.I) = exp (ϑ 0 * Complex.I) := by
      rw [← hexp _ ⟨by linarith, le_rfl⟩, ← hexp _ ⟨by linarith, by linarith⟩]
      simpa using hper 0
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 e
    refine ⟨m, ?_⟩
    have := congrArg im hm
    simp at this
    linarith
  have hg : HasWinding g m :=
    ⟨ϑ, ϑ, hϑ.mono (Icc_subset_Icc_right (by linarith)),
      hϑ.mono (Icc_subset_Icc (by linarith) (by linarith)),
      fun t ht => (hexp t ⟨ht.1, by linarith [ht.2]⟩).symm,
      fun t ht => (hexp t ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm, by linarith⟩
  have hI : ∀ s : I, 2 * π * (s : ℝ) ∈ Icc (-(π / 2)) (2 * π) := fun s =>
    ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
  have hdeg := BraidGroup.loopDegree_eq_ofAdd_of_exp_lift γ
    ⟨fun s => (Real.log ‖(γ s : ℂ)‖ : ℂ) + ϑ (2 * π * s) * Complex.I, by
      refine (continuous_ofReal.comp (Continuous.log (by fun_prop) fun s => ?_)).add
        ((continuous_ofReal.comp (hϑ.comp_continuous (by fun_prop) hI)).mul continuous_const)
      simpa using (γ s).2⟩
    (fun s => by
      have h0 : (‖(γ s : ℂ)‖ : ℂ) ≠ 0 := by simpa using (γ s).2
      rw [ContinuousMap.coe_mk, exp_add, ← hexp _ (hI s), hγ, ← ofReal_exp,
        Real.exp_log (by simpa using (γ s).2), mul_div_cancel₀ _ h0]) m
    (by
      simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, mul_one, mul_zero, γ.source,
        γ.target]
      have : ϑ (2 * π) = ϑ 0 + 2 * π * m := by linarith
      rw [this]
      push_cast
      ring)
  rw [hdeg, Multiplicative.ofAdd.injective.eq_iff]
  exact ⟨fun h => hg.unique h, fun h => h ▸ hg⟩

/-- **The two notions of winding agree for loops**: if `s ↦ g (exp (2 π i s))` is a loop in the
punctured plane, `g` winds `n` times along the unit circle exactly if the loop has degree `n`. -/
theorem hasWinding_iff_loopDegree {g : ℂ → ℂ} {n : ℤ} {w : {z : ℂ // z ≠ 0}} (γ : Path w w)
    (h : ∀ s : I, (γ s : ℂ) = g (exp (2 * π * Complex.I * s))) :
    HasWinding g n ↔ BraidGroup.loopDegree w
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Multiplicative.ofAdd n :=
  hasWinding_iff_of_div_norm_eq γ fun s => by rw [h s]

/-- **The two notions of winding agree**: a function `g` winds `n` times along the unit circle
exactly if its direction `g / |g|` along the circle is a loop of degree `n` in the punctured
plane. -/
theorem hasWinding_iff {g : ℂ → ℂ} {n : ℤ} :
    HasWinding g n ↔ ∃ (w : {z : ℂ // z ≠ 0}) (γ : Path w w),
      (∀ s : I, (γ s : ℂ) =
        g (exp (2 * π * Complex.I * s)) / ‖g (exp (2 * π * Complex.I * s))‖) ∧
      BraidGroup.loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd n := by
  have hone : ∀ {x y : ℂ}, x ≠ 0 → x = y / ‖y‖ → x / ‖x‖ = y / ‖y‖ := fun {x y} hx e => by
    have hy : y ≠ 0 := by
      rintro rfl
      simp [hx] at e
    have : ‖x‖ = 1 := by
      rw [e, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hy)]
    rw [this, ofReal_one, div_one, e]
  constructor
  · intro hg
    have hpi := Real.pi_pos
    set F : ℝ → ℂ := fun t => g (exp (t * Complex.I)) / ‖g (exp (t * Complex.I))‖ with hF
    have hper : Function.Periodic F (2 * π) := periodic_direction g
    have hcont : Continuous F := by
      obtain ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, -⟩ := id hg
      refine continuous_of_periodic (a := -(π / 2)) (by positivity) hper ?_
      rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring,
        ← Icc_union_Icc_eq_Icc neg_pi_div_two_le_pi_div_two pi_div_two_le_three_pi_div_two]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact (ContinuousOn.cexp ((continuous_ofReal.comp_continuousOn c₁).mul
          continuousOn_const)).congr fun t ht => (h₁ t ht).symm
      · exact (ContinuousOn.cexp ((continuous_ofReal.comp_continuousOn c₂).mul
          continuousOn_const)).congr fun t ht => (h₂ t ht).symm
    have hne : ∀ t, F t ≠ 0 := fun t => by
      have := hg.ne_zero (Complex.norm_exp_ofReal_mul_I t)
      simp [hF, this]
    have he : ∀ s : I, F (2 * π * s) =
        g (exp (2 * π * Complex.I * s)) / ‖g (exp (2 * π * Complex.I * s))‖ := fun s => by
      simp only [hF]
      push_cast
      ring_nf
    let γ : Path (⟨F 0, hne 0⟩ : {z : ℂ // z ≠ 0}) ⟨F 0, hne 0⟩ :=
      { toFun := fun s => ⟨F (2 * π * s), hne _⟩
        source' := by simp
        target' := by simpa using hper 0 }
    exact ⟨_, γ, he, (hasWinding_iff_of_div_norm_eq γ fun s => hone (γ s).2 (he s)).1 hg⟩
  · rintro ⟨w, γ, h, hn⟩
    exact (hasWinding_iff_of_div_norm_eq γ fun s => hone (γ s).2 (h s)).2 hn

end Published2.Links.Winding
