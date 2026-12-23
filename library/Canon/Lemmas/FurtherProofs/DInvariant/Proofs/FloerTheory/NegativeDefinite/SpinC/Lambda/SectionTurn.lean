import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.Orientation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Section

/-!
# Two fields along a loop

Along a loop in the domain of a positive reading let `u`, `w` be two fields each independent of
`T` over `J`.  Their readings have normal coordinates against a lift to spinors of the reading of
`J T`; the determinant of `(T, w)` in `(T, u)` turns as the quotient of these coordinates.  So the
values of a primitive by pairs on the two differ by the difference of the turns.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsPairPrimitive.loopValue_sub_eq_turns`.
-/

open Module Set Function AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.SpinClass EulerVect PoleDegree Bundle

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S : AlmostComplexPair oX}
  {ψ : singularCochain X ℚ 2} {η : singularCochain S.Pairs ℚ 1}
  {Y : Type} [TopologicalSpace Y] {T : ∀ x : X, TangentSpace (𝓡∂ 4) x}
  {R : SpinC.OrbitReading X Y T}

/-- The structure of a pair is continuous along continuous fields. -/
theorem continuous_J {A : Type} [TopologicalSpace A] {p : A → X}
    {u : ∀ a, TangentSpace (𝓡∂ 4) (p a)}
    (hu : Continuous fun a => (⟨p a, u a⟩ : TangentBundle (𝓡∂ 4) X))
    (hp : ∀ a, p a ∉ S.punctures) :
    Continuous fun a => (⟨p a, S.J (p a) (u a)⟩ : TangentBundle (𝓡∂ 4) X) :=
  S.isAlmostComplex.1.comp_continuous
    (f := fun a => ((0 : ℝ), (⟨p a, u a⟩ : TangentBundle (𝓡∂ 4) X)))
    (continuous_const.prodMk hu) fun a => ⟨left_mem_Icc.2 zero_le_one, hp a⟩

/-- **The values on two fields differ by the difference of their turns.** -/
theorem IsPairPrimitive.loopValue_sub_eq_turns (h : IsPairPrimitive S ψ η)
    (hR : R.IsPositive oX) {p : Circle → X} (hdom : ∀ z, p z ∈ R.domain)
    (hp : ∀ z, p z ∉ S.punctures)
    (hT : Continuous fun z => (⟨p z, T (p z)⟩ : TangentBundle (𝓡∂ 4) X))
    {u w : ∀ z, TangentSpace (𝓡∂ 4) (p z)}
    (hu : Continuous fun z => (⟨p z, u z⟩ : TangentBundle (𝓡∂ 4) X))
    (hw : Continuous fun z => (⟨p z, w z⟩ : TangentBundle (𝓡∂ 4) X))
    (hli : ∀ z, LinearIndependent ℝ ![T (p z), S.J (p z) (T (p z)), u z, S.J (p z) (u z)])
    {s : ℝ → ℂ × ℂ} (hs : Continuous s) (hsp : Periodic s (2 * π))
    (hsn : ∀ θ, IsSpinor (R.read (p (Circle.exp θ)) (S.J (p (Circle.exp θ)) (T (p (Circle.exp θ)))))
      (s θ) ∧ s θ ≠ 0) {m m' : ℤ}
    (hm : Winds (fun θ => normal (s θ) (R.read (p (Circle.exp θ)) (u (Circle.exp θ)))) m)
    (hm' : Winds (fun θ => normal (s θ) (R.read (p (Circle.exp θ)) (w (Circle.exp θ)))) m') :
    loopValue η (pairSection S (u := fun z => T (p z)) (w := w) hT hw hp) - loopValue η (pairSection S (u := fun z => T (p z)) (w := u) hT hu hp) =
      (m : ℚ) - m' := by
  have hrc : ∀ {f : ∀ z, TangentSpace (𝓡∂ 4) (p z)},
      Continuous (fun z => (⟨p z, f z⟩ : TangentBundle (𝓡∂ 4) X)) →
        Continuous fun θ => normal (s θ) (R.read (p (Circle.exp θ)) (f (Circle.exp θ))) := by
    intro f hf
    have h1 : Continuous fun θ : ℝ =>
        (⟨p (Circle.exp θ), f (Circle.exp θ)⟩ : TangentBundle (𝓡∂ 4) X) :=
      hf.comp Circle.exp.continuous
    have h2 : Continuous fun θ : ℝ => R.read (p (Circle.exp θ)) (f (Circle.exp θ)) :=
      R.continuousOn_read.comp_continuous h1 fun θ => hdom _
    exact Continuous.comp'
      (f := fun θ : ℝ => (s θ, R.read (p (Circle.exp θ)) (f (Circle.exp θ))))
      (g := fun q : (ℂ × ℂ) × (ℝ × ℂ) => normal q.1 q.2) continuous_normal (hs.prodMk h2)
  set ν : ℝ → ℂ := fun θ => normal (s θ) (R.read (p (Circle.exp θ)) (u (Circle.exp θ))) with hν
  set ν' : ℝ → ℂ := fun θ => normal (s θ) (R.read (p (Circle.exp θ)) (w (Circle.exp θ))) with hν'
  set μ : ℝ → ℂ := fun θ => normal (s θ)
    (R.read (p (Circle.exp θ)) (S.J (p (Circle.exp θ)) (u (Circle.exp θ)))) / ν θ with hμ
  obtain ⟨l, hl, hle, hln⟩ := hm
  obtain ⟨l', hl', hle', hln'⟩ := hm'
  have hν0 : ∀ θ, ν θ ≠ 0 := fun θ => by rw [← hle θ]; exact Complex.exp_ne_zero _
  have hνc : Continuous ν := hrc hu
  have hμc : Continuous μ := (hrc (continuous_J hu hp)).div hνc hν0
  have hper : ∀ (f : ∀ z, TangentSpace (𝓡∂ 4) (p z)) (θ : ℝ),
      normal (s (θ + 2 * π)) (R.read (p (Circle.exp (θ + 2 * π))) (f (Circle.exp (θ + 2 * π)))) =
        normal (s θ) (R.read (p (Circle.exp θ)) (f (Circle.exp θ))) := fun f θ => by
    rw [hsp θ, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hμp : Periodic μ (2 * π) := fun θ => by
    simp only [hμ, hν]
    rw [hper u θ, hper (fun z => S.J (p z) (u z)) θ]
  have hμ0 : ∀ θ, 0 < (μ θ).im := fun θ =>
    SpinC.OrbitReading.normal_ratio_im_pos hR (hdom _) (hp _) (hli _) (hsn θ).1 (hsn θ).2
  set q : ℝ → ℂ := fun θ => ν' θ / ν θ with hq
  have hqc : Continuous q := (hrc hw).div hνc hν0
  have hqp : Periodic q (2 * π) := fun θ => by
    simp only [hq, hν, hν']
    rw [hper u θ, hper w θ]
  have hqw : Winds q (m' - m) := by
    refine ⟨fun θ => l' θ - l θ, hl'.sub hl, fun θ => ?_, ?_⟩
    · rw [Complex.exp_sub, hle', hle]
    · push_cast
      linear_combination hln' - hln
  -- the coefficient of the first field
  set β : ℝ → ℝ := fun θ => (q θ).im / (μ θ).im
  set b : ℝ → ℂ := fun θ =>
    (((q θ).re - β θ * (μ θ).re : ℝ) : ℂ) + (β θ : ℂ) * Complex.I with hb
  have hβ : Continuous β := (Complex.continuous_im.comp hqc).div
    (Complex.continuous_im.comp hμc) fun θ => (hμ0 θ).ne'
  have hbc : Continuous b := by
    simp only [hb]
    fun_prop
  have hbp : Periodic b (2 * π) := fun θ => by simp only [hb, β, hqp θ, hμp θ]
  have hbre : ∀ θ, (b θ).re = (q θ).re - β θ * (μ θ).re ∧ (b θ).im = β θ := fun θ => by
    simp [hb]
  have hqb : ∀ θ, ((b θ).re : ℂ) + ((b θ).im : ℂ) * μ θ = q θ := fun θ => by
    rw [(hbre θ).1, (hbre θ).2]
    apply Complex.ext
    · simp
    · simp [β, div_mul_cancel₀ _ (hμ0 θ).ne']
  have hb0 : ∀ θ, b θ ≠ 0 := fun θ e =>
    div_ne_zero (show ν' θ ≠ 0 by rw [← hle' θ]; exact Complex.exp_ne_zero _) (hν0 θ)
      (show q θ = 0 by rw [← hqb θ, e]; simp)
  obtain ⟨k, hk⟩ := exists_winds hbc hb0 hbp
  have hkq : k = m' - m :=
    ((funext hqb ▸ winds_re_add_im_mul hμc hμp hμ0 hbc hbp hk : Winds q k)).unique hqw
  -- the coefficient of `T`
  have hcomb : ∀ θ, ∃ a : ℂ, w (Circle.exp θ) = S.complexComb (T (p (Circle.exp θ)))
      (u (Circle.exp θ)) (a, b θ) := by
    intro θ
    set x := p (Circle.exp θ)
    set d : TangentSpace (𝓡∂ 4) x := w (Circle.exp θ) - (b θ).re • u (Circle.exp θ) -
      (b θ).im • S.J x (u (Circle.exp θ)) with hd
    have hv0 : R.read x (S.J x (T x)) ≠ 0 := fun e => by
      obtain ⟨c, hc⟩ := R.exists_eq_add x (hdom _) (S.J x (T x))
      rw [e, map_zero, zero_add] at hc
      have h4 := Fintype.linearIndependent_iff.1 (hli (Circle.exp θ)) ![c, -1, 0, 0]
        (by simp [Fin.sum_univ_four, x, hc]) 1
      norm_num at h4
    have hd0 : normal (s θ) (R.read x d) = 0 := by
      have hadd : ∀ A B : ℝ × ℂ, normal (s θ) (A - B) = normal (s θ) A - normal (s θ) B :=
        fun A B => by simp [normal, map_sub]
      rw [hd, map_sub, map_sub, map_smul, map_smul, hadd, hadd, normal_smul, normal_smul]
      have e := hqb θ
      simp only [hq, hμ] at e
      field_simp [hν0 θ] at e
      linear_combination -e
    obtain ⟨r, hr⟩ : ∃ r : ℝ, R.read x d = r • R.read x (S.J x (T x)) := by
      by_contra! hall
      exact normal_ne_zero hv0 (hsn θ).1 (hsn θ).2 hall hd0
    obtain ⟨c, hc⟩ := R.exists_eq_add x (hdom _) (d - r • S.J x (T x))
    rw [map_sub, map_smul, hr, sub_self, map_zero, zero_add] at hc
    refine ⟨⟨c, r⟩, ?_⟩
    have e : w (Circle.exp θ) = c • T x + r • S.J x (T x) + (b θ).re • u (Circle.exp θ) +
        (b θ).im • S.J x (u (Circle.exp θ)) := by
      rw [← hc, hd]
      abel
    exact e
  choose a ha using hcomb
  have hturn := h.turn (pairSection S (u := fun z => T (p z)) (w := u) hT hu hp) (pairSection S (u := fun z => T (p z)) (w := w) hT hw hp) hli
    (fun θ => ((1, 0), (a θ, b θ))) (fun θ => ?_) k (by simpa [coordDet] using hk)
  · rw [hturn, hkq]
    push_cast
    ring
  · refine Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ (ha θ)))
    show T (p (Circle.exp θ)) = S.complexComb _ _ ((1 : ℂ), (0 : ℂ))
    simp [combThrough, pairSection]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
