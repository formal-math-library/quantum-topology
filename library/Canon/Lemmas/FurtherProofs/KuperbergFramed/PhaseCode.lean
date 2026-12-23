/-
Framed Heegaard diagrams after turns about the normal of the surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.DegreeTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhaseChart

/-!
# Framed diagrams and turns about the normal

The framing of a framed diagram is turned about the normal of the Heegaard surface, by an angle
which is given by a map `b` to the circle, and about its first vector, by an amount which is
continuous up to full turns. Let this amount have degree zero along the upper circles, and this
amount plus twice the angle of `b` degree zero along the lower circles. Then the diagram is framed
by the turned framing, perhaps after one more turn about the first vector by a constant.

## Main results

* `exists_isFramedHeegaardCode_of_phaseUnit`: the diagram framed by the turned framing.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion Real

namespace FurtherProofs.KuperbergFramed

/-- A loop in the circle, based at `1`, has an angle which starts at `0` and ends at an integer. -/
theorem exists_angle_loop {f : ℝ → Circle} (hf : Continuous f) (h0 : f 0 = 1)
    (h1 : f (2 * π) = 1) : ∃ (a : ℝ → ℝ) (d : ℤ), Continuous a ∧ a 0 = 0 ∧ a (2 * π) = d ∧
      ∀ s, Circle.exp (2 * π * a s) = f s := by
  let f' : C(ℝ, Circle) := ⟨f, hf⟩
  obtain ⟨θ, hθ⟩ := Circle.exists_lift_of_nullhomotopic f' ((id_nullhomotopic ℝ).comp_right f')
  have h2 : Circle.exp (θ 0) = 1 := (hθ 0).trans h0
  have h3 : ∀ s, Circle.exp (θ s - θ 0) = f s := fun s => by
    rw [Circle.exp_sub, h2, div_one]
    exact hθ s
  obtain ⟨d, hd⟩ := Circle.exp_eq_one.1 ((h3 _).trans h1)
  refine ⟨fun s => (θ s - θ 0) / (2 * π), d, (θ.continuous.sub continuous_const).div_const _,
    by simp, ?_, fun s => ?_⟩
  · beta_reduce
    rw [hd, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  · rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', h3]

/-- The turn about the first coordinate vector depends on its angle up to full turns. -/
theorem planeTurn_congr {a b : ℝ} (h : Circle.exp (2 * π * a) = Circle.exp (2 * π * b)) (y : ℝ) :
    planeTurn (a + y) = planeTurn (b + y) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : 2 * π * (a + y) = 2 * π * (b + y) + m * (2 * π) := by
    rw [mul_add, hm]
    ring
  refine LinearEquiv.ext fun v => ?_
  rw [planeTurn_apply, planeTurn_apply, h1, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

variable {M : Type} [TopologicalSpace M] [T2Space M] [NormalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h r : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {b : M → Circle} {H₁ H₂ : Set M} {θl θu : Fin g → ℝ}
  {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}

/-- **A framed diagram is framed by the turned framing**, if all is turned about the first vector by
a constant more which avoids countably many values. -/
theorem exists_isFramedHeegaardCode_of_phaseUnit
    (hC : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu) (hZ : HasZeroPair o F h α β) {c : ℕ}
    {lower upper : Fin g → List (Fin c)} {n t : Fin c → ℤ}
    (hR : IsStrictReading o F H₁ H₂ α β ϑl ψl ϑu ψu lower upper n t)
    (hb : ContinuousOn b {p | h p = 0}) (hbl : ∀ i, b (α i 1) = 1) (hbu : ∀ j, b (β j 1) = 1)
    (hrl : ∀ i, ∃ R : ℝ → ℝ, Continuous R ∧ R (2 * π) = R 0 ∧ ∀ s, Circle.exp (2 * π * R s) =
      b (α i (Circle.exp s)) ^ 2 * Circle.exp (2 * π * r (α i (Circle.exp s))))
    (hru : ∀ j, ∃ R : ℝ → ℝ, Continuous R ∧ R (2 * π) = R 0 ∧ ∀ s, Circle.exp (2 * π * R s) =
      Circle.exp (2 * π * r (β j (Circle.exp s)))) :
    ∃ T : Set ℝ, T.Countable ∧ ∀ y ∉ T,
      ∀ G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p, IsFraming o G →
        (∀ p, h p = 0 → ∀ v, G p v =
          F p (rotor (phaseUnit (b p) (unitNormal F h p)) (planeTurn (r p + y) v))) →
        ∃ (lower' upper' : Fin g → ℝ × List (Fin c)) (n' t' : Fin c → ℤ),
          IsFramedHeegaardCode o G H₁ H₂ α β lower' upper' n' t' := by
  have hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0 := fun p hp h0 => by
    obtain ⟨i, hi⟩ := hC.regular p hp
    exact hi (by rw [← gradVec_apply, h0]; rfl)
  have hmem : ∀ p ∈ H₁ ∩ H₂, h p = 0 := fun p hp => by
    rw [hC.eq_lower, hC.eq_upper] at hp
    exact le_antisymm hp.1 hp.2
  have hα0 : ∀ i z, h (α i z) = 0 := fun i z =>
    hmem _ (hC.isHeegaardDiagram.lower_subset i ⟨z, rfl⟩)
  have hβ0 : ∀ j z, h (β j z) = 0 := fun j z =>
    hmem _ (hC.isHeegaardDiagram.upper_subset j ⟨z, rfl⟩)
  choose ψl₀ _ hl using hC.lower
  choose ψu₀ _ hu using hC.upper
  obtain ⟨ε, i, j, s, u, hx, hinj, hall, hlow, hupp⟩ := hR
  -- the angles of `b` along the circles
  have hloop : ∀ {c : Circle → M}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s : ℝ => c (Circle.exp s)) →
      (∀ z, h (c z) = 0) → b (c 1) = 1 → ∃ (a : ℝ → ℝ) (d : ℤ), Continuous a ∧ a 0 = 0 ∧
        a (2 * π) = d ∧ ∀ s, Circle.exp (2 * π * a s) = b (c (Circle.exp s)) := fun hc hc0 h1 =>
    exists_angle_loop (hb.comp_continuous hc.continuous fun s => hc0 _) (by simpa using h1)
      (by simpa using h1)
  choose al dl hal hal0 hald hale using fun i => hloop (hl i).1.1 (hα0 i) (hbl i)
  choose au du hau hau0 haud haue using fun j => hloop (hu j).1.1 (hβ0 j) (hbu j)
  choose Rl hRl hRl0 hRle using hrl
  choose Ru hRu hRu0 hRue using hru
  -- the constants which make a twist at a base point or at a crossing an integer
  refine ⟨(⋃ i, range fun z : ℤ => ψl₀ i - (Rl i 0 - 2 * al i 0) - z) ∪
    (⋃ j, range fun z : ℤ => ψu₀ j - Ru j 0 - z) ∪ ⋃ x, range fun z : ℤ =>
      ψl (i x) (s x) - al (i x) (s x) - (Rl (i x) (s x) - 2 * al (i x) (s x)) - z,
    ((countable_iUnion fun i => countable_range _).union
      (countable_iUnion fun j => countable_range _)).union (countable_iUnion fun x =>
        countable_range _), fun y hy G hGF hG => ?_⟩
  simp only [mem_union, mem_iUnion, mem_range, not_or, not_exists] at hy
  obtain ⟨⟨hyl, hyu⟩, hyx⟩ := hy
  have hh := hC.contMDiff
  have hchart : ∀ {w : ℤ} {χ}, IsZeroChart o F h χ w → IsZeroChart o G h χ w := fun hχ =>
    isZeroChart_of_phaseUnit hC.isFraming hh hreg hb hG hχ
  -- rotation and twist along a circle
  have hcirc : ∀ {c : Circle → M} {σ θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}, IsCircleRotation F h c σ ϑ ψ θ ψ₀ →
      (∀ z, h (c z) = 0) → ∀ {a ρ : ℝ → ℝ}, Continuous a → Continuous ρ →
      (∀ s, Circle.exp (2 * π * a s) = b (c (Circle.exp s))) →
      (∀ s, Circle.exp (2 * π * ρ s) = Circle.exp (2 * π * r (c (Circle.exp s)))) → a 0 = 0 →
      ∀ {d : ℤ}, a (2 * π) = d → ρ (2 * π) = ρ 0 + (σ - 1) * d → (∀ z : ℤ, ψ₀ - ρ 0 - z ≠ y) →
      IsCircleRotation G h c σ (fun s => ϑ s - a s) (fun s => ψ s - a s - (ρ s + y)) (θ - d)
        (ψ₀ - (ρ 0 + y)) := by
    intro c σ θ ψ₀ ϑ ψ hc hc0 a ρ ha hρ hae hρe ha0 d had hρd hψ₀
    refine isCircleRotation_of_screw_of_twist (ρ := fun s => ρ s + y) hc
      (fun z => hh.mdifferentiableAt (by simp)) hc0 ha (hρ.add continuous_const) (fun s v => ?_) ha0
      had (by linarith) fun z hz => hψ₀ z (by linarith)
    rw [hG _ (hc0 _), phaseUnit_eq_screw (hreg _ (hc0 _)) (hae s), planeTurn_congr (hρe s)]
  have hlower : ∀ i, IsLowerCircle o G h (α i) (θl i - dl i) (fun s => ϑl i s - al i s)
      (fun s => ψl i s - al i s - (Rl i s - 2 * al i s + y)) (ψl₀ i - (Rl i 0 - 2 * al i 0 + y)) :=
    fun i => by
      obtain ⟨hr, ⟨m, hm⟩, χ, hχ, hχ0⟩ := hl i
      refine ⟨hcirc (ρ := fun s => Rl i s - 2 * al i s) hr (hα0 i) (hal i)
        ((hRl i).sub (continuous_const.mul (hal i))) (hale i) (fun s => ?_) (hal0 i) (hald i) ?_
        (hyl i), ⟨m - dl i, ?_⟩, χ, hchart hχ, hχ0⟩
      · have h1 : 2 * π * (Rl i s - 2 * al i s) =
            2 * π * Rl i s - (2 * π * al i s + 2 * π * al i s) := by ring
        rw [h1, Circle.exp_sub, Circle.exp_add, hRle, hale, pow_two, mul_div_cancel_left]
      · rw [hRl0, hald, hal0]
        ring
      · rw [hm]
        push_cast
        ring
  have hupper : ∀ j, IsUpperCircle o G h (β j) (θu j - du j) (fun s => ϑu j s - au j s)
      (fun s => ψu j s - au j s - (Ru j s + y)) (ψu₀ j - (Ru j 0 + y)) := fun j => by
    obtain ⟨hr, ⟨m, hm⟩, χ, hχ, hχ0⟩ := hu j
    refine ⟨hcirc hr (hβ0 j) (hau j) (hRu j) (haue j) (hRue j) (hau0 j) (haud j) (by
      rw [hRu0]; ring) (hyu j), ⟨m - du j, ?_⟩, χ, hchart hχ, hχ0⟩
    rw [hm]
    push_cast
    ring
  -- the crossings
  have hint : ∀ x, ∃ k : ℤ, al (i x) (s x) = au (j x) (u x) + k := fun x => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hale (i x) (s x)).trans
      ((congrArg b (hx x).2.2.1).trans (haue (j x) (u x)).symm))
    exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (by ring))⟩
  choose k hk using hint
  refine ⟨fun i => (θl i - dl i, lower i), fun j => (θu j - du j, upper j), fun x => n x - 2 * k x,
    fun x => (⌊-(ψl (i x) (s x) - al (i x) (s x) - (Rl (i x) (s x) - 2 * al (i x) (s x) + y))⌋ -
        ⌊-(ψl₀ (i x) - (Rl (i x) 0 - 2 * al (i x) 0 + y))⌋) -
      (⌊-(ψu (j x) (u x) - au (j x) (u x) - (Ru (j x) (u x) + y))⌋ -
        ⌊-(ψu₀ (j x) - (Ru (j x) 0 + y))⌋), hGF, hC.isHeegaardDiagram, h, hh, hC.eq_lower,
    hC.eq_upper, fun p hp => ?_, _, _, _, _, _, _, hlower, hupper, ⟨ε, i, j, s, u, fun x => ?_,
    hinj, hall, hlow, hupp⟩, hZ.of_phaseUnit hC.isFraming hh hreg hb hG hGF⟩
  · obtain ⟨h1, h2⟩ := frameGradient_of_phaseUnit (r := fun p => r p + y) (hreg p hp) (hG p hp)
    by_contra! h0
    obtain ⟨h3, h4⟩ := h2.1 ⟨h0 1, h0 2⟩
    refine hreg p hp ?_
    ext i
    fin_cases i
    exacts [h1.symm.trans (h0 0), h3, h4]
  · obtain ⟨hs, hu', hp, hε, hperp, hn, -, -⟩ := hx x
    refine ⟨⟨_, ⟨hs, hp⟩, hu', rfl⟩, hε, ?_, ?_, fun z hz => hyx x z (by linarith), rfl⟩
    · exact (inner_symm_of_phaseUnit (r := fun p => r p + y) (hreg _ (hα0 _ _)) (hG _ (hα0 _ _)) hp
        _ _).trans hperp
    · push_cast
      rw [hn, hk]
      ring

end FurtherProofs.KuperbergFramed
