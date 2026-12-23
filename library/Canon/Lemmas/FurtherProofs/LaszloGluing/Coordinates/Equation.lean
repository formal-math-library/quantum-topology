/-
An equation for families of holomorphic functions, solved up to a given order.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.Combination
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.Taylor

/-!
# An equation for holomorphic functions

A linear combination of members `G` of families of holomorphic functions should be the product of a
holomorphic function `B` and a given function `P`, up to the order `M` at zero.  The coefficients of
the combination, which also move the parameters of the families, are found by the implicit function
theorem.

## Main definition

* `LaszloRoute.IsHolomorphicFamily`: smooth families of holomorphic functions on a disc.

## Main result

* `LaszloRoute.exists_combination_eq`: the coefficients.
-/

noncomputable section

open Filter Set Topology Metric FurtherTheory.Faithful
open scoped ContDiff

namespace LaszloRoute

variable {T E A : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℂ A] {D M : ℕ} {t₀ : T} {p₀ : E} {y : Fin D → E}
  {r : ℝ}

/-- A family of functions that are holomorphic on the disc of radius `r`, for the parameters near
`x₀`, and smooth at `x₀`. -/
structure IsHolomorphicFamily (x₀ : E) (r : ℝ) (f : E → ℂ → A) : Prop where
  contDiffAt : ∀ s ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ (fun q : E × ℂ => f q.1 q.2) (x₀, s)
  differentiableOn : ∀ᶠ x in 𝓝 x₀, DifferentiableOn ℂ (f x) (ball 0 r)

/-- For one point the members of a family are differentiable in the parameter. -/
theorem IsHolomorphicFamily.differentiableAt {f : E → ℂ → A} {x₀ : E}
    (h : IsHolomorphicFamily x₀ r f) {s : ℂ} (hs : s ∈ ball (0 : ℂ) r) :
    DifferentiableAt ℝ (fun x => f x s) x₀ :=
  ((h.contDiffAt s hs).differentiableAt (by simp)).comp x₀ (f := fun x => (x, s)) (by fun_prop)

/-- One holomorphic function as a family. -/
theorem isHolomorphicFamily_const [CompleteSpace A] {f : ℂ → A}
    (hf : DifferentiableOn ℂ f (ball 0 r)) (x₀ : E) : IsHolomorphicFamily x₀ r fun _ => f where
  contDiffAt s hs := ContDiffAt.comp (x₀, s) (g := f) (((hf.contDiffOn isOpen_ball).contDiffAt
    (isOpen_ball.mem_nhds hs)).restrict_scalars ℝ) contDiffAt_snd
  differentiableOn := Eventually.of_forall fun _ => hf

variable {G₀ : T × E → ℂ → A} {G : Fin D → T × E → ℂ → A} {B : ℂ → A} {β : Fin D → ℂ → A}
  {P : T → ℂ → A}

/-- Linear combinations with parameters that move. -/
theorem IsHolomorphicFamily.combination (h₀ : IsHolomorphicFamily (t₀, p₀) r G₀)
    (h : ∀ q, IsHolomorphicFamily (t₀, p₀) r (G q)) :
    IsHolomorphicFamily (t₀, (0 : Fin D → ℝ)) r fun x s =>
      combination p₀ y (fun x => G₀ x s) (fun q x => G q x s) x where
  contDiffAt s hs := contDiffAt_combination (h₀.contDiffAt s hs) fun q => (h q).contDiffAt s hs
  differentiableOn := by
    have h1 : Continuous fun x : T × (Fin D → ℝ) => (x.1, p₀ + ∑ q, x.2 q • y q) := by fun_prop
    have h2 : Tendsto (fun x : T × (Fin D → ℝ) => (x.1, p₀ + ∑ q, x.2 q • y q)) (𝓝 (t₀, 0))
        (𝓝 (t₀, p₀)) := by simpa using h1.tendsto (t₀, 0)
    filter_upwards [h2.eventually h₀.differentiableOn,
      h2.eventually (eventually_all.2 fun q => (h q).differentiableOn)] with x h3 h4
    exact h3.add (DifferentiableOn.fun_sum fun q _ => (h4 q).const_smul (x.2 q))

/-- The left side of the equation. -/
theorem isHolomorphicFamily_equation [CompleteSpace A] (h₀ : IsHolomorphicFamily (t₀, p₀) r G₀)
    (h : ∀ q, IsHolomorphicFamily (t₀, p₀) r (G q)) (hB : DifferentiableOn ℂ B (ball 0 r))
    (hβ : ∀ q, DifferentiableOn ℂ (β q) (ball 0 r)) (hP : IsHolomorphicFamily t₀ r P) :
    IsHolomorphicFamily (t₀, (0 : Fin D → ℝ)) r fun x s =>
      LaszloRoute.combination p₀ y (fun x => G₀ x s) (fun q x => G q x s) x -
        (B s + ∑ q, x.2 q • β q s) * P x.1 s where
  contDiffAt s hs := by
    have h1 : ∀ q, ContDiffAt ℝ ∞ (fun x : (T × (Fin D → ℝ)) × ℂ => x.1.2 q) ((t₀, 0), s) :=
      fun q => by fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun x : (T × (Fin D → ℝ)) × ℂ => P x.1.1 x.2) ((t₀, 0), s) :=
      ContDiffAt.comp ((t₀, 0), s) (g := fun q : T × ℂ => P q.1 q.2)
        (f := fun x : (T × (Fin D → ℝ)) × ℂ => (x.1.1, x.2)) (hP.contDiffAt s hs) (by fun_prop)
    exact ((IsHolomorphicFamily.combination h₀ h).contDiffAt s hs).sub
      ((((isHolomorphicFamily_const hB (t₀, (0 : Fin D → ℝ))).contDiffAt s hs).add
        (ContDiffAt.sum fun q _ => (h1 q).smul
          ((isHolomorphicFamily_const (hβ q) (t₀, (0 : Fin D → ℝ))).contDiffAt s hs))).mul h2)
  differentiableOn := by
    filter_upwards [(IsHolomorphicFamily.combination (y := y) h₀ h).differentiableOn,
      (continuous_fst.tendsto (t₀, (0 : Fin D → ℝ))).eventually hP.differentiableOn] with x h1 h2
    exact h1.sub ((hB.add (DifferentiableOn.fun_sum fun q _ => (hβ q).const_smul (x.2 q))).mul h2)

/-- **Solution of the equation**, up to the order `M`, if the derivatives in the coefficients are
all the polynomials of lower degree. -/
theorem exists_combination_eq [CompleteSpace T] [CompleteSpace A] (hr : 0 < r)
    (h₀ : IsHolomorphicFamily (t₀, p₀) r G₀) (h : ∀ q, IsHolomorphicFamily (t₀, p₀) r (G q))
    (hB : DifferentiableOn ℂ B (ball 0 r)) (hβ : ∀ q, DifferentiableOn ℂ (β q) (ball 0 r))
    (hP : IsHolomorphicFamily t₀ r P) (hG₀ : ∀ s ∈ ball (0 : ℂ) r, G₀ (t₀, p₀) s = B s * P t₀ s)
    (b : Module.Basis (Fin D) ℝ (Fin M → A))
    (hb : ∀ q, ∀ s ∈ ball (0 : ℂ) r, G q (t₀, p₀) s + fderiv ℝ (fun x => G₀ x s) (t₀, p₀) (0, y q) -
      β q s * P t₀ s = ∑ k : Fin M, s ^ (k : ℕ) • b q k) :
    ∃ (v : T → Fin D → ℝ) (R : T → ℂ → A), v t₀ = 0 ∧ ContDiffAt ℝ ∞ v t₀ ∧
      ContDiffAt ℝ ∞ (fun q : T × ℂ => R q.1 q.2) (t₀, 0) ∧ R t₀ 0 = 0 ∧
      ∀ᶠ t in 𝓝 t₀, DifferentiableOn ℂ (R t) (ball 0 r) ∧ ∀ s,
        LaszloRoute.combination p₀ y (fun x => G₀ x s) (fun q x => G q x s) (t, v t) =
          s ^ M • R t s + (B s + ∑ q, v t q • β q s) * P t s := by
  have hH := isHolomorphicFamily_equation (y := y) h₀ h hB hβ hP
  set H : T × (Fin D → ℝ) → ℂ → A := fun x s =>
    LaszloRoute.combination p₀ y (fun x => G₀ x s) (fun q x => G q x s) x -
      (B s + ∑ q, x.2 q • β q s) * P x.1 s with hHd
  have hr0 := mem_ball_self (x := (0 : ℂ)) hr
  have h0 : ∀ᶠ s in 𝓝 0, H (t₀, 0) s = 0 := by
    filter_upwards [ball_mem_nhds 0 hr] with s hs
    rw [hHd]
    beta_reduce
    rw [combination_zero]
    simpa using sub_eq_zero.2 (hG₀ s hs)
  have hv : ∀ v, ∀ᶠ s in 𝓝[≠] (0 : ℂ), fderiv ℝ (fun x => H x s) (t₀, 0) (0, v) =
      ∑ k : Fin M, s ^ (k : ℕ) • b.equivFunL.symm v k := fun v => by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 hr)] with s hs
    have hv' : ∀ q, HasDerivAt (fun τ : ℝ => (τ • v) q) (v q) 0 := fun q => by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v q)
    have hl : HasDerivAt (fun τ : ℝ => (t₀, τ • v)) (0, v) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_pi.2 hv')
    have h1 := (hH.differentiableAt hs).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have h2 := hasDerivAt_combination (y := y) (h₀.differentiableAt hs)
      (fun q => (h q).differentiableAt hs) v
    have h3 : HasDerivAt (fun τ : ℝ => (B s + ∑ q, (τ • v) q • β q s) * P t₀ s)
        ((∑ q, v q • β q s) * P t₀ s) 0 :=
      ((HasDerivAt.fun_sum fun q _ => (hv' q).smul_const (β q s)).const_add (B s)).mul_const _
    have h5 : ∀ k, b.equivFunL.symm v k = ∑ q, v q • b q k := fun k => by
      have h6 : b.equivFunL.symm v = ∑ q, v q • b q := b.equivFun_symm_apply v
      rw [h6, Finset.sum_apply]
      rfl
    rw [h1.unique (h2.sub h3), Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [smul_mul_assoc, ← smul_sub]
    refine (Finset.sum_congr rfl fun q _ => congrArg (v q • ·)
      ((congrArg (· - _) (add_comm _ _)).trans (hb q s hs))).trans ?_
    simp only [h5, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => smul_comm _ _ _
  obtain ⟨v, hv0, hvc, hvH⟩ := exists_eq_pow_smul (hH.contDiffAt 0 hr0) hr hH.differentiableOn h0
    b.equivFunL.symm hv
  have hp : Tendsto (fun t => (t, v t)) (𝓝 t₀) (𝓝 (t₀, 0)) := by
    have h1 := (continuousAt_id (x := t₀)).prodMk hvc.continuousAt
    rw [ContinuousAt, hv0] at h1
    exact h1
  have hHt := (isSmoothWithin_taylorRemainder (R := univ) (hH.contDiffAt 0 hr0).isSmoothWithin hr
    (by simpa only [nhdsWithin_univ] using hH.differentiableOn) M).2
  rw [nhdsWithin_univ] at hHt
  refine ⟨v, fun t => taylorRemainder (H (t, v t)) M, hv0, hvc, ?_, ?_, ?_⟩
  · have h1 := contDiffAt_taylorRemainder (hH.contDiffAt 0 hr0) hr hH.differentiableOn M
    rw [← hv0] at h1
    exact ContDiffAt.comp (t₀, (0 : ℂ)) (f := fun q : T × ℂ => ((q.1, v q.1), q.2)) h1
      ((contDiffAt_fst.prodMk (hvc.comp (t₀, (0 : ℂ)) contDiffAt_fst)).prodMk contDiffAt_snd)
  · beta_reduce
    rw [hv0]
    exact (taylorRemainder_eventuallyEq_zero h0 M).self_of_nhds
  · filter_upwards [hp.eventually hHt, hvH] with t h1 h2
    exact ⟨h1, fun s => sub_eq_iff_eq_add.1 (h2 s)⟩

end LaszloRoute

end
