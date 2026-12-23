/-
Flat bundles are trivial off one point, in smooth families.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Completion
import Canon.Lemmas.FurtherProofs.LaszloGluing.Frame
import Canon.Lemmas.FurtherProofs.LaszloGluing.Word

/-!
# Flat bundles are glued by words

A flat bundle with values in `SU(N)` over a closed surface is trivial off one point, and glued there
by a product of root loops.  Near one parameter of a smooth family of flat bundles everything can be
chosen smooth.

## Main results

* `LaszloRoute.exists_trivialisation`
* `LaszloRoute.exists_gluing`
-/

noncomputable section

open Set Filter Topology FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups ContDiff Matrix.Norms.L2Operator

namespace LaszloRoute

variable {Γ : Type*} [Group Γ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
  {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)} {μ : Γ → E → ℂ → ℂ}
  {j : Γ → E → ℂ → Matrix (Fin N) (Fin N) ℂ} {q : ℂ} {r : ℝ} {i₀ : Fin N}

/-- Independent columns have a Gram determinant. -/
theorem gram_ne_zero {X : Matrix (Fin N) (Fin N) ℂ}
    (h : LinearIndependent ℂ fun i : {i // i ≠ i₀} => X.col i) : gram i₀ X ≠ 0 := fun h0 => by
  obtain ⟨e, he⟩ := exists_isUnit_updateCol h
  have h1 : ∀ k, X.adjugate i₀ k = 0 := by
    have h2 : ∑ k, (Complex.normSq (X.adjugate i₀ k) : ℂ) = 0 := by
      simpa [gram, Matrix.mul_apply, Complex.mul_conj] using h0
    have h3 : ∑ k, Complex.normSq (X.adjugate i₀ k) = 0 := by exact_mod_cast h2
    exact fun k => Complex.normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).1 h3 k
        (Finset.mem_univ k))
  refine (Matrix.isUnit_iff_isUnit_det _).1 he |>.ne_zero ?_
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun k _ => by rw [h1, zero_mul]

/-- **Flat bundles are trivial off one point**, in smooth families: the matrices `A` have determinant
one, and the columns but one are those of `F`, which are independent at the point also. -/
theorem exists_trivialisation [Group.FG Γ] [NeZero N] (h : IsFactorFamily R x₀ ι μ j)
    (hj : ∀ x ∈ R, IsFlat fun γ => j γ x) {ρ : Γ →* Matrix.unitaryGroup (Fin N) ℂ}
    (hρ : (fun γ => j γ x₀) = flatFactor ρ) (hq : q ∈ upperHalfPlaneSet) (hr0 : 0 < r)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ Metric.ball q r, ∀ γ,
      moebius (ι x γ) w ∈ Metric.ball q r → γ = 1)
    (hf : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1) (i₀ : Fin N) :
    ∃ (n k : ℕ) (F G A B : E → ℂ → Matrix (Fin N) (Fin N) ℂ), IsPolarFamily R x₀ ι j q r n F G ∧
      (LinearIndependent ℂ fun i : {i // i ≠ i₀} => (G x₀ 0).col i) ∧
      IsPolarFamily R x₀ ι j q r k A B ∧ ∀ᶠ x in 𝓝[R] x₀, ∀ z ∈ upperHalfPlaneSet,
        (∀ γ, moebius (ι x γ) z ≠ q) → (A x z).det = 1 ∧
          A x z * (1 - Matrix.single i₀ i₀ 1) = F x z * (1 - Matrix.single i₀ i₀ 1) := by
  have hr₀ := hr.self_of_nhdsWithin h.mem
  obtain ⟨m, hm⟩ := exists_detecting h.isProperCocompact ρ (j := fun γ => j γ x₀)
    (fun γ z _ => congrFun (congrFun hρ γ) z) hq
  obtain ⟨n, hn, f, g, hfg, hf1, hg1⟩ := exists_frame h.isProperCocompact ρ hq hr0 hrU hr₀ hf i₀
    (m + 1)
  rw [← hρ] at hfg
  obtain ⟨F, G, hF, hFf⟩ := exists_isPolarFamily h hq hr0 hrU hr
    (e := fun k : Fin m × Fin N × Fin N => k.1) (fun k => k.1.2.trans_le (by omega)) hm hfg
  have hG0 : G x₀ 0 = g 0 := (hF.eventually.self_of_nhdsWithin h.mem).eqOn_ball hfg
    (fun s hs _ => hFf _ (hrU (by simpa using hs))) (Metric.mem_ball_self hr0)
  have h0 := hg1 0 (Metric.mem_ball_self hr0)
  rw [← hG0] at h0
  obtain ⟨k, A, B, hA, hAF⟩ := exists_completion h hj hq hr0 hrU hr (show 0 < n by omega) hF
    (fun z hz hzq => by rw [hFf z hz]; exact gram_ne_zero (hf1 z hz hzq)) (gram_ne_zero h0)
  exact ⟨n, k, F, G, A, B, hF, h0, hA, hAF⟩

/-- A diagonal matrix with two values. -/
theorem mul_diagonal_ite (X : Matrix (Fin N) (Fin N) ℂ) (i₀ : Fin N) (a b : ℂ) :
    X * (Matrix.diagonal fun i => if i = i₀ then a else b) =
      b • (X * (1 - Matrix.single i₀ i₀ 1)) + a • (X * Matrix.single i₀ i₀ 1) := by
  ext i k
  rw [Matrix.mul_diagonal]
  split_ifs with hk
  · subst hk
    simp [mul_sub, mul_comm]
  · simp [mul_sub, Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, mul_comm]

/-- The columns of a matrix with another column `i₀`. -/
theorem col_mul_one_sub_add (X Y : Matrix (Fin N) (Fin N) ℂ) (i : {i // i ≠ i₀}) :
    (X * (1 - Matrix.single i₀ i₀ 1) + Y * Matrix.single i₀ i₀ 1).col i = X.col i := by
  ext a
  simp [mul_sub, Matrix.mul_single_apply_of_ne _ _ _ _ _ i.2]

/-- **Flat bundles are glued by words**, with smooth coefficients in smooth families. -/
theorem exists_gluing [Group.FG Γ] [NeZero N] (h : IsFactorFamily R x₀ ι μ j)
    (hj : ∀ x ∈ R, IsFlat fun γ => j γ x) {ρ : Γ →* Matrix.unitaryGroup (Fin N) ℂ}
    (hρ : (fun γ => j γ x₀) = flatFactor ρ) (hq : q ∈ upperHalfPlaneSet) (hr0 : 0 < r)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ Metric.ball q r, ∀ γ,
      moebius (ι x γ) w ∈ Metric.ball q r → γ = 1)
    (hf : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1) :
    ∃ (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ)))
      (A B : E → ℂ → Matrix (Fin N) (Fin N) ℂ), (∀ f ∈ L, IsSmoothWithin f.2.2 R x₀) ∧
      (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) z ≠ q) → IsSmoothNear R x₀ A z) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r,
        IsSmoothWithin (fun y : E × ℂ => B y.1 y.2) (R ×ˢ univ) (x₀, s)) ∧
      ∀ᶠ x in 𝓝[R] x₀, IsAutomorphic (ι x) (fun γ => j γ x) (A x) ∧
        (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x γ) z ≠ q) →
          DifferentiableAt ℂ (A x) z ∧ (A x z).det = 1) ∧
        DifferentiableOn ℂ (B x) (Metric.ball 0 r) ∧
        ∀ s ∈ Metric.ball (0 : ℂ) r, (B x s).det = 1 ∧
          (s ≠ 0 → B x s = A x (q + s) * loopMatrix (wordAt L x) s) := by
  have i₀ : Fin N := 0
  obtain ⟨n, k, F, G, A, B, hF, h0, hA, hAF⟩ := exists_trivialisation h hj hρ hq hr0 hrU hr hf i₀
  have hc : ∀ (c : Matrix (Fin N) (Fin N) ℂ) s, IsSmoothNear R x₀ (fun _ _ => c) s := fun c s =>
    isSmoothNear_of_contDiffAt (Eventually.of_forall fun _ => contDiffAt_const)
  have hG : ∀ s ∈ Metric.ball (0 : ℂ) r, IsSmoothWithin (fun y : E × ℂ =>
      G y.1 y.2 * (1 - Matrix.single i₀ i₀ 1) + B y.1 y.2 * Matrix.single i₀ i₀ 1) (R ×ˢ univ)
      (x₀, s) := fun s hs => (((hF.isSmoothNear_disc s hs).mul (hc _ s)).add
        ((hA.isSmoothNear_disc s hs).mul (hc _ s))).isSmoothWithin
  have hGA : ∀ᶠ x in 𝓝[R] x₀, DifferentiableOn ℂ (fun s =>
      G x s * (1 - Matrix.single i₀ i₀ 1) + B x s * Matrix.single i₀ i₀ 1) (Metric.ball 0 r) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → (A x (q + s)).det = 1 ∧
        G x s * (1 - Matrix.single i₀ i₀ 1) + B x s * Matrix.single i₀ i₀ 1 =
          A x (q + s) * Matrix.diagonal fun i => if i = i₀ then s ^ k else s ^ n := by
    filter_upwards [hF.eventually, hA.eventually, hAF, hr] with x hxF hxA hxAF hxr
    refine ⟨(hxF.differentiableOn.mul_const _).add (hxA.differentiableOn.mul_const _),
      fun s hs hs0 => ?_⟩
    have hw : q + s ∈ Metric.ball q r := by simpa using hs
    have h1 := hxAF _ (hrU hw) (moebius_ne_of_mem_ball hrU hxr hw (by simpa using hs0))
    refine ⟨h1.1, ?_⟩
    rw [hxF.eq_smul s hs hs0, hxA.eq_smul s hs hs0, smul_mul_assoc, ← h1.2, smul_mul_assoc,
      mul_diagonal_ite]
  obtain ⟨L, B', hL, hB', hLB⟩ := exists_word h.mem hr0 (fun x s => A x (q + s)) _ i₀ hG hGA (by
    simpa only [col_mul_one_sub_add] using h0)
  refine ⟨L, A, B', hL, hA.isSmoothNear, hB', ?_⟩
  filter_upwards [hA.eventually, hAF, hLB] with x hxA hxAF hxL
  exact ⟨hxA.isAutomorphic, fun z hz hzq => ⟨hxA.differentiableAt z hz hzq, (hxAF z hz hzq).1⟩, hxL⟩

end LaszloRoute

end
