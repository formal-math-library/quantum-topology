/-
A manifold with a flow that turns a map to the circle and returns every point of a level is a
product.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.SmoothFlow

/-!
# The product end

Let a flow turn a map `E` of a manifold to the unit circle at unit speed.  If it returns every
point of the level `1` to itself after one turn, the manifold is the product of the level and the
circle.  A reflection that reverses the flow and fixes the levels `i` and `-i`, as on a double,
makes every point return.

## Main results

* `FurtherProofs.PropertyP.exists_diffeomorph_prodCircle`: the diffeomorphism.
* `FurtherProofs.PropertyP.exists_turningFlow`: the flow of a field along which the map turns at
  unit speed.
* `FurtherProofs.PropertyP.exists_diffeomorph_prodCircle_of_reflection`: the case of a double.
-/

open Set Function Manifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : ℕ} {R : Type*} [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin n)) R]
  [IsManifold (𝓡 n) ∞ R] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) N] [IsManifold (𝓡 (n + 1)) ∞ N]
  {Θ : ℝ → N → N} {E : N → ℂ} {j : R → N}

/-- The level `1` swept out by a flow that turns the map at unit speed. -/
theorem isLocalDiffeomorph_sweep
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞ fun p : ℝ × N => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hE : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℂ) ∞ E)
    (hturn : ∀ t x, E (Θ t x) = Complex.exp (t * Complex.I) * E x)
    (hj : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ j) (hdj : ∀ y, Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) j y))
    (hj1 : ∀ y, E (j y) = 1) :
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ fun p : R × ℝ => Θ p.2 (j p.1) := by
  set F : R × ℝ → N := fun p => Θ p.2 (j p.1)
  have hF : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ F :=
    hΘ.comp (contMDiff_snd.prodMk (hj.comp contMDiff_fst))
  rintro ⟨y, t⟩
  let L : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) F (y, t)
  have hL : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) F (y, t) L :=
    (hF.mdifferentiableAt (by simp)).hasMFDerivAt
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 ?_
    rintro ⟨v, s⟩ hvs
    have hs : s = 0 := by
      let D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℂ := mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℂ) E (F (y, t))
      have hD : HasMFDerivAt (𝓡 (n + 1)) 𝓘(ℝ, ℂ) E (F (y, t)) D :=
        (hE.mdifferentiableAt (by simp)).hasMFDerivAt
      have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
          (Complex.exp (t * Complex.I) * Complex.I) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
      have h2 : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) (E ∘ F) (y, t) _ :=
        (h1.hasFDerivAt.hasMFDerivAt.comp (y, t) (hasMFDerivAt_snd (y, t))).congr_of_eventuallyEq
          (.of_forall fun p => by simp [F, hturn, hj1])
      have h3 : D (L (v, s)) = s • (Complex.exp (t * Complex.I) * Complex.I) :=
        congrArg (fun A : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℂ => A (v, s))
          (hasMFDerivAt_unique (hD.comp (y, t) hL) h2)
      rw [hvs, map_zero] at h3
      simpa using h3.symm
    subst hs
    let M : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (Θ (-t)) (F (y, t))
    have hM : HasMFDerivAt (𝓡 (n + 1)) (𝓡 (n + 1)) (Θ (-t)) (F (y, t)) M :=
      ((hΘ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 : HasMFDerivAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) (fun y' : R => (y', t)) y
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) :=
      mfderiv_prod_left (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (x₀ := y) (y₀ := t) ▸
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const).hasMFDerivAt
    have h2 := (hM.comp y (hL.comp y h1)).congr_of_eventuallyEq (f₁ := j)
      (.of_forall fun y' => by simp [F, ← hadd, h0])
    refine Prod.ext (hdj y ?_) rfl
    rw [h2.mfderiv]
    show M (L (v, 0)) = M (L (0, 0))
    rw [hvs, show ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) = 0 from rfl, map_zero L]
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall hF) ?_
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by simp)).1 hinj⟩

/-- **The product end.**  If a flow turns a map to the unit circle at unit speed and returns every
point of the level `1` to itself after one turn, it sweeps out a product. -/
theorem exists_diffeomorph_prodCircle
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞ fun p : ℝ × N => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hE : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℂ) ∞ E) (hE1 : ∀ x, ‖E x‖ = 1)
    (hturn : ∀ t x, E (Θ t x) = Complex.exp (t * Complex.I) * E x)
    (hj : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ j) (hdj : ∀ y, Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) j y))
    (hinj : Injective j) (hrange : range j = {x | E x = 1})
    (hret : ∀ y, Θ (2 * Real.pi) (j y) = j y) :
    ∃ Ψ : (R × Circle) ≃ₘ⟮(𝓡 n).prod (𝓡 1), 𝓡 (n + 1)⟯ N,
      ∀ y t, Ψ (y, Circle.exp t) = Θ t (j y) := by
  have hj1 : ∀ y, E (j y) = 1 := fun y => hrange.subset (mem_range_self y)
  have hk : ∀ (k : ℤ) y, Θ (k * (2 * Real.pi)) (j y) = j y := fun k y => by
    induction k using Int.induction_on with
    | zero => simp [h0]
    | succ k ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hadd, hret, ih]
    | pred k ih =>
      nth_rw 1 [← hret y]
      rw [← hadd, ← add_one_mul, Int.cast_sub, Int.cast_one, sub_add_cancel, ih]
  let f : R × Circle → N := fun p => Θ (Complex.arg p.2) (j p.1)
  have hf : ∀ y t, f (y, Circle.exp t) = Θ t (j y) := fun y t => by
    obtain ⟨k, hk'⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    simp only [f]
    rw [hk', hadd, hk]
  have hexp : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 1)) ∞
      (Prod.map id Circle.exp : R × ℝ → R × Circle) :=
    (Diffeomorph.refl (𝓡 n) R ∞).isLocalDiffeomorph.prodMap Manifold.isLocalDiffeomorph_circleExp
  have hloc : IsLocalDiffeomorph ((𝓡 n).prod (𝓡 1)) (𝓡 (n + 1)) ∞ f := by
    rintro ⟨y, z⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have h1 : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞
        (f ∘ Prod.map id Circle.exp) (y, t) := by
      convert isLocalDiffeomorph_sweep hΘ h0 hadd hE hturn hj hdj hj1 (y, t) using 1
      exact funext fun p => hf p.1 p.2
    exact isLocalDiffeomorphAt_of_comp_right (j := Prod.map id Circle.exp) (hexp (y, t)) h1
  refine ⟨hloc.diffeomorphOfBijective ⟨?_, fun x => ?_⟩, hf⟩
  · rintro ⟨y, z⟩ ⟨y', z'⟩ h
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t', rfl⟩ := Circle.exp_surjective z'
    rw [hf, hf] at h
    have h1 : Circle.exp t = Circle.exp t' := by
      have := congrArg E h
      rw [hturn, hturn, hj1, hj1, mul_one, mul_one] at this
      exact Circle.ext (by simpa using this)
    rw [← hf y' t', ← h1, hf] at h
    have h2 := congrArg (Θ (-t)) h
    rw [← hadd, ← hadd, neg_add_cancel, h0, h0] at h2
    rw [hinj h2, h1]
  · obtain ⟨y, hy⟩ : Θ (-Complex.arg (E x)) x ∈ range j := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (E x)
      rw [hE1, Complex.ofReal_one, one_mul] at h1
      rw [hrange, mem_ofPred_eq, hturn]
      nth_rw 2 [← h1]
      rw [← Complex.exp_add]
      simp
    exact ⟨(y, Circle.exp (Complex.arg (E x))), by rw [hf, hy, ← hadd, add_neg_cancel, h0]⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) N]
  [IsManifold (𝓡 (n + 1)) ∞ N] in
/-- If a reflection reverses the flow and fixes the levels `i` and `-i`, the flow returns every
point to itself after one turn. -/
theorem flow_two_pi_eq_of_reflection (h0 : ∀ x, Θ 0 x = x)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (hE1 : ∀ x, ‖E x‖ = 1)
    (hturn : ∀ t x, E (Θ t x) = Complex.exp (t * Complex.I) * E x) {ρ : N → N}
    (hρ : ∀ t x, ρ (Θ t x) = Θ (-t) (ρ x)) (hfix : ∀ x, (E x).re = 0 → ρ x = x) (x : N) :
    Θ (2 * Real.pi) x = x := by
  obtain ⟨s, y, hy, hyE⟩ : ∃ s y, Θ s x = y ∧ E y = Complex.I := by
    refine ⟨Real.pi / 2 - Complex.arg (E x), _, rfl, ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I (E x)
    rw [hE1, Complex.ofReal_one, one_mul] at h1
    rw [hturn]
    nth_rw 2 [← h1]
    rw [← Complex.exp_add]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have h1 : ρ (Θ Real.pi y) = Θ Real.pi y := hfix _ (by simp [hturn, hyE])
  rw [hρ, hfix y (by simp [hyE])] at h1
  have h2 : Θ (2 * Real.pi) y = y := by
    rw [two_mul, hadd, ← h1, ← hadd, add_neg_cancel, h0]
  have h3 := congrArg (Θ (-s)) h2
  rwa [← hy, ← hadd, ← hadd, ← hadd, neg_add_cancel, h0, neg_add_cancel_comm] at h3

open Canon.Sutured (turnRate rateAlong)

/-- The derivative of a map to the unit circle along a field that turns it at unit speed. -/
theorem hasMFDerivAt_apply_of_turnRate {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E : N → ℂ} (hE1 : ∀ x, ‖E x‖ = 1)
    {X : N → EuclideanSpace ℝ (Fin 3)} {x : N} (hturn : turnRate X E x = 1)
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ} (hD : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) E x D) :
    D (X x) = Complex.I * E x := by
  have h1 : rateAlong X (fun y => (E y).re) x = (D (X x)).re := by
    have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (E y).re) x (Complex.reCLM.comp D) :=
      Complex.reCLM.hasMFDerivAt.comp x hD
    rw [rateAlong, h.mfderiv]
    rfl
  have h2 : rateAlong X (fun y => (E y).im) x = (D (X x)).im := by
    have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (E y).im) x (Complex.imCLM.comp D) :=
      Complex.imCLM.hasMFDerivAt.comp x hD
    rw [rateAlong, h.mfderiv]
    rfl
  have h3 : (E x).re * (D (X x)).re + (E x).im * (D (X x)).im = 0 := by
    have h := (hasStrictFDerivAt_norm_sq (E x)).hasFDerivAt.hasMFDerivAt.comp x hD
    have h0 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) ((fun z : ℂ => ‖z‖ ^ 2) ∘ E) x 0 :=
      (hasMFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (.of_forall fun y => by simp [hE1])
    have h5 : (2 • innerSL ℝ (E x)) (D (X x)) = 0 :=
      DFunLike.congr_fun (hasMFDerivAt_unique h h0) (X x)
    simp [Complex.inner] at h5
    linear_combination h5 / 2
  have h4 : (E x).re * (E x).re + (E x).im * (E x).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hE1, one_pow]
  rw [turnRate, h1, h2] at hturn
  refine Complex.ext ?_ ?_
  · simp
    linear_combination (E x).re * h3 - (E x).im * hturn - (D (X x)).re * h4
  · simp
    linear_combination (E x).im * h3 + (E x).re * hturn - (D (X x)).im * h4

/-- On a closed manifold the flow of a field along which a map to the unit circle turns at unit
speed turns the map at unit speed. -/
theorem exists_turningFlow {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {E : N → ℂ}
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (hE1 : ∀ x, ‖E x‖ = 1)
    {X : N → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hturn : ∀ x, turnRate X E x = 1) :
    ∃ Θ : ℝ → N → N, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × N => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ x, IsMIntegralCurve (I := 𝓡 3) (fun t => Θ t x) fun y => X y) ∧
      (∀ γ : ℝ → N, IsMIntegralCurve (I := 𝓡 3) γ (fun y => X y) → ∀ t, γ t = Θ t (γ 0)) ∧
      ∀ t x, E (Θ t x) = Complex.exp (t * Complex.I) * E x := by
  obtain ⟨Θ, hΘ, h0, hcurve, hadd, -, -, huniq⟩ := exists_contMDiff_flow (I := 𝓡 3) hX
    isCompact_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    fun x hx => absurd (mem_univ x) hx
  refine ⟨Θ, hΘ, h0, hadd, hcurve, fun γ hγ t => huniq γ (-(|t| + 1)) (|t| + 1)
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ (hγ.isMIntegralCurveOn _) t
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, fun t x => ?_⟩
  have hd : ∀ t, HasDerivAt (fun t => E (Θ t x)) (Complex.I * E (Θ t x)) t := fun t => by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E (Θ t x)
    have hD : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) E (Θ t x) D :=
      (hE.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [← hasMFDerivAt_apply_of_turnRate hE1 (hturn _) hD]
    have h : HasFDerivAt (fun t => E (Θ t x))
        (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Θ t x)))) t :=
      (hD.comp t (hcurve x t)).hasFDerivAt
    simpa using h.hasDerivAt
  have hc : ∀ t, HasDerivAt (fun t : ℝ => Complex.exp (-(t * Complex.I)) * E (Θ t x)) 0 t :=
    fun t => ((((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).neg.cexp).mul
      (hd t)).congr_deriv (by simp; ring)
  have h := is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt) (fun t => (hc t).deriv) t 0
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, h0] at h
  rw [← h, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- **The product end of a double.**  On a closed manifold with a field that turns a map to the unit
circle at unit speed, and a reflection that reverses the field and fixes the levels `i` and `-i`,
the flow sweeps out a product. -/
theorem exists_diffeomorph_prodCircle_of_reflection {R : Type*} [TopologicalSpace R]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] [IsManifold (𝓡 2) ∞ R]
    {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {E : N → ℂ}
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (hE1 : ∀ x, ‖E x‖ = 1)
    {X : N → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hturn : ∀ x, turnRate X E x = 1) {ρ : N → N} (hρ : ContMDiff (𝓡 3) (𝓡 3) ∞ ρ)
    (hρX : ∀ x, (mfderiv (𝓡 3) (𝓡 3) ρ x (X x) : EuclideanSpace ℝ (Fin 3)) = -X (ρ x))
    (hfix : ∀ x, (E x).re = 0 → ρ x = x) {j : R → N} (hj : ContMDiff (𝓡 2) (𝓡 3) ∞ j)
    (hdj : ∀ y, Injective (mfderiv (𝓡 2) (𝓡 3) j y)) (hinj : Injective j)
    (hrange : range j = {x | E x = 1}) :
    ∃ Ψ : (R × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N, (∀ y, Ψ (y, 1) = j y) ∧
      (∀ y z, E (Ψ (y, z)) = z) ∧
      ∀ y, IsMIntegralCurve (I := 𝓡 3) (fun t => Ψ (y, Circle.exp t)) fun y => X y := by
  obtain ⟨Θ, hΘ, h0, hadd, hcurve, huniq, hEΘ⟩ := exists_turningFlow hE hE1 hX hturn
  have hrev : ∀ t x, ρ (Θ t x) = Θ (-t) (ρ x) := fun t x => by
    have hγ : IsMIntegralCurve (I := 𝓡 3) (fun t => ρ (Θ (-t) x)) fun y => X y := fun t => by
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) ρ (Θ (t * -1) x)
      have hD : HasMFDerivAt (𝓡 3) (𝓡 3) ρ (Θ (t * -1) x) D :=
        (hρ.mdifferentiableAt (by simp)).hasMFDerivAt
      refine ((hD.comp t ((hcurve x).comp_mul (-1) t)).congr_of_eventuallyEq
        (.of_forall fun t => by simp)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      show D ((1 : ℝ) • (-1 : ℝ) • X (Θ (t * -1) x)) = (1 : ℝ) • X (ρ (Θ (-t) x))
      have h : D (X (Θ (t * -1) x)) = -X (ρ (Θ (t * -1) x)) := hρX _
      rw [one_smul, one_smul, map_smul, h, neg_one_smul, neg_neg, mul_neg_one]
    have := huniq _ hγ (-t)
    simpa [h0] using this
  obtain ⟨Ψ, hΨ⟩ := exists_diffeomorph_prodCircle (n := 2) hΘ h0 hadd hE hE1 hEΘ hj hdj hinj hrange
    fun y => flow_two_pi_eq_of_reflection h0 hadd hE1 hEΘ hrev hfix _
  refine ⟨Ψ, fun y => ?_, fun y z => ?_, fun y => ?_⟩
  · rw [← Circle.exp_zero, hΨ, h0]
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have h1 : E (j y) = 1 := hrange.subset (mem_range_self y)
    rw [hΨ, hEΘ, h1, mul_one, Circle.coe_exp]
  · simp only [hΨ]
    exact hcurve _

end FurtherProofs.PropertyP
