/-
The loop on the torus that runs twice round the first factor.
-/
import Canon.Lemmas.CurveDiagram.RimLoop
import Canon.Lemmas.CurveDiagram.TorusLoop
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.MarkedSurface.Bracelet.Profile
import Canon.Lemmas.MarkedSurface.Bracelet.Torus
import Canon.Lemmas.FurtherNotions.Bracelet.CircleFamily
import Canon.Lemmas.FurtherNotions.Bracelet.TautLoop
import Canon.Lemmas.Surface.SimpleLoopDegree
import Canon.MarkedSurface.LoopBracelet
import Canon.Skein.Bracelet.Chain
import Canon.Skein.Diagram.TautDiagram

/-!
# Loops that run round the torus

On the torus `Circle × Circle` without marked points, the closed curve with the profile `h` of a
`k`-th bracelet runs `k` times round the first factor, at the height `h`. It is the loop of a
diagram. For `k = 2` it crosses itself once, and no homotopic diagram is free of crossings.

* `FurtherNotions.Bracelet.torusWind`: the curve.
* `FurtherNotions.Bracelet.exists_diagram_torusWind`: it is the loop of a diagram.
* `FurtherNotions.Bracelet.not_homotopic_torusWind`: for `k > 1`, no diagram homotopic to it is free of
  crossings.
* `FurtherNotions.Bracelet.isIrreducible_of_support_eq`: the loop `Circle × {1}` is irreducible.
* `FurtherNotions.Bracelet.exists_torusBracelet`: the curve for `k = 2` is taut and has one crossing.
-/

open Set Function ComplementaryLemmas.RoundRim CurveDiagram MarkedSurface
open Manifold (velocity circleExpVelocity)
open scoped Manifold ContDiff Real

namespace FurtherNotions.Bracelet

/-- The velocity of `t ↦ exp (i t)` depends on the point of the circle only. -/
theorem circleExpVelocity_congr {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    circleExpVelocity a = circleExpVelocity b := by
  have h1 := Manifold.mfderiv_circleExp_mul_circleExp a 1
  rw [h, Manifold.mfderiv_circleExp_mul_circleExp b 1, one_smul, one_smul] at h1
  exact h1.symm

/-- The closed curve on the torus that runs `k` times round the first factor, at the height `h`. -/
noncomputable def torusWind (k : ℕ) (h : ℝ → ℝ) (s : ℝ) : Circle × Circle :=
  torusAnnulus (Circle.exp (2 * π * (k * s)), h (k * s))

variable {k : ℕ} {h : ℝ → ℝ} {s t : ℝ}

/-- The velocity of the curve. -/
theorem velocity_torusWind (hh : Differentiable ℝ h) (s : ℝ) :
    velocity ((𝓡 1).prod (𝓡 1)) (torusWind k h) s =
      ((2 * π * k) • circleExpVelocity (2 * π * (k * s)),
        (k * deriv h (k * s)) • circleExpVelocity (h (k * s))) := by
  have h0 : HasDerivAt (fun s : ℝ => (k : ℝ) * s) k s := by
    simpa using (hasDerivAt_id s).const_mul (k : ℝ)
  have h1 : HasDerivAt (fun s : ℝ => 2 * π * (k * s)) (2 * π * k) s := h0.const_mul (2 * π)
  have h2 : HasDerivAt (fun s : ℝ => h (k * s)) (k * deriv h (k * s)) s := by
    rw [mul_comm]
    exact (hh _).hasDerivAt.comp s h0
  have key : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' s →
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ g) s ∧
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ g) s (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) =
          g' • circleExpVelocity (g s) := fun {g g'} hg => by
    have hg' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g s (ContinuousLinearMap.toSpanSingleton ℝ g') :=
      hg.hasFDerivAt.hasMFDerivAt
    have h3 := (Manifold.mdifferentiableAt_circleExp (g s)).hasMFDerivAt.comp s hg'
    refine ⟨h3.mdifferentiableAt, ?_⟩
    rw [h3.mfderiv]
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (g s)
      (ContinuousLinearMap.toSpanSingleton ℝ g' (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact Manifold.mfderiv_circleExp_apply (g s) g'
  obtain ⟨d1, e1⟩ := key h1
  obtain ⟨d2, e2⟩ := key h2
  refine Eq.trans (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
    L 1) (mfderiv_prodMk d1 d2)) ?_
  exact Prod.ext e1 e2

/-- Two places on the curve agree if and only if they lie over the same point of the first factor
and have the same height. -/
theorem torusWind_eq_iff (hI : ∀ x, h x ∈ Ioo (-1 : ℝ) 1) :
    torusWind k h s = torusWind k h t ↔ (∃ n : ℤ, k * s = k * t + n) ∧ h (k * s) = h (k * t) := by
  have h2 : (2 * π : ℝ) ≠ 0 := by positivity
  rw [torusWind, torusWind, torusAnnulus, torusAnnulus, Prod.mk.injEq, Circle.exp_eq_exp]
  refine and_congr (exists_congr fun n => ?_) ⟨fun h0 => injOn_circle_exp_Icc
    (Ioo_subset_Icc_self (hI _)) (Ioo_subset_Icc_self (hI _)) h0, fun h0 => by rw [h0]⟩
  rw [← mul_comm (2 * π) (n : ℝ), ← mul_add, mul_right_inj' h2]

/-- Times on the curve whose multiples differ by a multiple of `k` agree up to whole turns. -/
theorem fract_eq_of_dvd (hk : 0 < k) {n : ℤ} (hn : k * s = k * t + n) (h : (k : ℤ) ∣ n) :
    Int.fract s = Int.fract t := by
  obtain ⟨m, rfl⟩ := h
  refine Int.fract_eq_fract.2 ⟨m, mul_left_cancel₀ (Nat.cast_ne_zero.2 hk.ne' : (k : ℝ) ≠ 0) ?_⟩
  push_cast at hn
  linear_combination hn

/-- The curve is the loop of a diagram, if its branches are transverse and no three of them meet. -/
theorem isLoopCurve_torusWind (hk : 0 < k) (hh : ContDiff ℝ ∞ h) (hper : Periodic h k)
    (hI : ∀ x, h x ∈ Ioo (-1 : ℝ) 1)
    (h2 : ∀ (x : ℝ) (n : ℤ), ¬ (k : ℤ) ∣ n → h (x + n) = h x → deriv h (x + n) ≠ deriv h x)
    (h3 : ∀ (x : ℝ) (n m : ℤ), h (x + n) = h x → h (x + m) = h x →
      (k : ℤ) ∣ n ∨ (k : ℤ) ∣ m ∨ (k : ℤ) ∣ n - m) :
    IsLoopCurve ((𝓡 1).prod (𝓡 1)) ∅ (torusWind k h) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  refine ⟨?_, fun r h0 => ?_, fun r => ?_, fun r => ?_, fun a b d hab had => ?_,
    fun a b hne hab => ?_⟩
  · have e1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => 2 * π * (k * s) :=
      ContDiff.contMDiff (by fun_prop)
    have e2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => h (k * s) :=
      (hh.comp (contDiff_const.mul contDiff_id)).contMDiff
    exact (contMDiff_circleExp.comp e1).prodMk (contMDiff_circleExp.comp e2)
  · rw [velocity_torusWind hd] at h0
    exact smul_ne_zero (by positivity) (Manifold.circleExpVelocity_ne_zero _) (congrArg Prod.fst h0)
  · refine (torusWind_eq_iff hI).2 ⟨⟨k, by push_cast; ring⟩, ?_⟩
    rw [mul_add, mul_one]
    exact hper _
  · simp [ModelWithCorners.interior_eq_univ]
  · obtain ⟨⟨n, hn⟩, e1⟩ := (torusWind_eq_iff hI).1 hab
    obtain ⟨⟨m, hm⟩, e2⟩ := (torusWind_eq_iff hI).1 had
    rcases h3 (k * a) (-n) (-m) (by rw [e1, hn]; push_cast; ring_nf)
      (by rw [e2, hm]; push_cast; ring_nf) with h4 | h4 | h4
    · exact Or.inl (fract_eq_of_dvd hk hn ((dvd_neg).1 h4))
    · exact Or.inr (Or.inl (fract_eq_of_dvd hk hm ((dvd_neg).1 h4)))
    · refine Or.inr (Or.inr (fract_eq_of_dvd hk (n := m - n) ?_ (by convert h4 using 1; ring)))
      push_cast
      linear_combination hm - hn
  · obtain ⟨⟨n, hn⟩, e1⟩ := (torusWind_eq_iff hI).1 hab
    have h4 := h2 (k * b) n (fun h => hne (fract_eq_of_dvd hk hn h)) (by rw [← hn, e1])
    rw [← hn] at h4
    have c1 : circleExpVelocity (2 * π * (k * a)) = circleExpVelocity (2 * π * (k * b)) :=
      circleExpVelocity_congr (congrArg Prod.fst hab)
    rw [velocity_torusWind hd, velocity_torusWind hd, c1, e1, LinearIndependent.pair_iff]
    intro x y hxy
    have v0 := Manifold.circleExpVelocity_ne_zero (2 * π * (k * b))
    have v1 := Manifold.circleExpVelocity_ne_zero (h (k * b))
    have f1 : (x * (2 * π * k) + y * (2 * π * k)) • circleExpVelocity (2 * π * (k * b)) = 0 := by
      rw [add_smul, mul_smul x, mul_smul y]
      exact congrArg Prod.fst hxy
    have f2 : (x * (k * deriv h (k * a)) + y * (k * deriv h (k * b))) •
        circleExpVelocity (h (k * b)) = 0 := by
      rw [add_smul, mul_smul x, mul_smul y]
      exact congrArg Prod.snd hxy
    have g1 := (smul_eq_zero.1 f1).resolve_right v0
    have g2 := (smul_eq_zero.1 f2).resolve_right v1
    have g3 : x + y = 0 := by
      refine (mul_eq_zero.1 (?_ : (2 * π * k) * (x + y) = 0)).resolve_left (by positivity)
      linear_combination g1
    have g4 : x * (deriv h (k * a) - deriv h (k * b)) = 0 := by
      refine (mul_eq_zero.1 (?_ : (k : ℝ) * _ = 0)).resolve_left hk0
      linear_combination g2 - k * deriv h (k * b) * g3
    have g5 := (mul_eq_zero.1 g4).resolve_right (sub_ne_zero.2 h4)
    exact ⟨g5, by rwa [g5, zero_add] at g3⟩

/-- The curve turns `k` times round the first factor and not round the second one. -/
theorem degree_torusWind (hper : Periodic h k) (hc : Continuous h) {κ : C(Circle, Circle × Circle)}
    (hκ : ∀ s, κ (Circle.exp (2 * π * s)) = torusWind k h s) :
    Circle.degree (ContinuousMap.fst.comp κ) = k ∧
      Circle.degree (ContinuousMap.snd.comp κ) = 0 := by
  have hκ' : ∀ θ : ℝ, κ (Circle.exp θ) = torusWind k h (θ / (2 * π)) := fun θ => by
    rw [← hκ, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  constructor
  · refine Circle.degree_eq_of_lift (F := fun θ => k * θ) (by fun_prop) (fun θ => ?_) (t := 0) ?_
    · refine Eq.trans ?_ (congrArg Prod.fst (hκ' θ)).symm
      change _ = Circle.exp (2 * π * (k * (θ / (2 * π))))
      congr 1
      field_simp
    · push_cast
      ring
  · refine Circle.degree_eq_of_lift (F := fun θ => h (k * (θ / (2 * π)))) (by fun_prop)
      (fun θ => by exact (congrArg Prod.snd (hκ' θ)).symm) (t := 0) ?_
    rw [zero_add, div_self Real.two_pi_pos.ne', zero_div, mul_zero, mul_one]
    simpa using hper 0

/-- A simple closed curve on the torus that does not turn round the second factor turns at most once
round the first one. -/
theorem natAbs_degree_fst_le_one {κ : C(Circle, Circle × Circle)} (hκ : Injective κ)
    (h2 : Circle.degree (ContinuousMap.snd.comp κ) = 0) :
    (Circle.degree (ContinuousMap.fst.comp κ)).natAbs ≤ 1 := by
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h2
  have hφ : ∀ z, (κ z).2 = Circle.exp (φ z) := hφ
  let γ : C(Circle, ℂ) := ⟨fun z => Real.exp (φ z) * ((κ z).1 : ℂ), by fun_prop⟩
  have hn : ∀ z, ‖γ z‖ = Real.exp (φ z) := fun z => by
    change ‖(Real.exp (φ z) : ℂ) * ((κ z).1 : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h0 : ∀ z, γ z ≠ 0 := fun z h => by
    have h1 := hn z
    rw [h, norm_zero] at h1
    exact (Real.exp_pos _).ne h1
  have hinj : Injective γ := fun z w h => by
    have h1 : φ z = φ w := Real.exp_injective (by rw [← hn, ← hn, h])
    refine hκ (Prod.ext (Circle.ext ?_) (by rw [hφ, hφ, h1]))
    have h3 : (Real.exp (φ z) : ℂ) * ((κ z).1 : ℂ) = Real.exp (φ w) * ((κ w).1 : ℂ) := h
    rw [h1] at h3
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h3
  convert Surface.SimpleLoop.natAbs_degree_directionFrom_le_one γ hinj 0 h0 using 3
  refine ContinuousMap.ext fun z => Circle.ext ?_
  rw [Surface.Disc.coe_directionFrom, sub_zero, hn]
  exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')).symm

/-- The curve with the profile `h` of a `k`-th bracelet has at most `k - 1` double points. -/
theorem doublePoints_torusWind (hk : 0 < k) (hf : IsBraceletProfile k h) :
    ∃ p : ℕ → Circle × Circle, doublePoints (torusWind k h) ⊆ p '' Iio (k - 1) := by
  obtain ⟨hh, hper, hI, hpos, hneg⟩ := hf
  have h0 : ∀ i : ℕ, ∃ p : Circle × Circle, i + 1 < k → ∀ τ ∈ Ioo (1 / 2 : ℝ) 1,
      h (τ + i) = h (τ + (k - 1)) → torusAnnulus (Circle.exp (2 * π * τ), h (τ + i)) = p := by
    intro i
    by_cases hi : i + 1 < k
    · obtain ⟨τ, -, hτ⟩ := exists_unique_profile_meet hh.continuous hper hpos hneg hi
      exact ⟨_, fun _ τ' h1 h2 => by rw [hτ τ' ⟨h1, h2⟩]⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose p hp using h0
  refine ⟨p, ?_⟩
  rintro _ ⟨a, b, hne, rfl, hab⟩
  obtain ⟨⟨n, hn⟩, e1⟩ := (torusWind_eq_iff hI).1 hab
  obtain ⟨i, τ, m, hi, hτ, hm, h1, h2, -⟩ := profile_meet_normal_form hk hh.continuous hper hpos
    hneg (x := k * a) (n₁ := 0) (n₂ := n)
    (fun h => hne.symm (fract_eq_of_dvd hk hn (by simpa using h)))
    (by rw [← hn, e1, Int.cast_zero, add_zero])
  refine ⟨i, Nat.lt_sub_of_add_lt hi, ?_⟩
  rw [← hp i hi τ hτ h1, torusWind, ← h2, Int.cast_zero, add_zero]
  refine congrArg torusAnnulus (Prod.ext (Circle.exp_eq_exp.2 ⟨-m, ?_⟩) rfl)
  rw [hm]
  push_cast
  ring

/-- The curve with the profile `h` is the loop of a diagram on the torus without marked points. -/
theorem exists_diagram_torusWind (hk : 0 < k) (hf : IsBraceletProfile k h) :
    ∃ D : CurveDiagram ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∅,
      D.IsLoop ∧ ∀ j, D.path (.inr j) = torusWind k h := by
  obtain ⟨p, hp⟩ := doublePoints_torusWind hk hf
  obtain ⟨hh, hper, hI, hpos, hneg⟩ := hf
  refine (isLoopCurve_torusWind hk hh hper hI (fun x n hn he => ?_)
    fun x n m h1 h2 => ?_).exists_diagram (((finite_Iio _).image p).subset hp)
  · obtain ⟨-, -, -, -, -, -, -, -, h⟩ := profile_meet_normal_form hk hh.continuous hper hpos hneg
      (n₁ := n) (n₂ := 0) (by simpa using hn) (by simpa using he)
    simpa using h
  · have h := profile_no_triple hk hh.continuous hper hpos hneg (n₁ := n) (n₂ := m) (n₃ := 0)
      (h1.trans h2.symm) (by simpa using h2)
    simp only [sub_zero] at h
    tauto

/-- The curve at the height `0` that runs once round the first factor is the loop of a diagram. -/
theorem exists_diagram_torusLine :
    ∃ L : CurveDiagram ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∅,
      L.IsLoop ∧ L.cross = ∅ ∧ ∀ j, L.path (.inr j) = torusWind 1 fun _ => 0 := by
  have h0 : ∀ n : ℤ, ((1 : ℕ) : ℤ) ∣ n := fun n => by simp
  have hI : ∀ x : ℝ, (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun _ => by simp
  have h1 : doublePoints (torusWind 1 fun _ => 0) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨a, b, hne, rfl, hab⟩
    obtain ⟨⟨n, hn⟩, -⟩ := (torusWind_eq_iff hI).1 hab
    exact hne (fract_eq_of_dvd one_pos hn (h0 n)).symm
  obtain ⟨L, hL, hLp⟩ := (isLoopCurve_torusWind one_pos contDiff_const (fun _ => rfl) hI
    (fun _ n hn => absurd (h0 n) hn) fun _ n _ _ _ => Or.inl (h0 n)).exists_diagram
    (h1 ▸ finite_empty)
  refine ⟨L, hL, ?_, hLp⟩
  have j : Fin L.nL := ⟨0, by rw [hL.2]; exact one_pos⟩
  rw [(isLoopCurve_path hL j).2, hLp, h1]

/-- In a family of closed curves on the torus, the first and the last curve turn equally often round
each factor. -/
theorem degree_eq_of_family {K : C(unitInterval × Circle, Circle × Circle)}
    (f : C(Circle × Circle, Circle)) {κ : C(Circle, Circle × Circle)} (hκ : ∀ z, K (0, z) = κ z) :
    Circle.degree (f.comp κ) = Circle.degree (f.comp ⟨fun z => K (1, z), by fun_prop⟩) :=
  Circle.degree_eq_of_homotopic
    ⟨⟨⟨fun q => f (K q), by fun_prop⟩, fun z => congrArg f (hκ z), fun z => rfl⟩⟩

/-- A loop on the torus that turns round the first factor is not trivial. -/
theorem not_isTrivialComponent_torusWind (hk : 0 < k) (hper : Periodic h k) (hc : Continuous h)
    {D : CurveDiagram ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∅} {j : Fin D.nL}
    (hD : D.path (.inr j) = torusWind k h) : ¬ D.IsTrivialComponent (.inr j) := by
  intro ht
  obtain ⟨K, x, hK, -, hx⟩ := exists_circleFamily_of_isTrivialComponent ht
  have h1 := (degree_torusWind hper hc (κ := ⟨fun z => K (0, z), by fun_prop⟩)
    fun s => (hK s).trans (congrFun hD s)).1
  have h2 := degree_eq_of_family ContinuousMap.fst (K := K) (κ := ⟨fun z => K (0, z), by fun_prop⟩)
    fun z => rfl
  have h3 : ContinuousMap.fst.comp (⟨fun z => K (1, z), by fun_prop⟩ : C(Circle, Circle × Circle)) =
      .const _ x.1 := ContinuousMap.ext fun z => congrArg Prod.fst (hx z)
  rw [h3, Circle.degree_const] at h2
  exact hk.ne' (by exact_mod_cast h1.symm.trans h2)

/-- A loop on the torus that runs at least twice round the first factor is not homotopic to a
diagram without crossings. -/
theorem not_homotopic_torusWind (hk : 1 < k) (hper : Periodic h k) (hc : Continuous h)
    {D D' : CurveDiagram ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∅} {j : Fin D.nL}
    (hD : D.path (.inr j) = torusWind k h) (h' : D'.cross = ∅) : ¬ D.Homotopic D' := by
  intro ht
  obtain ⟨K, hK, -, hinj⟩ := exists_circleFamily_of_homotopic (j := j) ht h'
  obtain ⟨h1, h2⟩ := degree_torusWind hper hc (κ := ⟨fun z => K (0, z), by fun_prop⟩)
    fun s => (hK s).trans (congrFun hD s)
  have e := fun f => degree_eq_of_family f (K := K) (κ := ⟨fun z => K (0, z), by fun_prop⟩)
    fun z => rfl
  have h3 := natAbs_degree_fst_le_one (κ := ⟨fun z => K (1, z), by fun_prop⟩) hinj
    ((e ContinuousMap.snd).symm.trans h2)
  rw [← e, h1] at h3
  omega

/-- A diagram without crossings that covers the loop `Circle × {1}` of the torus is irreducible: a
disc that shows this loop would contract it. -/
theorem isIrreducible_of_support_eq {L : CurveDiagram ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∅}
    (hL : L.support = {q | q.2 = 1}) (hc : L.cross = ∅) : L.IsIrreducible := by
  refine congrArg₂ (fun a b => toLex (a, b)) (by rw [hc, ncard_empty]) (reducibleCount_eq_zero
    fun c h => ?_)
  obtain ⟨e, he, -, hrim⟩ := h.exists_rim
  have hK : ∀ w : Circle, (e (radialPoint (1, w))).2 = 1 := fun w =>
    hL.subset (hrim (mem_image_of_mem e (norm_radialPoint_one w)))
  let K : C(unitInterval × Circle, Circle × Circle) :=
    ⟨fun q => e (radialPoint q), he.continuous.comp continuous_radialPoint⟩
  have h0 := degree_eq_of_family (K := K) ContinuousMap.fst (κ := .const _ (K (0, 1)))
    fun w => congrArg e (radialPoint_zero w 1)
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero
    (h0.symm.trans (Circle.degree_const (K (0, 1)).1))
  obtain ⟨w, hw⟩ := exists_exp_pi_mul_eq φ φ.continuous
  refine radialPoint_exp_pi_mul_ne w (he.injective (Prod.ext ?_ ((hK _).trans (hK w).symm)))
  exact (hφ _).trans ((congrArg Circle.exp hw).trans (hφ w).symm)

/-- On the torus without marked points, the curve with the profile of a second bracelet is a taut
loop with one crossing.  It is freely homotopic to the simple loop `Circle × {1}`, run through
twice. -/
theorem exists_torusBracelet :
    ∃ L D : CurveDiagram ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∅,
      L.IsLoop ∧ L.IsSimple ∧ L.support = {q | q.2 = 1} ∧ D.IsLoop ∧ D.IsTautDiagram ∧
        D.cross.ncard = 1 ∧ (∀ j, L.IsPowerPath 2 fun s => D.path (.inr j) s) ∧
          IsBracelet (∅ : Finset (Circle × Circle)) L.support 2 D.support := by
  have hf : IsBraceletProfile 2 (braceletProfile 2) :=
    ⟨contDiff_braceletProfile two_pos, periodic_braceletProfile two_pos,
      braceletProfile_mem_Ioo two_pos, fun _ => deriv_braceletProfile_pos two_pos,
      fun _ => deriv_braceletProfile_neg two_pos⟩
  have hc := hf.1.continuous
  obtain ⟨L, hL, hLc, hLp⟩ := exists_diagram_torusLine
  obtain ⟨D, hD, hDp⟩ := exists_diagram_torusWind two_pos hf
  have hcw : Continuous (torusWind 2 (braceletProfile 2)) :=
    continuous_torusAnnulus.comp (by fun_prop)
  have i : Fin L.nL := ⟨0, by rw [hL.2]; exact one_pos⟩
  have j : Fin D.nL := ⟨0, by rw [hD.2]; exact one_pos⟩
  have hLs : L.support = {q | q.2 = 1} := by
    rw [support_eq_range hL i, hLp, ← image_torusAnnulus_core]
    ext q
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(_, 0), ⟨trivial, rfl⟩, rfl⟩
    · rintro ⟨⟨z, r⟩, ⟨-, rfl⟩, rfl⟩
      obtain ⟨s, rfl⟩ := exists_exp_eq z
      exact ⟨s, by simp [torusWind]⟩
  have hcr : D.cross.ncard = 1 := by
    obtain ⟨p, hp⟩ := doublePoints_torusWind two_pos hf
    rw [← hDp j, ← (isLoopCurve_path hD j).2] at hp
    refine le_antisymm ((ncard_le_ncard hp ((finite_Iio _).image p)).trans
      ((ncard_image_le (finite_Iio _)).trans ?_)) (Nat.one_le_iff_ne_zero.2 fun h => ?_)
    · simp
    · refine not_homotopic_torusWind one_lt_two hf.2.1 hc (hDp j)
        ((ncard_eq_zero D.doublePoints_finite).1 h) (homotopic_of_isLoop hD hD
          (F := fun q => torusWind 2 (braceletProfile 2) q.2) (hcw.comp continuous_snd)
          (fun i θ => (congrFun (hDp i) θ).symm) 0 (fun i θ => ?_) (fun r => ?_) fun _ => by simp)
      · rw [hDp, add_zero]
      · exact hDp j ▸ D.periodic j
  refine ⟨L, D, hL, ⟨hLc, ?_⟩, hLs, hD, ⟨fun ⟨D', h, hlt⟩ => ?_, fun ⟨c, hc'⟩ => ?_⟩, hcr,
    fun j => ?_, two_pos, torusAnnulus, _, ⟨isEmbedding_torusAnnulus, isOpen_image_torusAnnulus,
      by simp, hLs ▸ image_torusAnnulus_core⟩, hf, ?_⟩
  · rintro (c | c)
    · exact absurd c.2 (by simp [hL.1])
    · exact not_isTrivialComponent_torusWind one_pos (fun _ => rfl) continuous_const (hLp c)
  · rw [hcr, Nat.lt_one_iff] at hlt
    exact not_homotopic_torusWind one_lt_two hf.2.1 hc (hDp j)
      ((ncard_eq_zero D'.doublePoints_finite).1 hlt) h
  · rcases c with c | c
    · exact absurd c.2 (by simp [hD.1])
    · exact not_isTrivialComponent_torusWind two_pos hf.2.1 hc (hDp c) hc'
  · refine ⟨hL, i, fun q => (Circle.exp (2 * π * (2 * q.2)),
      Circle.exp ((1 - q.1) * braceletProfile 2 (2 * q.2))), by fun_prop, fun s => ?_, fun s => ?_,
        fun t => ?_, fun _ => by simp⟩
    · rw [hDp]
      simp [torusWind, torusAnnulus]
    · rw [hLp]
      simp [torusWind, torusAnnulus]
    · have h := hf.2.1 0
      simp only [zero_add, Nat.cast_ofNat] at h
      refine Prod.ext (Circle.exp_eq_exp.2 ⟨-2, ?_⟩) ?_
      · simp
        ring
      · simp [h]
  · rw [support_eq_range hD j, hDp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨s / 2, by simp [torusWind, mul_div_cancel₀]⟩

end FurtherNotions.Bracelet
