/-
Continuation of words that have the values of the vacua at a point of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PolynomialGrowth
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic

/-!
# Continuation along words

Over every point `p` of the circle bundle let a word be given at which the vacua have the values of
sections at `p`.  Let `Δ` be a vacuum such that the values of the vacua are holomorphic coordinates
wherever `Δ` does not vanish.  Along a polynomial path of words the vacua have the values of points
of the circle bundle as soon as this holds near one time, as long as `Δ` does not vanish; and a
section is along the path a polynomial.

## Main definitions

* `LaszloVacuum.IsPolynomialPath`: polynomial paths of words.
* `LaszloVacuum.ValueSystem`: words over all points.
* `LaszloVacuum.ValueSystem.IsOver`: a word has the values of a point.
* `LaszloVacuum.ValueSystem.HasCoordinates`: the values are coordinates.
* `LaszloVacuum.ValueSystem.IsDiscriminant`: the vacuum `Δ`.

## Main results

* `LaszloVacuum.ValueSystem.IsDiscriminant.exists_eventually_isOver`: continuation near a time.
* `LaszloVacuum.ValueSystem.IsDiscriminant.exists_isOver`: continuation along a path.
* `LaszloVacuum.ValueSystem.IsDiscriminant.exists_polynomial`: sections along a path.
-/

noncomputable section

open CFT FurtherTheory.Faithful FlatConnection LaszloRoute Module QuantumRep.SUn Topology Filter Set
  Polynomial
open scoped MatrixGroups

namespace LaszloVacuum

/-- A function of polynomial growth that is holomorphic off the zeros of a polynomial is a
polynomial there. -/
theorem exists_polynomial_off_roots {D : ℂ[X]} (hD : D ≠ 0) {F : ℂ → ℂ}
    (hF : ∀ τ, D.eval τ ≠ 0 → DifferentiableAt ℂ F τ) {C : ℝ} {k : ℕ}
    (hC : ∀ τ, D.eval τ ≠ 0 → ‖F τ‖ ≤ C * (1 + ‖τ‖) ^ k) :
    ∃ P : ℂ[X], P.natDegree ≤ k ∧ ∀ τ, D.eval τ ≠ 0 → F τ = P.eval τ := by
  have hfin := finite_setOfPred_isRoot hD
  have hroot : ∀ c : ℂ, ∀ᶠ τ in 𝓝[≠] c, D.eval τ ≠ 0 := fun c =>
    (mem_nhdsWithin.2 ⟨_, (hfin.subset sdiff_subset).isClosed.isOpen_compl,
      fun h : c ∈ {x | D.IsRoot x} \ {c} => h.2 rfl, fun τ hτ h => hτ.1 ⟨h, hτ.2⟩⟩)
  classical
  let G : ℂ → ℂ := fun τ => if D.eval τ = 0 then limUnder (𝓝[≠] τ) F else F τ
  have hG : Differentiable ℂ G := fun c => by
    by_cases hc : D.eval c = 0
    · obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
        (eventually_nhdsWithin_iff.1 (hroot c))
      have h1 := Complex.differentiableOn_update_limUnder_of_bddAbove (f := F)
        (Metric.ball_mem_nhds c hr)
        (fun τ hτ => (hF τ (hr' τ hτ.1 hτ.2)).differentiableWithinAt)
        ⟨max C 0 * (1 + (‖c‖ + r)) ^ k, by
          rintro _ ⟨τ, hτ, rfl⟩
          have h2 : ‖τ‖ ≤ ‖c‖ + r := by
            have := norm_le_norm_add_norm_sub' τ c
            have := mem_ball_iff_norm.1 hτ.1
            linarith
          refine (hC τ (hr' τ hτ.1 hτ.2)).trans ?_
          gcongr
          exact le_max_left _ _⟩
      refine ((h1 c (Metric.mem_ball_self hr)).differentiableAt
        (Metric.ball_mem_nhds c hr)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds c hr] with τ hτ
      rcases eq_or_ne τ c with rfl | hne
      · simp [G, hc]
      · rw [Function.update_of_ne hne]
        exact if_neg (hr' τ hτ hne)
    · refine (hF c hc).congr_of_eventuallyEq ?_
      filter_upwards [D.continuous.continuousAt.eventually_ne hc] with τ hτ using if_neg hτ
  have hGC : ∀ τ, ‖G τ‖ ≤ C * (1 + ‖τ‖) ^ k := fun c => by
    have h1 : Continuous fun τ : ℂ => C * (1 + ‖τ‖) ^ k := by fun_prop
    refine le_of_tendsto_of_tendsto ((hG.continuous.norm.tendsto c).mono_left nhdsWithin_le_nhds)
      ((h1.tendsto c).mono_left nhdsWithin_le_nhds)
      ((hroot c).mono fun τ hτ => (congrArg norm (if_neg hτ)).trans_le (hC τ hτ))
  obtain ⟨P, hP, hPG⟩ := exists_polynomial_of_growth hG hGC
  exact ⟨P, hP, fun τ hτ => (if_neg hτ).symm.trans (hPG τ)⟩

/-- Polynomials have polynomial growth. -/
theorem exists_norm_eval_le {P : ℂ[X]} {n : ℕ} (hP : P.natDegree ≤ n) :
    ∃ C, ∀ τ, ‖P.eval τ‖ ≤ C * (1 + ‖τ‖) ^ n := by
  refine ⟨∑ i ∈ Finset.range (n + 1), ‖P.coeff i‖, fun τ => ?_⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  gcongr
  calc ‖τ‖ ^ i ≤ (1 + ‖τ‖) ^ i := by gcongr; linarith
    _ ≤ (1 + ‖τ‖) ^ n := pow_le_pow_right₀ (by linarith [norm_nonneg τ])
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

/-- The values of all forms at the words are polynomials in the time. -/
def IsPolynomialPath {N : ℕ} (hN : 2 ≤ N) (w : ℂ → List (RootFactor N)) : Prop :=
  ∀ K (ψ : Dual ℂ (vacuumModule hN K)), ∃ P : ℂ[X],
    ∀ τ, ψ (loopOrbitVector hN K (w τ)) = P.eval τ

/-- The values along a polynomial path are holomorphic. -/
theorem IsPolynomialPath.differentiable {N : ℕ} {hN : 2 ≤ N} {w : ℂ → List (RootFactor N)}
    (hw : IsPolynomialPath hN w) (K : ℕ) (ψ : Dual ℂ (vacuumModule hN K)) :
    Differentiable ℂ fun τ => ψ (loopOrbitVector hN K (w τ)) := by
  obtain ⟨P, hP⟩ := hw K ψ
  simpa only [hP] using P.differentiable

variable {g N : ℕ} (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
  (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)

/-- Over every point of the circle bundle a word and a number that turn the values of the vacua of
all levels into sections over the whole moduli space. -/
structure ValueSystem where
  word : Q.Total → List (RootFactor N)
  factor : Q.Total → ℂ
  mem_globalSections : ∀ K : ℕ+, ∀ φ ∈ vacuaFibre hN K (mirrorMarking h),
    (fun p => factor p ^ (K : ℕ) * φ (loopOrbitVector hN K (word p))) ∈ Q.globalSections K h hh

variable {Q hN h hh}

namespace ValueSystem

variable (W : ValueSystem Q hN h hh)

/-- The value of a form at a point of the circle bundle. -/
def value (K : ℕ) (φ : Dual ℂ (vacuumModule hN K)) (p : Q.Total) : ℂ :=
  W.factor p ^ K * φ (loopOrbitVector hN K (W.word p))

/-- The vacua have at the word `w` the values of the point `p`, up to the powers of `ν`. -/
structure IsOver (w : List (RootFactor N)) (p : Q.Total) (ν : ℂ) : Prop where
  ne_zero : ν ≠ 0
  apply_eq : ∀ K : ℕ+, ∀ φ ∈ vacuaFibre hN K (mirrorMarking h),
    φ (loopOrbitVector hN K w) = ν ^ (K : ℕ) * W.value K φ p

/-- The vacua of level `M` have no common zero and separate the points of the moduli space. -/
structure IsAmple (M : ℕ+) : Prop where
  exists_ne_zero : ∀ p, ∃ φ ∈ vacuaFibre hN M (mirrorMarking h), W.value M φ p ≠ 0
  separates : ∀ p q, Q.proj p ≠ Q.proj q → ∃ φ ∈ vacuaFibre hN M (mirrorMarking h),
    W.value M φ p = 0 ∧ W.value M φ q ≠ 0

/-- The ratios of the values of the forms `φ i` to that of `φ a`. -/
def ratio {ι : Type} {M : ℕ+} (φ : ι → Dual ℂ (vacuumModule hN M)) (a : ι) (p : Q.Total) : ι → ℂ :=
  fun i => W.value M (φ i) p / W.value M (φ a) p

/-- Near `p₀` the ratios of the values of the forms `φ i` to that of `φ a` are holomorphic
coordinates: there are points `σ x` with the ratios `x`, and numbers `e x` such that the quotients
of all sections by the powers of `e` are holomorphic functions of `x`. -/
def HasCoordinates {ι : Type} [Fintype ι] {M : ℕ+} (φ : ι → Dual ℂ (vacuumModule hN M)) (a : ι)
    (p₀ : Q.Total) : Prop :=
  ∃ (O : Set (ι → ℂ)) (σ : (ι → ℂ) → Q.Total) (e : (ι → ℂ) → ℂ), IsOpen O ∧
    W.ratio φ a p₀ ∈ O ∧ (∀ x ∈ O, e x ≠ 0) ∧
    (∀ K : ℕ+, ∀ s ∈ Q.globalSections K h hh,
      DifferentiableOn ℂ (fun x => s (σ x) / e x ^ (K : ℕ)) O) ∧
    ∀ᶠ p in 𝓝 p₀, Q.proj (σ (W.ratio φ a p)) = Q.proj p

/-- The forms `φ i` generate the vacua of level `M`, and the vacuum `Δ` of this level vanishes where
their values are not coordinates. -/
structure IsDiscriminant {ι : Type} [Fintype ι] {M : ℕ+} (φ : ι → Dual ℂ (vacuumModule hN M))
    (Δ : Dual ℂ (vacuumModule hN M)) : Prop where
  isAmple : W.IsAmple M
  isAmple_add_one : W.IsAmple (M + 1)
  span_eq : Submodule.span ℂ (range φ) = vacuaFibre hN M (mirrorMarking h)
  mem : Δ ∈ vacuaFibre hN M (mirrorMarking h)
  mem_irreducibleModuli : ∀ p, W.value M Δ p ≠ 0 → Q.proj p ∈ irreducibleModuli g N 0
  hasCoordinates : ∀ p a, W.value M Δ p ≠ 0 → W.value M (φ a) p ≠ 0 → W.HasCoordinates φ a p

end ValueSystem

/-- Recovering a number from its powers. -/
theorem mul_div_mul_eq {M : ℕ+} {ζ X Y A B : ℂ} (hA : A = ζ ^ ((M + 1 : ℕ+) : ℕ) * X)
    (hB : B = ζ ^ (M : ℕ) * Y) (hB0 : B ≠ 0) (hX : X ≠ 0) : A * Y / (X * B) = ζ := by
  subst hB hA
  have h1 := right_ne_zero_of_mul hB0
  have h2 := left_ne_zero_of_mul hB0
  rw [PNat.add_coe, PNat.one_coe, pow_succ]
  field_simp

/-- Sections at two points of one fibre over the irreducible locus. -/
theorem apply_mul_pow_eq {K : ℕ+} {s : Q.Total → ℂ} (hs : s ∈ Q.globalSections K h hh)
    {p q : Q.Total} (hp : Q.proj p ∈ irreducibleModuli g N 0) {c : Circle} (hc : c • p = q) :
    s q * (c : ℂ) ^ (K : ℕ) = s p :=
  hs.2.1.2 c ⟨p, hp⟩ ⟨q, (Q.proj_eq_iff p q).2 ⟨c, hc⟩ ▸ hp⟩ hc

/-- All sections at two points of one fibre over the irreducible locus. -/
theorem exists_factor {p q : Q.Total} {ν ε : ℂ} (hν : ν ≠ 0) (hε : ε ≠ 0)
    (hp : Q.proj p ∈ irreducibleModuli g N 0) (hpq : Q.proj q = Q.proj p) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ ∀ K : ℕ+, ∀ s ∈ Q.globalSections K h hh,
      ν ^ (K : ℕ) * s p = ζ ^ (K : ℕ) * (s q / ε ^ (K : ℕ)) := by
  obtain ⟨c, hc⟩ := (Q.proj_eq_iff _ _).1 hpq.symm
  refine ⟨ν * c * ε, mul_ne_zero (mul_ne_zero hν c.coe_ne_zero) hε, fun K s hs => ?_⟩
  rw [← apply_mul_pow_eq hs hp hc]
  field_simp
  ring

namespace ValueSystem

variable {W : ValueSystem Q hN h hh} {ι : Type} [Fintype ι] {M : ℕ+}
  {φ : ι → Dual ℂ (vacuumModule hN M)} {Δ : Dual ℂ (vacuumModule hN M)}
  {w : ℂ → List (RootFactor N)} {τ₀ : ℂ}

omit [Fintype ι] in
/-- The ratios of the values at a word. -/
theorem IsOver.ratio_eq {u : List (RootFactor N)} {p : Q.Total} {ν : ℂ} (hu : W.IsOver u p ν)
    (hφ : ∀ i, φ i ∈ vacuaFibre hN M (mirrorMarking h)) {a : ι} :
    W.ratio φ a p = fun i =>
      φ i (loopOrbitVector hN M u) / φ a (loopOrbitVector hN M u) := funext fun i => by
  rw [hu.apply_eq M _ (hφ i), hu.apply_eq M _ (hφ a),
    mul_div_mul_left _ _ (pow_ne_zero _ hu.ne_zero), ratio]

/-- The generators are vacua. -/
theorem IsDiscriminant.apply_mem (hD : W.IsDiscriminant φ Δ) (i : ι) :
    φ i ∈ vacuaFibre hN M (mirrorMarking h) :=
  hD.span_eq ▸ Submodule.subset_span (mem_range_self i)

/-- **Continuation near a time**: where `Δ` does not vanish, words that have the values of points at
times arbitrarily near `τ₀` have them at all times near `τ₀`, and holomorphically. -/
theorem IsDiscriminant.exists_eventually_isOver (hD : W.IsDiscriminant φ Δ)
    (hw : ∀ K (ψ : Dual ℂ (vacuumModule hN K)),
      Differentiable ℂ fun τ => ψ (loopOrbitVector hN K (w τ)))
    (h0 : Δ (loopOrbitVector hN M (w τ₀)) ≠ 0)
    (hτ : ∃ᶠ τ in 𝓝[≠] τ₀, ∃ p ν, W.IsOver (w τ) p ν) :
    ∃ (p : ℂ → Q.Total) (ν : ℂ → ℂ), (∀ᶠ τ in 𝓝 τ₀, W.IsOver (w τ) (p τ) (ν τ)) ∧
      ∀ K : ℕ+, ∀ s ∈ Q.globalSections K h hh,
        DifferentiableAt ℂ (fun τ => ν τ ^ (K : ℕ) * s (p τ)) τ₀ := by
  have hφ := hD.apply_mem
  have hΔ := hD.mem
  obtain ⟨a, ha⟩ : ∃ a, φ a (loopOrbitVector hN M (w τ₀)) ≠ 0 := by
    by_contra! h1
    refine h0 ?_
    have h2 : Submodule.span ℂ (range φ) ≤
        LinearMap.ker (Dual.eval ℂ _ (loopOrbitVector hN M (w τ₀))) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact h1 i
    exact h2 (hD.span_eq ▸ hΔ)
  obtain ⟨_, p₁, -⟩ := hτ.exists
  have : Nonempty Q.Total := ⟨p₁⟩
  choose! p ν hpν using fun τ (h : ∃ p ν, W.IsOver (w τ) p ν) => h
  have := frequently_iff_neBot.1 hτ
  set 𝒰 := Ultrafilter.of (𝓝[≠] τ₀ ⊓ 𝓟 {τ | ∃ p ν, W.IsOver (w τ) p ν})
  have h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[≠] τ₀ ⊓ 𝓟 {τ | ∃ p ν, W.IsOver (w τ) p ν} := Ultrafilter.of_le _
  have h𝒰τ : (𝒰 : Filter ℂ) ≤ 𝓝 τ₀ := h𝒰.trans (inf_le_left.trans nhdsWithin_le_nhds)
  have hover : ∀ᶠ τ in (𝒰 : Filter ℂ), W.IsOver (w τ) (p τ) (ν τ) :=
    Eventually.mono (h𝒰.trans inf_le_right (mem_principal_self _)) hpν
  obtain ⟨q, hq⟩ : ∃ q, Tendsto p 𝒰 (𝓝 q) := ⟨_, (𝒰.map p).le_nhds_lim⟩
  have hval : ∀ K : ℕ+, ∀ ψ ∈ vacuaFibre hN K (mirrorMarking h), Continuous (W.value K ψ) :=
    fun K ψ hψ => (W.mem_globalSections K ψ hψ).1
  -- the values at the limit
  have hlim : ∀ ψ ∈ vacuaFibre hN M (mirrorMarking h),
      W.value M ψ q * φ a (loopOrbitVector hN M (w τ₀)) =
        W.value M (φ a) q * ψ (loopOrbitVector hN M (w τ₀)) := fun ψ hψ => by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((((hval M ψ hψ).tendsto q).comp hq).mul (((hw M (φ a)).continuous.tendsto τ₀).mono_left h𝒰τ))
      ((((hval M _ (hφ a)).tendsto q).comp hq).mul
        (((hw M ψ).continuous.tendsto τ₀).mono_left h𝒰τ)) (hover.mono fun τ hτ => ?_)
    simp only [Function.comp_apply, hτ.apply_eq M ψ hψ, hτ.apply_eq M _ (hφ a)]
    ring
  have haq : W.value M (φ a) q ≠ 0 := fun h1 => by
    obtain ⟨ψ, hψ, hψq⟩ := hD.isAmple.exists_ne_zero q
    have h2 := hlim ψ hψ
    rw [h1, zero_mul] at h2
    exact mul_ne_zero hψq ha h2
  have hΔq : W.value M Δ q ≠ 0 := fun h1 => by
    have h2 := hlim Δ hΔ
    rw [h1, zero_mul] at h2
    exact mul_ne_zero haq h0 h2.symm
  obtain ⟨O, σ, e, hO, hqO, he, hol, hσ⟩ := hD.hasCoordinates q a hΔq haq
  obtain ⟨χ, hχ, hχq⟩ := hD.isAmple_add_one.exists_ne_zero q
  set x : ℂ → ι → ℂ := fun τ i =>
    φ i (loopOrbitVector hN M (w τ)) / φ a (loopOrbitVector hN M (w τ))
  have hxq : W.ratio φ a q = x τ₀ := funext fun i => by
    rw [ratio, div_eq_div_iff haq ha, hlim _ (hφ i), mul_comm]
  rw [hxq] at hqO
  -- the sections in the coordinates
  let H : ∀ K : ℕ, Dual ℂ (vacuumModule hN K) → (ι → ℂ) → ℂ := fun K ψ y =>
    W.value K ψ (σ y) / e y ^ K
  have hH : ∀ K : ℕ+, ∀ ψ ∈ vacuaFibre hN K (mirrorMarking h), DifferentiableOn ℂ (H K ψ) O :=
    fun K ψ hψ => hol K _ (W.mem_globalSections K ψ hψ)
  have hχx : H _ χ (x τ₀) ≠ 0 := fun h1 => by
    have h2 := hσ.self_of_nhds
    rw [hxq] at h2
    obtain ⟨ζ, -, hζ⟩ := exists_factor one_ne_zero (he _ hqO) (hD.mem_irreducibleModuli q hΔq) h2
    have h3 := hζ _ _ (W.mem_globalSections _ χ hχ)
    rw [one_pow, one_mul] at h3
    exact hχq (h3.trans (mul_eq_zero_of_right _ h1))
  let η : ℂ → ℂ := fun τ => χ (loopOrbitVector hN (M + 1 : ℕ+) (w τ)) * H M (φ a) (x τ) /
    (H (M + 1 : ℕ+) χ (x τ) * φ a (loopOrbitVector hN M (w τ)))
  have hxd : ∀ τ, φ a (loopOrbitVector hN M (w τ)) ≠ 0 → DifferentiableAt ℂ x τ := fun τ hτ =>
    differentiableAt_pi.2 fun i => (hw M (φ i) τ).div (hw M (φ a) τ) hτ
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ τ ∈ Metric.ball τ₀ r, φ a (loopOrbitVector hN M (w τ)) ≠ 0 ∧
      x τ ∈ O ∧ H (M + 1 : ℕ+) χ (x τ) ≠ 0 :=
    Metric.eventually_nhds_iff_ball.1 (((hw M (φ a)).continuous.continuousAt.eventually_ne ha).and
      (((hxd τ₀ ha).continuousAt.eventually (hO.mem_nhds hqO)).and
        (((hH _ χ hχ).differentiableAt (hO.mem_nhds hqO)).continuousAt.comp
          (hxd τ₀ ha).continuousAt |>.eventually_ne hχx)))
  -- the values near the limit
  have hnear : ∀ᶠ τ in (𝒰 : Filter ℂ), ∀ K : ℕ+, ∀ ψ ∈ vacuaFibre hN K (mirrorMarking h),
      ψ (loopOrbitVector hN K (w τ)) = η τ ^ (K : ℕ) * H K ψ (x τ) := by
    filter_upwards [hover, hq.eventually hσ, hq.eventually
      ((hval M Δ hΔ).continuousAt.eventually_ne hΔq), h𝒰τ (Metric.ball_mem_nhds τ₀ hr)]
      with τ hτ h1 h2 h3
    obtain ⟨h4, h5, h6⟩ := hball τ h3
    rw [hτ.ratio_eq hφ] at h1
    obtain ⟨ζ, -, hζ⟩ := exists_factor hτ.ne_zero (he _ h5) (hD.mem_irreducibleModuli _ h2) h1
    have key : ∀ K : ℕ+, ∀ ψ ∈ vacuaFibre hN K (mirrorMarking h),
        ψ (loopOrbitVector hN K (w τ)) = ζ ^ (K : ℕ) * H K ψ (x τ) := fun K ψ hψ =>
      (hτ.apply_eq K ψ hψ).trans (hζ K _ (W.mem_globalSections K ψ hψ))
    have h7 : η τ = ζ := mul_div_mul_eq (key _ χ hχ) (key M _ (hφ a)) h4 h6
    exact fun K ψ hψ => by rw [h7, key K ψ hψ]
  -- the values at all times near `τ₀`
  have hηd : ∀ τ ∈ Metric.ball τ₀ r, DifferentiableAt ℂ η τ := fun τ hτ => by
    obtain ⟨h1, h2, h3⟩ := hball τ hτ
    have h4 := fun {K : ℕ+} {ψ} hψ =>
      ((hH K ψ hψ).differentiableAt (hO.mem_nhds h2)).comp τ (hxd τ h1)
    exact ((hw _ χ τ).mul (h4 (hφ a))).div ((h4 hχ).mul (hw M (φ a) τ)) (mul_ne_zero h3 h1)
  have hall : ∀ τ ∈ Metric.ball τ₀ r, ∀ K : ℕ+, ∀ ψ ∈ vacuaFibre hN K (mirrorMarking h),
      ψ (loopOrbitVector hN K (w τ)) = η τ ^ (K : ℕ) * H K ψ (x τ) := fun τ hτ K ψ hψ => by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      ((hw K ψ).differentiableOn.analyticOnNhd Metric.isOpen_ball)
      (DifferentiableOn.analyticOnNhd (fun τ hτ => DifferentiableAt.differentiableWithinAt ?_)
        Metric.isOpen_ball) (convex_ball τ₀ r).isPreconnected (Metric.mem_ball_self hr)
      (((hnear.mono fun τ h => h K ψ hψ).frequently).filter_mono (h𝒰.trans inf_le_left)) hτ
    obtain ⟨h1, h2, -⟩ := hball τ hτ
    exact ((hηd τ hτ).pow _).mul
      (((hH _ ψ hψ).differentiableAt (hO.mem_nhds h2)).comp τ (hxd τ h1))
  refine ⟨fun τ => σ (x τ), fun τ => η τ / e (x τ), ?_, fun K s hs => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds τ₀ hr] with τ hτ
    obtain ⟨h1, h2, -⟩ := hball τ hτ
    refine ⟨div_ne_zero (fun h3 => h1 ?_) (he _ h2), fun K ψ hψ => ?_⟩
    · rw [hall τ hτ M _ (hφ a), h3, zero_pow M.ne_zero, zero_mul]
    · rw [hall τ hτ K ψ hψ]
      simp only [H]
      ring
  · have h1 : (fun τ => (η τ / e (x τ)) ^ (K : ℕ) * s (σ (x τ))) =
        fun τ => η τ ^ (K : ℕ) * (s (σ (x τ)) / e (x τ) ^ (K : ℕ)) := funext fun τ => by ring
    rw [h1]
    exact ((hηd τ₀ (Metric.mem_ball_self hr)).pow _).mul
      (((hol K s hs).differentiableAt (hO.mem_nhds hqO)).comp τ₀ (hxd τ₀ ha))

/-- The value of a section is determined by the word. -/
theorem IsDiscriminant.pow_mul_eq (hD : W.IsDiscriminant φ Δ) {u : List (RootFactor N)}
    (hu : Δ (loopOrbitVector hN M u) ≠ 0) {p q : Q.Total} {ν μ : ℂ} (hp : W.IsOver u p ν)
    (hq : W.IsOver u q μ) {K : ℕ+} {s : Q.Total → ℂ} (hs : s ∈ Q.globalSections K h hh) :
    ν ^ (K : ℕ) * s p = μ ^ (K : ℕ) * s q := by
  have hpi : Q.proj p ∈ irreducibleModuli g N 0 := hD.mem_irreducibleModuli p
    (right_ne_zero_of_mul (hp.apply_eq M Δ hD.mem ▸ hu))
  obtain ⟨c, hc⟩ : ∃ c : Circle, c • p = q := by
    refine (Q.proj_eq_iff _ _).1 (not_ne_iff.1 fun h1 => ?_)
    obtain ⟨ψ, hψ, h2, h3⟩ := hD.isAmple.separates p q h1
    have h4 := (hp.apply_eq M ψ hψ).symm.trans (hq.apply_eq M ψ hψ)
    rw [h2, mul_zero] at h4
    exact mul_ne_zero (pow_ne_zero _ hq.ne_zero) h3 h4.symm
  have hpow : ∀ L : ℕ+, W.IsAmple L → (ν * c) ^ (L : ℕ) = μ ^ (L : ℕ) := fun L hL => by
    obtain ⟨ψ, hψ, h1⟩ := hL.exists_ne_zero q
    have h2 := (hp.apply_eq L ψ hψ).symm.trans (hq.apply_eq L ψ hψ)
    have h3 : W.value L ψ q * (c : ℂ) ^ (L : ℕ) = W.value L ψ p :=
      apply_mul_pow_eq (W.mem_globalSections L ψ hψ) hpi hc
    refine mul_right_cancel₀ h1 (Eq.trans ?_ h2)
    rw [← h3, mul_pow]
    ring
  have h1 : ν * c = μ := by
    have h2 := hpow _ hD.isAmple_add_one
    rw [PNat.add_coe, PNat.one_coe, pow_succ, pow_succ, hpow M hD.isAmple] at h2
    exact mul_left_cancel₀ (pow_ne_zero _ hq.ne_zero) h2
  rw [← apply_mul_pow_eq hs hpi hc, ← h1, mul_pow]
  ring

/-- **Continuation along a polynomial path** of words. -/
theorem IsDiscriminant.exists_isOver (hD : W.IsDiscriminant φ Δ)
    (hw : IsPolynomialPath hN w)
    (h0 : Δ (loopOrbitVector hN M (w τ₀)) ≠ 0)
    (hτ : ∃ᶠ τ in 𝓝[≠] τ₀, ∃ p ν, W.IsOver (w τ) p ν) {τ : ℂ}
    (h1 : Δ (loopOrbitVector hN M (w τ)) ≠ 0) : ∃ p ν, W.IsOver (w τ) p ν := by
  obtain ⟨D, hDe⟩ := hw M Δ
  have hD0 : D ≠ 0 := fun h2 => h0 (by rw [hDe, h2, eval_zero])
  set R := {τ | ∃ p ν, W.IsOver (w τ) p ν}
  have hR : ∀ τ, D.eval τ ≠ 0 → (∃ᶠ τ' in 𝓝[≠] τ, τ' ∈ R) → R ∈ 𝓝 τ := fun τ h2 h3 => by
    obtain ⟨p, ν, hpν, -⟩ := hD.exists_eventually_isOver hw.differentiable (hDe τ ▸ h2) h3
    exact hpν.mono fun τ' h4 => ⟨_, _, h4⟩
  have hΩ : IsPreconnected {x | D.IsRoot x}ᶜ := (Set.Countable.isPathConnected_compl_of_one_lt_rank
    (by simp) (finite_setOfPred_isRoot hD0).countable).isConnected.isPreconnected
  suffices h2 : τ ∈ interior R from (interior_subset h2 : τ ∈ R)
  refine hΩ.subset_of_closure_inter_subset isOpen_interior
    ⟨τ₀, fun h2 => h0 ((hDe τ₀).trans h2), mem_interior_iff_mem_nhds.2
      (hR τ₀ (hDe τ₀ ▸ h0) hτ)⟩ (fun x hx => ?_) fun h2 => h1 ((hDe τ).trans h2)
  by_cases hxR : x ∈ interior R
  · exact hxR
  · refine mem_interior_iff_mem_nhds.2 (hR x hx.2 (frequently_nhdsWithin_iff.2
      ((mem_closure_iff_frequently.1 hx.1).mono fun y hy => ⟨interior_subset hy, ?_⟩)))
    rintro rfl
    exact hxR hy

/-- **Sections along polynomial paths** of words are polynomials. -/
theorem IsDiscriminant.exists_polynomial (hD : W.IsDiscriminant φ Δ)
    (hw : IsPolynomialPath hN w) {n : ℕ}
    (hn : ∀ i, ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ τ, φ i (loopOrbitVector hN M (w τ)) = P.eval τ)
    (hτ : ∀ τ, Δ (loopOrbitVector hN M (w τ)) ≠ 0 → ∃ p ν, W.IsOver (w τ) p ν) {K : ℕ+}
    {s : Q.Total → ℂ} (hs : s ∈ Q.globalSections K h hh) :
    ∃ P : ℂ[X], P.natDegree ≤ n * K ∧ ∀ τ p ν, Δ (loopOrbitVector hN M (w τ)) ≠ 0 →
      W.IsOver (w τ) p ν → ν ^ (K : ℕ) * s p = P.eval τ := by
  obtain ⟨D, hDe⟩ := hw M Δ
  simp only [hDe] at hτ ⊢
  by_cases hD0 : D = 0
  · exact ⟨0, by simp, fun τ p ν h1 => absurd (by rw [hD0, eval_zero]) h1⟩
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ, D.eval τ ≠ 0 := by
    by_contra! h1
    exact hD0 (funext fun τ => (h1 τ).trans eval_zero.symm)
  have : Nonempty Q.Total := ⟨(hτ τ₁ hτ₁).choose⟩
  choose! p ν hpν using hτ
  -- bounds on the compact bundle
  have hval : ∀ i, Continuous (W.value M (φ i)) := fun i =>
    (W.mem_globalSections M _ (hD.apply_mem i)).1
  have hpos : ∀ q, ∑ i, ‖W.value M (φ i) q‖ ≠ 0 := fun q h1 => by
    obtain ⟨ψ, hψ, hψq⟩ := hD.isAmple.exists_ne_zero q
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _] at h1
    have h2 : Submodule.span ℂ (range φ) ≤ LinearMap.ker
        (W.factor q ^ (M : ℕ) • Dual.eval ℂ _ (loopOrbitVector hN M (W.word q))) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact norm_eq_zero.1 (h1 i (Finset.mem_univ i))
    exact hψq (h2 (hD.span_eq ▸ hψ))
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn hs.1.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun q => (∑ i, ‖W.value M (φ i) q‖)⁻¹)
      ((continuous_finsetSum _ fun i _ => (hval i).norm).inv₀ hpos).continuousOn
  choose P hPn hP using hn
  choose C₃ hC₃ using fun i => exists_norm_eval_le (hPn i)
  have hν : ∀ τ, D.eval τ ≠ 0 → ‖ν τ‖ ≤ (1 + C₂ * ∑ i, C₃ i) * (1 + ‖τ‖) ^ n := fun τ h1 => by
    have h2 : ∑ i, ‖φ i (loopOrbitVector hN M (w τ))‖ =
        ‖ν τ‖ ^ (M : ℕ) * ∑ i, ‖W.value M (φ i) (p τ)‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hpν τ h1).apply_eq M _ (hD.apply_mem i), norm_mul, norm_pow]
    have h3 : ∑ i, ‖φ i (loopOrbitVector hN M (w τ))‖ ≤ (∑ i, C₃ i) * (1 + ‖τ‖) ^ n := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hP i τ ▸ hC₃ i τ
    have h4 : (∑ i, ‖W.value M (φ i) (p τ)‖)⁻¹ ≤ C₂ :=
      (le_abs_self _).trans (hC₂ (p τ) (mem_univ _))
    have h5 : ‖ν τ‖ ^ (M : ℕ) ≤ C₂ * ((∑ i, C₃ i) * (1 + ‖τ‖) ^ n) := by
      rw [eq_comm, ← eq_mul_inv_iff_mul_eq₀ (hpos _)] at h2
      rw [h2, mul_comm]
      refine mul_le_mul h4 h3 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (le_trans ?_ h4)
      exact inv_nonneg.2 (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have h6 : ‖ν τ‖ ≤ 1 + ‖ν τ‖ ^ (M : ℕ) := by
      rcases le_total ‖ν τ‖ 1 with h7 | h7
      · linarith [pow_nonneg (norm_nonneg (ν τ)) (M : ℕ)]
      · linarith [le_self_pow₀ h7 M.ne_zero]
    have h7 : (1 : ℝ) ≤ (1 + ‖τ‖) ^ n := one_le_pow₀ (by linarith [norm_nonneg τ])
    nlinarith
  have hF : ∀ τ, D.eval τ ≠ 0 → DifferentiableAt ℂ (fun τ => ν τ ^ (K : ℕ) * s (p τ)) τ :=
    fun τ h1 => by
      have h2 := D.continuous.continuousAt.eventually_ne h1
      obtain ⟨q, μ, hq, hd⟩ := hD.exists_eventually_isOver hw.differentiable (τ₀ := τ)
        (by rwa [hDe]) ((h2.filter_mono nhdsWithin_le_nhds).frequently.mono fun τ h3 =>
          ⟨_, _, hpν τ h3⟩)
      refine (hd K s hs).congr_of_eventuallyEq ?_
      filter_upwards [hq, h2] with τ' h3 h4
      exact hD.pow_mul_eq (by rwa [hDe]) (hpν τ' h4) h3 hs
  obtain ⟨R, hR, hRe⟩ := exists_polynomial_off_roots hD0 hF (k := n * K)
    (C := (1 + C₂ * ∑ i, C₃ i) ^ (K : ℕ) * C₁) fun τ h1 => by
      rw [norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hν τ h1) _) (hC₁ _ (mem_univ _))
        (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans (hν τ h1)) _)
  exact ⟨R, hR, fun τ q μ h1 hq => (hD.pow_mul_eq (by rwa [hDe]) hq (hpν τ h1) hs).trans (hRe τ h1)⟩

end ValueSystem

end LaszloVacuum

end
