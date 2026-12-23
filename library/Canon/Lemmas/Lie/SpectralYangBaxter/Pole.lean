/-
The pole at the origin of a nondegenerate solution of the classical Yang–Baxter equation.
-/
import Canon.Lemmas.Lie.SpectralYangBaxter.Simple
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The pole at the origin

For a family `R` of endomorphisms of a simple Lie algebra that solves
`[R x η, R (x + y) ζ] + R x [R y ζ, η] + R (x + y) [(R y)ᵗ η, ζ] = 0` near the origin and is
generically invertible, the origin is a simple pole with scalar residue, and
`(R (-x))ᵗ = -R x`.

The absence of a pole would give an invertible derivation or an automorphism without a fixed
vector; a higher pole would give `R' = R M`, which no pole satisfies.

## Main definitions

* `LieAlgebra.SpectralEquation`: the equation at one pair of arguments.
* `LieAlgebra.IsSolutionOn`: a nondegenerate meromorphic solution on a neighbourhood of `0`.

## Main results

* `LieAlgebra.IsSolutionOn.exists_residue`: the simple pole.
* `LieAlgebra.IsSolutionOn.killingAdjoint_neg`: unitarity.
-/

noncomputable section

open Module Filter Topology

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- The spectral Yang–Baxter equation for a family of endomorphisms, at one pair of arguments. -/
def SpectralEquation (R : ℂ → g →L[ℂ] g) (x y : ℂ) : Prop :=
  ∀ η ζ : g, ⁅R x η, R (x + y) ζ⁆ + R x ⁅R y ζ, η⁆ +
    R (x + y) ⁅killingAdjoint (R y) η, ζ⁆ = 0

/-- A nondegenerate meromorphic solution of the spectral equation near the origin. -/
structure IsSolutionOn (R : ℂ → g →L[ℂ] g) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  zero_mem : (0 : ℂ) ∈ U
  meromorphic : MeromorphicOn R U
  equation : ∀ x y : ℂ, x ∈ U → y ∈ U → x + y ∈ U → AnalyticAt ℂ R x → AnalyticAt ℂ R y →
    AnalyticAt ℂ R (x + y) → SpectralEquation R x y
  nondegenerate : ∀ᶠ x in 𝓝[≠] (0 : ℂ), Function.Bijective (R x)

/-- An analytic function that vanishes near a point, the point excepted, vanishes there with
its derivative. -/
theorem eq_zero_and_deriv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Z : ℂ → E} {a : ℂ} (hZ : AnalyticAt ℂ Z a) (h : ∀ᶠ y in 𝓝[≠] a, Z y = 0) :
    Z a = 0 ∧ deriv Z a = 0 := by
  have h' : Z =ᶠ[𝓝 a] fun _ => 0 :=
    (hZ.frequently_zero_iff_eventually_zero).1 h.frequently
  exact ⟨h'.eq_of_nhds, by simp [h'.deriv_eq]⟩

/-- An endomorphism `f` with `[f ζ, η] + [fᵗ η, ζ] = 0` is a scalar. -/
theorem exists_eq_smul_id_of_lie_add (f : g →L[ℂ] g)
    (h : ∀ η ζ : g, ⁅f ζ, η⁆ + ⁅killingAdjoint f η, ζ⁆ = 0) :
    ∃ c : ℂ, f = c • ContinuousLinearMap.id ℂ g := by
  have hcomm : ∀ x y : g, f ⁅x, y⁆ = ⁅f x, y⁆ := fun x y => killingForm_ext fun η => by
    have h0 := congrArg (fun w => (killingForm ℂ g) w y) (h η x)
    simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at h0
    rw [killingForm_lie_left, killingForm_lie_left, killingForm_killingAdjoint_left,
      LieModule.traceForm_comm ℂ g g η] at h0
    rw [killingForm_lie_left, ← lie_skew y η, map_neg]
    linear_combination h0
  obtain ⟨c, hc⟩ := exists_eq_smul_id_of_commute_ad (f : g →ₗ[ℂ] g) fun x y => by
    rw [ContinuousLinearMap.coe_coe, ← lie_skew x y, map_neg, hcomm, lie_skew]
  exact ⟨c, ContinuousLinearMap.ext fun x => LinearMap.congr_fun hc x⟩

/-- A solution near the origin has no invertible value at the origin: there is no regular one. -/
theorem false_of_regular (F₀ : g →L[ℂ] g) (P : g →L[ℂ] g) (hP : Function.Bijective P)
    (hPB : ∀ η ζ : g, ⁅P η, P ζ⁆ = P (-(⁅F₀ ζ, η⁆ + ⁅killingAdjoint F₀ η, ζ⁆)))
    (hF : ∀ η ζ : g, ⁅F₀ η, F₀ ζ⁆ = F₀ (-(⁅F₀ ζ, η⁆ + ⁅killingAdjoint F₀ η, ζ⁆))) : False := by
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  set B : g → g → g := fun η ζ => -(⁅F₀ ζ, η⁆ + ⁅killingAdjoint F₀ η, ζ⁆) with hB
  have hanti : ∀ η ζ : g, B η ζ + B ζ η = 0 := fun η ζ => hP.1 <| by
    rw [map_add, map_zero, ← hPB, ← hPB, ← lie_skew (P η) (P ζ), neg_add_cancel]
  obtain ⟨s, hs⟩ := exists_eq_smul_id_of_lie_add (F₀ + killingAdjoint F₀) fun η ζ => by
    have := hanti η ζ
    simp only [hB] at this
    simp only [map_add, _root_.add_apply, killingAdjoint_killingAdjoint, add_lie]
    linear_combination (norm := abel) (-1 : ℤ) • this
  have hadj : ∀ η : g, killingAdjoint F₀ η = s • η - F₀ η := fun η => by
    have h := congrArg (fun f : g →L[ℂ] g => f η) hs
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply] at h
    rw [← h, add_sub_cancel_left]
  -- the kernel of `F₀` is trivial
  have hinj : Function.Injective F₀ := by
    rcases submodule_eq_bot_or_top ((LinearMap.ker (F₀ : g →ₗ[ℂ] g)).map (P : g →ₗ[ℂ] g))
        (by
          rintro x _ ⟨η, hη, rfl⟩
          obtain ⟨a, rfl⟩ := hP.2 x
          refine ⟨B a η, ?_, (hPB a η).symm⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hη ⊢
          rw [← hF a η, hη, lie_zero]) with h | h
    · refine (injective_iff_map_eq_zero _).2 fun η hη => hP.1 ?_
      have : P η ∈ (LinearMap.ker (F₀ : g →ₗ[ℂ] g)).map (P : g →ₗ[ℂ] g) := ⟨η, hη, rfl⟩
      rw [h, Submodule.mem_bot] at this
      rw [this, map_zero]
    · exfalso
      have h0 : F₀ = 0 := ContinuousLinearMap.ext fun η => by
        have hmem : P η ∈ (LinearMap.ker (F₀ : g →ₗ[ℂ] g)).map (P : g →ₗ[ℂ] g) := h ▸ trivial
        obtain ⟨η', h1, h2⟩ := hmem
        rw [← hP.1 h2]
        exact h1
      have hzero : ∀ x y : g, ⁅x, y⁆ = 0 := fun x y => by
        obtain ⟨a, rfl⟩ := hP.2 x
        obtain ⟨b, rfl⟩ := hP.2 y
        rw [hPB, h0]
        simp
      obtain ⟨x, hx⟩ := exists_ne (0 : g)
      exact hx (eq_zero_of_forall_lie (hzero x))
  let e := LinearEquiv.ofBijective (F₀ : g →ₗ[ℂ] g)
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  set D : g →ₗ[ℂ] g := e.symm.toLinearMap with hD
  have hFD : ∀ a : g, F₀ (D a) = a := fun a => e.apply_symm_apply a
  have hDlie : ∀ a b : g, D ⁅a, b⁆ = ⁅D a, b⁆ + ⁅a, D b⁆ - s • ⁅D a, D b⁆ := fun a b => hinj <| by
    rw [hFD]
    conv_lhs => rw [← hFD a, ← hFD b, hF]
    congr 1
    rw [hadj, hFD, hFD, sub_lie, smul_lie, ← lie_skew b (D a)]
    abel
  by_cases hs0 : s = 0
  · exact not_injective_derivation D (fun a b => by simp [hDlie, hs0]) e.symm.injective
  set φ : g →ₗ[ℂ] g := LinearMap.id - s • D with hφ
  have hφlie : ∀ a b : g, φ ⁅a, b⁆ = ⁅φ a, φ b⁆ := fun a b => by
    simp only [hφ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hDlie, sub_lie,
      lie_sub, smul_lie, lie_smul, smul_add, smul_sub, smul_smul]
    abel
  by_cases hφ0 : φ = 0
  · have hid : ∀ a : g, F₀ a = s • a := fun a => by
      have h := LinearMap.congr_fun hφ0 (F₀ a)
      simp only [hφ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.zero_apply, sub_eq_zero] at h
      rw [h]
      exact congrArg (s • ·) (e.symm_apply_apply a)
    have hF0 : F₀ = s • ContinuousLinearMap.id ℂ g := ContinuousLinearMap.ext hid
    obtain ⟨x, hx⟩ := exists_ne (0 : g)
    have := hadj x
    rw [hF0, map_smul, killingAdjoint_id] at this
    simp [hs0, hx] at this
  obtain ⟨x, hx, hfix⟩ :=
    exists_apply_eq_self_of_isSimple φ hφlie (bijective_of_map_bracket φ hφ0 hφlie).1
  simp [hφ, hs0] at hfix
  exact hx (e.symm.injective (hfix.trans (map_zero _).symm))

omit [IsSimple ℂ g] in
/-- An analytic family of endomorphisms applied to an analytic map is analytic. -/
@[fun_prop]
theorem analyticAt_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E →L[ℂ] E} {u : ℂ → E} {a : ℂ} (hf : AnalyticAt ℂ f a) (hu : AnalyticAt ℂ u a) :
    AnalyticAt ℂ (fun y => f y (u y)) a :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] E)).analyticAt_bilinear (f a, u a)).comp₂ hf hu

omit [IsSimple ℂ g] in
/-- The bracket of two analytic maps is analytic. -/
@[fun_prop]
theorem analyticAt_lie {u v : ℂ → g} {a : ℂ} (hu : AnalyticAt ℂ u a) (hv : AnalyticAt ℂ v a) :
    AnalyticAt ℂ (fun y => adCLM (u y) (v y)) a :=
  (adCLM.analyticAt_bilinear (u a, v a)).comp₂ hu hv

omit [IsSimple ℂ g] in
/-- The product rule for the bracket. -/
theorem hasDerivAt_lie {u v : ℂ → g} {u' v' : g} {a : ℂ} (hu : HasDerivAt u u' a)
    (hv : HasDerivAt v v' a) :
    HasDerivAt (fun y => adCLM (u y) (v y)) (⁅u', v a⁆ + ⁅u a, v'⁆) a :=
  ((adCLM (g := g)).hasFDerivAt.comp_hasDerivAt a hu).clm_apply hv

variable {R : ℂ → g →L[ℂ] g} {U : Set ℂ}

namespace IsSolutionOn

theorem eventually_mem_analyticAt (h : IsSolutionOn R U) :
    ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ∈ U ∧ AnalyticAt ℂ R y :=
  (eventually_nhdsWithin_of_eventually_nhds (h.isOpen.mem_nhds h.zero_mem)).and
    (h.meromorphic 0 h.zero_mem).eventually_analyticAt

theorem eventually_add_mem_analyticAt (h : IsSolutionOn R U) {x : ℂ} (hx : x ∈ U)
    (hax : AnalyticAt ℂ R x) :
    ∀ᶠ y in 𝓝 (0 : ℂ), x + y ∈ U ∧ AnalyticAt ℂ R (x + y) := by
  have hcont : Tendsto (fun y : ℂ => x + y) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const_add x).tendsto 0
  exact hcont.eventually
    ((eventually_of_mem (h.isOpen.mem_nhds hx) fun _ hz => hz).and hax.eventually_analyticAt)

/-- With `R y = y⁻ᵏ F y`, the equation times `yᵏ`, at `y = 0` and differentiated there. -/
theorem limit_equation (h : IsSolutionOn R U) {k : ℕ} {F : ℂ → g →L[ℂ] g}
    (hF : AnalyticAt ℂ F 0) (hR : ∀ᶠ y in 𝓝[≠] (0 : ℂ), R y = (y ^ k)⁻¹ • F y) {x : ℂ}
    (hx : x ∈ U) (hax : AnalyticAt ℂ R x) (η ζ : g) :
    (0 : ℂ) ^ k • ⁅R x η, R x ζ⁆ + R x ⁅F 0 ζ, η⁆ + R x ⁅killingAdjoint (F 0) η, ζ⁆ = 0 ∧
    ((k : ℂ) * (0 : ℂ) ^ (k - 1)) • ⁅R x η, R x ζ⁆ + (0 : ℂ) ^ k • ⁅R x η, deriv R x ζ⁆ +
        R x ⁅deriv F 0 ζ, η⁆ + (deriv R x ⁅killingAdjoint (F 0) η, ζ⁆ +
          R x ⁅killingAdjoint (deriv F 0) η, ζ⁆) = 0 := by
  set Z : ℂ → g := fun y => y ^ k • adCLM (R x η) (R (x + y) ζ) + R x (adCLM (F y ζ) η) +
    R (x + y) (adCLM (killingAdjoint (F y) η) ζ) with hZ
  have hs : AnalyticAt ℂ (fun y => R (x + y)) 0 := by
    have : AnalyticAt ℂ R (x + 0) := by rwa [add_zero]
    exact this.comp (analyticAt_const.add analyticAt_id)
  have hZa : AnalyticAt ℂ Z 0 := by
    exact (((analyticAt_id.pow k).smul
      (analyticAt_lie analyticAt_const (analyticAt_apply hs analyticAt_const))).add
        (analyticAt_apply analyticAt_const
          (analyticAt_lie (analyticAt_apply hF analyticAt_const) analyticAt_const))).add
      (analyticAt_apply hs (analyticAt_lie
        (analyticAt_apply (((killingAdjoint (g := g)).analyticAt _).comp hF) analyticAt_const)
        analyticAt_const))
  have hz : ∀ᶠ y in 𝓝[≠] (0 : ℂ), Z y = 0 := by
    filter_upwards [h.eventually_mem_analyticAt,
      eventually_nhdsWithin_of_eventually_nhds (h.eventually_add_mem_analyticAt hx hax), hR,
      self_mem_nhdsWithin] with y hy hxy hRy hy0
    have hyk : y ^ k ≠ 0 := pow_ne_zero _ hy0
    have hFy : F y = y ^ k • R y := by rw [hRy, smul_smul, mul_inv_cancel₀ hyk, one_smul]
    have he := h.equation x y hx hy.1 hxy.1 hax hy.2 hxy.2 η ζ
    simp only [hZ, adCLM_apply, hFy, map_smul, _root_.smul_apply, smul_lie]
    rw [← smul_add, ← smul_add, he, smul_zero]
  obtain ⟨h0, h1⟩ := eq_zero_and_deriv_eq_zero hZa hz
  refine ⟨by simpa [hZ] using h0, ?_⟩
  have hsd : HasDerivAt (fun y => R (x + y)) (deriv R x) 0 := by
    have hd : HasDerivAt R (deriv R x) (x + 0) := by
      simpa using hax.differentiableAt.hasDerivAt
    exact hd.comp_const_add x 0
  have hFd : HasDerivAt F (deriv F 0) 0 := hF.differentiableAt.hasDerivAt
  have hRz : HasDerivAt (fun y => R (x + y) ζ) (deriv R x ζ) 0 := by
    simpa using hsd.clm_apply (hasDerivAt_const (0 : ℂ) ζ)
  have hFz : HasDerivAt (fun y => F y ζ) (deriv F 0 ζ) 0 := by
    simpa using hFd.clm_apply (hasDerivAt_const (0 : ℂ) ζ)
  have hAe : HasDerivAt (fun y => killingAdjoint (F y) η) (killingAdjoint (deriv F 0) η) 0 := by
    simpa using ((killingAdjoint (g := g)).hasFDerivAt.comp_hasDerivAt 0 hFd).clm_apply
      (hasDerivAt_const (0 : ℂ) η)
  have hd : HasDerivAt Z _ 0 :=
    (((hasDerivAt_pow k (0 : ℂ)).smul (hasDerivAt_lie (hasDerivAt_const (0 : ℂ) (R x η)) hRz)).add
      ((R x).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_lie hFz (hasDerivAt_const (0 : ℂ) η)))).add
      (hsd.clm_apply (hasDerivAt_lie hAe (hasDerivAt_const (0 : ℂ) ζ)))
  rw [hd.deriv] at h1
  simp only [adCLM_apply, add_zero, zero_lie, lie_zero, zero_add] at h1
  rw [← h1]
  abel

/-- **The pole at the origin** is simple and its residue is a nonzero scalar. -/
theorem exists_residue (h : IsSolutionOn R U) :
    ∃ (c : ℂ) (F : ℂ → g →L[ℂ] g), c ≠ 0 ∧ AnalyticAt ℂ F 0 ∧
      F 0 = c • ContinuousLinearMap.id ℂ g ∧ ∀ᶠ y in 𝓝[≠] (0 : ℂ), R y = y⁻¹ • F y := by
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  have hmer := h.meromorphic 0 h.zero_mem
  have hgood : ∀ᶠ x in 𝓝[≠] (0 : ℂ), (x ∈ U ∧ AnalyticAt ℂ R x) ∧ Function.Bijective (R x) :=
    h.eventually_mem_analyticAt.and h.nondegenerate
  obtain ⟨k, F, hF, hk, hR⟩ : ∃ (k : ℕ) (F : ℂ → g →L[ℂ] g), AnalyticAt ℂ F 0 ∧
      (k ≠ 0 → F 0 ≠ 0) ∧ ∀ᶠ y in 𝓝[≠] (0 : ℂ), R y = (y ^ k)⁻¹ • F y := by
    cases hord : meromorphicOrderAt R 0 with
    | top =>
      obtain ⟨x, hx, hx'⟩ :=
        ((meromorphicOrderAt_eq_top_iff.1 hord).and h.nondegenerate).exists
      obtain ⟨v, hv⟩ := exists_ne (0 : g)
      exact absurd (hx'.1 (show R x v = R x 0 by simp [hx])) hv
    | coe n =>
      obtain ⟨F, hF, hF0, hR⟩ := (meromorphicOrderAt_eq_int_iff hmer).1 hord
      simp only [sub_zero] at hR
      rcases le_or_gt 0 n with hn | hn
      · lift n to ℕ using hn
        refine ⟨0, fun y => y ^ n • F y, by fun_prop, fun h => absurd rfl h, ?_⟩
        filter_upwards [hR] with y hy
        simpa [zpow_natCast] using hy
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
        refine ⟨m, F, hF, fun _ => hF0, ?_⟩
        filter_upwards [hR] with y hy
        simpa [zpow_neg, zpow_natCast] using hy
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exfalso
    simp only [pow_zero, inv_one, one_smul] at hR
    obtain ⟨x₀, ⟨hx₀, hax₀⟩, hbij⟩ := hgood.exists
    have hid : ∀ x, x ∈ U → AnalyticAt ℂ R x → ∀ η ζ : g,
        ⁅R x η, R x ζ⁆ = R x (-(⁅F 0 ζ, η⁆ + ⁅killingAdjoint (F 0) η, ζ⁆)) := by
      intro x hx hax η ζ
      have h0 := (h.limit_equation (k := 0) hF (by simpa using hR) hx hax η ζ).1
      rw [pow_zero, one_smul] at h0
      rw [map_neg, map_add]
      exact eq_neg_of_add_eq_zero_left (by rw [← h0]; abel)
    refine false_of_regular (F 0) (R x₀) hbij (hid x₀ hx₀ hax₀) fun η ζ => ?_
    set Z : ℂ → g := fun y => adCLM (F y η) (F y ζ) -
      F y (-(adCLM (F 0 ζ) η + adCLM (killingAdjoint (F 0) η) ζ)) with hZ
    have hZ0 := (eq_zero_and_deriv_eq_zero (Z := Z) (a := 0) (by rw [hZ]; fun_prop) (by
      filter_upwards [hR, h.eventually_mem_analyticAt] with y hy hy'
      have := hid y hy'.1 hy'.2 η ζ
      rw [hy] at this
      simp [hZ, this])).1
    simpa [hZ, sub_eq_zero] using hZ0
  · have hzero : ∀ η ζ : g, ⁅F 0 ζ, η⁆ + ⁅killingAdjoint (F 0) η, ζ⁆ = 0 := by
      intro η ζ
      obtain ⟨x, ⟨hx, hax⟩, hbij⟩ := hgood.exists
      have h0 := (h.limit_equation hF hR hx hax η ζ).1
      rw [zero_pow hkpos.ne', zero_smul, zero_add, ← map_add] at h0
      exact hbij.1 (h0.trans (map_zero _).symm)
    obtain ⟨c, hc⟩ := exists_eq_smul_id_of_lie_add (F 0) hzero
    have hc0 : c ≠ 0 := fun e => hk hkpos.ne' (by rw [hc, e]; simp)
    obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
    · exact ⟨c, F, hc0, hF, hc, by simpa using hR⟩
    exfalso
    set B : g → g → g := fun η ζ =>
      -c⁻¹ • (⁅deriv F 0 ζ, η⁆ + ⁅killingAdjoint (deriv F 0) η, ζ⁆) with hB
    have hder : ∀ x, x ∈ U → AnalyticAt ℂ R x → ∀ η ζ : g,
        deriv R x ⁅η, ζ⁆ = R x (B η ζ) := by
      intro x hx hax η ζ
      have h1 := (h.limit_equation hF hR hx hax η ζ).2
      rw [zero_pow (by omega : k ≠ 0), zero_pow (by omega : k - 1 ≠ 0), mul_zero, zero_smul,
        zero_smul, zero_add, zero_add, hc] at h1
      simp only [map_smul, killingAdjoint_id, _root_.smul_apply,
        ContinuousLinearMap.id_apply, smul_lie] at h1
      simp only [hB, map_smul, map_add]
      rw [← sub_eq_zero, ← (smul_right_injective g hc0).eq_iff, smul_zero, smul_sub, smul_smul,
        mul_neg, mul_inv_cancel₀ hc0]
      rw [← h1]
      module
    obtain ⟨x₀, ⟨hx₀, hax₀⟩, hbij⟩ := hgood.exists
    let e := LinearEquiv.ofBijective (R x₀ : g →ₗ[ℂ] g) hbij
    set M : g →L[ℂ] g :=
      LinearMap.toContinuousLinearMap
        (e.symm.toLinearMap ∘ₗ ((deriv R x₀ : g →L[ℂ] g) : g →ₗ[ℂ] g)) with hM
    have hMB : ∀ η ζ : g, M ⁅η, ζ⁆ = B η ζ := fun η ζ => by
      have : R x₀ (B η ζ) = e (B η ζ) := rfl
      simp only [hM, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, hder x₀ hx₀ hax₀, this,
        LinearEquiv.symm_apply_apply]
    have hode : ∀ x, x ∈ U → AnalyticAt ℂ R x → deriv R x = (R x).comp M := fun x hx hax => by
      have hDM : ∀ η ζ : g, deriv R x ⁅η, ζ⁆ = ((R x).comp M) ⁅η, ζ⁆ := fun η ζ => by
        simp [hder x hx hax, hMB]
      generalize deriv R x = T at hDM ⊢
      have := linearMap_ext_lie (f := (T : g →ₗ[ℂ] g))
        (f' := (((R x).comp M : g →L[ℂ] g) : g →ₗ[ℂ] g)) hDM
      exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun this v
    set Z : ℂ → g →L[ℂ] g := fun y =>
      -(k : ℂ) • F y + y • deriv F y - y • (F y).comp M with hZ
    have hZ0 := (eq_zero_and_deriv_eq_zero (Z := Z) (a := 0) (by
        have := hF.deriv
        have hcomp : AnalyticAt ℂ (fun y => (F y).comp M) 0 :=
          ((ContinuousLinearMap.compL ℂ g g g).flip M).analyticAt _ |>.comp hF
        rw [hZ]; fun_prop) (by
      filter_upwards [h.eventually_mem_analyticAt, eventually_nhdsWithin_of_eventually_nhds
        hF.eventually_analyticAt, eventually_eventually_nhdsWithin.2 hR, self_mem_nhdsWithin]
        with y hy hFy hRy hy0
      have hy0' : y ≠ 0 := hy0
      have hev : R =ᶠ[𝓝 y] fun z => (z ^ k)⁻¹ • F z := by
        rwa [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hy0')] at hRy
      have hd : HasDerivAt (fun z : ℂ => (z ^ k)⁻¹ • F z)
          ((y ^ k)⁻¹ • deriv F y + (-((k : ℂ) * y ^ (k - 1)) / (y ^ k) ^ 2) • F y) y :=
        ((hasDerivAt_pow k y).inv (pow_ne_zero _ hy0')).smul hFy.differentiableAt.hasDerivAt
      have he := hode y hy.1 hy.2
      rw [hev.deriv_eq, hd.deriv, hev.eq_of_nhds] at he
      have he' := congrArg (fun T => (y ^ (k + 1)) • T) he
      simp only [ContinuousLinearMap.smul_comp, smul_add, smul_smul] at he'
      rw [hZ]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at he'
      linear_combination (norm := skip) he'
      match_scalars <;> field_simp <;> ring)).1
    simp [hZ, hc, hc0] at hZ0
    obtain ⟨v, hv⟩ := exists_ne (0 : g)
    rcases hZ0 with hk0 | hid
    · omega
    · exact hv (congrArg (fun f : g →L[ℂ] g => f v) hid)

/-- **Unitarity**: `(R (-x))ᵗ = -R x`. -/
theorem killingAdjoint_neg (h : IsSolutionOn R U) {x : ℂ} (hx : x ∈ U) (hx' : -x ∈ U)
    (hax : AnalyticAt ℂ R x) (hax' : AnalyticAt ℂ R (-x)) :
    killingAdjoint (R (-x)) = -R x := by
  obtain ⟨c, F, hc, hF, hF0, hR⟩ := h.exists_residue
  set s := R x + killingAdjoint (R (-x)) with hs
  suffices s = 0 from eq_neg_of_add_eq_zero_right this
  refine ContinuousLinearMap.ext fun v => LinearMap.congr_fun
    (linearMap_ext_lie (f := (s : g →ₗ[ℂ] g)) (f' := 0) fun ζ η => ?_) v
  set Z : ℂ → g := fun y => y • adCLM (s η) (R (x + y) ζ) + s (adCLM (F y ζ) η) with hZ
  have hshift : AnalyticAt ℂ (fun y => R (x + y)) 0 := by
    have : AnalyticAt ℂ R (x + 0) := by rwa [add_zero]
    exact this.comp (analyticAt_const.add analyticAt_id)
  have hZ0 := (eq_zero_and_deriv_eq_zero (Z := Z) (a := 0)
    ((analyticAt_id.smul (analyticAt_lie analyticAt_const
      (analyticAt_apply hshift analyticAt_const))).add (analyticAt_apply analyticAt_const
        (analyticAt_lie (analyticAt_apply hF analyticAt_const) analyticAt_const))) (by
    filter_upwards [h.eventually_mem_analyticAt,
      eventually_nhdsWithin_of_eventually_nhds (h.eventually_add_mem_analyticAt hx hax), hR,
      self_mem_nhdsWithin] with y hy hxy hRy hy0
    have hFy : F y = y • R y := by rw [hRy, smul_smul, mul_inv_cancel₀ hy0, one_smul]
    suffices ⁅s η, R (x + y) ζ⁆ + s ⁅R y ζ, η⁆ = 0 by
      simp only [hZ, adCLM_apply, hFy, _root_.smul_apply, smul_lie, map_smul]
      rw [← smul_add, this, smul_zero]
    refine killingForm_nondegenerate'.1 _ fun θ => ?_
    have e1 := congrArg (fun w => killingForm ℂ g w θ)
      (h.equation x y hx hy.1 hxy.1 hax hy.2 hxy.2 η ζ)
    have e2 := congrArg (fun w => (killingForm ℂ g) w η) (h.equation (-x) (x + y) hx' hxy.1
      (by rw [neg_add_cancel_left]; exact hy.1) hax' hxy.2
      (by rw [neg_add_cancel_left]; exact hy.2) θ ζ)
    simp only [neg_add_cancel_left, map_add, map_zero, LinearMap.add_apply,
      LinearMap.zero_apply] at e1 e2
    simp only [hs, map_add, LinearMap.add_apply, _root_.add_apply, add_lie]
    rw [killingForm_lie_left (killingAdjoint (R (-x)) η), killingForm_killingAdjoint_left,
      killingForm_killingAdjoint_left]
    have t1 : (killingForm ℂ g) ⁅R (-x) θ, R y ζ⁆ η = (killingForm ℂ g) ⁅R y ζ, η⁆ (R (-x) θ) := by
      rw [killingForm_lie_left, LieModule.traceForm_comm]
    have t2 :
        killingForm ℂ g (R (-x) ⁅R (x + y) ζ, θ⁆) η = killingForm ℂ g η (R (-x) ⁅R (x + y) ζ, θ⁆) :=
      LieModule.traceForm_comm ℂ g g _ _
    have t3 : (killingForm ℂ g) (R y ⁅killingAdjoint (R (x + y)) θ, ζ⁆) η =
        -(killingForm ℂ g) (R (x + y) ⁅killingAdjoint (R y) η, ζ⁆) θ := by
      rw [LieModule.traceForm_comm, ← killingForm_killingAdjoint_left,
        ← killingForm_killingAdjoint_right (R (x + y)), killingForm_lie_left,
        ← lie_skew ζ (killingAdjoint (R (x + y)) θ), map_neg, neg_neg]
    rw [t1, t2, t3] at e2
    linear_combination e1 + e2)).1
  simpa [hZ, hF0, hc] using hZ0

end IsSolutionOn

end LieAlgebra
