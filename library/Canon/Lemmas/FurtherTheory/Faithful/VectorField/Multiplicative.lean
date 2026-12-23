/-
Multiplicative functions on a closed quotient of the half-plane and their divisors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Moebius
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Multiplicative functions on a closed surface

A group acts on the half-plane through matrices `ι γ`.  A multiplicative function is a meromorphic
function on the half-plane that a transformation `ι γ` multiplies with a phase `F γ`.  Its divisor
determines the phases.

## Main definitions

* `FurtherTheory.Faithful.IsMultiplicative`: multiplicative functions with given divisor and phases.
* `FurtherTheory.Faithful.HasMultiplier`: the phases that belong to a divisor.
* `FurtherTheory.Faithful.orbitDivisor`: the divisor of one orbit.

## Main results

* `FurtherTheory.Faithful.IsMultiplicative.exists_eq_const`: a multiplicative function without
  poles is constant.
* `FurtherTheory.Faithful.HasMultiplier.unique`: the divisor determines the phases.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {F F' : Γ →* Circle} {D D' : ℂ → ℤ}
  {f f' : ℂ → ℂ}

/-- `f` is meromorphic on the half-plane with divisor `D`, and the transformation `ι γ` multiplies
it with the phase `F γ`. -/
structure IsMultiplicative (ι : Γ →* SL(2, ℝ)) (F : Γ →* Circle) (D : ℂ → ℤ) (f : ℂ → ℂ) :
    Prop where
  meromorphicOn : MeromorphicOn f upperHalfPlaneSet
  apply_moebius : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z,
    f (moebius (ι γ) w) = F γ * f w
  order_eq : ∀ z ∈ upperHalfPlaneSet, meromorphicOrderAt f z = D z

/-- A multiplicative function with divisor `D` has the phases `F`. -/
def HasMultiplier (ι : Γ →* SL(2, ℝ)) (D : ℂ → ℤ) (F : Γ →* Circle) : Prop :=
  ∃ f, IsMultiplicative ι F D f

open Classical in
/-- The divisor of the orbit of a point. -/
def orbitDivisor (ι : Γ →* SL(2, ℝ)) (p z : ℂ) : ℤ :=
  if ∃ γ, moebius (ι γ) p = z then 1 else 0

namespace IsMultiplicative

/-- The product of multiplicative functions. -/
theorem mul (h : IsMultiplicative ι F D f) (h' : IsMultiplicative ι F' D' f') :
    IsMultiplicative ι (F * F') (D + D') (f * f') where
  meromorphicOn := h.meromorphicOn.mul h'.meromorphicOn
  apply_moebius γ z hz := by
    filter_upwards [h.apply_moebius γ z hz, h'.apply_moebius γ z hz] with w hw hw'
    rw [Pi.mul_apply, hw, hw', MonoidHom.mul_apply, Circle.coe_mul, Pi.mul_apply]
    ring
  order_eq z hz := by
    rw [meromorphicOrderAt_mul (h.meromorphicOn z hz) (h'.meromorphicOn z hz), h.order_eq z hz,
      h'.order_eq z hz]
    rfl

/-- The inverse of a multiplicative function. -/
theorem inv (h : IsMultiplicative ι F D f) : IsMultiplicative ι F⁻¹ (-D) f⁻¹ where
  meromorphicOn := h.meromorphicOn.inv
  apply_moebius γ z hz := by
    filter_upwards [h.apply_moebius γ z hz] with w hw
    rw [Pi.inv_apply, hw, MonoidHom.inv_apply, Circle.coe_inv, Pi.inv_apply, mul_inv]
  order_eq z hz := by
    rw [meromorphicOrderAt_inv, h.order_eq z hz]
    rfl

/-- The divisor is invariant. -/
theorem divisor_moebius (h : IsMultiplicative ι F D f) (γ : Γ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : D (moebius (ι γ) z) = D z := by
  have h1 := meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) (analyticAt_moebius (ι γ) hz).1
    (analyticAt_moebius (ι γ) hz).2
  have h2 : meromorphicOrderAt (fun w => (F γ : ℂ) * f w) z = meromorphicOrderAt f z :=
    meromorphicOrderAt_mul_of_ne_zero (g := fun _ => (F γ : ℂ)) analyticAt_const
      (Circle.coe_ne_zero _)
  rw [meromorphicOrderAt_congr (show f ∘ moebius (ι γ) =ᶠ[𝓝[≠] z] fun w => (F γ : ℂ) * f w from
      h.apply_moebius γ z hz), h.order_eq _ (moebius_mem (ι γ) hz), h2, h.order_eq z hz] at h1
  exact_mod_cast h1.symm

/-- A multiplicative function moved by a transformation that normalises the group. -/
theorem comp (h : IsMultiplicative ι F D f) (a : SL(2, ℝ)) (φ : Γ →* Γ)
    (hφ : ∀ γ, a * ι γ = ι (φ γ) * a) :
    IsMultiplicative ι (F.comp φ) (D ∘ moebius a) (f ∘ moebius a) where
  meromorphicOn z hz := (h.meromorphicOn _ (moebius_mem a hz)).comp_analyticAt
    (analyticAt_moebius a hz).1
  apply_moebius γ z hz := by
    filter_upwards [(tendsto_moebius_nhdsNE a hz).eventually
      (h.apply_moebius (φ γ) _ (moebius_mem a hz)),
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw hwU
    rw [Function.comp_apply, ← moebius_mul _ _ hwU, hφ, moebius_mul _ _ hwU, hw]
    rfl
  order_eq z hz := by
    rw [meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_moebius a hz).1
      (analyticAt_moebius a hz).2, h.order_eq _ (moebius_mem a hz)]
    rfl

/-- A multiplicative function without poles is constant, and its phases are trivial. -/
theorem exists_eq_const (hι : IsProperCocompact ι) (h : IsMultiplicative ι F D f)
    (hD : ∀ z ∈ upperHalfPlaneSet, 0 ≤ D z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, f w = c := by
  set g := toMeromorphicNFOn f upperHalfPlaneSet with hg
  have hgf : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, g w = f w := fun z hz =>
    h.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have hga : ∀ z ∈ upperHalfPlaneSet, AnalyticAt ℂ g z := fun z hz =>
    ((meromorphicNFOn_toMeromorphicNFOn f upperHalfPlaneSet
      hz).meromorphicOrderAt_nonneg_iff_analyticAt).1 (by
        rw [meromorphicOrderAt_toMeromorphicNFOn h.meromorphicOn hz, h.order_eq z hz]
        exact_mod_cast hD z hz)
  have hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ‖g (moebius (ι γ) z)‖ = ‖g z‖ := fun γ z hz => by
    have h1 : ContinuousAt (fun w => ‖g (moebius (ι γ) w)‖ - ‖g w‖) z :=
      (((hga _ (moebius_mem _ hz)).continuousAt.comp
        (analyticAt_moebius (ι γ) hz).1.continuousAt).norm).sub (hga z hz).continuousAt.norm
    have h2 : ∀ᶠ w in 𝓝[≠] z, ‖g (moebius (ι γ) w)‖ - ‖g w‖ = 0 := by
      filter_upwards [(tendsto_moebius_nhdsNE (ι γ) hz).eventually (hgf _ (moebius_mem _ hz)),
        hgf z hz, h.apply_moebius γ z hz] with w h1 h2 h3
      rw [h1, h2, h3, norm_mul, Circle.norm_coe, one_mul, sub_self]
    exact sub_eq_zero.1 (tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h2.mono fun w hw => hw.symm)))
  obtain ⟨K, hK, hKU, hcov⟩ := hι.2
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨γ₀, hγ₀⟩ := hcov I hI
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn ⟨_, hγ₀⟩
    (fun z hz => (hga z (hKU hz)).continuousAt.norm.continuousWithinAt)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet
    (fun z hz => (hga z hz).differentiableAt.differentiableWithinAt) (hKU hz₀) (fun z hz => by
      obtain ⟨γ, hγ⟩ := hcov z hz
      exact (hinv γ z hz).symm.le.trans (hmax hγ))
  have hc : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, f w = g z₀ := fun z hz => by
    filter_upwards [hgf z hz, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)]
      with w hw hwU
    rw [← hw]
    exact hconst hwU
  refine ⟨g z₀, fun h0 => ?_, hc⟩
  have h1 := h.order_eq I hI
  rw [(meromorphicOrderAt_eq_top_iff).2 (by simpa [h0] using hc I hI)] at h1
  exact WithTop.top_ne_coe h1

/-- The divisor of a multiplicative function without poles is zero. -/
theorem eq_zero_of_nonneg (hι : IsProperCocompact ι) (h : IsMultiplicative ι F D f)
    (hD : ∀ z ∈ upperHalfPlaneSet, 0 ≤ D z) : F = 1 ∧ ∀ z ∈ upperHalfPlaneSet, D z = 0 := by
  obtain ⟨c, hc, hf⟩ := h.exists_eq_const hι hD
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  refine ⟨MonoidHom.ext fun γ => ?_, fun z hz => ?_⟩
  · obtain ⟨w, h1, h2, h3⟩ := (((tendsto_moebius_nhdsNE (ι γ) hI).eventually
      (hf _ (moebius_mem _ hI))).and ((hf I hI).and (h.apply_moebius γ I hI))).exists
    rw [h1, h2] at h3
    exact Circle.ext (mul_right_cancel₀ hc (by simpa using h3.symm))
  · have h1 := h.order_eq z hz
    rw [meromorphicOrderAt_congr (f₂ := fun _ => c) (hf z hz), meromorphicOrderAt_const,
      if_neg hc] at h1
    exact_mod_cast h1.symm

end IsMultiplicative

/-! ### The divisor of an orbit -/

/-- The value of the divisor of an orbit at a point of the orbit. -/
theorem orbitDivisor_of_mem {p z : ℂ} (h : ∃ γ, moebius (ι γ) p = z) : orbitDivisor ι p z = 1 :=
  if_pos h

/-- The value of the divisor of an orbit at a point of another orbit. -/
theorem orbitDivisor_of_notMem {p z : ℂ} (h : ¬∃ γ, moebius (ι γ) p = z) :
    orbitDivisor ι p z = 0 :=
  if_neg h

/-- The value of the divisor of an orbit at its point. -/
theorem orbitDivisor_self {p : ℂ} (hp : p ∈ upperHalfPlaneSet) : orbitDivisor ι p p = 1 :=
  orbitDivisor_of_mem ⟨1, by rw [map_one, moebius_one hp]⟩

/-- The divisor of an orbit has the values zero and one. -/
theorem orbitDivisor_nonneg (p z : ℂ) : 0 ≤ orbitDivisor ι p z := by
  rw [orbitDivisor]
  split_ifs <;> simp

/-- Being in one orbit is symmetric. -/
theorem exists_moebius_symm {p z : ℂ} (hp : p ∈ upperHalfPlaneSet)
    (h : ∃ γ, moebius (ι γ) p = z) : ∃ γ, moebius (ι γ) z = p := by
  obtain ⟨γ, rfl⟩ := h
  exact ⟨γ⁻¹, by rw [map_inv, moebius_inv_moebius _ hp]⟩

/-- Being in one orbit is transitive. -/
theorem exists_moebius_trans {p z w : ℂ} (hp : p ∈ upperHalfPlaneSet)
    (h : ∃ γ, moebius (ι γ) p = z) (h' : ∃ γ, moebius (ι γ) z = w) :
    ∃ γ, moebius (ι γ) p = w := by
  obtain ⟨γ, rfl⟩ := h
  obtain ⟨δ, rfl⟩ := h'
  exact ⟨δ * γ, by rw [map_mul, moebius_mul _ _ hp]⟩

/-- Points of one orbit have one divisor. -/
theorem orbitDivisor_congr {p q : ℂ} (hp : p ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet)
    (h : ∃ γ, moebius (ι γ) p = q) : orbitDivisor ι p = orbitDivisor ι q := by
  funext z
  by_cases hz : ∃ γ, moebius (ι γ) q = z
  · rw [orbitDivisor_of_mem hz, orbitDivisor_of_mem (exists_moebius_trans hp h hz)]
  · rw [orbitDivisor_of_notMem hz, orbitDivisor_of_notMem fun hz' =>
      hz (exists_moebius_trans hq (exists_moebius_symm hp h) hz')]

/-! ### Phases of divisors -/

namespace HasMultiplier

/-- The phases of a sum of divisors. -/
theorem mul (h : HasMultiplier ι D F) (h' : HasMultiplier ι D' F') :
    HasMultiplier ι (D + D') (F * F') :=
  let ⟨_, hf⟩ := h
  let ⟨_, hf'⟩ := h'
  ⟨_, hf.mul hf'⟩

/-- The phases of the opposite divisor. -/
theorem inv (h : HasMultiplier ι D F) : HasMultiplier ι (-D) F⁻¹ :=
  let ⟨_, hf⟩ := h
  ⟨_, hf.inv⟩

/-- The phases depend on the values of the divisor in the half-plane alone. -/
theorem congr (h : HasMultiplier ι D F) (hD : EqOn D D' upperHalfPlaneSet) :
    HasMultiplier ι D' F :=
  let ⟨f, hf⟩ := h
  ⟨f, hf.meromorphicOn, hf.apply_moebius, fun z hz => by rw [hf.order_eq z hz, hD hz]⟩

/-- The divisor determines the phases. -/
theorem unique (hι : IsProperCocompact ι) (h : HasMultiplier ι D F) (h' : HasMultiplier ι D F') :
    F = F' := by
  obtain ⟨f, hf⟩ := h.mul h'.inv
  exact mul_inv_eq_one.1 (hf.eq_zero_of_nonneg hι fun z _ => by simp).1

/-- A divisor with phases that is not zero has a point with positive value. -/
theorem exists_pos (hι : IsProperCocompact ι) (h : HasMultiplier ι D F) {x : ℂ}
    (hx : x ∈ upperHalfPlaneSet) (hDx : D x < 0) : ∃ p ∈ upperHalfPlaneSet, 0 < D p := by
  by_contra! hn
  obtain ⟨f, hf⟩ := h.inv
  have := (hf.eq_zero_of_nonneg hι fun z hz => by simpa using hn z hz).2 x hx
  simp only [Pi.neg_apply] at this
  omega

/-- The divisor of a multiplicative function is invariant. -/
theorem divisor_moebius (h : HasMultiplier ι D F) (γ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    D (moebius (ι γ) z) = D z :=
  let ⟨_, hf⟩ := h
  hf.divisor_moebius γ hz

end HasMultiplier

end FurtherTheory.Faithful
