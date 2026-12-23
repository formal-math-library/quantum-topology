/-
Characters of the gauge group of the real units over the torus from additive functions.
-/
import Canon.Lemmas.ChernSimons.UnitsLoopForm
import Mathlib.NumberTheory.Real.Irrational

/-!
# Continuous and discontinuous characters of a gauge group

A gauge transformation of `T² × ℝˣ` with the multiplier `u` has, for every additive function `a` on
the reals, the character `exp (2πi a(log |u(0)|))`. It is smooth along smooth families of gauge
transformations exactly when `a` is continuous, and there are additive functions that are not.
Multiplication by any of these characters keeps the circle, composes as the gauge transformations
do and commutes with the transports of the trivial connection on the trivial line.

## Main definitions and results

* `FurtherTheorems.ChernSimonsMomentMap.additiveCharacter`: the characters.
* `FurtherTheorems.ChernSimonsMomentMap.IsAdditiveLift`: multiplication by a character.
* `FurtherTheorems.ChernSimonsMomentMap.contDiff_additiveCharacter`: smooth families.
* `FurtherTheorems.ChernSimonsMomentMap.expPath`: the multiplications by `exp t`.
* `FurtherTheorems.ChernSimonsMomentMap.continuous_of_contDiff_expPath`: the converse.
* `FurtherTheorems.ChernSimonsMomentMap.exists_addMonoidHom_not_continuous`
-/

open Bundle MulOpposite Set
open ChernSimons ChernSimons.UnitsTorus ChernSimons.UnitsGauge ChernSimons.SurfaceBundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

attribute [local instance] PrincipalBundle.rightMulAction

/-- An additive function `a` on the reals is continuous if `exp (2πi a(t))` is so at zero. -/
theorem continuous_of_continuousAt_exp {a : ℝ →+ ℝ}
    (h : ContinuousAt (fun t => Complex.exp (2 * Real.pi * Complex.I * (a t : ℂ))) 0) :
    Continuous a := by
  have hre : ∀ x : ℝ, (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))).re =
      Real.cos (2 * Real.pi * x) := fun x => by
    rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < Real.cos (2 * Real.pi * a t) := by
    have h2 := (Complex.continuous_re.continuousAt.comp h).eventually
      (lt_mem_nhds (show (0 : ℝ) < _ by simp))
    exact h2.mono fun t ht => by simpa only [Function.comp_apply, hre] using ht
  have h2 : ∀ x : ℝ, 0 < Real.cos (2 * Real.pi * x) → |x - round x| < 1 / 4 := fun x hx => by
    by_contra! hc
    have hl := abs_sub_round x
    have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |x - round x|) := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, Real.cos_abs, abs_of_pos Real.two_pi_pos,
        mul_sub, mul_comm (2 * Real.pi) (round x : ℝ), Real.cos_sub_int_mul_two_pi]
    refine hx.not_ge (hcos.trans_le (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_)) <;>
      nlinarith [Real.pi_pos]
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h1
  have h3 : ∀ t : ℝ, |t| < δ → |t / 2| < δ ∧ round (a t) = 2 * round (a (t / 2)) := fun t ht => by
    have e : a t = 2 * a (t / 2) := by
      rw [two_mul, ← map_add, add_halves]
    have ht' : |t / 2| < δ := by
      rw [abs_div, abs_two]
      linarith [abs_nonneg t]
    have i1 := abs_lt.1 (h2 _ (hb (by simpa using ht)))
    have i2 := abs_lt.1 (h2 _ (hb (by simpa using ht')))
    have i3 : |((round (a t) - 2 * round (a (t / 2)) : ℤ) : ℝ)| < 1 := by
      push_cast
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    exact ⟨ht', sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast i3))⟩
  have h4 : ∀ (k : ℕ) (t : ℝ), |t| < δ → (2 : ℤ) ^ k ∣ round (a t) := fun k => by
    induction k with
    | zero => exact fun t _ => by simp
    | succ k ih =>
      intro t ht
      rw [(h3 t ht).2, pow_succ']
      exact mul_dvd_mul_left _ (ih _ (h3 t ht).1)
  refine a.continuous_of_isBounded_nhds_zero (Metric.ball_mem_nhds 0 hδ)
    ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨1 / 4, ?_⟩)
  rintro - ⟨t, ht, rfl⟩
  have ht' : |t| < δ := by simpa using ht
  have h5 : round (a t) = 0 := by
    by_contra h0
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |round (a t)| (by norm_num : (1 : ℤ) < 2)
    exact (Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 (h4 k t ht'))).not_gt hk
  have h6 := h2 _ (hb (by simpa using ht'))
  rw [h5] at h6
  simpa using h6.le

/-- There is an additive function on the reals that is not continuous. -/
theorem exists_addMonoidHom_not_continuous : ∃ a : ℝ →+ ℝ, ¬ Continuous a := by
  obtain ⟨g, hg⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  refine ⟨(Rat.castHom ℝ).toAddMonoidHom.comp g.toAddMonoidHom, fun h => ?_⟩
  have h1 := (AddMonoidHom.toRealLinearMap _ h).map_smul (√2) 1
  have h2 : g 1 = 1 := by simpa using LinearMap.congr_fun hg 1
  exact irrational_sqrt_two ⟨g √2, by simpa [h2] using h1⟩

/-- The character `exp (2πi a(log |u(0)|))` of a gauge transformation. -/
def additiveCharacter (a : ℝ →+ ℝ) (φ : (torusUnits ℝ).Gauge) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a (Real.log (unitMultiplier φ 0 : ℝ)) : ℂ))

/-- The map of trivial lines is the multiplication by the character. -/
def IsAdditiveLift (a : ℝ →+ ℝ) (φ : (torusUnits ℝ).Gauge) (_ _ : (torusUnits ℝ).Connection)
    (Ψ : ℂ →ₗ[ℂ] ℂ) : Prop :=
  Ψ = additiveCharacter a φ • LinearMap.id

/-- The character has modulus one. -/
theorem norm_additiveCharacter (a : ℝ →+ ℝ) (φ : (torusUnits ℝ).Gauge) :
    ‖additiveCharacter a φ‖ = 1 := by
  rw [additiveCharacter, Complex.norm_exp]
  simp

/-- The characters of a product of gauge transformations multiply. -/
theorem additiveCharacter_mul (a : ℝ →+ ℝ) {φ ψ χ : (torusUnits ℝ).Gauge}
    (h : ∀ q, χ.toDiffeomorph q = φ.toDiffeomorph (ψ.toDiffeomorph q)) :
    additiveCharacter a χ = additiveCharacter a ψ * additiveCharacter a φ := by
  have e : unitMultiplier χ 0 = unitMultiplier φ 0 * unitMultiplier ψ 0 := by
    have h1 : (ψ.toDiffeomorph (unitSection 0) : (product ℝ).E) =
        op (unitMultiplier ψ 0) • (unitSection 0 : (product ℝ).E) :=
      Prod.ext (ψ.proj_apply _) (one_mul _).symm
    have h2 : (χ.toDiffeomorph (unitSection 0) : (product ℝ).E) =
        op (unitMultiplier ψ 0) • (φ.toDiffeomorph (unitSection 0) : (product ℝ).E) :=
      (h _).trans ((congrArg φ.toDiffeomorph h1).trans (φ.map_smul _ _))
    exact congrArg Prod.snd h2
  rw [additiveCharacter, additiveCharacter, additiveCharacter, ← Complex.exp_add, e, Units.val_mul,
    Real.log_mul (Units.ne_zero _) (Units.ne_zero _), map_add]
  congr 1
  push_cast
  ring

/-- Every gauge transformation has exactly one lift, which is bijective and keeps the circle. -/
theorem exists_isAdditiveLift (a : ℝ →+ ℝ) (φ : (torusUnits ℝ).Gauge)
    (A' A : (torusUnits ℝ).Connection) :
    ∃ Ψ, IsAdditiveLift a φ A' A Ψ ∧ (∀ Ψ', IsAdditiveLift a φ A' A Ψ' → Ψ' = Ψ) ∧
      Function.Bijective Ψ ∧ MapsTo Ψ (Metric.sphere 0 1) (Metric.sphere 0 1) := by
  have h1 := norm_additiveCharacter a φ
  have h0 : additiveCharacter a φ ≠ 0 := Complex.exp_ne_zero _
  refine ⟨_, rfl, fun _ h => h, ⟨fun z w e => mul_left_cancel₀ h0 e,
    fun z => ⟨_, mul_inv_cancel_left₀ h0 z⟩⟩, fun z hz => ?_⟩
  simp only [mem_sphere_zero_iff_norm, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
    norm_mul] at hz ⊢
  rw [h1, hz, one_mul]

/-- The lifts compose as the gauge transformations do. -/
theorem IsAdditiveLift.comp_eq {a : ℝ →+ ℝ} {φ ψ χ : (torusUnits ℝ).Gauge}
    (hχ : ∀ q, χ.toDiffeomorph q = φ.toDiffeomorph (ψ.toDiffeomorph q))
    {A'' A' A : (torusUnits ℝ).Connection} {Ψ Ψ' Ψ'' : ℂ →ₗ[ℂ] ℂ} (h : IsAdditiveLift a φ A' A Ψ)
    (h' : IsAdditiveLift a ψ A'' A' Ψ') (h'' : IsAdditiveLift a χ A'' A Ψ'') :
    Ψ'' = Ψ'.comp Ψ := by
  rw [h, h', h'', additiveCharacter_mul a hχ]
  exact LinearMap.ext fun z => mul_assoc _ _ _

/-- The transports of the one-form zero are the identity. -/
theorem isPhaseTransport_zero_iff {γ : ℝ → (torusUnits ℝ).Connection}
    (hγ : (torusUnits ℝ).IsSmoothFamily γ) (a b : ℝ) (T : ℂ →ₗ[ℂ] ℂ) :
    IsPhaseTransport (fun _ => 0) γ a b T ↔ T = LinearMap.id := by
  obtain ⟨d, hd, -⟩ := exists_hasVariation hγ
  constructor
  · rintro ⟨d, hd, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun t => d t 1, fun t => hd t 1, by simp⟩

/-- The lifts commute with the transports of the trivial connection. -/
theorem IsAdditiveLift.comp_transport {a : ℝ →+ ℝ} {φ : (torusUnits ℝ).Gauge}
    {γ' γ : ℝ → (torusUnits ℝ).Connection} (hγ' : (torusUnits ℝ).IsSmoothFamily γ')
    (hγ : (torusUnits ℝ).IsSmoothFamily γ) {s t : ℝ} {T T' Ψs Ψt : ℂ →ₗ[ℂ] ℂ}
    (hT : IsPhaseTransport (fun _ => 0) γ s t T) (hT' : IsPhaseTransport (fun _ => 0) γ' s t T')
    (hs : IsAdditiveLift a φ (γ' s) (γ s) Ψs) (ht : IsAdditiveLift a φ (γ' t) (γ t) Ψt) :
    Ψt.comp T = T'.comp Ψs := by
  rw [hs, ht, (isPhaseTransport_zero_iff hγ s t T).1 hT,
    (isPhaseTransport_zero_iff hγ' s t T').1 hT']
  rfl

/-- For a continuous function the character is smooth along smooth families of gauge
transformations. -/
theorem contDiff_additiveCharacter {a : ℝ →+ ℝ} (ha : Continuous a) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V → (torusUnits ℝ).Gauge}
    (hφ : ContMDiff (𝓘(ℝ, V).prod (torusUnits ℝ).IQ) (torusUnits ℝ).IQ ∞
      fun z : V × (torusUnits ℝ).bundle.E => (φ z.1).toDiffeomorph z.2) :
    ContDiff ℝ ∞ fun v => additiveCharacter a (φ v) := by
  have hs : ContMDiff 𝓘(ℝ, V) (torusUnits ℝ).IQ ∞ fun v => (φ v).toDiffeomorph (unitSection 0) :=
    hφ.comp (contMDiff_id.prodMk contMDiff_const)
  have hu : ContDiff ℝ ∞ fun v => (unitMultiplier (φ v) 0 : ℝ) :=
    (Units.contMDiff_val.comp (contMDiff_snd.comp hs)).contDiff
  have hl : ContDiff ℝ ∞ fun v => a (Real.log (unitMultiplier (φ v) 0 : ℝ)) :=
    (AddMonoidHom.toRealLinearMap a ha).contDiff.comp (hu.log fun v => Units.ne_zero _)
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hl)).cexp

/-- The multiplications by `exp t`. -/
def expPath (t : ℝ) : (torusUnits ℝ).Gauge :=
  leftMul (fun _ => Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) contMDiff_const

/-- They are a smooth family. -/
theorem contMDiff_expPath :
    ContMDiff (𝓘(ℝ, ℝ).prod (torusUnits ℝ).IQ) (torusUnits ℝ).IQ ∞
      fun z : ℝ × (torusUnits ℝ).bundle.E => (expPath z.1).toDiffeomorph z.2 := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      fun t => Units.mk0 (Real.exp t) (Real.exp_ne_zero t) :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val Real.contDiff_exp.contMDiff
  exact (contMDiff_fst.comp contMDiff_snd).prodMk
    ((h.comp contMDiff_fst).mul (contMDiff_snd.comp contMDiff_snd))

/-- The character is continuous along them only for a continuous function. -/
theorem continuous_of_contDiff_expPath {a : ℝ →+ ℝ}
    (h : ContDiff ℝ ∞ fun t => additiveCharacter a (expPath t)) : Continuous a := by
  refine continuous_of_continuousAt_exp (h.continuous.continuousAt.congr
    (Filter.Eventually.of_forall fun t => ?_))
  have h : (unitMultiplier (expPath t) 0 : ℝ) = Real.exp t := mul_one _
  show additiveCharacter a (expPath t) = _
  rw [additiveCharacter, h, Real.log_exp]

end FurtherTheorems.ChernSimonsMomentMap
