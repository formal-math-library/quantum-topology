/-
Simple points near the stable points of a fibre of the moment map of a quiver.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.FibrePoints
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.Submersion
import Canon.Lemmas.ShortProofs.QuiverReduction.FrobeniusSections
import Canon.Lemmas.ShortProofs.QuiverStability.LieSemiInvariant

/-!
# Simple points near a stable point

Multiplying the scalars `ξ v` by `t ^ θ v`, with `t` near one, moves a `θ`-stable point of a fibre
of the moment map to simple representations.

## Main results

* `FurtherProofs.QuiverAzumaya.exists_simplePoint_mem`: the simple points.
-/

noncomputable section

universe u v

open Matrix Filter Topology

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup SourceTargetQuiver ShortProofs.QuiverStability

section Scalars

/-- A character takes the value one at most once on the positive real numbers. -/
theorem subsingleton_setOf_pow_eq_one {ℓ : ℕ} (hℓ : ℓ ≠ 0) (a : ℂˣ) {m : ℤ} (hm : m ≠ 0) :
    {t : ℝ | 0 < t ∧ ((a : ℂ) * (t : ℂ) ^ m) ^ ℓ = 1}.Subsingleton := by
  have h : ∀ t : ℝ, 0 < t → ((a : ℂ) * (t : ℂ) ^ m) ^ ℓ = 1 → t ^ m = ‖(a : ℂ)‖⁻¹ := by
    intro t ht h
    have h' := congrArg norm h
    rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hℓ, norm_mul, norm_zpow,
      Complex.norm_real, Real.norm_of_nonneg ht.le] at h'
    exact eq_inv_of_mul_eq_one_right h'
  rintro t ⟨ht, h₁⟩ t' ⟨ht', h₂⟩
  exact (zpow_left_inj₀ ht.le ht'.le hm).1 ((h t ht h₁).trans (h t' ht' h₂).symm)

variable {ι : Type*} [Fintype ι] (ξ : ι → ℂˣ) (θ : ι → ℤ) (t : ℂˣ)

/-- A monomial of the moved scalars. -/
theorem prod_mul_zpow_pow (n : ι → ℕ) :
    ∏ v, (ξ v * t ^ θ v) ^ n v = (∏ v, ξ v ^ n v) * t ^ ∑ v, θ v * n v := by
  have h : ∀ s : Finset ι, ∏ v ∈ s, t ^ (θ v * n v) = t ^ ∑ v ∈ s, θ v * n v := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih => rw [Finset.prod_insert hv, Finset.sum_insert hv, ih, _root_.zpow_add]
  rw [← h, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by
    rw [mul_pow, _root_.zpow_mul, zpow_natCast]

omit [Fintype ι] in
/-- A product of powers of units, read in the complex numbers. -/
theorem prod_pow_pow (s : Finset ι) (ℓ : ℕ) (n : ι → ℕ) :
    ∏ v ∈ s, ((ξ v : ℂ) ^ ℓ) ^ n v = ((∏ v ∈ s, ξ v ^ n v : ℂˣ) : ℂ) ^ ℓ := by
  rw [Units.coe_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun v _ => by rw [Units.val_pow_eq_pow_val, pow_right_comm]

end Scalars

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- A stable point over scalars at which no other monomial is one is simple. -/
theorem isStablePoint_zero {ℓ : ℕ} {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}
    {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} (hx : FramedCoordinateRing.IsStablePoint θ x)
    (hξ : ∀ y ∈ reductionFibre ℓ ξ, x y = 0)
    (h : ∀ S : ∀ v, Finset (Fin (d v)), ∏ v, ((ξ v : ℂ) ^ ℓ) ^ (S v).card = 1 →
      ∑ v, θ v * ((S v).card : ℤ) = 0) :
    FramedCoordinateRing.IsStablePoint 0 x := by
  obtain ⟨-, hd, hdest⟩ := (isStablePoint_iff θ x).1 hx
  refine (isStablePoint_iff 0 x).2 ⟨by simp, hd, fun ⟨k, S, h₁, h₂, _, h₄⟩ =>
    hdest ⟨k, S, h₁, h₂, (h S ?_).ge, h₄⟩⟩
  exact prod_pow_card_eq_one (fun e => (factors_mul_eq_one x e).1)
    (fun e => (factors_mul_eq_one x e).2)
    (fun v => (momentProduct_coordinates x v).trans (forall_mem_fibreIdeal_iff.1 hξ v)) k S h₄

/-- Near one there is no other root of unity of given order. -/
theorem eventually_eq_one_of_pow_eq_one {N : ℕ} (hN : N ≠ 0) :
    ∀ᶠ c : ℂ in 𝓝 1, c ^ N = 1 → c = 1 := by
  have h : {c : ℂ | c ^ N = 1}.Finite :=
    (Polynomial.nthRootsFinset N (1 : ℂ)).finite_toSet.subset fun c hc =>
      Finset.mem_coe.2 ((Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hN) _).2 hc)
  have h' := nhdsNE_le_cofinite (1 : ℂ) h.compl_mem_cofinite
  exact (eventually_nhdsWithin_iff.1 h').mono fun c hc hcN => not_not.1 fun hc1 => hc hc1 hcN

/-- The scalars at a point where the moment map is scalar up to a common scalar near one. -/
theorem prod_pow_eq_one_of_smul {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} {c : ℂ} {g : Q.I₀ → ℂ}
    (h : ∀ v, c • (FramedCoordinateRing.momentMap ℂ Q d v).map x =
      g v • (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ)) : c ^ ∑ v, d v = ∏ v, g v ^ d v := by
  have h' : ∀ v, c ^ d v * ((FramedCoordinateRing.momentMap ℂ Q d v).map x).det = g v ^ d v :=
    fun v => by
      have := congrArg Matrix.det (h v)
      rwa [Matrix.det_smul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
  rw [← Finset.prod_congr rfl fun v _ => h' v, Finset.prod_mul_distrib, prod_det_momentMap,
    mul_one, Finset.prod_pow_eq_pow_sum]

/-- **Simple points near a stable point**: arbitrarily near a stable point of a fibre and its
scalars there are simple points of fibres over other scalars, with the same product. -/
theorem exists_simplePoint_mem {ℓ : ℕ} (hℓ : ℓ ≠ 0) {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}
    {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} (hx : FramedCoordinateRing.IsStablePoint θ x)
    (hξ : ∀ y ∈ reductionFibre ℓ ξ, x y = 0) {U : Set ((Q.Entry d → ℂ) × (Q.I₀ → ℂ))}
    (hU : U ∈ 𝓝 (coordinates x, fun v => (ξ v : ℂ))) :
    ∃ (x' : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) (ξ' : Q.I₀ → ℂˣ),
      (coordinates x', fun v => (ξ' v : ℂ)) ∈ U ∧ ∏ v, ξ' v ^ d v = ∏ v, ξ v ^ d v ∧
        (∀ y ∈ reductionFibre ℓ ξ', x' y = 0) ∧ FramedCoordinateRing.IsStablePoint 0 x' := by
  obtain ⟨U₁, hU₁, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨-, -, f, -, hfx, hf⟩ :=
    exists_semiInvariant_ne_zero_forall_isStablePoint (reductionFibre ℓ ξ) θ x hx
  have hE : ∀ᶠ y in 𝓝 (coordinates x), y ∈ U₁ ∧ evaluation f y ≠ 0 ∧
      ∃ x' : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, coordinates x' = y :=
    (eventually_mem_set.2 hU₁).and (((analyticAt_evaluation f x).continuousAt.eventually_ne
      (by rwa [evaluation_coordinates])).and (eventually_exists_coordinates_eq x))
  have hN : ∑ v, d v ≠ 0 := by
    obtain ⟨-, ⟨v, hv⟩, -⟩ := hx
    exact fun h => hv (Finset.sum_eq_zero_iff.1 h v (Finset.mem_univ v))
  have himg := image_mem_map (m := scaledMoment Q d)
    (prod_mem_nhds hE (eventually_eq_one_of_pow_eq_one hN))
  rw [map_nhds_scaledMoment hx] at himg
  have hcont : ∀ v, ContinuousAt (fun t : ℝ => (ξ v : ℂ) * (t : ℂ) ^ θ v) 1 := fun v =>
    continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.zpow₀ _ (Or.inl (by simp)))
  let τ : ℝ → ∀ v, Fin (d v) → Fin (d v) → ℂ := fun t v i j =>
    ((ξ v : ℂ) * (t : ℂ) ^ θ v) ^ ℓ * (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ) i j
  have hτ : ContinuousAt τ 1 := continuousAt_pi.2 fun v => continuousAt_pi.2 fun i =>
    continuousAt_pi.2 fun j => ((hcont v).pow ℓ).mul continuousAt_const
  have hfib := forall_mem_fibreIdeal_iff.1 hξ
  have hτ1 : τ 1 = scaledMoment Q d (coordinates x, 1) := by
    funext v i j
    have h := congrFun (congrFun (hfib v) i) j
    simp only [τ, scaledMoment, evaluation_coordinates, one_mul, Complex.ofReal_one,
      _root_.one_zpow, mul_one]
    exact h.symm
  have hbad : {t : ℝ | ∃ S : ∀ v, Finset (Fin (d v)), ∑ v, θ v * ((S v).card : ℤ) ≠ 0 ∧ 0 < t ∧
      (((∏ v, ξ v ^ (S v).card : ℂˣ) : ℂ) * (t : ℂ) ^ ∑ v, θ v * ((S v).card : ℤ)) ^ ℓ =
        1}.Finite := by
    rw [Set.ofPred_exists]
    refine Set.finite_iUnion fun S => ?_
    by_cases hS : ∑ v, θ v * ((S v).card : ℤ) = 0
    · simp [hS]
    · exact (subsingleton_setOf_pow_eq_one hℓ _ hS).finite.subset fun t ht => ht.2
  have hV' : ∀ᶠ t : ℝ in 𝓝 1, (fun v => (ξ v : ℂ) * (t : ℂ) ^ θ v) ∈ V :=
    (continuousAt_pi.2 hcont).eventually_mem (by simpa using hV)
  have hev := (((hτ.eventually_mem (hτ1 ▸ himg)).and hV').and
    (lt_mem_nhds one_pos)).filter_mono (nhdsWithin_le_nhds (s := {1}ᶜ))
  obtain ⟨t, ⟨⟨ht, htV⟩, ht0⟩, htb⟩ :=
    (hev.and (nhdsNE_le_cofinite (1 : ℝ) hbad.compl_mem_cofinite)).exists
  obtain ⟨⟨-, c⟩, ⟨⟨hyU, hyf, x', rfl⟩, hc⟩, hyc⟩ := ht
  let T : ℂˣ := Units.mk0 (t : ℂ) (Complex.ofReal_ne_zero.2 ht0.ne')
  have hx' : ∀ v, c • (FramedCoordinateRing.momentMap ℂ Q d v).map x' =
      ((ξ v * T ^ θ v : ℂˣ) : ℂ) ^ ℓ • (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ) := fun v => by
    ext i j
    have h := congrFun (congrFun (congrFun hyc v) i) j
    simp only [scaledMoment, evaluation_coordinates] at h
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val]
    exact h
  have hprod : ∏ v, (ξ v * T ^ θ v) ^ d v = ∏ v, ξ v ^ d v := by
    rw [prod_mul_zpow_pow, hx.1, _root_.zpow_zero, mul_one]
  have hc1 : c = 1 := hc (by
    rw [prod_pow_eq_one_of_smul hx', prod_pow_pow, hprod, ← prod_pow_pow,
      ← prod_pow_eq_one_of_smul (c := 1) fun v => (one_smul _ _).trans (hfib v), one_pow])
  have hfib' : ∀ y ∈ reductionFibre ℓ fun v => ξ v * T ^ θ v, x' y = 0 :=
    forall_mem_fibreIdeal_iff.2 fun v => by rw [← hx' v, hc1, one_smul]
  refine ⟨x', fun v => ξ v * T ^ θ v, hUV ⟨hyU, ?_⟩, hprod, hfib',
    isStablePoint_zero (hf x' (by rwa [evaluation_coordinates] at hyf)) hfib' fun S hS => ?_⟩
  · simpa [T] using htV
  · by_contra h
    refine htb ⟨S, h, ht0, ?_⟩
    rw [prod_pow_pow, prod_mul_zpow_pow] at hS
    simpa [T] using hS

end FurtherProofs.QuiverAzumaya

end
