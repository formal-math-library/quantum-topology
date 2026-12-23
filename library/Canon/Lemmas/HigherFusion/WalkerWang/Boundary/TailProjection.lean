/-
A projection of the von Neumann algebra of a cone that is no observable.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.SiteOperators

/-!
# The projection onto an empty tail

In the product representation the projection onto the configurations that are zero along a
sequence of sites commutes with whatever commutes with the observables of these sites, and its
commutator with the flip at each of them has norm at least one, whereas that of an observable
tends to zero.

## Main definitions

* `Quantum.Lattice.tailProjection`: the projection.

## Main results

* `Quantum.Lattice.commute_tailProjection`
* `Quantum.Lattice.exists_norm_commutator_lt`
* `Quantum.Lattice.tailSymmetry_ne`
-/

namespace Quantum.Lattice

variable {V : Type} [DecidableEq V] {d : V → ℕ}

open scoped Classical in
/-- The projection onto the configurations that are zero at all the sites `f n`. -/
noncomputable def tailProjection (f : ℕ → V) : ConfigSpace d →L[ℂ] ConfigSpace d :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨fun σ => if ∀ n, (σ.1 (f n) : ℕ) = 0 then g σ else 0,
        memℓp_gen' (C := ‖g‖ ^ (2 : ℝ)) fun s => by
          refine le_trans (Finset.sum_le_sum fun σ _ => ?_)
            (lp.sum_rpow_le_norm_rpow (p := 2) (by simp) g s)
          simp only [ENNReal.toReal_ofNat]
          split_ifs <;> simp⟩
      map_add' := fun g h => lp.ext (funext fun σ => by
        simp only [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp)
      map_smul' := fun c g => lp.ext (funext fun σ => by
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
        split_ifs <;> simp) }
    1 fun g => by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg _) fun s => ?_
      refine le_trans (Finset.sum_le_sum fun σ _ => ?_)
        (lp.sum_rpow_le_norm_rpow (p := 2) (by simp) g s)
      simp only [ENNReal.toReal_ofNat, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs <;> simp

omit [DecidableEq V] in
open scoped Classical in
/-- The values of the projection. -/
theorem tailProjection_apply (f : ℕ → V) (g : ConfigSpace d) (σ : FiniteConfig d) :
    tailProjection f g σ = if ∀ n, (σ.1 (f n) : ℕ) = 0 then g σ else 0 := rfl

omit [DecidableEq V] in
open scoped Classical in
/-- The projection keeps or kills each configuration. -/
theorem tailProjection_single (f : ℕ → V) (τ : FiniteConfig d) :
    tailProjection f (lp.single 2 τ 1) =
      (if ∀ n, (τ.1 (f n) : ℕ) = 0 then (1 : ℂ) else 0) • lp.single 2 τ (1 : ℂ) := by
  refine lp.ext (funext fun σ => ?_)
  rw [tailProjection_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply]
  by_cases h : σ = τ
  · subst h; split_ifs <;> simp
  · simp [h]

omit [DecidableEq V] in
/-- It is idempotent. -/
theorem tailProjection_mul_self (f : ℕ → V) :
    tailProjection f * tailProjection f = (tailProjection f : ConfigSpace d →L[ℂ] ConfigSpace d) :=
  ContinuousLinearMap.ext fun g => lp.ext (funext fun σ => by
    simp only [mul_apply_eq_comp, tailProjection_apply]
    split_ifs <;> rfl)

omit [DecidableEq V] in
/-- It is self-adjoint. -/
theorem star_tailProjection (f : ℕ → V) :
    star (tailProjection f : ConfigSpace d →L[ℂ] ConfigSpace d) = tailProjection f := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro g h
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun σ => ?_
  simp only [tailProjection_apply]
  split_ifs <;> simp

open scoped Classical in
/-- It commutes with whatever commutes with the observables of the sites of the sequence. -/
theorem commute_tailProjection (f : ℕ → V) {u : ConfigSpace d →L[ℂ] ConfigSpace d}
    (hu : CommutesOff (Set.range f)ᶜ u) : Commute (tailProjection f) u := by
  refine clm_ext_single fun σ τ => ?_
  simp only [mul_apply_eq_comp, tailProjection_apply, tailProjection_single, map_smul,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : u (lp.single 2 τ 1) σ = 0
  · simp [h]
  have he : ∀ n, σ.1 (f n) = τ.1 (f n) := fun n => by
    by_contra hne
    exact h (entry_eq_zero hu (by simp) hne)
  simp [he]

omit [DecidableEq V] in
/-- The reflection at the projection is unitary. -/
theorem tailSymmetry_mem_unitary (f : ℕ → V) :
    (1 - (2 : ℂ) • tailProjection f : ConfigSpace d →L[ℂ] ConfigSpace d) ∈ unitary _ := by
  have h : star (1 - (2 : ℂ) • tailProjection f : ConfigSpace d →L[ℂ] ConfigSpace d) =
      1 - (2 : ℂ) • tailProjection f := by
    simp [star_sub, star_smul, star_tailProjection]
  have h2 : (1 - (2 : ℂ) • tailProjection f : ConfigSpace d →L[ℂ] ConfigSpace d) *
      (1 - (2 : ℂ) • tailProjection f) = 1 := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      tailProjection_mul_self]
    module
  exact Unitary.mem_iff.2 ⟨by rw [h, h2], by rw [h, h2]⟩

variable (hd : ∀ x, 1 ≤ d x) (f : ℕ → V) (hf : Function.Injective f) (h2 : ∀ n, d (f n) = 2)

include hd hf in
/-- The commutator of an observable with the flips along the sequence tends to zero. -/
theorem exists_norm_commutator_lt (a : configAlgebra d) {e : ℝ} (he : 0 < e) :
    ∃ n, ‖a * flipAt (f n) (h2 n) - flipAt (f n) (h2 n) * a‖ < e := by
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 ((isQuasiLocalAlgebra_configEmbed hd).dense a)
    (e / 2) (half_pos he)
  obtain ⟨X, x, rfl⟩ := Set.mem_iUnion.1 hb
  obtain ⟨n, hn⟩ := X.finite_toSet.preimage hf.injOn |>.exists_notMem
  refine ⟨n, ?_⟩
  set F := flipAt (f n) (h2 n) with hF
  have hc : Commute (configEmbed d X x) F :=
    (isQuasiLocalAlgebra_configEmbed hd).commute_apply
      (Finset.disjoint_singleton_right.2 (by simpa using hn)) _ _
  have := nontrivial_configAlgebra hd (f 0) (h2 0)
  have hF1 : ‖F‖ = 1 := CStarRing.norm_of_mem_unitary <| Unitary.mem_iff.2 <| by
    obtain ⟨-, ha, -, -, -, -, hs, -⟩ := siteMatrix_products (f n) (h2 n)
    simp only [hF, hs, ha, and_self]
  rw [dist_eq_norm] at hab
  calc ‖a * F - F * a‖ = ‖(a - configEmbed d X x) * F - F * (a - configEmbed d X x)‖ := by
        rw [sub_mul, mul_sub, hc.eq]; abel_nf
    _ ≤ ‖a - configEmbed d X x‖ * ‖F‖ + ‖F‖ * ‖a - configEmbed d X x‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ < e := by rw [hF1]; linarith

include hd in
/-- The commutator of the reflection with each flip has norm at least two. -/
theorem two_le_norm_commutator (n : ℕ) :
    2 ≤ ‖(1 - (2 : ℂ) • tailProjection f) *
        (flipAt (f n) (h2 n) : ConfigSpace d →L[ℂ] ConfigSpace d) -
      (flipAt (f n) (h2 n) : ConfigSpace d →L[ℂ] ConfigSpace d) *
        (1 - (2 : ℂ) • tailProjection f)‖ := by
  classical
  set P : ConfigSpace d →L[ℂ] ConfigSpace d := tailProjection f with hP
  set X := (flipAt (f n) (h2 n) : ConfigSpace d →L[ℂ] ConfigSpace d) with hX
  let σ₀ : FiniteConfig d := ⟨fun y => ⟨0, hd y⟩, by simp⟩
  let σ₁ : FiniteConfig d := σ₀.update (X := {f n}) fun y => Fin.cast
    (by rw [Finset.mem_singleton.1 y.2, h2 n]) (1 : Fin 2)
  have hoff : ∀ y ≠ f n, σ₁.1 y = σ₀.1 y := fun y hy => by simp [σ₁, FiniteConfig.update, hy]
  have hne : ¬∀ k, (σ₁.1 (f k) : ℕ) = 0 := fun h => by
    simpa [σ₁, FiniteConfig.update] using h n
  have hx : X (lp.single 2 σ₀ 1) σ₁ = 1 := by
    refine (entry_siteMatrix _ _ _ _ _ hoff).trans ?_
    simp [σ₁, σ₀, FiniteConfig.update, Fin.cast]
  have e : ((1 - (2 : ℂ) • P) * X - X * (1 - (2 : ℂ) • P)) (lp.single 2 σ₀ 1) σ₁ = 2 := by
    have e' : (1 - (2 : ℂ) • P) * X - X * (1 - (2 : ℂ) • P) = (2 : ℂ) • (X * P - P * X) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    have h0 : ∀ k, (σ₀.1 (f k) : ℕ) = 0 := fun k => rfl
    rw [e']
    simp only [hP, mul_apply_eq_comp, smul_apply, sub_apply,
      tailProjection_single, if_pos h0, one_smul, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply,
      Pi.sub_apply, tailProjection_apply, if_neg hne, hx, sub_zero, smul_eq_mul, mul_one]
  have hb := (lp.norm_apply_le_norm (by simp)
      (((1 - (2 : ℂ) • P) * X - X * (1 - (2 : ℂ) • P)) (lp.single 2 σ₀ 1)) σ₁).trans
    (ContinuousLinearMap.le_opNorm _ _)
  rw [e, lp.norm_single (by simp)] at hb
  simpa using hb

include hd hf h2 in
/-- The reflection is no observable. -/
theorem tailSymmetry_ne (a : configAlgebra d) :
    (a : ConfigSpace d →L[ℂ] ConfigSpace d) ≠ 1 - (2 : ℂ) • tailProjection f := by
  intro h
  obtain ⟨n, hn⟩ := exists_norm_commutator_lt hd f hf h2 a two_pos
  have := two_le_norm_commutator hd f h2 n
  rw [← h] at this
  exact absurd hn (not_lt.2 this)

end Quantum.Lattice
