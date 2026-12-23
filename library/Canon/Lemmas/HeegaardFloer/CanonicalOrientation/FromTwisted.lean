/-
Polynomials that kill the homology of an untwisted complex.
-/
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Quotients
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Untwisting
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination

/-!
# The homology of an untwisted complex

A complex whose homology is `ℤ[U, U⁻¹]`, with a lattice that acts by powers of `U`, is divided by
this lattice, with signs.  The polynomials in `U` that kill the homology of the quotient tell
whether there are signs, and whether the lattice acts trivially.

## Main results

* `HeegaardFloer.Untwisting.exists_kills_of_ne`: with signs `(1 + U ^ k) ^ N` kills the homology.
* `HeegaardFloer.Untwisting.exists_kills_of_pos`: if the lattice does not act trivially, a
  polynomial with constant term one kills it.
* `HeegaardFloer.Untwisting.eval_one_eq_zero`: without signs what kills the homology vanishes
  at one.
* `HeegaardFloer.Untwisting.eq_zero`: if moreover the lattice acts trivially, only zero kills it.
-/

open Finsupp
open scoped Polynomial

noncomputable section

namespace HeegaardFloer

/-- A linear map that intertwines two operators intertwines the polynomials in them. -/
theorem map_aeval_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N] {A : Module.End ℤ M}
    {B : Module.End ℤ N} (f : M →ₗ[ℤ] N) (h : ∀ x, f (A x) = B (f x)) (p : ℤ[X]) (x : M) :
    f (Polynomial.aeval A p x) = Polynomial.aeval B p (f x) := by
  induction p using Polynomial.induction_on' generalizing x with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n r =>
    have hn : ∀ y, f ((A ^ n) y) = (B ^ n) (f y) := by
      induction n with
      | zero => exact fun y => rfl
      | succ n ih =>
        intro y
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      map_smul, hn]

variable {V W : Type*} {b : ℕ} {χ : Multiplicative (Fin b → ℤ) →* ℤˣ} {κ : (Fin b → ℤ) →+ ℤ}
  {δ : Module.End ℤ (V →₀ ℤ)} {U : V → V} {d : Module.End ℤ (W →₀ ℤ)} {T : W → W}

theorem Kills.mul {a : ℤ[X]} (h : Kills d T a) (p : ℤ[X]) (hp : Commute d (lmapDomain ℤ ℤ T)) :
    Kills d T (p * a) := by
  intro x hx
  obtain ⟨y, hy⟩ := h x hx
  refine ⟨Polynomial.aeval (lmapDomain ℤ ℤ T) p y, ?_⟩
  rw [map_mul, Module.End.mul_apply, ← hy]
  exact map_aeval_apply d (fun x => LinearMap.congr_fun hp x) p y

namespace Untwisting

variable (h : Untwisting χ κ δ U d T)

include h

theorem act_neg_act (g : Fin b → ℤ) (v : V) : h.act (-g) (h.act g v) = v := by
  have := congrFun (h.act_add (-g) g) v
  rwa [neg_add_cancel, h.act_zero, id, eq_comm] at this

theorem act_injective (v : V) : Function.Injective fun g => h.act g v := by
  intro g g' e
  refine neg_injective (eq_neg_of_add_eq_zero_left (h.free (-g + g') v ?_))
  rw [h.act_add, Function.comp_apply, ← show h.act g v = h.act g' v from e, act_neg_act]

/-- An element of each orbit. -/
def base (w : W) : V := Function.surjInv h.orbit_surjective w

theorem orbit_base (w : W) : h.orbit (h.base w) = w := Function.surjInv_eq h.orbit_surjective w

theorem orbit_act (g : Fin b → ℤ) (v : V) : h.orbit (h.act g v) = h.orbit v :=
  ((h.orbit_eq _ _).2 ⟨g, rfl⟩).symm

/-- The basis as a product. -/
def equivProd : W × (Fin b → ℤ) ≃ V :=
  Equiv.ofBijective (fun p => h.act p.2 (h.base p.1)) <| by
    refine ⟨fun p q e => ?_, fun v => ?_⟩
    · have h1 : p.1 = q.1 := by
        rw [← h.orbit_base p.1, ← h.orbit_act p.2, show h.act p.2 (h.base p.1) = _ from e,
          orbit_act, orbit_base]
      refine Prod.ext h1 (h.act_injective (h.base p.1) ?_)
      simp only at e ⊢
      rw [e, h1]
    · obtain ⟨g, hg⟩ := (h.orbit_eq (h.base (h.orbit v)) v).1 (h.orbit_base _)
      exact ⟨(h.orbit v, g), hg.symm⟩

theorem equivProd_symm_fst (v : V) : (h.equivProd.symm v).1 = h.orbit v := by
  obtain ⟨p, rfl⟩ := h.equivProd.surjective v
  rw [Equiv.symm_apply_apply]
  exact (h.orbit_base p.1).symm.trans (h.orbit_act p.2 _).symm

theorem equivProd_symm_act (g : Fin b → ℤ) (v : V) :
    h.equivProd.symm (h.act g v) = ((h.equivProd.symm v).1, (h.equivProd.symm v).2 + g) := by
  obtain ⟨p, rfl⟩ := h.equivProd.surjective v
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq, add_comm]
  exact (congrFun (h.act_add g p.2) _).symm

/-- The chains as chains of a product, with signs. -/
def chains : (V →₀ ℤ) ≃ₗ[ℤ] (W × (Fin b → ℤ) →₀ ℤ) :=
  LinearEquiv.ofLinearMap
    (linearCombination ℤ fun v => single (h.equivProd.symm v) (h.sign v : ℤ))
    (linearCombination ℤ fun p => single (h.equivProd p) (h.sign (h.equivProd p) : ℤ))
    (by
      refine Finsupp.lhom_ext fun p r => ?_
      simp [mul_assoc, Int.units_coe_mul_self])
    (by
      refine Finsupp.lhom_ext fun p r => ?_
      simp [mul_assoc, Int.units_coe_mul_self])

theorem chains_single (v : V) (r : ℤ) :
    h.chains (single v r) = single (h.equivProd.symm v) (r * h.sign v) := by
  simp [chains]

/-- The projection to the chains of the quotient. -/
def proj : (V →₀ ℤ) →ₗ[ℤ] (W →₀ ℤ) :=
  lmapDomain ℤ ℤ Prod.fst ∘ₗ h.chains.toLinearMap

theorem proj_single (v : V) (r : ℤ) : h.proj (single v r) = single (h.orbit v) (r * h.sign v) := by
  rw [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, chains_single, lmapDomain_apply,
    mapDomain_single, equivProd_symm_fst]

theorem proj_surjective : Function.Surjective h.proj := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := hy
    exact ⟨a + c, map_add _ _ _⟩
  | single w r =>
    refine ⟨single (h.base w) (r * h.sign (h.base w)), ?_⟩
    rw [proj_single, orbit_base, mul_assoc, Int.units_coe_mul_self, mul_one]

theorem proj_differential (x : V →₀ ℤ) : h.proj (δ x) = d (h.proj x) := by
  suffices e : h.proj ∘ₗ δ = d ∘ₗ h.proj from LinearMap.congr_fun e x
  refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply]
  rw [proj_single, one_mul, h.differential_orbit]
  conv_lhs => rw [← Finsupp.sum_single (δ (single v 1)), Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun u _ => h.proj_single u _

theorem proj_U (x : V →₀ ℤ) : h.proj (lmapDomain ℤ ℤ U x) = lmapDomain ℤ ℤ T (h.proj x) := by
  suffices e : h.proj ∘ₗ lmapDomain ℤ ℤ U = lmapDomain ℤ ℤ T ∘ₗ h.proj from LinearMap.congr_fun e x
  refine Finsupp.lhom_ext fun v r => ?_
  simp only [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single, proj_single, h.orbit_U,
    h.sign_U]

theorem proj_act (g : Fin b → ℤ) (x : V →₀ ℤ) :
    h.proj (lmapDomain ℤ ℤ (h.act g) x) = (χ (.ofAdd g) : ℤ) • h.proj x := by
  suffices e : h.proj ∘ₗ lmapDomain ℤ ℤ (h.act g) = (χ (.ofAdd g) : ℤ) • h.proj from
    LinearMap.congr_fun e x
  refine Finsupp.lhom_ext fun v r => ?_
  simp only [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single, proj_single, h.orbit_act,
    h.sign_act, LinearMap.smul_apply, smul_single, smul_eq_mul, Units.val_mul]
  congr 1
  ring

/-- The square of the differential of the quotient is zero. -/
theorem comp_self : d ∘ₗ d = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := h.proj_surjective x
  rw [LinearMap.comp_apply, ← proj_differential, ← proj_differential,
    show δ (δ y) = 0 from LinearMap.congr_fun h.square y, map_zero, LinearMap.zero_apply]

theorem killsModulo_iff {A : Module.End ℤ (V →₀ ℤ)} {a : ℤ[X]}
    (hA : ∀ x, h.proj (A x) = Polynomial.aeval (lmapDomain ℤ ℤ T) a (h.proj x)) :
    KillsModulo (truncationKernel W b b) (h.chains.conjRingEquiv δ) (h.chains.conjRingEquiv A) ↔
      Kills d T a := by
  have hm (x : V →₀ ℤ) : h.chains x ∈ truncationKernel W b b ↔ h.proj x = 0 :=
    mem_truncationKernel_last
  have hc (A : Module.End ℤ (V →₀ ℤ)) (x) : h.chains.conjRingEquiv A (h.chains x) =
      h.chains (A x) := by simp
  refine ⟨fun hk x hx => ?_, fun hk x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := h.proj_surjective x
    obtain ⟨y, hy⟩ := hk (h.chains x) (by rw [hc, hm, proj_differential, hx])
    obtain ⟨y, rfl⟩ := h.chains.surjective y
    rw [hc, hc, ← map_sub, hm, map_sub, proj_differential, hA, sub_eq_zero] at hy
    exact ⟨_, hy.symm⟩
  · obtain ⟨x, rfl⟩ := h.chains.surjective x
    rw [hc, hm, proj_differential] at hx
    obtain ⟨y, hy⟩ := hk _ hx
    obtain ⟨y, rfl⟩ := h.proj_surjective y
    exact ⟨h.chains y, by rw [hc, hc, ← map_sub, hm, map_sub, proj_differential, hA, hy, sub_self]⟩

theorem killsModulo_bot_iff {A : Module.End ℤ (V →₀ ℤ)} :
    KillsModulo ⊥ (h.chains.conjRingEquiv δ) (h.chains.conjRingEquiv A) ↔
      ∀ x, δ x = 0 → A x ∈ LinearMap.range δ := by
  have hc (A : Module.End ℤ (V →₀ ℤ)) (x) : h.chains.conjRingEquiv A (h.chains x) =
      h.chains (A x) := by simp
  refine ⟨fun hk x hx => ?_, fun hk x hx => ?_⟩
  · obtain ⟨y, hy⟩ := hk (h.chains x) (by rw [hc, hx, map_zero]; exact zero_mem _)
    obtain ⟨y, rfl⟩ := h.chains.surjective y
    rw [hc, hc, ← map_sub, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff, sub_eq_zero] at hy
    exact ⟨y, hy.symm⟩
  · obtain ⟨x, rfl⟩ := h.chains.surjective x
    rw [hc, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hx
    obtain ⟨y, hy⟩ := hk x hx
    exact ⟨h.chains y, by rw [hc, hc, hy, sub_self]; exact zero_mem _⟩

theorem difference_eq (i : Fin b) : difference W i =
    (χ (.ofAdd (Pi.single i 1)) : ℤ) •
      h.chains.conjRingEquiv (lmapDomain ℤ ℤ (h.act (Pi.single i 1))) - 1 := by
  rw [difference]
  congr 1
  refine Finsupp.lhom_ext fun p r => ?_
  have e : h.chains.symm (single p r) = single (h.equivProd p) (r * h.sign (h.equivProd p)) := by
    rw [LinearEquiv.symm_apply_eq, chains_single, Equiv.symm_apply_apply, mul_assoc,
      Int.units_coe_mul_self, mul_one]
  rw [LinearMap.smul_apply, LinearEquiv.conjRingEquiv_apply_apply, e, lmapDomain_apply,
    lmapDomain_apply, mapDomain_single, mapDomain_single, chains_single, equivProd_symm_act,
    Equiv.symm_apply_apply, sign_act, smul_single, smul_eq_mul, Units.val_mul]
  congr 1
  linear_combination (-r * (h.sign (h.equivProd p) : ℤ) * h.sign (h.equivProd p)) *
    Int.units_coe_mul_self (χ (.ofAdd (Pi.single i 1))) -
    r * Int.units_coe_mul_self (h.sign (h.equivProd p))

theorem commute_difference {A : Module.End ℤ (V →₀ ℤ)}
    (hA : ∀ g, Commute A (lmapDomain ℤ ℤ (h.act g))) (i : Fin b) :
    Commute (h.chains.conjRingEquiv A) (difference W i) := by
  rw [h.difference_eq]
  exact (((hA _).map h.chains.conjRingEquiv).smul_right _).sub_right (Commute.one_right _)

theorem commute_differential (g : Fin b → ℤ) : Commute δ (lmapDomain ℤ ℤ (h.act g)) :=
  LinearMap.ext fun x => h.differential_act g x

theorem commute_differential_U : Commute δ (lmapDomain ℤ ℤ U) :=
  LinearMap.ext fun x => h.differential_U x

theorem commute_act (g g' : Fin b → ℤ) :
    Commute (lmapDomain ℤ ℤ (h.act g)) (lmapDomain ℤ ℤ (h.act g')) := by
  refine Finsupp.lhom_ext fun v r => ?_
  simp only [Module.End.mul_apply, lmapDomain_apply, mapDomain_single]
  rw [← Function.comp_apply (f := h.act g), ← Function.comp_apply (f := h.act g'), ← h.act_add,
    ← h.act_add, add_comm]

theorem commute_U_act (g : Fin b → ℤ) : Commute (lmapDomain ℤ ℤ U) (lmapDomain ℤ ℤ (h.act g)) := by
  refine Finsupp.lhom_ext fun v r => ?_
  simp only [Module.End.mul_apply, lmapDomain_apply, mapDomain_single]
  rw [← Function.comp_apply (f := h.act g), h.act_U, Function.comp_apply]

theorem commute_differential_T : Commute d (lmapDomain ℤ ℤ T) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := h.proj_surjective x
  rw [Module.End.mul_apply, Module.End.mul_apply, ← proj_U, ← proj_differential,
    ← proj_differential, ← proj_U]
  exact congrArg h.proj (h.differential_U x)

/-- The action of `U` on the cycles. -/
theorem value_pow (n : ℕ) {x y : LinearMap.ker δ}
    (hy : (y : V →₀ ℤ) = (lmapDomain ℤ ℤ U ^ n) (x : V →₀ ℤ)) :
    h.value y = mapDomain (· + (n : ℤ)) (h.value x) := by
  induction n generalizing y with
  | zero =>
    obtain rfl : y = x := Subtype.ext hy
    simp only [Nat.cast_zero, add_zero]
    exact mapDomain_id.symm
  | succ n ih =>
    have hz : (lmapDomain ℤ ℤ U ^ n) (x : V →₀ ℤ) ∈ LinearMap.ker δ := by
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, (h.commute_differential_U.pow_right n).eq,
        Module.End.mul_apply, LinearMap.mem_ker.1 x.2, map_zero]
    rw [h.value_U ⟨_, hz⟩ y (by rw [hy, pow_succ', Module.End.mul_apply, lmapDomain_apply]),
      ih rfl, ← mapDomain_comp]
    congr 1
    ext m
    simp [add_assoc]

/-- A power of `U` less the sign of an element of the lattice that acts so, up to a power, kills the
homology. -/
theorem kills (g : Fin b → ℤ) {k : ℕ} (hk : κ g = k) :
    Kills d T ((Polynomial.C (χ (.ofAdd g) : ℤ) - Polynomial.X ^ k) ^ 2 ^ b) := by
  let B : Module.End ℤ (V →₀ ℤ) := lmapDomain ℤ ℤ (h.act g) - lmapDomain ℤ ℤ U ^ k
  have hB (g') : Commute B (lmapDomain ℤ ℤ (h.act g')) :=
    (h.commute_act g g').sub_left ((h.commute_U_act g').pow_left k)
  have hδB : Commute δ B :=
    (h.commute_differential g).sub_right (h.commute_differential_U.pow_right k)
  have h0 : KillsModulo ⊥ (h.chains.conjRingEquiv δ) (h.chains.conjRingEquiv B) := by
    refine h.killsModulo_bot_iff.2 fun x hx => ?_
    have h1 : lmapDomain ℤ ℤ (h.act g) x ∈ LinearMap.ker δ := by
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, (h.commute_differential g).eq,
        Module.End.mul_apply, hx, map_zero]
    have h2 : (lmapDomain ℤ ℤ U ^ k) x ∈ LinearMap.ker δ := by
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, (h.commute_differential_U.pow_right k).eq,
        Module.End.mul_apply, hx, map_zero]
    refine (h.value_eq_zero (⟨_, h1⟩ - ⟨_, h2⟩)).1 ?_
    rw [map_sub, h.value_act g ⟨x, hx⟩ ⟨_, h1⟩ rfl, h.value_pow k (x := ⟨x, hx⟩) (y := ⟨_, h2⟩) rfl,
      hk, sub_self]
  have h1 := h0.pow_of_bot (fun x => ?_) (h.commute_difference h.commute_differential)
    (hδB.map _) (h.commute_difference hB) le_rfl
  · rw [← map_pow] at h1
    refine (h.killsModulo_iff fun x => ?_).1 h1
    have hUk : ∀ x, h.proj ((lmapDomain ℤ ℤ U ^ k) x) = (lmapDomain ℤ ℤ T ^ k) (h.proj x) := by
      intro x
      have := map_aeval_apply h.proj h.proj_U (Polynomial.X ^ k) x
      simpa using this
    have hBx : ∀ x, h.proj (B x) = Polynomial.aeval (lmapDomain ℤ ℤ T)
        (Polynomial.C (χ (.ofAdd g) : ℤ) - Polynomial.X ^ k) (h.proj x) := by
      intro x
      simp only [B, LinearMap.sub_apply, map_sub, proj_act, hUk, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, Module.algebraMap_end_apply]
    have := map_aeval_apply h.proj hBx (Polynomial.X ^ 2 ^ b) x
    simpa using this
  · rw [← Module.End.mul_apply, ← map_mul]
    rw [show δ * δ = 0 from h.square, map_zero, LinearMap.zero_apply]

/-- With signs, a power of `1 + U ^ k` kills the homology. -/
theorem exists_kills_of_ne {g : Fin b → ℤ} (hg : χ (.ofAdd g) = -1) :
    ∃ N : ℕ, Kills d T ((1 + Polynomial.X ^ (κ g).natAbs) ^ N) := by
  suffices key : ∀ g, χ (.ofAdd g) = -1 → ∀ k : ℕ, κ g = k →
      Kills d T ((1 + Polynomial.X ^ k) ^ 2 ^ b) by
    rcases Int.natAbs_eq (κ g) with h1 | h1
    · exact ⟨2 ^ b, key g hg _ h1⟩
    · exact ⟨2 ^ b, key (-g) (by rw [ofAdd_neg, map_inv, hg]; rfl) _ (by rw [map_neg]; omega)⟩
  intro g hg k hk
  have := (h.kills g hk).mul ((-1) ^ 2 ^ b) h.commute_differential_T
  rw [hg, ← mul_pow] at this
  convert this using 2
  simp
  ring

/-- If the lattice does not act trivially, a polynomial with constant term one kills the
homology. -/
theorem exists_kills_of_pos (hκ : κ ≠ 0) : ∃ r : ℤ[X], r.coeff 0 = 1 ∧ Kills d T r := by
  obtain ⟨g, k, hk0, hk⟩ : ∃ (g : Fin b → ℤ) (k : ℕ), k ≠ 0 ∧ κ g = k := by
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hκ
    rcases Int.natAbs_eq (κ g) with h1 | h1
    · exact ⟨g, _, Int.natAbs_ne_zero.2 hg, h1⟩
    · exact ⟨-g, _, Int.natAbs_ne_zero.2 hg, by rw [map_neg]; omega⟩
  refine ⟨_, ?_, (h.kills g hk).mul (Polynomial.C (χ (.ofAdd g) : ℤ) ^ 2 ^ b)
    h.commute_differential_T⟩
  rw [← mul_pow, Polynomial.coeff_zero_eq_eval_zero]
  simp [hk0, Int.units_coe_mul_self]

/-- Polynomials in `U` act on the cycles. -/
theorem value_aeval (p : ℤ[X]) {x y : LinearMap.ker δ}
    (hy : (y : V →₀ ℤ) = Polynomial.aeval (lmapDomain ℤ ℤ U) p (x : V →₀ ℤ)) :
    h.value y = Polynomial.aeval (lmapDomain ℤ ℤ (· + (1 : ℤ))) p (h.value x) := by
  have hU : ∀ x ∈ LinearMap.ker δ, lmapDomain ℤ ℤ U x ∈ LinearMap.ker δ := fun x hx => by
    rw [LinearMap.mem_ker]
    exact (h.differential_U x).trans (by rw [LinearMap.mem_ker.1 hx, mapDomain_zero])
  rw [← map_aeval_apply h.value (A := (lmapDomain ℤ ℤ U).restrict hU)
    (fun x => h.value_U x _ rfl)]
  congr 1
  refine Subtype.ext (hy.trans ?_)
  exact (map_aeval_apply (LinearMap.ker δ).subtype
    (A := (lmapDomain ℤ ℤ U).restrict hU) (fun x => rfl) p x).symm

omit h in
/-- What kills the quotient kills the quotient by fewer generators, up to a power. -/
theorem exists_killsModulo (h : Untwisting 1 κ δ U d T) {a : ℤ[X]} (ha : Kills d T a) {m : ℕ}
    (hm : m ≤ b) (hκ : ∀ i : Fin b, m ≤ i → κ (Pi.single i 1) = 0) :
    ∃ n : ℕ, KillsModulo (truncationKernel W b m) (h.chains.conjRingEquiv δ)
      (h.chains.conjRingEquiv (Polynomial.aeval (lmapDomain ℤ ℤ U) (a ^ n))) := by
  have hδ (p : ℤ[X]) : Commute δ (Polynomial.aeval (lmapDomain ℤ ℤ U) p) :=
    LinearMap.ext fun x => map_aeval_apply δ h.differential_U p x
  have hg (p : ℤ[X]) (g : Fin b → ℤ) : Commute (Polynomial.aeval (lmapDomain ℤ ℤ U) p)
      (lmapDomain ℤ ℤ (h.act g)) :=
    (LinearMap.ext fun x => map_aeval_apply (lmapDomain ℤ ℤ (h.act g))
      (fun x => (LinearMap.congr_fun (h.commute_U_act g) x).symm) p x : Commute _ _).symm
  obtain ⟨n, hn⟩ := KillsModulo.exists_pow (D := h.chains.conjRingEquiv δ)
    (A := h.chains.conjRingEquiv (Polynomial.aeval (lmapDomain ℤ ℤ U) a))
    (fun x => by
      rw [← Module.End.mul_apply, ← map_mul, show δ * δ = 0 from h.square, map_zero,
        LinearMap.zero_apply])
    (h.commute_difference h.commute_differential) ((hδ a).map _) (h.commute_difference (hg a))
    ((h.killsModulo_iff fun x => map_aeval_apply h.proj h.proj_U a x).2 ha) hm fun i hi => by
      have e : difference W i =
          h.chains.conjRingEquiv (lmapDomain ℤ ℤ (h.act (Pi.single i 1)) - 1) := by
        rw [h.difference_eq, map_sub, map_one, MonoidHom.one_apply, Units.val_one, one_smul]
      rw [e]
      refine h.killsModulo_bot_iff.2 fun x hx => ?_
      have h1 : lmapDomain ℤ ℤ (h.act (Pi.single i 1)) x ∈ LinearMap.ker δ := by
        rw [LinearMap.mem_ker, ← Module.End.mul_apply, (h.commute_differential _).eq,
          Module.End.mul_apply, hx, map_zero]
      refine (h.value_eq_zero (⟨_, h1⟩ - ⟨x, hx⟩)).1 ?_
      rw [map_sub, h.value_act _ ⟨x, hx⟩ ⟨_, h1⟩ rfl, hκ i hi, sub_eq_zero]
      simp only [add_zero]
      exact mapDomain_id
  exact ⟨n, by rwa [map_pow, map_pow]⟩

omit h in
/-- Without signs, and if the lattice acts trivially, only zero kills the homology. -/
theorem eq_zero (h : Untwisting 1 (0 : (Fin b → ℤ) →+ ℤ) δ U d T) {a : ℤ[X]} (ha : Kills d T a) :
    a = 0 := by
  obtain ⟨n, hn⟩ := h.exists_killsModulo ha (m := 0) (Nat.zero_le _) fun i _ => rfl
  rw [truncationKernel_zero, killsModulo_bot_iff] at hn
  obtain ⟨x, hx⟩ := h.value_surjective (single 0 1)
  obtain ⟨y, hy⟩ := hn x x.2
  have h1 : δ (δ y) = 0 := LinearMap.congr_fun h.square y
  have h2 := h.value_aeval (a ^ n) (x := x) (y := ⟨δ y, h1⟩) hy
  rw [(h.value_eq_zero _).2 ⟨y, rfl⟩, hx] at h2
  have key (p : ℤ[X]) (i : ℕ) :
      Polynomial.aeval (lmapDomain ℤ ℤ (· + (1 : ℤ))) p (single 0 1) (i : ℤ) = p.coeff i := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hp, hq,
        Polynomial.coeff_add]
    | monomial k r =>
      have hk (k : ℕ) : (lmapDomain ℤ ℤ (· + (1 : ℤ)) ^ k) (single 0 1) = single (k : ℤ) 1 := by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, lmapDomain_apply, mapDomain_single,
            Nat.cast_succ]
      rw [Polynomial.aeval_monomial, Module.End.mul_apply, hk, Module.algebraMap_end_apply,
        Finsupp.smul_apply, Polynomial.coeff_monomial]
      simp [single_apply]
  refine eq_zero_of_pow_eq_zero (n := n) ?_
  ext i
  rw [← key, ← h2]
  rfl

/-- The lattice in other coordinates. -/
def comp (θ : (Fin b → ℤ) ≃+ (Fin b → ℤ)) :
    Untwisting (χ.comp θ.toAddMonoidHom.toMultiplicative) (κ.comp θ.toAddMonoidHom) δ U d T where
  act g := h.act (θ g)
  act_zero := by rw [map_zero, h.act_zero]
  act_add g g' := by rw [map_add, h.act_add]
  free g v hv := θ.map_eq_zero_iff.1 (h.free _ v hv)
  act_U g := h.act_U _
  square := h.square
  differential_act g := h.differential_act _
  differential_U := h.differential_U
  value := h.value
  value_surjective := h.value_surjective
  value_eq_zero := h.value_eq_zero
  value_U := h.value_U
  value_act g := h.value_act _
  orbit := h.orbit
  orbit_surjective := h.orbit_surjective
  orbit_eq v v' := (h.orbit_eq v v').trans
    ⟨fun ⟨g, hg⟩ => ⟨θ.symm g, by rw [θ.apply_symm_apply, hg]⟩, fun ⟨g, hg⟩ => ⟨_, hg⟩⟩
  orbit_U := h.orbit_U
  sign := h.sign
  sign_act g := h.sign_act _
  sign_U := h.sign_U
  differential_orbit := h.differential_orbit

omit h in
/-- In suitable coordinates a functional of the lattice depends on the first one only. -/
theorem exists_addEquiv {n : ℕ} (κ : (Fin (n + 1) → ℤ) →+ ℤ) :
    ∃ θ : (Fin (n + 1) → ℤ) ≃+ (Fin (n + 1) → ℤ), ∀ i ≠ 0, κ (θ (Pi.single i 1)) = 0 := by
  let s := (Submodule.smithNormalForm (Pi.basisFun ℤ (Fin (n + 1)))
    (LinearMap.ker κ.toIntLinearMap)).2
  have hs (j) : κ (s.bM (s.f j)) = 0 := by
    have h1 : κ (s.bN j) = 0 := (s.bN j).2
    rw [s.snf, map_zsmul, smul_eq_mul] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun h2 => s.bN.ne_zero j (Subtype.ext ?_)
    rw [s.snf, h2, zero_smul]
    rfl
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i ≠ i₀, κ (s.bM i) = 0 := by
    by_cases h0 : ∃ i₀, κ (s.bM i₀) ≠ 0
    · obtain ⟨i₀, h0⟩ := h0
      refine ⟨i₀, fun i hi => ?_⟩
      have hi₀ : i₀ ∉ Set.range s.f := by
        rintro ⟨j, rfl⟩
        exact h0 (hs j)
      have h1 := s.repr_eq_zero_of_notMem_range ⟨κ (s.bM i) • s.bM i₀ - κ (s.bM i₀) • s.bM i, by
        change κ _ = 0
        rw [map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]⟩ hi₀
      rwa [map_sub, map_smul, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        Module.Basis.repr_self, Module.Basis.repr_self, single_eq_same, single_eq_of_ne hi.symm,
        smul_zero, sub_zero, smul_eq_mul, mul_one] at h1
    · exact ⟨0, fun i _ => not_not.1 fun h => h0 ⟨i, h⟩⟩
  let B := s.bM.reindex (Equiv.swap i₀ 0)
  refine ⟨B.equivFun.symm.toAddEquiv, fun i hi => ?_⟩
  have h1 : B.equivFun.symm (Pi.single i 1) = B i := by
    rw [LinearEquiv.symm_apply_eq]
    exact funext fun j => by simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  refine (congrArg κ h1).trans ?_
  rw [Module.Basis.reindex_apply]
  refine hi₀ _ fun h => hi ?_
  rw [Equiv.symm_apply_eq, Equiv.swap_apply_left] at h
  exact h

omit h in
/-- Without signs, what kills the homology vanishes at one. -/
theorem eval_one_eq_zero (h : Untwisting 1 κ δ U d T) {a : ℤ[X]} (ha : Kills d T a) :
    a.eval 1 = 0 := by
  rcases b with - | b
  · obtain rfl : κ = 0 := AddMonoidHom.ext fun g => by
      rw [Subsingleton.elim g 0, map_zero, map_zero]
    rw [h.eq_zero ha, Polynomial.eval_zero]
  obtain ⟨θ, hθ⟩ := exists_addEquiv κ
  replace h := h.comp θ
  rw [MonoidHom.one_comp] at h
  obtain ⟨n, hn⟩ := h.exists_killsModulo ha (m := 1) (by omega) fun i hi => hθ i (by
    rintro rfl
    simp at hi)
  obtain ⟨x, hx⟩ := h.value_surjective (single 0 1)
  let A := Polynomial.aeval (lmapDomain ℤ ℤ U) (a ^ n)
  have hc (A : Module.End ℤ (V →₀ ℤ)) (x) : h.chains.conjRingEquiv A (h.chains x) =
      h.chains (A x) := by simp
  obtain ⟨y, hy⟩ := hn (h.chains x) (by
    rw [hc, LinearMap.mem_ker.1 x.2, map_zero]
    exact zero_mem _)
  obtain ⟨y, rfl⟩ := h.chains.surjective y
  obtain ⟨z, hz⟩ := exists_sub_difference_mem (i := (0 : Fin (b + 1))) hy
  obtain ⟨z, rfl⟩ := h.chains.surjective z
  let S := lmapDomain ℤ ℤ (h.act (Pi.single 0 1))
  have hS (z) : difference W 0 (h.chains z) = h.chains (S z - z) := by
    rw [h.difference_eq, MonoidHom.one_apply, Units.val_one, one_smul, LinearMap.sub_apply, hc,
      Module.End.one_apply, map_sub]
  have e : A x - δ y = S z - z := by
    rw [Fin.val_zero, truncationKernel_zero, Submodule.mem_bot, hc, hc, hS, ← map_sub, ← map_sub,
      LinearEquiv.map_eq_zero_iff, sub_eq_zero] at hz
    exact hz
  have hδA (p : ℤ[X]) (x : V →₀ ℤ) : δ (Polynomial.aeval (lmapDomain ℤ ℤ U) p x) =
      Polynomial.aeval (lmapDomain ℤ ℤ U) p (δ x) := map_aeval_apply δ h.differential_U p x
  have hδS (x) : δ (S x) = S (δ x) := h.differential_act _ x
  have hδy : δ (δ y) = 0 := LinearMap.congr_fun h.square y
  have hAx : δ (A x) = 0 := by rw [hδA, LinearMap.mem_ker.1 x.2, map_zero]
  have hδz : δ z = 0 := by
    refine h.chains.map_eq_zero_iff.1 (difference_injective (i := (0 : Fin (b + 1))) ?_)
    rw [hS, ← hδS, ← map_sub, ← e, map_sub, hAx, hδy, sub_zero, map_zero]
  have hSz : δ (S z) = 0 := by rw [hδS, hδz, map_zero]
  have h1 : h.value ⟨A x, hAx⟩ = h.value ⟨δ y, hδy⟩ + (h.value ⟨S z, hSz⟩ - h.value ⟨z, hδz⟩) := by
    rw [← map_sub, ← map_add]
    congr 1
    exact Subtype.ext (sub_eq_iff_eq_add'.1 e)
  rw [(h.value_eq_zero ⟨δ y, hδy⟩).2 ⟨y, rfl⟩, zero_add, h.value_act _ ⟨z, hδz⟩ ⟨S z, hSz⟩ rfl,
    h.value_aeval (a ^ n) (x := x) rfl, hx] at h1
  let ev : (ℤ →₀ ℤ) →ₗ[ℤ] ℤ := linearCombination ℤ fun _ => 1
  have hev (k : ℤ) (v : ℤ →₀ ℤ) : ev (mapDomain (· + k) v) = ev v :=
    linearCombination_mapDomain ℤ _ v
  have key (p : ℤ[X]) (v : ℤ →₀ ℤ) :
      ev (Polynomial.aeval (lmapDomain ℤ ℤ (· + (1 : ℤ))) p v) = p.eval 1 * ev v := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, LinearMap.add_apply, map_add, hp, hq, Polynomial.eval_add, add_mul]
    | monomial k r =>
      have hk : ev ((lmapDomain ℤ ℤ (· + (1 : ℤ)) ^ k) v) = ev v := by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Module.End.mul_apply, lmapDomain_apply, hev, ih]
      rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
        hk, Polynomial.eval_monomial, one_pow, mul_one, smul_eq_mul]
  replace h1 := congrArg ev h1
  rw [map_sub, hev, sub_self, key, Polynomial.eval_pow, linearCombination_single, smul_eq_mul,
    mul_one, mul_one] at h1
  exact eq_zero_of_pow_eq_zero h1

end Untwisting

end HeegaardFloer

end
