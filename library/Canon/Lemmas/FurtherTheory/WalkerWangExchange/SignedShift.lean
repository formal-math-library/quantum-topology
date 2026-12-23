/-
Signed translations of the square-summable functions of finitely supported bit strings.
-/
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Signed translations

A translation `a` and a functional `g` of the finitely supported bit strings give the operator
that takes the basis vector at `τ` to the one at `τ + a` with the sign of `g τ`. These operators
multiply as Pauli operators do. Two operators whose matrices move bits only in disjoint sets, and
which commute with translations of the other's bits with opposite signs, commute.

## Main definitions

* `FurtherTheory.WalkerWangExchange.shift`: the operator of a translation and a functional.
* `FurtherTheory.WalkerWangExchange.pairing`: the parity of the reordering of two of them.

## Main results

* `FurtherTheory.WalkerWangExchange.commute_shift_of_approx`: strong limits keep commutation.
* `FurtherTheory.WalkerWangExchange.commute_of_blocks`: locality.
-/

open scoped InnerProductSpace

namespace FurtherTheory.WalkerWangExchange

/-- Finitely supported bit strings. -/
abbrev Bits (K : Type*) : Type _ := K →₀ ZMod 2

/-- Translations paired with functionals. -/
abbrev Pauli (K : Type*) : Type _ := Bits K × (Bits K →ₗ[ZMod 2] ZMod 2)

/-- The square-summable functions of bit strings. -/
abbrev BitSpace (K : Type*) : Type _ := lp (fun _ : Bits K => ℂ) 2

/-- The sign of a parity. -/
def signOf (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

/-- A parity is zero or one. -/
theorem eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert

@[simp]
theorem signOf_zero : signOf 0 = 1 := rfl

@[simp]
theorem signOf_one : signOf 1 = -1 := rfl

/-- Signs multiply as parities add. -/
theorem signOf_add (a b : ZMod 2) : signOf (a + b) = signOf a * signOf b := by
  rcases eq_zero_or_one a with rfl | rfl <;> rcases eq_zero_or_one b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]

/-- A sign has norm one. -/
theorem norm_signOf (b : ZMod 2) : ‖signOf b‖ = 1 := by
  rcases eq_zero_or_one b with rfl | rfl <;> simp

/-- A sign is its own inverse. -/
theorem signOf_mul_self (b : ZMod 2) : signOf b * signOf b = 1 := by
  rw [← signOf_add, CharTwo.add_self_eq_zero, signOf_zero]

/-- A sign is real. -/
theorem star_signOf (b : ZMod 2) : star (signOf b) = signOf b := by
  rcases eq_zero_or_one b with rfl | rfl <;> simp

variable {K : Type*}

/-- Bit strings have exponent two. -/
theorem bits_add_self (a : Bits K) : a + a = 0 := ZModModule.add_self a

/-- Adding twice cancels. -/
theorem bits_add_cancel (σ a : Bits K) : σ + a + a = σ := by
  rw [add_assoc, bits_add_self, add_zero]

/-- The translated function with signs is square-summable, with no larger sums. -/
theorem sum_norm_shift_sq_le (P : Pauli K) (f : BitSpace K) (s : Finset (Bits K)) :
    ∑ σ ∈ s, ‖signOf (P.2 (σ + P.1)) * f (σ + P.1)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  classical
  have h2 : ∀ t : Finset (Bits K), ∑ σ ∈ t, ‖f σ‖ ^ 2 ≤ ‖f‖ ^ 2 := fun t => by
    simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by simp) f t
  simp only [norm_mul, norm_signOf, one_mul]
  rw [← Finset.sum_image (f := fun σ => ‖f σ‖ ^ 2) (g := fun σ : Bits K => σ + P.1)
    fun σ _ σ' _ h => add_right_cancel h]
  exact h2 _

/-- The signed translation: the basis vector at `τ` goes to that at `τ + a`, times the sign of
`g τ`. -/
noncomputable def shift (P : Pauli K) : BitSpace K →L[ℂ] BitSpace K :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun σ => signOf (P.2 (σ + P.1)) * f (σ + P.1), memℓp_gen' fun s => by
        simpa using sum_norm_shift_sq_le P f s⟩
      map_add' := fun f g => lp.ext (funext fun σ => mul_add _ _ _)
      map_smul' := fun c f => lp.ext (funext fun σ => mul_left_comm _ _ _) }
    1 fun f => lp.norm_le_of_forall_sum_le (by simp) (by positivity) fun s => by
      simpa using sum_norm_shift_sq_le P f s

/-- Its values. -/
theorem shift_apply (P : Pauli K) (f : BitSpace K) (σ : Bits K) :
    shift P f σ = signOf (P.2 (σ + P.1)) * f (σ + P.1) := rfl

/-- The trivial translation. -/
theorem shift_zero : shift (0 : Pauli K) = 1 :=
  ContinuousLinearMap.ext fun f => lp.ext (funext fun σ => by simp [shift_apply])

/-- Signed translations multiply up to a sign. -/
theorem shift_mul (P Q : Pauli K) : shift P * shift Q = signOf (P.2 Q.1) • shift (P + Q) := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun σ => ?_)
  change shift P (shift Q f) σ = signOf (P.2 Q.1) * shift (P + Q) f σ
  simp only [shift_apply, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, ← mul_assoc,
    ← signOf_add, add_assoc]
  congr 2
  simp only [map_add]
  linear_combination (norm := ring_nf) (-1 : ZMod 2) * CharTwo.add_self_eq_zero (P.2 Q.1)

/-- The parity of the sign in reordering two signed translations. -/
noncomputable def pairing (P Q : Pauli K) : ZMod 2 := P.2 Q.1 + Q.2 P.1

/-- The pairing is symmetric. -/
theorem pairing_comm (P Q : Pauli K) : pairing P Q = pairing Q P := add_comm _ _

/-- The pairing is additive. -/
theorem pairing_add_left (P P' Q : Pauli K) :
    pairing (P + P') Q = pairing P Q + pairing P' Q := by
  simp only [pairing, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
  abel

/-- The pairing is additive on the right. -/
theorem pairing_add_right (P Q Q' : Pauli K) :
    pairing P (Q + Q') = pairing P Q + pairing P Q' := by
  simp only [pairing_comm P, pairing_add_left]

/-- Reordering costs the sign of the pairing. -/
theorem shift_mul_comm (P Q : Pauli K) :
    shift P * shift Q = signOf (pairing P Q) • (shift Q * shift P) := by
  rw [shift_mul, shift_mul, add_comm Q P, smul_smul, pairing, signOf_add, mul_assoc,
    signOf_mul_self, mul_one]

/-- With even pairing they commute. -/
theorem commute_shift {P Q : Pauli K} (h : pairing P Q = 0) : Commute (shift P) (shift Q) := by
  rw [Commute, SemiconjBy, shift_mul_comm, h, signOf_zero, one_smul]

/-- Where the functional vanishes on the translation, an involution. -/
theorem shift_mul_self {P : Pauli K} (h : P.2 P.1 = 0) : shift P * shift P = 1 := by
  rw [shift_mul, h, signOf_zero, one_smul, show P + P = 0 from
    Prod.ext (ZModModule.add_self _) (ZModModule.add_self _), shift_zero]

section Coefficients

/-- Equality of bit strings is decided classically here. -/
noncomputable local instance bitsDecidableEq : DecidableEq (Bits K) :=
  fun _ _ => Classical.propDecidable _

open Classical

/-- The matrix element between two bit strings. -/
noncomputable def coeff (y : BitSpace K →L[ℂ] BitSpace K) (σ τ : Bits K) : ℂ :=
  y (lp.single 2 τ 1) σ

/-- A signed translation on a basis vector. -/
theorem shift_single (P : Pauli K) (τ : Bits K) :
    shift P (lp.single 2 τ 1) = signOf (P.2 τ) • lp.single 2 (τ + P.1) (1 : ℂ) := by
  refine lp.ext (funext fun σ => ?_)
  rw [shift_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  simp only [lp.single_apply, Pi.single_apply]
  by_cases h : σ = τ + P.1
  · subst h
    rw [bits_add_cancel, if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg fun e => h (by rw [← e, bits_add_cancel]), mul_zero, mul_zero]

/-- The matrix elements of a signed translation. -/
theorem coeff_shift (P : Pauli K) (σ τ : Bits K) :
    coeff (shift P) σ τ = if σ = τ + P.1 then signOf (P.2 τ) else 0 := by
  rw [coeff, shift_single, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  simp [lp.single_apply, Pi.single_apply]

/-- An operator commutes with a signed translation iff its matrix is covariant under it. -/
theorem commute_shift_iff (y : BitSpace K →L[ℂ] BitSpace K) (P : Pauli K) :
    Commute y (shift P) ↔
      ∀ σ τ, coeff y (σ + P.1) (τ + P.1) = signOf (P.2 σ + P.2 τ) * coeff y σ τ := by
  have hl : ∀ σ τ, coeff (y * shift P) σ τ = signOf (P.2 τ) * coeff y σ (τ + P.1) := fun σ τ => by
    simp only [coeff, mul_apply_eq_comp, shift_single, map_smul]
    rfl
  have hr : ∀ σ τ, coeff (shift P * y) σ τ =
      signOf (P.2 (σ + P.1)) * coeff y (σ + P.1) τ := fun σ τ => rfl
  constructor
  · intro h σ τ
    have e := congrArg (fun w => coeff w (σ + P.1) τ) h.eq
    simp only [hl, hr, bits_add_cancel] at e
    rw [add_comm (P.2 σ), signOf_add, mul_assoc, ← e, ← mul_assoc, signOf_mul_self, one_mul]
  · intro h
    refine Quantum.Lattice.clm_ext_single fun σ τ => ?_
    change coeff (y * shift P) σ τ = coeff (shift P * y) σ τ
    rw [hl, hr]
    have e := h (σ + P.1) τ
    rw [bits_add_cancel] at e
    rw [e, add_comm (P.2 (σ + P.1)), signOf_add, ← mul_assoc, ← mul_assoc, signOf_mul_self,
      one_mul]

/-- A functional and one that agrees with it on the bits of a string have the same value there. -/
theorem functional_congr {g h : Bits K →ₗ[ZMod 2] ZMod 2} {σ : Bits K}
    (he : ∀ k ∈ σ.support, g (Finsupp.single k 1) = h (Finsupp.single k 1)) : g σ = h σ := by
  rw [← σ.sum_single, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun k hk => ?_
  have h1 : σ k = 1 := (eq_zero_or_one _).resolve_left (Finsupp.mem_support_iff.1 hk)
  rw [h1]
  exact he k hk

/-- An operator that commutes with signed translations having the same translation as `L` and
functionals agreeing with that of `L` on any finitely many bits commutes with `L`. -/
theorem commute_shift_of_approx {y : BitSpace K →L[ℂ] BitSpace K} {L : Pauli K}
    (h : ∀ F : Finset K, ∃ P, Commute y (shift P) ∧ P.1 = L.1 ∧
      ∀ k ∈ F, P.2 (Finsupp.single k 1) = L.2 (Finsupp.single k 1)) :
    Commute y (shift L) := by
  refine (commute_shift_iff y L).2 fun σ τ => ?_
  obtain ⟨P, hP, h1, h2⟩ := h (σ.support ∪ τ.support)
  rw [← h1, (commute_shift_iff y P).1 hP,
    functional_congr fun k hk => h2 k (Finset.mem_union_left _ hk),
    functional_congr fun k hk => h2 k (Finset.mem_union_right _ hk)]

/-- **Locality.** Let the matrix of `y` move bits only by strings in `G`, supported in `A`, and
that of `z` by strings in `G'`, supported in a disjoint `B`. If each is covariant under
translations by the strings of the other with signs that cancel, they commute. -/
theorem commute_of_blocks {y z : BitSpace K →L[ℂ] BitSpace K} {A B : Set K} (hAB : Disjoint A B)
    {G G' : Set (Bits K)} (hG : ∀ Δ ∈ G, ↑Δ.support ⊆ A) (hG' : ∀ Δ ∈ G', ↑Δ.support ⊆ B)
    (hy : ∀ σ τ, coeff y σ τ ≠ 0 → σ + τ ∈ G) (hz : ∀ σ τ, coeff z σ τ ≠ 0 → σ + τ ∈ G')
    (h : ∀ Δ ∈ G, ∀ Δ' ∈ G', ∃ P Q, Commute y (shift P) ∧ P.1 = Δ' ∧
      Commute z (shift Q) ∧ Q.1 = Δ ∧ P.2 Δ + Q.2 Δ' = 0) :
    Commute y z := by
  refine Quantum.Lattice.clm_ext_single fun σ τ => ?_
  change coeff (y * z) σ τ = coeff (z * y) σ τ
  set D₁ : Bits K := (σ + τ).filter (· ∈ A) with hD₁
  set D₂ : Bits K := (σ + τ).filter (¬· ∈ A) with hD₂
  have hsum : D₁ + D₂ = σ + τ := Finsupp.filter_add_filter_not _ _
  have hτ : τ = σ + D₁ + D₂ := by
    rw [add_assoc, hsum, ← add_assoc, bits_add_self, zero_add]
  have huniq : ∀ {a b : Bits K}, ↑a.support ⊆ A → ↑b.support ⊆ B → a + b = σ + τ →
      a = D₁ ∧ b = D₂ := by
    intro a b ha hb hab
    constructor <;> ext q
    · by_cases hq : q ∈ A
      · have : b q = 0 := Finsupp.notMem_support_iff.1 fun h' =>
          Set.disjoint_left.1 hAB hq (hb h')
        rw [hD₁, Finsupp.filter_apply_pos (fun x => x ∈ A) (σ + τ) hq, ← hab, Finsupp.add_apply,
          this, add_zero]
      · rw [hD₁, Finsupp.filter_apply_neg (fun x => x ∈ A) (σ + τ) hq]
        exact Finsupp.notMem_support_iff.1 fun h' => hq (ha h')
    · by_cases hq : q ∈ A
      · rw [hD₂, Finsupp.filter_apply_neg (fun x => ¬x ∈ A) (σ + τ) (not_not.2 hq)]
        exact Finsupp.notMem_support_iff.1 fun h' => Set.disjoint_left.1 hAB hq (hb h')
      · have : a q = 0 := Finsupp.notMem_support_iff.1 fun h' => hq (ha h')
        rw [hD₂, Finsupp.filter_apply_pos (fun x => ¬x ∈ A) (σ + τ) hq, ← hab, Finsupp.add_apply,
          this, zero_add]
  have hprod : ∀ (u v : BitSpace K →L[ℂ] BitSpace K) (μ₀ : Bits K),
      (∀ μ, coeff u σ μ ≠ 0 → coeff v μ τ ≠ 0 → μ = μ₀) →
      coeff (u * v) σ τ = coeff u σ μ₀ * coeff v μ₀ τ := by
    intro u v μ₀ hμ
    have hh := (lp.hasSum_single (p := 2) (by simp) (v (lp.single 2 τ 1))).map
      ((lp.evalCLM (p := 2) ℂ (fun _ : Bits K => ℂ) σ).comp u) (ContinuousLinearMap.continuous _)
    refine hh.unique ((hasSum_single (f := fun ν => coeff u σ ν * coeff v ν τ) μ₀
      fun ν hν => ?_).congr_fun fun ν => ?_)
    · by_contra hne
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hne
      exact hν (hμ ν h₁ h₂)
    · simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
      rw [show lp.single (E := fun _ : Bits K => ℂ) 2 ν ((v (lp.single 2 τ 1)) ν) =
        (v (lp.single 2 τ 1)) ν • lp.single 2 ν (1 : ℂ) by rw [← lp.single_smul]; simp, map_smul,
        map_smul, smul_eq_mul, mul_comm]
      rfl
  have hsplit : ∀ μ : Bits K, σ + μ + (μ + τ) = σ + τ := fun μ => by
    rw [← add_assoc, bits_add_cancel]
  have hmu : ∀ {μ D : Bits K}, σ + μ = D → μ = σ + D := fun h' => by
    rw [← h', ← add_assoc, bits_add_self, zero_add]
  rw [hprod y z (σ + D₁) fun μ h₁ h₂ =>
      hmu (huniq (hG _ (hy _ _ h₁)) (hG' _ (hz _ _ h₂)) (hsplit μ)).1,
    hprod z y (σ + D₂) fun μ h₁ h₂ => hmu (huniq (a := μ + τ) (b := σ + μ)
      (hG _ (hy _ _ h₂)) (hG' _ (hz _ _ h₁)) (by rw [add_comm, hsplit])).2]
  have ey : σ + (σ + D₁) = D₁ := by rw [← add_assoc, bits_add_self, zero_add]
  have ez : σ + (σ + D₂) = D₂ := by rw [← add_assoc, bits_add_self, zero_add]
  have ey' : σ + D₂ + τ = D₁ := by
    rw [hτ, ← add_assoc, ← add_assoc]
    calc σ + D₂ + σ + D₁ + D₂ = (σ + σ) + (D₂ + D₂) + D₁ := by abel
      _ = D₁ := by rw [bits_add_self, bits_add_self, zero_add, zero_add]
  have ez' : σ + D₁ + τ = D₂ := by
    rw [hτ, ← add_assoc, bits_add_self, zero_add]
  by_cases hgood : D₁ ∈ G ∧ D₂ ∈ G'
  · obtain ⟨P, Q, hP, hP1, hQ, hQ1, hPQ⟩ := h D₁ hgood.1 D₂ hgood.2
    have e₁ := (commute_shift_iff y P).1 hP σ (σ + D₁)
    have e₂ := (commute_shift_iff z Q).1 hQ σ (σ + D₂)
    rw [hP1, ← hτ, map_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at e₁
    rw [hQ1, add_right_comm σ D₂ D₁, ← hτ, map_add, ← add_assoc, CharTwo.add_self_eq_zero,
      zero_add] at e₂
    rw [e₁, e₂, show P.2 D₁ = Q.2 D₂ from CharTwo.add_eq_zero.1 hPQ]
    ring
  · rcases not_and_or.1 hgood with h1 | h2
    · have a₁ : coeff y σ (σ + D₁) = 0 := not_not.1 fun hne => h1 (ey ▸ hy _ _ hne)
      have a₂ : coeff y (σ + D₂) τ = 0 := not_not.1 fun hne => h1 (ey' ▸ hy _ _ hne)
      rw [a₁, a₂, zero_mul, mul_zero]
    · have a₁ : coeff z σ (σ + D₂) = 0 := not_not.1 fun hne => h2 (ez ▸ hz _ _ hne)
      have a₂ : coeff z (σ + D₁) τ = 0 := not_not.1 fun hne => h2 (ez' ▸ hz _ _ hne)
      rw [a₁, a₂, zero_mul, mul_zero]

/-- The adjoint of a signed translation. -/
theorem star_shift (P : Pauli K) : star (shift P) = signOf (P.2 P.1) • shift P := by
  refine Quantum.Lattice.clm_ext_single fun σ τ => ?_
  have h := lp.inner_single_left (𝕜 := ℂ) (G := fun _ : Bits K => ℂ) σ (1 : ℂ)
    (star (shift P) (lp.single 2 τ 1))
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_single_right, RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one, one_mul] at h
  change star (shift P) (lp.single 2 τ 1) σ = signOf (P.2 P.1) * coeff (shift P) σ τ
  rw [ContinuousLinearMap.star_eq_adjoint, ← h,
    show shift P (lp.single 2 σ 1) τ = coeff (shift P) τ σ from rfl, coeff_shift, coeff_shift]
  by_cases hs : σ = τ + P.1
  · subst hs
    rw [if_pos (bits_add_cancel τ P.1).symm, if_pos rfl, map_add, signOf_add,
      mul_comm (signOf (P.2 τ))]
    simp only [map_mul, starRingEnd_apply, star_signOf]
  · rw [if_neg fun e => hs (by rw [e, bits_add_cancel]), if_neg hs, mul_zero, map_zero]

/-- Where the functional vanishes on the translation, self-adjoint. -/
theorem star_shift_eq {P : Pauli K} (h : P.2 P.1 = 0) : star (shift P) = shift P := by
  rw [star_shift, h, signOf_zero, one_smul]

end Coefficients

end FurtherTheory.WalkerWangExchange
