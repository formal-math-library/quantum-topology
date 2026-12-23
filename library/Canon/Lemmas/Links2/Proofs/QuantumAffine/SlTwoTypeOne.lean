import Canon.Lemmas.Links2.Proofs.QuantumAffine.SlTwoQCharacter
import Canon.Lemmas.Links2.Proofs.QuantumLoop.TypeOne
import Canon.Lemmas.QuantumAffine.RankOne.Pairs
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Rank-one modules and modules of type 1

The proofs work with a module of the quantum loop algebra of `sl₂` as a family of operators with the
relations of the currents, such that the eigenvalues of `K` are integral powers of `q`. For spaces
of finite dimension and `q` of infinite order these families are the official modules of type 1 over
the quantum affine algebra of `sl₂`. Both conditions are needed.

## Main results

* `Published2.Links.SlTwoTypeOne.exists_action_eq_iff`: the representations that come from a family
  of operators are those of type 1.
* `Published2.Links.SlTwoTypeOne.exists_slTwoModule`: every official module of type 1 comes from
  one.
* `Published2.Links.SlTwoTypeOne.exists_not_isTypeOne_ratFunc` and
  `Published2.Links.SlTwoTypeOne.exists_not_isTypeOne_of_isOfFinOrder`: families of operators that
  are not of type 1.
-/

noncomputable section

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumAffine QuantumAffine.RankOne
open Published2.Links.SlTwoQCharacter

namespace Published2.Links.SlTwoTypeOne

variable {r : ℂˣ} {hr : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0}

/-- A module of type 1 over the quantum affine algebra of `sl₂` as a family of operators. -/
def ofTypeOne (hr : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine CartanDatum.slTwo r) V]
    [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo r) V]
    (h : IsTypeOne CartanDatum.slTwo r V) : SlTwoModule r hr V :=
  have hq : ∀ i, (qPow CartanDatum.slTwo r i : ℂ) - (qPow CartanDatum.slTwo r i : ℂ)⁻¹ ≠ 0 :=
    fun i => by rwa [qPow_slTwo]
  { raise := fun n => Algebra.lsmul ℂ ℂ V (x CartanDatum.slTwo r 1 0 n)
    lower := fun n => Algebra.lsmul ℂ ℂ V (x CartanDatum.slTwo r (-1) 0 n)
    imag := imagMode CartanDatum.slTwo r V 0
    plus := phiMode CartanDatum.slTwo r V 1 0
    minus := phiMode CartanDatum.slTwo r V (-1) 0
    relations := by simpa only [qPow_slTwo] using slTwoRelations_node h.1 hq 0
    plus_zero_mul_minus_zero := phiMode_zero_mul 1 0
    weight := fun p hp => by
      have := exists_zpow_of_maxGenEigenspace_ne_bot h (i := 0) (c := p (.inl ((), 0))) fun h => hp
        (eq_bot_iff.mpr fun _ hu => h ▸ (Submodule.mem_iInf _).mp hu (.inl ((), 0)))
      rwa [qPow_slTwo] at this }

/-- The representation by these operators is the given one. -/
theorem action_ofTypeOne {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine CartanDatum.slTwo r) V]
    [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo r) V]
    (h : IsTypeOne CartanDatum.slTwo r V) :
    action (ofTypeOne hr h) = Algebra.lsmul ℂ ℂ V := by
  refine algHom_ext fun a => ?_
  rw [action, lift_mk, FreeAlgebra.lift_ι_apply]
  rcases a with ⟨s, i, n⟩ | ⟨i, n, hn⟩ | ⟨s, i⟩ | s
  · obtain rfl := Subsingleton.elim i 0
    rcases Int.units_eq_one_or s with rfl | rfl <;> rfl
  · obtain rfl := Subsingleton.elim i 0
    exact dif_neg hn
  · obtain rfl := Subsingleton.elim i 0
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [slTwoGen, ofTypeOne, phiMode, phi_zero, k, freeK]
  · have h1 : Algebra.lsmul ℂ ℂ V (cHalf CartanDatum.slTwo r 1) = 1 := LinearMap.ext h.1
    have h2 : cHalf CartanDatum.slTwo r (-1) * cHalf CartanDatum.slTwo r 1 = 1 := by
      have := mk_eq_of_rel (C := CartanDatum.slTwo) (q := r)
        (u := freeC (I := Fin 1) (-1) * freeC 1) (v := 1) (.inl ⟨-1, by simp, rfl⟩)
      rwa [map_mul, map_one] at this
    have h3 := congrArg (Algebra.lsmul ℂ ℂ V) h2
    rw [map_mul, h1, mul_one, map_one] at h3
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [h1.symm, h3.symm]

/-- Every official module of type 1 comes from a family of operators. -/
theorem exists_slTwoModule (hr : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0) (M : TypeOneModule CartanDatum.slTwo r) :
    ∃ S : SlTwoModule r hr M, action S = Algebra.lsmul ℂ ℂ M :=
  ⟨ofTypeOne hr M.typeOne, action_ofTypeOne _⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The operators of a family are those of the generators. -/
theorem action_generators (S : SlTwoModule r hr V) :
    (∀ n, action S (x CartanDatum.slTwo r 1 0 n) = S.raise n) ∧
      (∀ n, action S (x CartanDatum.slTwo r (-1) 0 n) = S.lower n) ∧
        ∀ n, action S (h CartanDatum.slTwo r 0 n) = S.imag n := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩ <;>
    simp [action, x, h, freeX, freeH, slTwoGen]

variable [FiniteDimensional ℂ V]

/-- A family of operators makes the space a module of type 1. -/
theorem isTypeOne_mod (hq : ¬ IsOfFinOrder r) (S : SlTwoModule r hr V) :
    IsTypeOne CartanDatum.slTwo r (Mod S) := by
  refine (QuantumLoop.integralWeights_iff hq (cHalf_smul S)).1 fun p hp i => ?_
  obtain rfl := Subsingleton.elim i 0
  have hle : (loopAction CartanDatum.slTwo r (Mod S) (cHalf_smul S)
      (qPow_sub_inv_ne_zero hq)).lSpace p ≤ S.action.lSpace (p ∘ nodeIndex 0) := by
    refine le_iInf fun y => (iInf_le _ (nodeIndex 0 y)).trans_eq ?_
    congr 1
    rcases y with ⟨_, n⟩ | ⟨_, n⟩
    · exact action_phi S 1 0 n
    · exact action_phi S (-1) 0 n
  obtain ⟨z, hz⟩ := S.weight (p ∘ nodeIndex 0) (ne_bot_of_le_ne_bot hp hle)
  refine ⟨z, ?_⟩
  rw [show CartanDatum.slTwo.d 0 = 1 from rfl, Nat.cast_one, one_mul, Units.val_zpow_eq_zpow_val]
  exact hz

/-- The official module of type 1 of a family of operators. -/
def typeOneModule {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hq : ¬ IsOfFinOrder r) (S : SlTwoModule r hr V) : TypeOneModule CartanDatum.slTwo r where
  carrier := Mod S
  typeOne := isTypeOne_mod hq S

/-- **Rank-one modules are modules of type 1.** A representation of the quantum affine algebra of
`sl₂` on a space of finite dimension, for `r` of infinite order, comes from a family of operators of
the proofs exactly if it is of type 1. -/
theorem exists_action_eq_iff (hq : ¬ IsOfFinOrder r)
    (ρ : QuantumAffine CartanDatum.slTwo r →ₐ[ℂ] End ℂ V) :
    (∃ S : SlTwoModule r hr V, action S = ρ) ↔ IsTypeOne CartanDatum.slTwo r (RepModule ρ) := by
  refine ⟨fun ⟨S, hS⟩ => hS ▸ isTypeOne_mod hq S, fun h => ?_⟩
  have h' : ∃ S : SlTwoModule r hr (RepModule ρ), action S = Algebra.lsmul ℂ ℂ (RepModule ρ) :=
    ⟨ofTypeOne hr h, action_ofTypeOne h⟩
  exact h'

/-! ### Families that are not of type 1 -/

/-- The element `k` acts as the zero mode. -/
theorem action_k {r : ℂˣ} {hr : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : SlTwoModule r hr V) : action S (k CartanDatum.slTwo r 1 0) = S.plus 0 := by
  simp [action, k, freeK, slTwoGen]

/-- For a family of type 1 a linear map is zero when it kills the vectors that the zero mode
multiplies by integral powers of `r`. -/
theorem eq_zero_of_isTypeOne {r : ℂˣ} {hr : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (S : SlTwoModule r hr V)
    (hS : IsTypeOne CartanDatum.slTwo r (SlTwoQCharacter.Mod S)) (g : V →ₗ[ℂ] W)
    (h : ∀ (z : ℤ) (v : V), S.plus 0 v = ((r ^ z : ℂˣ) : ℂ) • v → g v = 0) : g = 0 := by
  have hle : ∀ y, weightSpace CartanDatum.slTwo r (SlTwoQCharacter.Mod S) y ≤
      (LinearMap.ker g : Submodule ℂ V) := fun y v hv => by
    have h0 := hv 0
    rw [qPow_slTwo, RepModule.smul_def, action_k] at h0
    exact h (y 0) v h0
  exact LinearMap.ker_eq_top.1 (top_le_iff.1 (hS.2.ge.trans (iSup_le hle)))

/-- Diagonal operators without eigenvalues have no generalised eigenvectors. -/
theorem maxGenEigenspace_pairOp {A : Type*} [Field A] [Algebra ℂ A] {a d : A}
    (ha : ∀ μ, a ≠ algebraMap ℂ A μ) (hd : ∀ μ, d ≠ algebraMap ℂ A μ) (μ : ℂ) :
    End.maxGenEigenspace (pairOp a 0 0 d) μ = ⊥ := by
  have hinj : Function.Injective (pairOp a 0 0 d - μ • (1 : End ℂ (A × A))) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : (a - algebraMap ℂ A μ) * v.1 = 0 := by
      simpa [sub_mul, Algebra.smul_def] using congrArg Prod.fst hv
    have h2 : (d - algebraMap ℂ A μ) * v.2 = 0 := by
      simpa [sub_mul, Algebra.smul_def] using congrArg Prod.snd hv
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (ha μ)))
      ((mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (hd μ)))
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hv
  rw [Module.End.pow_apply] at hk
  exact (hinj.iterate k) (hk.trans (Function.iterate_fixed (map_zero _) k).symm)

/-- The modules of rank two over a field with an element `b` that is no complex number, with `-r`
and `-r⁻¹` as values of the zero mode, are not of type 1. -/
theorem exists_not_isTypeOne {r : ℂˣ} (hr : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0) (hq : ¬ IsOfFinOrder r)
    {A : Type*} [Field A] [Algebra ℂ A] {b : Aˣ} (hb : ∀ μ, (b : A) ≠ algebraMap ℂ A μ) :
    ∃ S : SlTwoModule r hr (A × A), ¬ IsTypeOne CartanDatum.slTwo r (Mod S) := by
  let f : ℂˣ →* Aˣ := Units.map (algebraMap ℂ A).toMonoidHom
  have hf : ∀ u, ((f u : Aˣ) : A) = algebraMap ℂ A u := fun u => rfl
  have h0 : (r : ℂ) ≠ 0 := r.ne_zero
  have h1 : ((f (-r⁻¹) : Aˣ) : A) = ((r : ℂ) ^ 2)⁻¹ • ((f (-r) : Aˣ) : A) := by
    rw [hf, hf, Algebra.smul_def, ← map_mul]
    congr 1
    simp only [Units.val_neg, Units.val_inv_eq_inv_val]
    field_simp
  have h2 : ((f (-r⁻¹) : Aˣ) : A) - ((f (-r⁻¹))⁻¹ : Aˣ) =
      -(((f (-r) : Aˣ) : A) - ((f (-r))⁻¹ : Aˣ)) := by
    rw [← map_inv, ← map_inv, hf, hf, hf, hf, ← map_sub, ← map_sub, ← map_neg]
    congr 1
    simp
  have h3 : ∀ n : ℤ, ((f (-r) ^ (-(2 * n)) : Aˣ) : A) - ((f (-r⁻¹) ^ (-(2 * n)) : Aˣ) : A) =
      algebraMap ℂ A (((r : ℂ) ^ 2)⁻¹ ^ n - ((r : ℂ) ^ 2) ^ n) := fun n => by
    rw [← map_zpow, ← map_zpow, hf, hf, ← map_sub, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_neg, Even.neg_zpow (by simp),
      Even.neg_zpow (by simp), Units.val_inv_eq_inv_val, inv_zpow', neg_neg, zpow_neg, zpow_mul,
      inv_zpow]
    rfl
  have hrel := slTwoRelations_pair (b := b) hr h1 h2 h3
  have hne : ∀ z : ℤ, r ^ z ≠ -1 := fun z hz => by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [zpow_zero] at hz
      exact absurd (congrArg Units.val hz) (by norm_num)
    · exact hq (isOfFinOrder_iff_zpow_eq_one.2 ⟨z * 2, mul_ne_zero hz0 two_ne_zero, by
        rw [zpow_mul, hz]
        norm_num⟩)
  have hc : (r : ℂ)⁻¹ - r ≠ 0 := fun e => hr (by linear_combination -e)
  have hl : ((f (-r) : Aˣ) : A) - ((f (-r))⁻¹ : Aˣ) = algebraMap ℂ A ((r : ℂ)⁻¹ - r) := by
    rw [← map_inv, hf, hf, ← map_sub]
    congr 1
    simp [sub_eq_add_neg, add_comm]
  have hb' : ∀ c : ℂ, c ≠ 0 → ∀ μ, algebraMap ℂ A c * (b : A) ^ 1 ≠ algebraMap ℂ A μ :=
    fun c hc μ e => hb (c⁻¹ * μ) <| by
      rw [map_mul, ← e, pow_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  refine ⟨⟨_, _, _, _, _, hrel, (hrel.plus_minus_comm 0 0).eq.trans hrel.minus_zero_mul_plus_zero,
    fun p hp => absurd ?_ hp⟩, fun hT => ?_⟩
  · rw [lSpace_toLoopAction]
    refine eq_bot_iff.2 ((iInf_le _ (Sum.inl 1)).trans ?_)
    rw [Sum.elim_inl]
    have h4 := maxGenEigenspace_pairOp (a := ratioMode (f (-r) : A) ((f (-r))⁻¹ : Aˣ) b 1)
      (d := ratioMode (f (-r⁻¹) : A) ((f (-r⁻¹))⁻¹ : Aˣ) b 1) ?_ ?_
    · exact (h4 _).le
    · rw [ratioMode, if_neg one_ne_zero, hl]
      exact hb' _ hc
    · rw [ratioMode, if_neg one_ne_zero, h2, hl, ← map_neg]
      exact hb' _ (neg_ne_zero.2 hc)
  · refine absurd (LinearMap.congr_fun (eq_zero_of_isTypeOne _ hT LinearMap.id fun z v hv => ?_)
      ((1 : A), (0 : A))) (by simp)
    have hz (u : ℂˣ) (hu : u ≠ r ^ z) (x : A)
        (hx : ((f u : Aˣ) : A) * x = ((r ^ z : ℂˣ) : ℂ) • x) : x = 0 := by
      rw [hf, Algebra.smul_def, ← sub_eq_zero, ← sub_mul, ← map_sub] at hx
      refine (mul_eq_zero.1 hx).resolve_left fun e => hu (Units.ext ?_)
      exact sub_eq_zero.1 ((map_eq_zero _).1 e)
    have e1 : ((f (-r) : Aˣ) : A) * v.1 = ((r ^ z : ℂˣ) : ℂ) • v.1 := by
      simpa [ratioMode] using congrArg Prod.fst hv
    have e2 : ((f (-r⁻¹) : Aˣ) : A) * v.2 = ((r ^ z : ℂˣ) : ℂ) • v.2 := by
      simpa [ratioMode] using congrArg Prod.snd hv
    refine Prod.ext (hz _ (fun e => hne (z - 1) ?_) _ e1) (hz _ (fun e => hne (z + 1) ?_) _ e2)
    · rw [zpow_sub_one, ← e, neg_mul, mul_inv_cancel]
    · rw [zpow_add_one, ← e, neg_mul, inv_mul_cancel]

/-- **Finite dimension is needed.** On the pairs of rational functions there is a family of
operators that is not of type 1: its Cartan modes have no joint eigenvectors, so the condition of
the proofs on their eigenvalues is empty. -/
theorem exists_not_isTypeOne_ratFunc {r : ℂˣ} (hr : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0)
    (hq : ¬ IsOfFinOrder r) : ∃ S : SlTwoModule r hr (RatFunc ℂ × RatFunc ℂ),
      ¬ IsTypeOne CartanDatum.slTwo r (SlTwoQCharacter.Mod S) := by
  refine exists_not_isTypeOne hr hq (b := Units.mk0 RatFunc.X RatFunc.X_ne_zero) fun μ e => ?_
  have e' : algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C μ) := by
    rw [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    exact e
  exact Polynomial.X_ne_C μ (RatFunc.algebraMap_injective ℂ e')

/-- The unit `1 + ε` of the dual numbers. -/
noncomputable def onePlusEps : (DualNumber ℂ)ˣ where
  val := 1 + DualNumber.eps
  inv := 1 - DualNumber.eps
  val_inv := by
    linear_combination -(DualNumber.eps_mul_eps (R := ℂ))
  inv_val := by
    linear_combination -(DualNumber.eps_mul_eps (R := ℂ))

/-- **Infinite order is needed.** For `r` of order four there is a family of operators on a space of
finite dimension that is not of type 1: the eigenvalues of its zero mode are integral powers of `r`,
but this operator is not diagonal. -/
theorem exists_not_isTypeOne_of_isOfFinOrder :
    ∃ (r : ℂˣ) (hr : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0) (S : SlTwoModule r hr (DualNumber ℂ × DualNumber ℂ)),
      IsOfFinOrder r ∧ ¬ IsTypeOne CartanDatum.slTwo r (Mod S) := by
  let r : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hr2 : (r : ℂ) ^ 2 = -1 := Complex.I_sq
  have hr : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0 := by
    simp [r, Complex.inv_I, ← two_mul]
  have hr4 : r ^ 4 = 1 := Units.ext (by simp [r, Complex.I_pow_four])
  have h1 : ((-onePlusEps : (DualNumber ℂ)ˣ) : DualNumber ℂ) =
      ((r : ℂ) ^ 2)⁻¹ • (onePlusEps : DualNumber ℂ) := by
    rw [hr2]
    norm_num
  have h2 : ((-onePlusEps : (DualNumber ℂ)ˣ) : DualNumber ℂ) - ((-onePlusEps)⁻¹ : (DualNumber ℂ)ˣ) =
      -((onePlusEps : DualNumber ℂ) - (onePlusEps⁻¹ : (DualNumber ℂ)ˣ)) := by
    rw [inv_neg, Units.val_neg, Units.val_neg]
    ring
  have h3 : ∀ n : ℤ, ((onePlusEps ^ (-(2 * n)) : (DualNumber ℂ)ˣ) : DualNumber ℂ) -
      (((-onePlusEps) ^ (-(2 * n)) : (DualNumber ℂ)ˣ) : DualNumber ℂ) =
        algebraMap ℂ (DualNumber ℂ) (((r : ℂ) ^ 2)⁻¹ ^ n - ((r : ℂ) ^ 2) ^ n) := fun n => by
    rw [Even.neg_zpow (by simp), sub_self, hr2, inv_neg, inv_one, sub_self, map_zero]
  have hrel := slTwoRelations_pair (b := 1) hr h1 h2 h3
  have hl : ∀ (μ : ℂ) (x : DualNumber ℂ), (onePlusEps : DualNumber ℂ) * x = μ • x →
      DualNumber.eps * x = 0 ∧ (μ = 1 ∨ x = 0) := fun μ x hx => by
    have he : DualNumber.eps * x = (μ - 1) • x := by
      rw [sub_smul, one_smul, ← hx]
      simp [onePlusEps, add_mul]
    have he2 : (μ - 1) • (μ - 1) • x = 0 := by
      rw [← he, ← mul_smul_comm, ← he, ← mul_assoc, DualNumber.eps_mul_eps, zero_mul]
    rcases smul_eq_zero.1 he2 with h | h
    · exact ⟨by rw [he, h, zero_smul], .inl (sub_eq_zero.1 h)⟩
    · exact ⟨he.trans h, (smul_eq_zero.1 h).imp_left sub_eq_zero.1⟩
  refine ⟨r, hr, ⟨_, _, _, _, _, hrel,
    (hrel.plus_minus_comm 0 0).eq.trans hrel.minus_zero_mul_plus_zero, fun p hp => ?_⟩,
    isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, hr4⟩, fun hT => ?_⟩
  · rw [lSpace_toLoopAction] at hp
    have hp' := ne_bot_of_le_ne_bot hp (iInf_le _ (Sum.inl 0))
    rw [Sum.elim_inl] at hp'
    obtain ⟨w, hw⟩ := (End.HasUnifEigenvalue.lt zero_lt_one hp').exists_hasUnifEigenvector
    have hw' := hw.apply_eq_smul
    change _ = p (.inl ((), 0)) • w at hw'
    have e1 : (onePlusEps : DualNumber ℂ) * w.1 = p (.inl ((), 0)) • w.1 := by
      simpa [ratioMode] using congrArg Prod.fst hw'
    have e2 : (onePlusEps : DualNumber ℂ) * w.2 = -p (.inl ((), 0)) • w.2 := by
      simpa [ratioMode, neg_eq_iff_eq_neg] using congrArg Prod.snd hw'
    have hw2 : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
      by_contra! h
      exact hw.2 (Prod.ext h.1 h.2)
    rcases hw2 with h | h
    · exact ⟨0, by rw [zpow_zero, (hl _ _ e1).2.resolve_right h]⟩
    · refine ⟨2, ?_⟩
      rw [zpow_ofNat, hr2, ← (hl _ _ e2).2.resolve_right h, neg_neg]
  · have h0 := LinearMap.congr_fun (eq_zero_of_isTypeOne _ hT (LinearMap.mulLeft ℂ DualNumber.eps ∘ₗ
      LinearMap.fst ℂ (DualNumber ℂ) (DualNumber ℂ)) fun z v hv => ?_)
      ((1 : DualNumber ℂ), (0 : DualNumber ℂ))
    · simpa using congrArg TrivSqZeroExt.snd h0
    · refine (hl ((r ^ z : ℂˣ) : ℂ) _ ?_).1
      simpa [ratioMode] using congrArg Prod.fst hv

end Published2.Links.SlTwoTypeOne
