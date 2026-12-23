/-
The simple module of a product of ℓ-weights inside a tensor product.
-/
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.QChar.TensorWeight
import Canon.Lemmas.GarsideBaxter.QChar.Triangular

/-!
# Bounds by tensor products of highest modules

In a tensor product of modules of highest ℓ-weights `Ψ₁` and `Ψ₂` the product of the highest
vectors is killed by the `e_i` and has ℓ-weight `Ψ₁Ψ₂`, so that `L(Ψ₁Ψ₂)` is a quotient of the
submodule it generates.  This bounds the weight spaces and the q-character of `L(Ψ₁Ψ₂)`.

## Main statements

* `GarsideBaxter.Prefundamental.exists_surjective_of_isTensorProduct`.
* `GarsideBaxter.Prefundamental.finrank_weightSpace_le_sum`.
* `GarsideBaxter.Prefundamental.qCharacter_le_of_isTensorProduct`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO IsSimpleOfLWeight)
open GarsideBaxter.Borel (rootWeight Below exists_highestVector below_of_weightSpace_ne_bot
  phiPlus xPlus_zero_apply)
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

/-- The dimension of a finite sum of finite-dimensional subspaces is at most the sum of theirs. -/
theorem finrank_finset_sup_le {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : Finset ι) (P : ι → Submodule K V) [∀ i, FiniteDimensional K (P i)] :
    finrank K ↥(s.sup P) ≤ ∑ i ∈ s, finrank K (P i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
variable {L₁ L₂ T M : ModuleCat.{0} (borel C q)} {Ψ₁ Ψ₂ : I → PowerSeries ℂ}
  (hT : QuantumAffine.Borel.IsTensorProduct C q ![L₁, L₂] T)
  (h₁ : IsSimpleOfLWeight C q L₁ Ψ₁) (h₂ : IsSimpleOfLWeight C q L₂ Ψ₂)
include hC hind hq hT h₁ h₂

/-- **The product of the highest vectors** is a highest vector of the product ℓ-weight. -/
theorem exists_highest_of_isTensorProduct : ∃ v : T, v ≠ 0 ∧
    (∀ i, QuantumAffine.Borel.e C q i • v = 0) ∧
    ∀ i (m : ℕ), ∃ h : toLoop C q (phi C q 1 i m) ∈ borel C q,
      (⟨_, h⟩ : borel C q) • v = PowerSeries.coeff m ((Ψ₁ * Ψ₂) i) • v := by
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight h₁
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight h₂
  obtain ⟨ω₁, v₁, hv₁, -, -, hω₁, hx₁, hφ₁, htop₁⟩ := exists_highestVector hC hind hq h₁.2
  obtain ⟨ω₂, v₂, hv₂, -, -, hω₂, hx₂, hφ₂, htop₂⟩ := exists_highestVector hC hind hq h₂.2
  obtain ⟨φ, ρ, hρ, hk, he, he0⟩ := QChar.exists_tensorAction hT
  refine ⟨φ (v₂ ⊗ₜ v₁), φ.map_ne_zero_iff.2 fun h => ?_, fun i => ?_, fun i m => ?_⟩
  · obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hv₂
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℂ hv₁
    have h0 := congrArg (TensorProduct.lid ℂ ℂ ∘ TensorProduct.map f g) h
    exact mul_ne_zero hf hg (by simpa using h0)
  · have hz₁ := hx₁ i 0
    have hz₂ := hx₂ i 0
    rw [Nat.cast_zero, xPlus_zero_apply] at hz₁ hz₂
    rw [← hρ, he, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      Algebra.lsmul_apply, Algebra.lsmul_apply, Algebra.lsmul_apply, hz₁, hz₂, zero_tmul,
      tmul_zero, add_zero, map_zero]
  · have hm := GarsideBaxter.Borel.phi_mem_borel hC hind hq i (m : ℤ)
    refine ⟨hm, ?_⟩
    obtain ⟨H, hH⟩ := QChar.exists_weightHeight (C := C) (q := q) hC hq
    have hrange : v₂ ⊗ₜ[ℂ] v₁ ∈ LinearMap.range (TensorProduct.map
        (QuantumAffine.Borel.weightSpace C q L₂ ω₂).subtype (LinearMap.id : L₁ →ₗ[ℂ] L₁)) :=
      ⟨(⟨v₂, hω₂⟩ : QuantumAffine.Borel.weightSpace C q L₂ ω₂) ⊗ₜ v₁, rfl⟩
    have key := QChar.exists_triangular_phi hC hind hq hH ρ hk he he0 i m hm ω₂ hrange
    have hbot : (⨆ b ∈ {b : I → ℂˣ | H ω₂ < H b}, LinearMap.range (TensorProduct.map
        (QuantumAffine.Borel.weightSpace C q L₂ b).subtype (LinearMap.id : L₁ →ₗ[ℂ] L₁))) = ⊥ := by
      refine le_antisymm (iSup₂_le fun b hb => ?_) bot_le
      have h0 : QuantumAffine.Borel.weightSpace C q L₂ b = ⊥ := by
        by_contra hne
        obtain ⟨n, hn⟩ := below_of_weightSpace_ne_bot hω₂ htop₂ hne
        refine (not_lt.2 ?_) (show H ω₂ < H b from hb)
        rw [hn, hH]
        exact le_add_of_nonneg_right (by positivity)
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | tmul x y =>
        have hx : (x : L₂) = 0 := (Submodule.eq_bot_iff _).1 h0 x x.2
        simp [hx]
    rw [hbot, Submodule.mem_bot, sub_eq_zero] at key
    rw [← hρ, key, Pi.mul_apply, mul_comm, PowerSeries.coeff_mul, Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [TensorProduct.map_tmul, hφ₂, hφ₁, TensorProduct.smul_tmul_smul, map_smul]

variable (hM : IsSimpleOfLWeight C q M (Ψ₁ * Ψ₂))
include hM

/-- **`L(Ψ₁Ψ₂)` is a subquotient of the tensor product.** -/
theorem exists_surjective_of_isTensorProduct :
    ∃ (N : Submodule (borel C q) T) (f : N →ₗ[borel C q] M), Function.Surjective f := by
  obtain ⟨v, hv0, hve, hvφ⟩ := exists_highest_of_isTensorProduct hC hind hq hT h₁ h₂
  set N := Submodule.span (borel C q) {v}
  set w : N := ⟨v, Submodule.mem_span_singleton_self v⟩
  have hgen : ∀ y : N, ∃ b : borel C q, b • w = y := fun y => by
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 y.2
    exact ⟨b, Subtype.ext hb⟩
  have : Module.Finite (borel C q) N :=
    Module.Finite.iff_fg.2 (Submodule.fg_span_singleton v)
  obtain ⟨K, hK, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule (borel C q) N)).resolve_left
    fun h => hv0 (congrArg Subtype.val ((Submodule.eq_bot_iff _).1 h.symm w Submodule.mem_top))
  have hw : K.mkQ w ≠ 0 := fun h => hK.1 (eq_top_iff.2 fun y _ => by
    obtain ⟨b, rfl⟩ := hgen y
    exact K.smul_mem b ((Submodule.Quotient.mk_eq_zero K).1 h))
  have hQ : IsSimpleOfLWeight C q (↥N ⧸ K) (Ψ₁ * Ψ₂) := by
    refine ⟨isSimpleModule_iff_isCoatom.2 hK, GarsideBaxter.Borel.isHighestLWeight_of_generator
      hw (eq_top_iff.2 fun y _ => ?_) (fun i => ?_) fun i m => ?_⟩
    · obtain ⟨y, rfl⟩ := K.mkQ_surjective y
      obtain ⟨b, rfl⟩ := hgen y
      rw [map_smul]
      exact Submodule.smul_mem _ b (Submodule.mem_span_singleton_self _)
    · rw [← map_smul, show QuantumAffine.Borel.e C q i • w = 0 from Subtype.ext (hve i), map_zero]
    · obtain ⟨hm, hval⟩ := hvφ i m
      refine ⟨hm, ?_⟩
      rw [← map_smul, show (⟨_, hm⟩ : borel C q) • w =
        PowerSeries.coeff m ((Ψ₁ * Ψ₂) i) • w from Subtype.ext hval]
      rfl
  obtain ⟨e⟩ := GarsideBaxter.Borel.IsSimpleOfLWeight.nonempty_equiv hC hind hq hQ hM
  exact ⟨N, e.toLinearMap ∘ₗ K.mkQ, e.surjective.comp K.mkQ_surjective⟩

variable (hO₁ : IsCategoryO C q L₁) (hO₂ : IsCategoryO C q L₂)
include hO₁ hO₂

/-- The weight spaces of `L(Ψ₁Ψ₂)` are at most as large as those of the tensor product. -/
theorem finrank_weightSpace_le (ν : I → ℂˣ) :
    finrank ℂ (QuantumAffine.Borel.weightSpace C q M ν) ≤
      finrank ℂ (QuantumAffine.Borel.weightSpace C q T ν) := by
  obtain ⟨N, f, hf⟩ := exists_surjective_of_isTensorProduct hC hind hq hT h₁ h₂ hM
  have hOT := QChar.isCategoryO_tensorProduct hC hq hO₁ hO₂ hT
  have hON := QChar.isCategoryO_of_injective hOT N.injective_subtype
  have := hON.2.1 ν
  have := hOT.2.1 ν
  rw [← QChar.map_weightSpace_of_surjective hON.1 hf ν]
  refine (Submodule.finrank_map_le _ _).trans ?_
  rw [(Submodule.equivMapOfInjective (N.subtype.restrictScalars ℂ)
      N.injective_subtype _).finrank_eq,
    QChar.map_weightSpace_of_injective N.injective_subtype]
  exact Submodule.finrank_mono inf_le_left

/-- **The weight spaces of `L(Ψ₁Ψ₂)` are bounded by those of the two factors.** -/
theorem finrank_weightSpace_le_sum {ω₁ ω₂ : I → ℂˣ}
    (hω₁ : ∀ i, PowerSeries.constantCoeff (Ψ₁ i) = (ω₁ i : ℂ))
    (hω₂ : ∀ i, PowerSeries.constantCoeff (Ψ₂ i) = (ω₂ i : ℂ)) (n : I → ℕ) :
    finrank ℂ (QuantumAffine.Borel.weightSpace C q M
        (ω₁ * ω₂ * rootWeight C q (-fun j => (n j : ℤ)))) ≤
      ∑ m ∈ Finset.Iic n,
        finrank ℂ (QuantumAffine.Borel.weightSpace C q L₁
            (ω₁ * rootWeight C q (-fun j => (m j : ℤ)))) *
          finrank ℂ (QuantumAffine.Borel.weightSpace C q L₂
            (ω₂ * rootWeight C q (-fun j => ((n j - m j : ℕ) : ℤ)))) := by
  refine (finrank_weightSpace_le hC hind hq hT h₁ h₂ hM hO₁ hO₂ _).trans ?_
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight h₁
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight h₂
  obtain ⟨ω₁', v₁, -, -, hω₁', hv₁, -, -, htop₁⟩ := exists_highestVector hC hind hq h₁.2
  obtain rfl : ω₁' = ω₁ := funext fun i => Units.ext ((hω₁' i).trans (hω₁ i))
  obtain ⟨ω₂', v₂, -, -, hω₂', hv₂, -, -, htop₂⟩ := exists_highestVector hC hind hq h₂.2
  obtain rfl : ω₂' = ω₂ := funext fun i => Units.ext ((hω₂' i).trans (hω₂ i))
  obtain ⟨φ, ρ, hρ, hk, -⟩ := QChar.exists_tensorAction hT
  obtain ⟨-, hsup⟩ := QChar.weightSpace_eq_iSup_of_isTensorProduct (φ := φ)
    (fun i n m => by rw [← hρ, hk, TensorProduct.map_tmul]; rfl) hO₁.1 hO₂.1
  set A := fun m : I → ℕ => QuantumAffine.Borel.weightSpace C q L₁
    (ω₁' * rootWeight C q (-fun j => (m j : ℤ)))
  set B := fun m : I → ℕ => QuantumAffine.Borel.weightSpace C q L₂
    (ω₂' * rootWeight C q (-fun j => ((n j - m j : ℕ) : ℤ)))
  set P := fun m : I → ℕ => (LinearMap.range (mapIncl (B m) (A m))).map (φ : _ →ₗ[ℂ] T)
  have : ∀ m, FiniteDimensional ℂ (P m) := fun m => by
    have := hO₁.2.1 (ω₁' * rootWeight C q (-fun j => (m j : ℤ)))
    have := hO₂.2.1 (ω₂' * rootWeight C q (-fun j => ((n j - m j : ℕ) : ℤ)))
    have := Module.Finite.range (mapIncl (B m) (A m))
    exact Module.Finite.map _ _
  have hle : QuantumAffine.Borel.weightSpace C q T
      (ω₁' * ω₂' * rootWeight C q (-fun j => (n j : ℤ))) ≤ (Finset.Iic n).sup P := by
    rw [hsup]
    refine iSup₂_le fun p hp => ?_
    by_cases h2 : QuantumAffine.Borel.weightSpace C q L₂ p.1 = ⊥
    · rw [QChar.range_mapIncl_eq_bot (Or.inl h2), Submodule.map_bot]
      exact bot_le
    by_cases h1 : QuantumAffine.Borel.weightSpace C q L₁ p.2 = ⊥
    · rw [QChar.range_mapIncl_eq_bot (Or.inr h1), Submodule.map_bot]
      exact bot_le
    obtain ⟨k, hk⟩ := below_of_weightSpace_ne_bot hv₂ htop₂ h2
    obtain ⟨m, hm⟩ := below_of_weightSpace_ne_bot hv₁ htop₁ h1
    have hp2 : p.2 = ω₁' * rootWeight C q (-fun j => (m j : ℤ)) := by
      rw [hm, GarsideBaxter.Borel.rootWeight_neg, mul_inv_cancel_right]
    have hp1 : p.1 = ω₂' * rootWeight C q (-fun j => (k j : ℤ)) := by
      rw [hk, GarsideBaxter.Borel.rootWeight_neg, mul_inv_cancel_right]
    have hsum : -(fun j => (m j : ℤ)) + -(fun j => (k j : ℤ)) = -fun j => (n j : ℤ) := by
      refine GarsideBaxter.Borel.rootWeight_injective (C := C) (q := q) hC hq ?_
      rw [hp1, hp2, mul_mul_mul_comm, mul_comm ω₂', ← GarsideBaxter.Borel.rootWeight_add,
        mul_right_inj, add_comm] at hp
      exact hp
    have hadd : ∀ j, m j + k j = n j := fun j => by
      have := congrFun hsum j
      simp only [Pi.add_apply, Pi.neg_apply] at this
      omega
    have hk' : k = fun j => n j - m j := funext fun j => by have := hadd j; omega
    rw [show p = (p.1, p.2) from rfl, hp1, hp2, hk']
    exact Finset.le_sup (f := P) (Finset.mem_Iic.2 fun j => Nat.le.intro (hadd j))
  refine ((Submodule.finrank_mono hle).trans (finrank_finset_sup_le _ P)).trans
    (Finset.sum_le_sum fun m _ => le_of_eq ?_)
  rw [LinearEquiv.finrank_map_eq φ, QChar.finrank_range_mapIncl, mul_comm]

/-- **The q-character of `L(Ψ₁Ψ₂)` is at most the product of the q-characters.** -/
theorem qCharacter_le_of_isTensorProduct
    (hmul : GarsideBaxter.Borel.qCharacter C q T = GarsideBaxter.Borel.lCharacterMul
      (GarsideBaxter.Borel.qCharacter C q L₁) (GarsideBaxter.Borel.qCharacter C q L₂))
    (Φ : I → PowerSeries ℂ) :
    GarsideBaxter.Borel.qCharacter C q M Φ ≤ GarsideBaxter.Borel.lCharacterMul
      (GarsideBaxter.Borel.qCharacter C q L₁) (GarsideBaxter.Borel.qCharacter C q L₂) Φ := by
  obtain ⟨N, f, hf⟩ := exists_surjective_of_isTensorProduct hC hind hq hT h₁ h₂ hM
  have hφ : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q :=
    fun i m => GarsideBaxter.Borel.phi_mem_borel hC hind hq i m
  have hOT := QChar.isCategoryO_tensorProduct hC hq hO₁ hO₂ hT
  have hON := QChar.isCategoryO_of_injective hOT N.injective_subtype
  rw [← hmul, QChar.qCharacter_add_of_exact hφ hOT N.subtype N.mkQ N.injective_subtype
      N.mkQ_surjective (LinearMap.exact_subtype_mkQ N),
    QChar.qCharacter_add_of_exact hφ hON (LinearMap.ker f).subtype f (Submodule.injective_subtype _)
      hf (LinearMap.exact_subtype_ker_map f)]
  simp only [Pi.add_apply, GarsideBaxter.Borel.qCharacter]
  omega

end GarsideBaxter.Prefundamental
