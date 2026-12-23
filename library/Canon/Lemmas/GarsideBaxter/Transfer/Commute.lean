/-
Transfer matrices commute.
-/
import Canon.Lemmas.GarsideBaxter.Loop.BorelHopf
import Canon.Lemmas.GarsideBaxter.QChar.GrothendieckMul
import Canon.Lemmas.GarsideBaxter.Transfer.GradingTwist
import Canon.Lemmas.GarsideBaxter.Transfer.NodeSystemOfPair
import Canon.Lemmas.GarsideBaxter.Transfer.PrefundamentalTop
import Canon.Lemmas.GarsideBaxter.Transfer.TensorTrace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Commutativity of transfer matrices

Two objects of category `O` give tensor products with one q-character in either order, hence equal
transfer matrices.  Twisting one factor by every `τ_a` separates the powers of `z`, so the
coefficients of the two transfer matrices commute in every weight.

## Main statements

* `GarsideBaxter.Transfer.sum_transferCoefficient_mul_comm`.
* `GarsideBaxter.Transfer.commute_transferMatrix_restrict`.
* `GarsideBaxter.Transfer.commute_transferSeriesMatrix_prefundamental`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {a : ℂˣ} {M N : ModuleCat.{0} (borel C q)}

/-- The twist by `τ_a` is a twist by `τ_a`. -/
theorem isGradingTwist_gradingTwist (a : ℂˣ) (M : ModuleCat.{0} (borel C q)) :
    IsGradingTwist C q a M (gradingTwist a M) := by
  refine ⟨toGradingTwist a M, fun v => ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩⟩
  · rw [smul_toGradingTwist, scaleBorel_k]
  · rw [smul_toGradingTwist, scaleBorel_e]
  · set E : borel C q := ⟨toLoop C q (eZero C q l j),
      Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))⟩
    have hE : GarsideBaxter.Borel.scaleBorel a E = (a : ℂ) • E :=
      Subtype.ext (by simp [E, Borel.scaleLoop_toLoop, Borel.scaleAffine_eZero])
    rw [smul_toGradingTwist, hE, smul_assoc]
    exact ((toGradingTwist a M).map_smul (a : ℂ) _).symm

/-- A twist has the weight spaces of the original module. -/
theorem exists_equiv_weightSpace_of_isGradingTwist (h : IsGradingTwist C q a M N) :
    ∃ φ : M ≃ₗ[ℂ] N, ∀ ω, Borel.weightSpace C q N ω =
      (Borel.weightSpace C q M ω).map (φ : M →ₗ[ℂ] N) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun ω => ?_⟩
  ext w
  obtain ⟨v, rfl⟩ := φ.surjective w
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Borel.mem_weightSpace_iff,
    Borel.mem_weightSpace_iff]
  exact forall_congr' fun i => by rw [← (hφ v).1 1 i, ← map_smul, φ.injective.eq_iff]

/-- A twist has the weights of the original module. -/
theorem weightSpace_ne_bot_iff_of_isGradingTwist (h : IsGradingTwist C q a M N) (ω : I → ℂˣ) :
    Borel.weightSpace C q N ω ≠ ⊥ ↔ Borel.weightSpace C q M ω ≠ ⊥ := by
  obtain ⟨φ, hφ⟩ := exists_equiv_weightSpace_of_isGradingTwist h
  simp [hφ, Submodule.map_eq_bot_iff]

/-- **A twist of an object of category `O` is in category `O`.** -/
theorem isCategoryO_of_isGradingTwist (h : IsGradingTwist C q a M N) (hM : IsCategoryO C q M) :
    IsCategoryO C q N := by
  obtain ⟨φ, hφ⟩ := exists_equiv_weightSpace_of_isGradingTwist h
  obtain ⟨htop, hfin, F, hF⟩ := hM
  refine ⟨?_, fun ω => ?_, F, fun ω hω => hF ω ?_⟩
  · simp only [hφ, ← Submodule.map_iSup, htop, Submodule.map_top, LinearEquiv.range]
  · have := hfin ω
    rw [hφ]
    infer_instance
  · exact (weightSpace_ne_bot_iff_of_isGradingTwist h ω).1 hω

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → TensorProduct ℂ (borel C q) (QuantumLoop C q)}
include hC hind hq

/-- **The coefficients of two transfer matrices commute in every weight.** -/
theorem sum_transferCoefficient_mul_comm (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ)
    {M M' : ModuleCat.{0} (borel C q)} (hM : IsCategoryO C q M) (hM' : IsCategoryO C q M')
    (hlat : ∀ ω, Borel.weightSpace C q M ω ≠ ⊥ → ∃ y, ω = weightCharacter C q y)
    (hlat' : ∀ ω, Borel.weightSpace C q M' ω ≠ ⊥ → ∃ y, ω = weightCharacter C q y)
    (W : TypeOneModule C q) (m m' : ℕ) (y : I → ℤ) {S : Finset ((I → ℤ) × (I → ℤ))}
    (hS : ∀ p ∈ S, p.1 + p.2 = y)
    (hS' : ∀ y₁ y₂, y₁ + y₂ = y → Borel.weightSpace C q M (weightCharacter C q y₁) ≠ ⊥ →
      Borel.weightSpace C q M' (weightCharacter C q y₂) ≠ ⊥ → (y₁, y₂) ∈ S) :
    ∑ p ∈ S, twistedTrace C q Θ h M W m p.1 * twistedTrace C q Θ h M' W m' p.2 =
      ∑ p ∈ S, twistedTrace C q Θ h M' W m' p.2 *
        twistedTrace C q Θ h M W m p.1 := by
  classical
  have hdet := (isNodeSystem_of_isNodeZeroPair hC hind hq (rMatrix_nodePair hΘ)).detectsLowering hq
  set A := fun m y => twistedTrace C q Θ h M W m y
  set B := fun m y => twistedTrace C q Θ h M' W m y
  set X : ℕ × ℕ → End ℂ W := fun r => ∑ p ∈ S, (A r.1 p.1 * B r.2 p.2 - B r.2 p.2 * A r.1 p.1)
  suffices hX : X (m, m') = 0 by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact hX
  refine Loop.eq_zero_of_forall_sum_pow_smul_eq_zero
    (S := Finset.HasAntidiagonal.antidiagonal (m + m')) Prod.snd
    (fun r hr r' hr' e => ?_) X (fun a => ?_) (by simp)
  · simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hr hr'
    exact Prod.ext (by omega) e
  set M'a := gradingTwist a M'
  have htw := isGradingTwist_gradingTwist a M'
  have hM'a := isCategoryO_of_isGradingTwist htw hM'
  have hne := fun ω => weightSpace_ne_bot_iff_of_isGradingTwist htw ω
  obtain ⟨T, hT⟩ := Borel.exists_tensorProduct hC hind hq ![M, M'a]
  obtain ⟨T', hT'⟩ := Borel.exists_tensorProduct hC hind hq ![M'a, M]
  have hTO := QChar.isCategoryO_tensorProduct hC hq hM hM'a hT
  have hTO' := QChar.isCategoryO_tensorProduct hC hq hM'a hM hT'
  have htr : twistedTrace C q Θ h T W (m + m') y =
      twistedTrace C q Θ h T' W (m + m') y := by
    rw [transferCoefficient_def, transferCoefficient_def,
      weightTrace_eq_of_qCharacter_eq hC hind hq hTO hTO'
        (by rw [QChar.qCharacter_of_isTensorProduct hC hind hq hM hM'a hT,
          QChar.qCharacter_of_isTensorProduct hC hind hq hM'a hM hT',
          Baxter.lCharacterMul_comm]) y]
  rw [transferCoefficient_tensor hC hq hdet hΘ h hM hM'a hTO hT hlat W _ y hS
      fun y₁ y₂ e h₁ h₂ => hS' y₁ y₂ e h₁ ((hne _).1 h₂),
    transferCoefficient_tensor hC hq hdet hΘ h hM'a hM hTO' hT'
      (fun ω hω => hlat' ω ((hne ω).1 hω)) W _ y
      (S := S.map (Equiv.prodComm _ _).toEmbedding)
      (fun p hp => by
        obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
        exact (add_comm _ _).trans (hS p' hp'))
      (fun y₁ y₂ e h₁ h₂ => Finset.mem_map.2
        ⟨(y₂, y₁), hS' y₂ y₁ ((add_comm _ _).trans e) h₂ ((hne _).1 h₁), rfl⟩)] at htr
  simp only [Finset.sum_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap, transferCoefficient_of_isGradingTwist htw hΘ, mul_smul_comm,
    smul_mul_assoc] at htr
  simp only [X, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  refine htr.trans ?_
  conv_lhs => rw [← Finset.HasAntidiagonal.map_prodComm_antidiagonal, Finset.sum_map]
  rfl

/-- **Transfer matrices of finite-dimensional modules commute.** -/
theorem commute_transferMatrix_restrict (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ)
    (W V V' : TypeOneModule C q) (u : I → ℂˣ) (m m' : ℕ) :
    Commute (torusSum (twistedTrace C q Θ h (Borel.restrict C q V) W m) u)
      (torusSum (twistedTrace C q Θ h (Borel.restrict C q V') W m') u) := by
  classical
  set S := (finite_setOf_weightSpace_ne_bot V hq).toFinset
  set S' := (finite_setOf_weightSpace_ne_bot V' hq).toFinset
  have hO := fun V : TypeOneModule C q => Baxter.isCategoryO_restrict (V := V)
  have hmem : ∀ (V : TypeOneModule C q) y, Borel.weightSpace C q (Borel.restrict C q V)
      (weightCharacter C q y) ≠ ⊥ → QuantumAffine.weightSpace C q V y ≠ ⊥ := fun V y hy h0 =>
    hy (by rw [Baxter.weightSpace_restrict, h0, Submodule.map_bot])
  rw [Commute, SemiconjBy,
    transferMatrix_restrict_eq_sum h W u m (S := S) fun y hy => (Set.Finite.mem_toFinset _).2 hy,
    transferMatrix_restrict_eq_sum h W u m' (S := S') fun y hy => (Set.Finite.mem_toFinset _).2 hy]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm (s := S')]
  have hg : ∀ p : (I → ℤ) × (I → ℤ), ((∏ i, u i ^ p.1 i : ℂˣ) : ℂ) * ((∏ i, u i ^ p.2 i : ℂˣ) : ℂ) =
      ((∏ i, u i ^ (p.1 + p.2) i : ℂˣ) : ℂ) := fun p => by
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    simp [zpow_add]
  simp only [fun y z : I → ℤ => (hg (y, z))]
  rw [← Finset.sum_product', ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to (s := S ×ˢ S') (t := (S ×ˢ S').image fun p => p.1 + p.2)
      (g := fun p => p.1 + p.2) fun p hp => Finset.mem_image_of_mem _ hp,
    ← Finset.sum_fiberwise_of_maps_to (s := S ×ˢ S') (t := (S ×ˢ S').image fun p => p.1 + p.2)
      (g := fun p => p.1 + p.2) fun p hp => Finset.mem_image_of_mem _ hp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have key := sum_transferCoefficient_mul_comm hC hind hq hΘ h (hO V) (hO V')
    (fun _ => Baxter.exists_eq_weightCharacter_of_weightSpace_restrict_ne_bot V)
    (fun _ => Baxter.exists_eq_weightCharacter_of_weightSpace_restrict_ne_bot V')
    W m m' y (S := (S ×ˢ S').filter fun p => p.1 + p.2 = y)
    (fun p hp => (Finset.mem_filter.1 hp).2) fun y₁ y₂ e h₁ h₂ => Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 (hmem V y₁ h₁),
        (Set.Finite.mem_toFinset _).2 (hmem V' y₂ h₂)⟩, e⟩
  refine ((Finset.sum_congr rfl fun p hp => ?_).trans (Finset.smul_sum.symm.trans
    ((congrArg (((∏ i, u i ^ y i : ℂˣ) : ℂ) • ·) key).trans Finset.smul_sum))).trans
      (Finset.sum_congr rfl fun p hp => ?_)
  · rw [(Finset.mem_filter.1 hp).2]
  · rw [add_comm p.2, (Finset.mem_filter.1 hp).2]

/-- **The coefficients of the transfer matrix of `L^+_{i,a}` commute** over `ℂ⟦y⟧`. -/
theorem commute_transferSeriesMatrix_prefundamental (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ)
    {i : I} {a : ℂˣ} {L : ModuleCat.{0} (borel C q)} (hL : IsCategoryO C q L)
    (hsimple : IsSimpleOfLWeight C q L (prefundamentalLWeight i a 1))
    (W : TypeOneModule C q) {D : ℕ} (b : Module.Basis (Fin D) ℂ W) (m m' : ℕ) :
    Commute (loweringSeries C b (twistedTrace C q Θ h L W m))
      (loweringSeries C b (twistedTrace C q Θ h L W m')) := by
  classical
  set wt : (I →₀ ℕ) → I → ℤ := fun n j => -∑ i, C.cartan j i * (n i : ℤ)
  have hwt : ∀ n : I →₀ ℕ, wt n = C.toWeight (-fun i => (n i : ℤ)) := fun n => funext fun j => by
    simp [wt, C.toWeight_apply, mul_comm, Finset.sum_neg_distrib]
  have hwt_add : ∀ n n', wt (n + n') = wt n + wt n' := fun n n' => funext fun j => by
    simp [wt, mul_add, Finset.sum_add_distrib, add_comm]
  have hwt_inj : Function.Injective wt := fun n n' e => by
    rw [hwt, hwt] at e
    exact Finsupp.ext fun i => by simpa using congrFun (hC.toWeight_injective e) i
  have hweights : ∀ ω, Borel.weightSpace C q L ω ≠ ⊥ → ∃ n, ω = weightCharacter C q (wt n) := by
    intro ω hω
    obtain ⟨n, rfl⟩ := exists_eq_rootWeight_of_ne_bot hC hind hq hsimple hω
    exact ⟨Finsupp.equivFunOnFinite.symm n, by
      rw [hwt]
      funext j
      simp [Borel.rootWeight_apply, weightCharacter]⟩
  refine Matrix.ext fun r c => MvPowerSeries.ext fun n => ?_
  have key := sum_transferCoefficient_mul_comm hC hind hq hΘ h hL hL
    (fun ω hω => (hweights ω hω).imp' wt fun _ e => e)
    (fun ω hω => (hweights ω hω).imp' wt fun _ e => e) W m m' (wt n)
    (S := (Finset.HasAntidiagonal.antidiagonal n).image fun p => (wt p.1, wt p.2))
    (fun p hp => by
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
      rw [← hwt_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp'])
    fun y₁ y₂ e h₁ h₂ => by
      obtain ⟨n₁, e₁⟩ := hweights _ h₁
      obtain ⟨n₂, e₂⟩ := hweights _ h₂
      obtain rfl := weightCharacter_injective hq e₁
      obtain rfl := weightCharacter_injective hq e₂
      exact Finset.mem_image.2 ⟨(n₁, n₂), Finset.HasAntidiagonal.mem_antidiagonal.2
        (hwt_inj ((hwt_add n₁ n₂).trans e)), rfl⟩
  have hinj : Set.InjOn (fun p : (I →₀ ℕ) × (I →₀ ℕ) => (wt p.1, wt p.2))
      (Finset.HasAntidiagonal.antidiagonal n : Finset _) := fun p _ p' _ e =>
    Prod.ext (hwt_inj (congrArg Prod.fst e)) (hwt_inj (congrArg Prod.snd e))
  rw [Finset.sum_image hinj, Finset.sum_image hinj] at key
  have hcoeff : ∀ (k : ℕ) (p : I →₀ ℕ) (r c : Fin D), MvPowerSeries.coeff p
      ((loweringSeries C b (twistedTrace C q Θ h L W k)) r c) =
        LinearMap.toMatrix b b (twistedTrace C q Θ h L W k (wt p)) r c := fun k p r c => by
    rw [LinearMap.toMatrix_apply, coeff_transferSeriesMatrix]
  have hmul : ∀ k k', MvPowerSeries.coeff n
      (((loweringSeries C b (twistedTrace C q Θ h L W k)) *
        (loweringSeries C b (twistedTrace C q Θ h L W k'))) r c) =
        LinearMap.toMatrix b b (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          twistedTrace C q Θ h L W k (wt p.1) *
            twistedTrace C q Θ h L W k' (wt p.2)) r c := fun k k' => by
    simp only [map_sum, Matrix.sum_apply, LinearMap.toMatrix_mul, Matrix.mul_apply,
      MvPowerSeries.coeff_mul, hcoeff]
    rw [Finset.sum_comm]
  rw [hmul, hmul, key]
  conv_rhs => rw [← Finset.HasAntidiagonal.map_prodComm_antidiagonal, Finset.sum_map]
  rfl

end GarsideBaxter.Transfer
