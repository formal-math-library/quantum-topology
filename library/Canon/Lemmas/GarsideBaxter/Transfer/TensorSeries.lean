/-
Transfer series of tensor products of modules with weights in `-Q⁺`.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.TensorCharacter
import Canon.Lemmas.GarsideBaxter.Loop.BorelHopf
import Canon.Lemmas.GarsideBaxter.QChar.TensorSpectrum
import Canon.Lemmas.GarsideBaxter.Transfer.PrefundamentalTop
import Canon.Lemmas.GarsideBaxter.Transfer.TensorTrace
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Transfer series of tensor products

The transfer coefficients are multiplicative on tensor products.  So for modules whose weights
lie in `-Q⁺` the series in `z` of the matrices over `ℂ⟦y⟧` of a finite tensor product is the
product of those of the factors; the coefficients of `[ω]` are the Cartan factor at `z^0` and
nothing else.

## Main declarations

* `GarsideBaxter.Transfer.transferPowerSeries`, `coeffAt`.
* `GarsideBaxter.Transfer.coeffAt_transferSeriesMatrix`.
* `GarsideBaxter.Transfer.exists_tensor_transferPowerSeries`.
* `GarsideBaxter.Transfer.transferCoefficient_constant`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO IsSimpleOfLWeight constantLWeight
  weightCharacter)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The weights of a module over the Borel algebra lie in `-Q⁺`. -/
def IsBelowZero (X : ModuleCat.{0} (borel C q)) : Prop :=
  ∀ ω, QuantumAffine.Borel.weightSpace C q X ω ≠ ⊥ →
    ∃ n : I →₀ ℕ, ω = weightCharacter C q (-C.toWeight fun i => (n i : ℤ))

/-- The series in `z` of the matrices over `ℂ⟦y⟧` of a twisted transfer matrix. -/
noncomputable def transferPowerSeries (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q)
    (h : ℂ) (X : ModuleCat.{0} (borel C q)) (W : TypeOneModule C q) {D : ℕ}
    (b : Module.Basis (Fin D) ℂ W) : PowerSeries (Matrix (Fin D) (Fin D) (MvPowerSeries I ℂ)) :=
  PowerSeries.mk fun m => loweringSeries C b (twistedTrace C q Θ h X W m)

/-- The coefficient of the weight `-z` in a series in the `y_i`: that of `y^n` when `z` is the
weight of `n`, and zero when there is none. -/
noncomputable def coeffAt (z : I → ℤ) : MvPowerSeries I ℂ →+ ℂ where
  toFun F := open Classical in
    if h : ∃ n : I →₀ ℕ, C.toWeight (fun i => (n i : ℤ)) = z then MvPowerSeries.coeff h.choose F
    else 0
  map_zero' := by split_ifs <;> simp
  map_add' F G := by split_ifs <;> simp

variable {C q}

/-- A one-dimensional module has one weight, whose space is everything. -/
theorem weightSpace_of_finrank_eq_one {X : ModuleCat.{0} (borel C q)} (h1 : finrank ℂ X = 1)
    {ω : I → ℂˣ} (hω : QuantumAffine.Borel.weightSpace C q X ω ≠ ⊥) :
    QuantumAffine.Borel.weightSpace C q X ω = ⊤ ∧
      ∀ ω', QuantumAffine.Borel.weightSpace C q X ω' ≠ ⊥ → ω' = ω := by
  have := Module.finite_of_finrank_eq_succ h1
  have htop : QuantumAffine.Borel.weightSpace C q X ω = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      (h1.symm ▸ Nat.one_le_iff_ne_zero.2 fun h0 => hω (Submodule.finrank_eq_zero.1 h0)))
  refine ⟨htop, fun ω' h' => by_contra fun hne => h' ?_⟩
  have hd : Disjoint (QuantumAffine.Borel.weightSpace C q X ω')
      (QuantumAffine.Borel.weightSpace C q X ω) :=
    (Borel.iSupIndep_weightSpace C q X).pairwiseDisjoint hne
  rwa [htop, disjoint_top] at hd

omit [DecidableEq I] in
/-- The weight of the monomial `y^n` read by `transferSeriesMatrix`. -/
theorem neg_toWeight_eq (n : I →₀ ℕ) :
    (fun j => -∑ i, C.cartan j i * (n i : ℤ)) = -C.toWeight fun i => (n i : ℤ) := by
  funext j
  simp [C.toWeight_apply, mul_comm]

variable (hC : C.IsFiniteType)
include hC

omit [DecidableEq I] in
/-- The coefficient at the weight of `y^n` is that of `y^n`. -/
theorem coeffAt_toWeight (n : I →₀ ℕ) (F : MvPowerSeries I ℂ) :
    coeffAt C (C.toWeight fun i => (n i : ℤ)) F = MvPowerSeries.coeff n F := by
  have h : ∃ m : I →₀ ℕ, C.toWeight (fun i => (m i : ℤ)) = C.toWeight fun i => (n i : ℤ) :=
    ⟨n, rfl⟩
  simp only [coeffAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_pos h]
  congr
  exact Finsupp.ext fun i => Int.ofNat_inj.1 (congrFun (hC.toWeight_injective h.choose_spec) i)

omit [DecidableEq I] in
/-- The sum of the coefficients of a weight is its coefficient. -/
theorem finsum_coeff_eq_coeffAt (z : I → ℤ) (F : MvPowerSeries I ℂ) :
    ∑ᶠ n ∈ {n : I →₀ ℕ | C.toWeight (fun i => (n i : ℤ)) = z}, MvPowerSeries.coeff n F =
      coeffAt C z F := by
  by_cases h : ∃ n : I →₀ ℕ, C.toWeight (fun i => (n i : ℤ)) = z
  · obtain ⟨n, rfl⟩ := h
    rw [coeffAt_toWeight hC, show {m : I →₀ ℕ | C.toWeight (fun i => (m i : ℤ)) =
      C.toWeight fun i => (n i : ℤ)} = {n} from Set.ext fun m => ⟨fun hm => Finsupp.ext fun i =>
        Int.ofNat_inj.1 (congrFun (hC.toWeight_injective hm.out) i), fun hm => by
          rw [Set.mem_singleton_iff.1 hm]; rfl⟩, finsum_mem_singleton]
  · rw [show {m : I →₀ ℕ | C.toWeight (fun i => (m i : ℤ)) = z} = ∅ from
      Set.eq_empty_of_forall_notMem fun m hm => h ⟨m, hm⟩, finsum_mem_empty]
    simp [coeffAt, h]

variable (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q) {e₀ : borel C q}
  {f₀ : QuantumLoop C q} {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} {h : ℂ}
  {W : TypeOneModule C q} {D : ℕ} (b : Module.Basis (Fin D) ℂ W)
include hq

/-- **The series of a module with weights in `-Q⁺` sees all its coefficients.** -/
theorem coeffAt_transferSeriesMatrix {X : ModuleCat.{0} (borel C q)} (hX : IsBelowZero C q X)
    (m : ℕ) (z : I → ℤ) :
    (loweringSeries C b (twistedTrace C q Θ h X W m)).map (coeffAt C z) =
      LinearMap.toMatrix b b (twistedTrace C q Θ h X W m (-z)) := by
  ext r c
  rw [Matrix.map_apply, LinearMap.toMatrix_apply]
  by_cases hn : ∃ n : I →₀ ℕ, C.toWeight (fun i => (n i : ℤ)) = z
  · obtain ⟨n, rfl⟩ := hn
    rw [coeffAt_toWeight hC]
    rw [coeff_transferSeriesMatrix]
    rw [neg_toWeight_eq]
  · rw [transferCoefficient_eq_zero h X W m (y := -z)]
    · simp [coeffAt, hn]
    · by_contra hne
      obtain ⟨n, he⟩ := hX _ hne
      exact hn ⟨n, neg_injective (weightCharacter_injective hq he).symm⟩

include hind in
/-- **The coefficients of `[ω]`**: the Cartan factor at `z^0`, and zero at the other powers and
weights. -/
theorem transferCoefficient_constant (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    {X : ModuleCat.{0} (borel C q)} {y : I → ℤ}
    (hX : IsSimpleOfLWeight C q X (constantLWeight (weightCharacter C q y))) (m : ℕ) (ν : I → ℤ) :
    twistedTrace C q Θ h X W m ν =
      if m = 0 ∧ ν = y then cartanFactor C q h y W else 0 := by
  have h1 := Baxter.finrank_eq_one_of_constant hC hind hq hX
  have hne := Baxter.weightSpace_ne_bot_of_constant hX
  have := Module.finite_of_finrank_eq_succ h1
  obtain ⟨htop, huniq⟩ := weightSpace_of_finrank_eq_one h1 hne
  rcases eq_or_ne ν y with rfl | hν
  swap
  · rw [if_neg fun h => hν h.2]
    exact transferCoefficient_eq_zero h X W m
      (by_contra fun h' => hν (weightCharacter_injective hq (huniq _ h')))
  have hdim : finrank ℂ (QuantumAffine.Borel.weightSpace C q X (weightCharacter C q ν)) = 1 := by
    rw [htop, finrank_top, h1]
  have hind' := Borel.iSupIndep_weightSpace C q X
  have hsup : ⨆ ω, QuantumAffine.Borel.weightSpace C q X ω = ⊤ :=
    top_le_iff.1 (htop.ge.trans (le_iSup (QuantumAffine.Borel.weightSpace C q X) _))
  rcases eq_or_ne m 0 with rfl | hm
  · rw [if_pos ⟨rfl, rfl⟩, transferCoefficient_def,
      show imaginaryDegree C 0 = 0 from funext fun o => by cases o <;> simp [imaginaryDegree],
      rMatrix_zero hΘ, Algebra.TensorProduct.one_def, TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply,
      LinearMap.lsmul_apply, AlgHom.toLinearMap_apply, map_one W.loopEnd, weightTrace_eq,
      show spaceTrace C q X (weightCharacter C q ν) 1 = 1 from
        (blockTrace_of_smul hind' hsup (c := 1) fun v _ => by simp).trans (by rw [hdim]; simp),
      one_smul, one_mul]
  · rw [if_neg fun h => hm h.1, transferCoefficient_def]
    refine mul_eq_zero_of_left ((Submodule.span_le (p := LinearMap.ker (TensorProduct.lift
      ((LinearMap.lsmul ℂ (End ℂ W)).compl₁₂ (weightTrace C q X ν) W.loopEnd.toLinearMap)))).2 ?_
        (rMatrix_mem_span hΘ (imaginaryDegree C m))) _
    rintro _ ⟨l, l', hl, -, rfl⟩
    have hβ : imaginaryDegree C m ≠ 0 := fun h0 => hm (congrFun h0 none)
    have hb : ∀ u : X, (l.map (nodeE C q e₀)).prod • u = 0 :=
      raisingSpan_smul_eq_zero_of_finrank_eq_one hC hind hq h1 hne (rMatrix_nodePair hΘ) hβ
        (Submodule.subset_span ⟨l, hl, rfl⟩)
    rw [SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.lsmul_apply, weightTrace_eq, show spaceTrace C q X (weightCharacter C q ν)
        (l.map (nodeE C q e₀)).prod = 0 from
          (blockTrace_of_smul hind' hsup (c := 0) fun v _ => by
            rw [zero_smul]; exact hb v).trans (zero_mul _), zero_smul]

omit hC in
/-- The Cartan factor of the weight zero is the identity. -/
theorem cartanFactor_zero : cartanFactor C q h 0 W = 1 :=
  ext_of_iSup_eq_top W.typeOne.2 fun z w hw => by
    rw [cartanFactor_apply_of_mem hq h 0 W hw]
    simp [weightPairing_def, ← Pi.zero_def]

include hind in
/-- **The series of a tensor product is the product of the series.** Finite tensor products of
objects of category `O` with weights in `-Q⁺` exist, are such objects, and their transfer series
are the products of those of the factors. -/
theorem exists_tensor_transferPowerSeries (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (hdet : DetectsLowering C q e₀ f₀) :
    ∀ l : List (ModuleCat.{0} (borel C q)), (∀ X ∈ l, IsCategoryO C q X ∧ IsBelowZero C q X) →
      ∃ T, QuantumAffine.Borel.IsTensorProduct C q l.get T ∧ IsCategoryO C q T ∧
        IsBelowZero C q T ∧ transferPowerSeries C q Θ h T W b =
          (l.map fun X => transferPowerSeries C q Θ h X W b).prod := by
  classical
  intro l
  induction l with
  | nil =>
    intro _
    obtain ⟨T, hT, hTO⟩ := Baxter.exists_isTensorProduct_categoryO hC hind hq 0
      ([] : List (ModuleCat.{0} (borel C q))).get fun r => r.elim0
    obtain ⟨h1, hs⟩ := Baxter.isSimpleOfLWeight_one_of_isTensorProduct hC hind hq hT
    have h0 : weightCharacter C q (0 : I → ℤ) = 1 := funext fun i => zpow_zero _
    rw [← h0] at hs
    have hbelow : IsBelowZero C q T := fun ω hω => ⟨0, by
      rw [(weightSpace_of_finrank_eq_one h1 (Baxter.weightSpace_ne_bot_of_constant hs)).2 ω hω]
      simp [← Pi.zero_def, C.toWeight_zero]⟩
    refine ⟨T, hT, hTO, hbelow, PowerSeries.ext fun m => Matrix.ext fun r c =>
      MvPowerSeries.ext fun n => ?_⟩
    rw [transferPowerSeries, PowerSeries.coeff_mk, List.map_nil, List.prod_nil]
    rw [coeff_transferSeriesMatrix]
    rw [neg_toWeight_eq, transferCoefficient_constant hC hind hq hΘ hs]
    have hn : -C.toWeight (fun i => (n i : ℤ)) = 0 ↔ n = 0 := by
      rw [neg_eq_zero, ← C.toWeight_zero, hC.toWeight_injective.eq_iff, funext_iff,
        DFunLike.ext_iff]
      simp
    rw [PowerSeries.coeff_one]
    by_cases hm : m = 0
    · by_cases hn0 : n = 0
      · rw [if_pos ⟨hm, hn.2 hn0⟩, if_pos hm, cartanFactor_zero hq, hn0]
        simp [Matrix.one_apply, Finsupp.single_apply, eq_comm, apply_ite]
      · rw [if_neg fun h' => hn0 (hn.1 h'.2), if_pos hm]
        simp [Matrix.one_apply, MvPowerSeries.coeff_one, hn0, apply_ite]
    · rw [if_neg fun h' => hm h'.1, if_neg hm]
      simp
  | cons A l ih =>
    intro hl
    obtain ⟨hA, hA'⟩ := hl A (List.mem_cons_self ..)
    obtain ⟨B, hB, hBO, hB', hser⟩ := ih fun X hX => hl X (List.mem_cons_of_mem _ hX)
    obtain ⟨T, hT⟩ := Borel.exists_tensorProduct hC hind hq ![A, B]
    obtain ⟨φ, ρ, hρ, hkk, -, -⟩ := QChar.exists_tensorAction hT
    have hk : ∀ (i : I) (v : B) (u : A), QuantumAffine.Borel.k C q 1 i • φ (v ⊗ₜ u) =
        φ ((QuantumAffine.Borel.k C q 1 i • v) ⊗ₜ (QuantumAffine.Borel.k C q 1 i • u)) :=
      fun i v u => by rw [← hρ, hkk, TensorProduct.map_tmul]; rfl
    have hTO : IsCategoryO C q T :=
      QChar.isCategoryO_of_isTensorProduct (φ := φ) hk hC hq hA hBO
    have hweights := (QChar.weightSpace_eq_iSup_of_isTensorProduct (φ := φ) hk hA.1 hBO.1).2
    have hT' : IsBelowZero C q T := fun ω hω => by
      by_contra hne
      refine hω (eq_bot_iff.2 ?_)
      rw [hweights]
      refine iSup₂_le fun p hp => ?_
      rw [QChar.range_mapIncl_eq_bot, Submodule.map_bot]
      by_contra hboth
      obtain ⟨n₁, h1⟩ := hB' p.1 fun h' => hboth (Or.inl h')
      obtain ⟨n₂, h2⟩ := hA' p.2 fun h' => hboth (Or.inr h')
      refine hne ⟨n₁ + n₂, ?_⟩
      rw [← hp, h1, h2]
      funext i
      simp only [Pi.mul_apply, weightCharacter, ← zpow_add, Finsupp.coe_add, Pi.add_apply,
        Nat.cast_add, ← Pi.add_def, C.toWeight_add, neg_add, Pi.neg_apply]
    refine ⟨T, Baxter.isTensorProduct_cons (M := (A :: l).get) hB hT, hTO, hT', ?_⟩
    rw [List.map_cons, List.prod_cons, ← hser]
    refine PowerSeries.ext fun m => Matrix.ext fun r c => MvPowerSeries.ext fun n => ?_
    simp only [transferPowerSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mk, Matrix.sum_apply,
      Matrix.mul_apply, map_sum, MvPowerSeries.coeff_mul]
    rw [coeff_transferSeriesMatrix]
    rw [neg_toWeight_eq, ← LinearMap.toMatrix_apply b b]
    have hadd : ∀ n₁ n₂ : I →₀ ℕ, -C.toWeight (fun i => ((n₁ + n₂) i : ℤ)) =
        -C.toWeight (fun i => (n₁ i : ℤ)) + -C.toWeight (fun i => (n₂ i : ℤ)) := fun n₁ n₂ => by
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, ← Pi.add_def, C.toWeight_add]
      abel
    have hinj : ∀ {n₁ n₂ : I →₀ ℕ},
        -C.toWeight (fun i => (n₁ i : ℤ)) = -C.toWeight (fun i => (n₂ i : ℤ)) → n₁ = n₂ :=
      fun he => Finsupp.ext fun i =>
        Int.ofNat_inj.1 (congrFun (hC.toWeight_injective (neg_injective he)) i)
    rw [transferCoefficient_tensor hC hq hdet hΘ h hA hBO hTO hT
      (fun ω h1 => let ⟨n₁, e1⟩ := hA' ω h1; ⟨_, e1⟩) W m _
      (S := (Finset.HasAntidiagonal.antidiagonal n).image fun u : (I →₀ ℕ) × (I →₀ ℕ) =>
        ((-C.toWeight fun i => (u.1 i : ℤ), -C.toWeight fun i => (u.2 i : ℤ)) : (I → ℤ) × (I → ℤ)))
      (fun w hw => ?_) fun y₁ y₂ hy h1 h2 => ?_]
    · simp only [map_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_image fun a _ a' _ hne => Prod.ext (hinj (congrArg Prod.fst hne))
        (hinj (congrArg Prod.snd hne)), Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [LinearMap.toMatrix_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← neg_toWeight_eq, ← neg_toWeight_eq,
        coeff_transferSeriesMatrix, coeff_transferSeriesMatrix]
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hu, hadd]
    · obtain ⟨n₁, e1⟩ := hA' _ h1
      obtain ⟨n₂, e2⟩ := hB' _ h2
      obtain rfl := weightCharacter_injective hq e1
      obtain rfl := weightCharacter_injective hq e2
      exact Finset.mem_image.2 ⟨(n₁, n₂),
        Finset.HasAntidiagonal.mem_antidiagonal.2 (hinj ((hadd n₁ n₂).trans hy)), rfl⟩

end GarsideBaxter.Transfer
