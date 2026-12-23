/-
The TQ relation at the highest weight of a module.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.BaxterLimit
import Canon.Lemmas.GarsideBaxter.Transfer.FundamentalTop
import Canon.Lemmas.GarsideBaxter.Transfer.HighestMonomial
import Canon.Lemmas.GarsideBaxter.Transfer.TQ

/-!
# Baxter's relation at the highest weight

On a weight line `ℂ w₀` of `W` every transfer coefficient is a scalar.  Read at the two top
weights `ω_l`, `ω_l - α_l` of a fundamental module `V`, Baxter's relation expresses the ratio of
the two scalars of `V` by the series of the `L^+_{j,1}`: only the monomials `Y_{l,b}` and
`Y_{l,b} A_{l,b q_l}⁻¹` of `χ_q(V)` occur, and the coefficients of the `L^+_{j,b}` at `-α_l` cancel
as both sides have the same number of factors at each node.

## Main statements

* `GarsideBaxter.Transfer.top_ratio`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO IsSimpleOfLWeight prefundamentalLWeight
  weightCharacter)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [DecidableEq I] in
/-- A weight that is no sum of simple roots has no coefficient. -/
theorem coeffAt_eq_zero {z : I → ℤ}
    (hz : ∀ n : I →₀ ℕ, C.toWeight (fun i => (n i : ℤ)) ≠ z) (F : MvPowerSeries I ℂ) :
    coeffAt C z F = 0 := by
  simp [coeffAt, hz]

omit [DecidableEq I] in
/-- On vectors with constant entries the coefficient at a weight commutes with a matrix. -/
theorem map_coeffAt_mulVec {D : ℕ} {A : Matrix (Fin D) (Fin D) (MvPowerSeries I ℂ)}
    {v : Fin D → ℂ} {a : MvPowerSeries I ℂ}
    (h : A.mulVec (fun r => MvPowerSeries.C (v r)) = a • fun r => MvPowerSeries.C (v r))
    (z : I → ℤ) : (A.map (coeffAt C z)).mulVec v = coeffAt C z a • v := by
  classical
  have hC' : ∀ (F : MvPowerSeries I ℂ) (c : ℂ),
      coeffAt C z (F * MvPowerSeries.C c) = coeffAt C z F * c := fun F c => by
    simp only [coeffAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    split_ifs <;> simp
  funext r
  have hr := congrArg (coeffAt C z) (congrFun h r)
  simp only [Matrix.mulVec, dotProduct, map_sum, Pi.smul_apply, smul_eq_mul, hC'] at hr
  simpa [Matrix.mulVec, dotProduct] using hr

omit [Fintype I] [DecidableEq I] in
/-- The terms of order at most one in one variable of a product of series: the first order terms
add up when they are multiples of the terms of order zero. -/
theorem coeff_list_prod_of_firstOrder {ι : Type*} (l : I) (a : ι → PowerSeries (MvPowerSeries I ℂ))
    (a₀ : ι → PowerSeries ℂ) (k : ι → ℂ)
    (h₀ : ∀ i m, MvPowerSeries.coeff 0 (PowerSeries.coeff m (a i)) = PowerSeries.coeff m (a₀ i))
    (h₁ : ∀ i m, MvPowerSeries.coeff (Finsupp.single l 1) (PowerSeries.coeff m (a i)) =
      k i * PowerSeries.coeff m (a₀ i)) (L : List ι) :
    ∀ m, MvPowerSeries.coeff 0 (PowerSeries.coeff m (L.map a).prod) =
        PowerSeries.coeff m (L.map a₀).prod ∧
      MvPowerSeries.coeff (Finsupp.single l 1) (PowerSeries.coeff m (L.map a).prod) =
        (L.map k).sum * PowerSeries.coeff m (L.map a₀).prod := by
  classical
  have hsplit : Finset.HasAntidiagonal.antidiagonal (Finsupp.single l 1) =
      {((0 : I →₀ ℕ), Finsupp.single l 1), (Finsupp.single l 1, 0)} := by
    rw [Finsupp.antidiagonal_single, show Finset.HasAntidiagonal.antidiagonal 1 =
      ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) from rfl]
    simp
  have hne : ((0 : I →₀ ℕ), Finsupp.single l 1) ≠ (Finsupp.single l 1, 0) :=
    fun h => one_ne_zero (Finsupp.single_eq_zero.1 (congrArg Prod.fst h).symm)
  induction L with
  | nil =>
    intro m
    rcases eq_or_ne m 0 with rfl | hm <;> simp [PowerSeries.coeff_one, MvPowerSeries.coeff_one, *]
  | cons i L ih =>
    intro m
    simp only [List.map_cons, List.prod_cons, List.sum_cons, PowerSeries.coeff_mul, map_sum,
      Finset.mul_sum]
    constructor <;> refine Finset.sum_congr rfl fun p _ => ?_
    · rw [MvPowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton,
        h₀, (ih p.2).1]
    · rw [MvPowerSeries.coeff_mul, hsplit, Finset.sum_pair hne, h₀, h₁, (ih p.2).1, (ih p.2).2]
      ring

omit [Fintype I] [DecidableEq I] in
/-- The sum over the factors of Baxter's relation. -/
theorem sum_map_baxterFactors (S : Finset (I × ℂˣ)) (e : I × ℂˣ → ℕ × ℕ) (k : I → ℂ) :
    ((baxterFactors C q S e).map fun x => k x.1).sum =
      ∑ x ∈ S, (((e x).1 + (e x).2 : ℕ) : ℂ) * k x.1 := by
  rw [← Finset.sum_map_toList, baxterFactors, List.map_flatMap]
  induction S.toList with
  | nil => simp
  | cons x L ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.sum_append, List.map_append,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul] at ih ⊢
    rw [ih]
    push_cast
    ring

omit [DecidableEq I] in
/-- The coefficient at the difference of the weights of `m` and `n` vanishes unless `n ≤ m`. -/
theorem coeffAt_sub_toWeight_eq_zero (hC : C.IsFiniteType) {m n : I →₀ ℕ} (h : ¬ n ≤ m)
    (F : MvPowerSeries I ℂ) :
    coeffAt C (C.toWeight (fun i => (m i : ℤ)) - C.toWeight fun i => (n i : ℤ)) F = 0 := by
  refine coeffAt_eq_zero (fun k hk => h fun i => ?_) F
  rw [eq_sub_iff_add_eq, ← C.toWeight_add] at hk
  have := congrFun (hC.toWeight_injective hk) i
  simp only [Pi.add_apply] at this
  omega

/-- The monomial below the top one in a fundamental module has the weight `ω_l - α_l` and the
coefficient `1`. -/
theorem coeff_qCharacter_sub_aExponent (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {V : TypeOneModule C q} {l : I} {b : ℂˣ} (hV : IsKirillovReshetikhin C q V l 1 b) :
    monomialWeight (Finsupp.single (l, b) 1 - aExponent C q l (b * qPow C q l)) =
        Pi.single l 1 - C.toWeight (Pi.single l 1) ∧
      (QuantumAffine.qCharacter C q V).coeff
        (Finsupp.single (l, b) 1 - aExponent C q l (b * qPow C q l)) = 1 := by
  classical
  obtain ⟨-, v₂, -, hv₂, -, hVlow, -⟩ := exists_fundamentalTop hC hq hV
  obtain ⟨M, hM0, hMw⟩ := exists_coeff_ne_zero_of_weightSpace_ne_bot hC hq V
    (show QuantumAffine.weightSpace C q V _ ≠ ⊥ by rw [hVlow]; simpa using hv₂)
  obtain rfl := eq_sub_aExponent_of_monomialWeight hC hq hV hM0 hMw
  have h1 := finrank_weightSpace_eq_sum hC hq V (Pi.single l 1 - C.toWeight (Pi.single l 1))
  rw [hVlow, finrank_span_singleton hv₂, Finset.sum_eq_single
      (Finsupp.single (l, b) 1 - aExponent C q l (b * qPow C q l))
    (fun N hN hne => absurd (eq_sub_aExponent_of_monomialWeight hC hq hV
      (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hN).1) (Finset.mem_filter.1 hN).2) hne)
    fun hn => absurd (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hM0, hMw⟩) hn] at h1
  exact ⟨hMw, h1.symm⟩

omit [Fintype I] [DecidableEq I] in
/-- Over the factors of Baxter's relation the series `g_j(z c)` multiply to a unit, times the value
of the substitution at the monomial giving the exponents. -/
theorem exists_unit_prod_map_baxterFactors {g : I → PowerSeries ℂ}
    (hg : ∀ j, PowerSeries.constantCoeff (g j) = 1) (S : Finset (I × ℂˣ)) (N : ℕ) :
    ∃ U : (PowerSeries ℂ)ˣ,
      ((baxterFactors C q S fun _ => (N, N)).map
        fun x => PowerSeries.rescale (x.2 : ℂ) (g x.1)).prod = U ∧
      ∀ M : I × ℂˣ →₀ ℤ, M.support ⊆ S → (∀ x, |M x| ≤ N) →
        ((baxterFactors C q S fun x => (((N : ℤ) + M x).toNat, ((N : ℤ) - M x).toNat)).map
            fun x => PowerSeries.rescale (x.2 : ℂ) (g x.1)).prod =
          ((U * monomialRatio C q g hg M : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
  classical
  set ua : I × ℂˣ → (PowerSeries ℂ)ˣ := fun x =>
    oneUnit (PowerSeries.rescale ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹) (g x.1))
      ((constantCoeff_rescale _ _).trans (hg _))
  set ub : I × ℂˣ → (PowerSeries ℂ)ˣ := fun x =>
    oneUnit (PowerSeries.rescale ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1) (g x.1))
      ((constantCoeff_rescale _ _).trans (hg _))
  refine ⟨∏ x ∈ S, ua x ^ N * ub x ^ N, by simp [prod_map_baxterFactors, ua, ub, oneUnit],
    fun M hS hN => ?_⟩
  have hunit : (∏ x ∈ S, ua x ^ N * ub x ^ N) * monomialRatio C q g hg M =
      ∏ x ∈ S, ua x ^ ((N : ℤ) + M x).toNat * ub x ^ ((N : ℤ) - M x).toNat := by
    rw [monomialRatio, Finsupp.prod_of_support_subset M hS _ (fun x _ => zpow_zero _),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    have := abs_le.1 (hN x)
    rw [← zpow_natCast (ua x) (_ : ℤ).toNat, ← zpow_natCast (ub x) (_ : ℤ).toNat,
      Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), zpow_add, zpow_sub,
      zpow_natCast, zpow_natCast]
    simp only [ratioUnit, map_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply, ua, ub]
    rw [div_zpow]
    simp only [div_eq_mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  rw [hunit]
  simp [prod_map_baxterFactors, ua, ub, oneUnit]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {e₀ : borel C q} {f₀ : QuantumLoop C q} (hdet : DetectsLowering C q e₀ f₀)
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
  {h : ℂ} (hh : Complex.exp h = q) {W : TypeOneModule C q}
  (L : I → ℂˣ → ModuleCat.{0} (borel C q))
  (hL : ∀ i a, IsSimpleOfLWeight C q (L i a) (prefundamentalLWeight i a 1))
include hC hind hq hdet hΘ hh hL

/-- **Baxter's relation at the highest weight.** Let `w₀` span a weight line of weight `ω`, let
`c^m g_{j,m}` and `κ_j c^m g_{j,m}` be the scalars of `L^+_{j,c}` at the weights `0` and `-α_j`,
the other weights `-α_k` giving `0`, and `F`, `D` the series of scalars of a fundamental module of
`Y_{l,b}` at `ω_l` and `ω_l - α_l`.  Then, with `Y_{j,c} ↦ g_j(z c q_j⁻¹) / g_j(z c q_j)`, `F` is
`q^{-(ω_l, ω)}` times the value at `Y_{l,b}`, and `D` is `F` times `q_l^{ω_l}` times the value at
`A_{l,b q_l}⁻¹`. -/
theorem top_ratio {ω : I → ℤ} {w₀ : W} (hw₀ : w₀ ≠ 0)
    (hline : QuantumAffine.weightSpace C q W ω = ℂ ∙ w₀)
    {g : I → PowerSeries ℂ} (hg : ∀ j, PowerSeries.constantCoeff (g j) = 1) (κ : I → ℂ)
    (hg₀ : ∀ j (c : ℂˣ) m, twistedTrace C q Θ h (L j c) W m 0 w₀ =
      ((c : ℂ) ^ m * PowerSeries.coeff m (g j)) • w₀)
    (hg₁ : ∀ j (c : ℂˣ) m, twistedTrace C q Θ h (L j c) W m
        (-C.toWeight (Pi.single j 1)) w₀ =
      (κ j * ((c : ℂ) ^ m * PowerSeries.coeff m (g j))) • w₀)
    (hg₂ : ∀ j (c : ℂˣ) m k, k ≠ j →
      twistedTrace C q Θ h (L j c) W m (-C.toWeight (Pi.single k 1)) w₀ = 0)
    {V : TypeOneModule C q} {l : I} {b : ℂˣ} (hV : IsKirillovReshetikhin C q V l 1 b)
    {F D : PowerSeries ℂ}
    (hF : ∀ m, twistedTrace C q Θ h (Borel.restrict C q V) W m (Pi.single l 1) w₀ =
      PowerSeries.coeff m F • w₀)
    (hD : ∀ m, twistedTrace C q Θ h (Borel.restrict C q V) W m
        (Pi.single l 1 - C.toWeight (Pi.single l 1)) w₀ = PowerSeries.coeff m D • w₀) :
    F = PowerSeries.C (Complex.exp (-h * (weightPairing C (Pi.single l 1) ω : ℂ))) *
        (monomialRatio C q g hg (Finsupp.single (l, b) 1) : PowerSeries ℂ) ∧
      D = PowerSeries.C ((qPow C q l ^ ω l : ℂˣ) : ℂ) * F *
        (monomialRatio C q g hg (-aExponent C q l (b * qPow C q l)) : PowerSeries ℂ) := by
  classical
  set Y₁ : I × ℂˣ →₀ ℤ := Finsupp.single (l, b) 1 with hY₁
  set A := aExponent C q l (b * qPow C q l) with hA
  set y₁ : I → ℤ := Pi.single l 1 with hy₁
  set α : I → ℤ := C.toWeight (Pi.single l 1) with hα
  set χ := (QuantumAffine.qCharacter C q V).coeff with hχ
  have hsingle : ∀ k : I, (fun i => ((Finsupp.single k 1 : I →₀ ℕ) i : ℤ)) = Pi.single k 1 :=
    fun k => funext fun i => by simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  -- the top of `V`
  have htop : HasTopMonomial C q (QuantumAffine.qCharacter C q V) Y₁ := by
    have := hasTopMonomial_of_isKirillovReshetikhin hC hq hV
    rwa [show stringExponent (qPow C q l) l 1 b = Y₁ by simp [stringExponent, hY₁]] at this
  have hw₁ : monomialWeight Y₁ = y₁ := monomialWeight_single _ _ |>.trans (by simp [hy₁])
  have hbelow : ∀ y, QuantumAffine.weightSpace C q V y ≠ ⊥ →
      ∃ n : I →₀ ℕ, y = y₁ - C.toWeight fun i => (n i : ℤ) := fun y hy => by
    obtain ⟨ht, hht⟩ := (isHighestMonomial_of_hasTopMonomial hC hq htop).2.1 y hy
    refine ⟨Finsupp.equivFunOnFinite.symm ht, funext fun j => ?_⟩
    have := hht j
    rw [hw₁] at this
    simp only [Pi.sub_apply, C.toWeight_apply, Finsupp.coe_equivFunOnFinite_symm,
      mul_comm (ht _ : ℤ)]
    omega
  obtain ⟨v, v₂, hv, hv₂, hVtop, hVlow, -⟩ := exists_fundamentalTop hC hq hV
  have hne₁ : QuantumAffine.weightSpace C q V y₁ ≠ ⊥ := by
    rw [hVtop]; simpa using hv
  have hne₂ : QuantumAffine.weightSpace C q V (y₁ - α) ≠ ⊥ := by
    rw [hVlow]; simpa using hv₂
  set M₂ := Y₁ - A with hM₂
  have hM : ∀ M, χ M ≠ 0 →
      (monomialWeight M = y₁ → M = Y₁) ∧ (monomialWeight M = y₁ - α → M = M₂) := fun M hM =>
    ⟨fun hw => eq_top_of_monomialWeight_eq hC htop hM (hw.trans hw₁.symm),
      eq_sub_aExponent_of_monomialWeight hC hq hV hM⟩
  obtain ⟨hw₂, hχ₂⟩ := coeff_qCharacter_sub_aExponent hC hq hV
  rw [← hM₂] at hw₂ hχ₂
  rw [← hy₁, ← hα] at hw₂
  rw [← hχ] at hχ₂
  have hM₂0 : χ M₂ ≠ 0 := by rw [hχ₂]; exact one_ne_zero
  -- the scalars on `w₀`
  have hwz : w₀ ∈ QuantumAffine.weightSpace C q W ω :=
    hline ▸ Submodule.mem_span_singleton_self w₀
  have hex : ∀ (X : ModuleCat.{0} (borel C q)) (m : ℕ) (y : I → ℤ),
      ∃ c : ℂ, twistedTrace C q Θ h X W m y w₀ = c • w₀ := fun X m y => by
    have := transferCoefficient_mem_weightSpace hq hΘ h X W m y hwz
    rw [hline, Submodule.mem_span_singleton] at this
    exact this.imp fun _ hc => hc.symm
  choose sc hsc using hex
  have hsceq : ∀ {X m y} {c : ℂ}, twistedTrace C q Θ h X W m y w₀ = c • w₀ →
      sc X m y = c := fun hc => smul_left_injective ℂ hw₀ ((hsc _ _ _).symm.trans hc)
  set β := Module.finBasis ℂ W
  set w : Fin (finrank ℂ W) → ℂ := ⇑(β.repr w₀)
  have hw : w ≠ 0 := fun h0 => hw₀ (β.repr.injective (Finsupp.ext fun r => by
    simpa [w] using congrFun h0 r))
  have hop : ∀ T : End ℂ W, ∀ c : ℂ, T w₀ = c • w₀ →
      (LinearMap.toMatrix β β T).mulVec w = c • w := fun T c hc => by
    rw [LinearMap.toMatrix_mulVec_repr, hc, map_smul]
    rfl
  obtain ⟨a, hcoef⟩ : ∃ a : I × ℂˣ → PowerSeries (MvPowerSeries I ℂ), ∀ x m n,
      MvPowerSeries.coeff n (PowerSeries.coeff m (a x)) =
        sc (L x.1 x.2) m (-C.toWeight fun i => (n i : ℤ)) :=
    ⟨fun x => PowerSeries.mk fun m n => sc (L x.1 x.2) m (-C.toWeight fun i => (n i : ℤ)),
      fun x m n => congrArg (MvPowerSeries.coeff n) (PowerSeries.coeff_mk m _)⟩
  set a₀ : I × ℂˣ → PowerSeries ℂ := fun x => PowerSeries.rescale (x.2 : ℂ) (g x.1) with ha₀
  set k : I → ℂ := fun j => if j = l then κ j else 0 with hk
  have heig : ∀ (x : I × ℂˣ) m,
      (PowerSeries.coeff m (transferPowerSeries C q Θ h (L x.1 x.2) W β)).mulVec
        (fun r => MvPowerSeries.C (w r)) =
      PowerSeries.coeff m (a x) • fun r => MvPowerSeries.C (w r) := by
    intro x m
    funext r
    refine MvPowerSeries.ext fun n => ?_
    have hn := congrFun (hop _ _ (hsc (L x.1 x.2) m (-C.toWeight fun i => (n i : ℤ)))) r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, hcoef,
      transferPowerSeries, PowerSeries.coeff_mk, MvPowerSeries.coeff_mul_C] at hn ⊢
    refine (Finset.sum_congr rfl fun c _ => ?_).trans hn
    rw [LinearMap.toMatrix_apply]
    rw [coeff_transferSeriesMatrix]
    rw [neg_toWeight_eq]
  have ha0 : ∀ x m, MvPowerSeries.coeff 0 (PowerSeries.coeff m (a x)) =
      PowerSeries.coeff m (a₀ x) := fun x m => by
    rw [hcoef, ha₀, PowerSeries.coeff_rescale]
    refine hsceq ?_
    simpa [← Pi.zero_def, C.toWeight_zero] using hg₀ x.1 x.2 m
  have ha1 : ∀ x m, MvPowerSeries.coeff (Finsupp.single l 1) (PowerSeries.coeff m (a x)) =
      k x.1 * PowerSeries.coeff m (a₀ x) := fun x m => by
    rw [hcoef, ha₀, PowerSeries.coeff_rescale]
    refine hsceq ?_
    simp only [hsingle, hk]
    by_cases hx : x.1 = l
    · rw [if_pos hx, ← hx]
      exact hg₁ _ _ _
    · rw [if_neg hx, zero_mul, zero_smul]
      exact hg₂ _ _ _ _ (Ne.symm hx)
  set P : List (I × ℂˣ) → ℕ → MvPowerSeries I ℂ := fun l' m =>
    PowerSeries.coeff m (l'.map a).prod
  have hP : ∀ (l' : List (I × ℂˣ)) m z, ((PowerSeries.coeff m (l'.map fun x =>
      transferPowerSeries C q Θ h (L x.1 x.2) W β).prod).map (coeffAt C z)).mulVec w =
        coeffAt C z (P l' m) • w := fun l' m z =>
    map_coeffAt_mulVec (coeff_list_prod_mulVec _ a l' (fun x _ => heig x) m) z
  -- Baxter's relation on `w₀`
  set S := χ.support.biUnion fun M => M.support
  set N := χ.support.sup fun M => M.support.sup fun x => (M x).natAbs
  have hS : ∀ x, x ∈ S ↔ ∃ M, χ M ≠ 0 ∧ M x ≠ 0 := fun x => by simp [S]
  have hN : ∀ M x, χ M ≠ 0 → |M x| ≤ N := fun M x hM => by
    by_cases hx : M x = 0
    · simp [hx]
    · rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.2 ((Finset.le_sup (f := fun x => (M x).natAbs)
        (Finsupp.mem_support_iff.2 hx)).trans (Finset.le_sup
          (f := fun M => M.support.sup fun x => (M x).natAbs) (Finsupp.mem_support_iff.2 hM)))
  set l₀ := baxterFactors C q S fun _ => (N, N)
  set lM : (I × ℂˣ →₀ ℤ) → List (I × ℂˣ) := fun M => baxterFactors C q S fun x =>
    (((N : ℤ) + M x).toNat, ((N : ℤ) - M x).toNat)
  set Y := (finite_setOf_weightSpace_ne_bot V hq).toFinset
  have hmemY : ∀ {y}, QuantumAffine.weightSpace C q V y ≠ ⊥ → y ∈ Y := fun hy =>
    (Set.Finite.mem_toFinset _).2 hy
  set e : (I → ℤ) → ℂ := fun y => Complex.exp (-h * (weightPairing C y ω : ℂ))
  have key : ∀ (ν : I → ℤ) (m : ℕ),
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ y ∈ Y,
          sc (Borel.restrict C q V) p.1 y * coeffAt C (y - ν) (P l₀ p.2) =
        ∑ M ∈ χ.support, (χ M : ℂ) *
          (e (monomialWeight M) * coeffAt C (monomialWeight M - ν) (P (lM M) m)) := by
    intro ν m
    have h1 := congrArg (Matrix.mulVec · w) (transferCoefficient_tq (h := h) hC hind hq hdet hΘ β L
      hL V S N hS hN (fun y hy => hmemY hy) m ν)
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hP,
      Matrix.mulVec_smul, hop _ _ (hsc _ _ _),
      fun M => hop _ _ (cartanFactor_apply_of_mem hq h M W hwz), smul_smul, ← Finset.sum_smul,
      ← Int.cast_smul_eq_zsmul ℂ] at h1
    refine Eq.trans ?_ ((smul_left_injective ℂ hw h1).trans ?_)
    · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun M _ => by rw [mul_comm (coeffAt C _ _)]
  have hfirst := fun l' => coeff_list_prod_of_firstOrder l a a₀ (fun x => k x.1) ha0 ha1 l'
  have hz0 : ∀ F, coeffAt C 0 F = MvPowerSeries.coeff 0 F := fun F => by
    rw [← coeffAt_toWeight hC (0 : I →₀ ℕ) F]
    simp [← Pi.zero_def, C.toWeight_zero]
  have hz1 : ∀ F, coeffAt C α F = MvPowerSeries.coeff (Finsupp.single l 1) F := fun F => by
    rw [← coeffAt_toWeight hC (Finsupp.single l 1) F, hsingle]
  -- only the two top weights are seen
  have hoff : ∀ y, QuantumAffine.weightSpace C q V y ≠ ⊥ → y ≠ y₁ → ∀ F,
      coeffAt C (y - y₁) F = 0 ∧ (y ≠ y₁ - α → coeffAt C (y - (y₁ - α)) F = 0) := by
    intro y hy hne F
    obtain ⟨n, rfl⟩ := hbelow y hy
    have hn0 : n ≠ 0 := fun h0 => hne (by simp [h0, ← Pi.zero_def, C.toWeight_zero])
    constructor
    · have := coeffAt_sub_toWeight_eq_zero hC (m := 0) (fun h0 => hn0 (le_antisymm h0 bot_le)) F
      simpa [← Pi.zero_def, C.toWeight_zero] using this
    · intro hne'
      have := coeffAt_sub_toWeight_eq_zero hC (m := Finsupp.single l 1) (n := n) (fun hle => ?_) F
      · rwa [hsingle, ← hα, ← show y₁ - C.toWeight (fun i => (n i : ℤ)) - (y₁ - α) =
          α - C.toWeight (fun i => (n i : ℤ)) by abel] at this
      · refine hne' ?_
        have hn : n = Finsupp.single l 1 := by
          obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hn0
          ext i
          have h₁ := hle i
          have h₂ := hle j
          simp only [Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply] at h₁ h₂ hj ⊢
          split_ifs at h₁ h₂ ⊢ <;> subst_vars <;> omega
        rw [hn, hsingle]
  have hαne : α ≠ 0 := fun h0 => by
    have := congrFun (hC.toWeight_injective (h0.trans C.toWeight_zero.symm)) l
    simp at this
  have h12 : y₁ ≠ y₁ - α := fun h0 => hαne (sub_eq_self.1 h0.symm)
  have hscF : ∀ m, sc (Borel.restrict C q V) m y₁ = PowerSeries.coeff m F := fun m => hsceq (hF m)
  have hscD : ∀ m, sc (Borel.restrict C q V) m (y₁ - α) = PowerSeries.coeff m D :=
    fun m => hsceq (hD m)
  have hχ₁ : χ Y₁ = 1 := htop.1
  have hsum : ∀ M, χ M ≠ 0 → ((lM M).map fun x => k x.1).sum = (l₀.map fun x => k x.1).sum := by
    intro M hM
    rw [sum_map_baxterFactors, sum_map_baxterFactors]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := abs_le.1 (hN M x hM)
    congr 2
    change ((N : ℤ) + M x).toNat + ((N : ℤ) - M x).toNat = N + N
    omega
  set Q : List (I × ℂˣ) → PowerSeries ℂ := fun l' => (l'.map a₀).prod
  have h₁ : F * Q l₀ = PowerSeries.C (e y₁) * Q (lM Y₁) := by
    refine PowerSeries.ext fun m => ?_
    have hk1 := key y₁ m
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_eq_single y₁
        (fun y hy hne => by rw [(hoff y ((Set.Finite.mem_toFinset _).1 hy) hne _).1, mul_zero])
        fun hn => absurd (hmemY hne₁) hn,
      Finset.sum_eq_single Y₁ (fun M hM' hne => ?_)
        fun hn => absurd (Finsupp.mem_support_iff.2 (by rw [hχ₁]; exact one_ne_zero)) hn] at hk1
    · simp only [hscF, hw₁, sub_self, hz0, P, (hfirst _ _).1, hχ₁, Int.cast_one, one_mul] at hk1
      rwa [PowerSeries.coeff_mul, PowerSeries.coeff_C_mul]
    · have hM0 := Finsupp.mem_support_iff.1 hM'
      rw [(hoff _ (weightSpace_ne_bot_of_coeff_ne_zero hC hq V hM0)
        (fun hh' => hne ((hM M hM0).1 hh')) _).1, mul_zero, mul_zero]
  have h₂ : D * Q l₀ = PowerSeries.C (e (y₁ - α)) * Q (lM M₂) := by
    refine PowerSeries.ext fun m => ?_
    have hk2 := key (y₁ - α) m
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_eq_add y₁ (y₁ - α) h12
        (fun y hy hne => by
          rw [(hoff y ((Set.Finite.mem_toFinset _).1 hy) hne.1 _).2 hne.2, mul_zero])
        (fun hn => absurd (hmemY hne₁) hn) fun hn => absurd (hmemY hne₂) hn,
      Finset.sum_eq_add Y₁ M₂
        (fun h0 => h12 (hw₁.symm.trans ((congrArg monomialWeight h0).trans hw₂)))
        (fun M hM' hne => ?_)
        (fun hn => absurd (Finsupp.mem_support_iff.2 (by rw [hχ₁]; exact one_ne_zero)) hn)
        fun hn => absurd (Finsupp.mem_support_iff.2 hM₂0) hn] at hk2
    · have hk1 := congrArg (PowerSeries.coeff m) h₁
      simp only [PowerSeries.coeff_C_mul] at hk1 ⊢
      rw [PowerSeries.coeff_mul] at hk1 ⊢
      simp only [hscF, hscD, hw₁, hw₂, sub_self, sub_sub_cancel, hz0, hz1, P, (hfirst _ _).1,
        (hfirst _ _).2, hχ₁, hχ₂, hsum _ (show χ Y₁ ≠ 0 by rw [hχ₁]; exact one_ne_zero),
        Int.cast_one, one_mul, Finset.sum_add_distrib, mul_left_comm _ ((l₀.map _).sum),
        ← Finset.mul_sum] at hk2
      simp only [Q] at hk1 ⊢
      rw [hk1] at hk2
      linear_combination hk2
    · have hM0 := Finsupp.mem_support_iff.1 hM'
      rw [(hoff _ (weightSpace_ne_bot_of_coeff_ne_zero hC hq V hM0)
        (fun hh' => hne.1 ((hM M hM0).1 hh')) _).2 fun hh' => hne.2 ((hM M hM0).2 hh'),
        mul_zero, mul_zero]
  -- products of units
  obtain ⟨U, hQ₀, hQU⟩ := exists_unit_prod_map_baxterFactors (C := C) (q := q) hg S N
  have hQM : ∀ M, χ M ≠ 0 → Q (lM M) = ((U * monomialRatio C q g hg M : (PowerSeries ℂ)ˣ) :
      PowerSeries ℂ) := fun M hM0 => hQU M
    (fun x hx => (hS x).2 ⟨M, hM0, Finsupp.mem_support_iff.1 hx⟩) fun x => hN M x hM0
  have hFeq : F = PowerSeries.C (e y₁) * (monomialRatio C q g hg Y₁ : PowerSeries ℂ) := by
    rw [show Q l₀ = U from hQ₀, hQM _ (by rw [hχ₁]; exact one_ne_zero), Units.val_mul] at h₁
    exact (Units.mul_left_inj U).1 (h₁.trans (by ring))
  have hDeq : D = PowerSeries.C (e (y₁ - α)) * (monomialRatio C q g hg M₂ : PowerSeries ℂ) := by
    rw [show Q l₀ = U from hQ₀, hQM _ hM₂0, Units.val_mul] at h₂
    exact (Units.mul_left_inj U).1 (h₂.trans (by ring))
  have he : e (y₁ - α) = ((qPow C q l ^ ω l : ℂˣ) : ℂ) * e y₁ := by
    have h0 : e y₁ = e (y₁ - α) * Complex.exp (-h * (weightPairing C α ω : ℂ)) := by
      simp only [e]
      rw [← Complex.exp_add, ← mul_add, ← Rat.cast_add, ← weightPairing_add_left, sub_add_cancel]
    rw [h0, exp_weightPairing_toWeight hC hh]
    rw [show (∑ i, (C.d i : ℤ) * (Pi.single l 1 : I → ℤ) i * ω i) = C.d l * ω l by
      simp [Pi.single_apply], qPow, ← zpow_natCast q, ← zpow_mul, mul_left_comm,
      ← Units.val_mul, zpow_neg, mul_inv_cancel, Units.val_one, mul_one]
  refine ⟨hFeq, ?_⟩
  rw [hDeq, hFeq, he, hM₂, sub_eq_add_neg, monomialRatio_add, Units.val_mul, map_mul]
  ring

end GarsideBaxter.Transfer
