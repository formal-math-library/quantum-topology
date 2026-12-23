/-
Baxter's TQ relation between joint eigenvalues of transfer matrices.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.Relations
import Canon.Lemmas.GarsideBaxter.Prefundamental.Character
import Canon.Lemmas.GarsideBaxter.Prefundamental.QCharacterShape
import Canon.Lemmas.GarsideBaxter.Transfer.GradingTwist
import Canon.Lemmas.GarsideBaxter.Transfer.HighestMonomial
import Canon.Lemmas.GarsideBaxter.Transfer.LaurentEvaluation
import Canon.Lemmas.GarsideBaxter.Transfer.TensorSeries
import Mathlib.RingTheory.LaurentSeries

/-!
# The TQ relation

Baxter's relation between q-characters holds between traces over weight spaces, hence between the
coefficients of the transfer matrices: at every weight and every power of `z` the transfer matrix
of a type 1 module `V` times those of enough `L^+_{i,b}` is the sum over the monomials of `χ_q(V)`
of Cartan factors times products of those of the `L^+_{i,b}`.  So, at a point of the torus
compatible with the `y_i`, the eigenvalue of `t_V` on a joint eigenvector is the q-character of `V`
with `Y_{i,b}` replaced by `u_i q^{-(ω_i, ·)}` times a ratio of the eigenvalue series of
`L^+_{i,1}`.

## Main declarations

* `GarsideBaxter.Transfer.baxterFactors`.
* `GarsideBaxter.Transfer.transferCoefficient_tq`.
* `GarsideBaxter.Transfer.tq_mul`, `tq_eigen`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO IsSimpleOfLWeight constantLWeight
  prefundamentalLWeight weightCharacter)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The parameters of the factors `L^+_{i,b/q_i}` and `L^+_{i,b q_i}` of Baxter's relation, with
multiplicities `e`. -/
noncomputable def baxterFactors (S : Finset (I × ℂˣ)) (e : I × ℂˣ → ℕ × ℕ) : List (I × ℂˣ) :=
  S.toList.flatMap fun x => List.replicate (e x).1 (x.1, x.2 * (q ^ C.d x.1)⁻¹) ++
    List.replicate (e x).2 (x.1, x.2 * q ^ C.d x.1)

variable {C q}

omit [Fintype I] [DecidableEq I] in
/-- The product over the factors of Baxter's relation. -/
theorem prod_map_baxterFactors {R : Type*} [CommMonoid R] (S : Finset (I × ℂˣ))
    (e : I × ℂˣ → ℕ × ℕ) (f : I × ℂˣ → R) :
    ((baxterFactors C q S e).map f).prod = ∏ x ∈ S,
      f (x.1, x.2 * (q ^ C.d x.1)⁻¹) ^ (e x).1 * f (x.1, x.2 * q ^ C.d x.1) ^ (e x).2 := by
  rw [← Finset.prod_map_toList, baxterFactors, List.map_flatMap]
  induction S.toList with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.prod_cons, List.prod_append, List.map_append,
      List.map_replicate, List.prod_replicate] at ih ⊢
    rw [ih]

omit [DecidableEq I] in
/-- Scalars pass through the coefficients at a weight. -/
theorem map_coeffAt_C_mul {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (P : Matrix n n (MvPowerSeries I ℂ)) (z : I → ℤ) :
    (A.map MvPowerSeries.C * P).map (coeffAt C z) = A * P.map (coeffAt C z) := by
  refine Matrix.ext fun r c => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [coeffAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs <;> simp

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {e₀ : borel C q} {f₀ : QuantumLoop C q} (hdet : DetectsLowering C q e₀ f₀)
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
  {h : ℂ} {W : TypeOneModule C q} {D : ℕ} (b : Module.Basis (Fin D) ℂ W)

include hC hind hq

/-- **A relation between q-characters holds between transfer coefficients.** -/
theorem transferCoefficient_eq_sum {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    {X : ModuleCat.{0} (borel C q)} (hX : IsCategoryO C q X)
    (T : ι → ModuleCat.{0} (borel C q)) (hT : ∀ i ∈ s, IsCategoryO C q (T i))
    (hχ : GarsideBaxter.Borel.qCharacter C q X =
      ∑ i ∈ s, c i • GarsideBaxter.Borel.qCharacter C q (T i)) (m : ℕ) (ν : I → ℤ) :
    twistedTrace C q Θ h X W m ν =
      ∑ i ∈ s, c i • twistedTrace C q Θ h (T i) W m ν := by
  classical
  have hrel := sum_spaceTrace_eq_zero hC hind hq (Finset.insertNone s)
    (fun o => o.elim 1 fun i => -c i) (fun o => o.elim X T) (fun o ho => by
      rcases o with _ | i
      exacts [hX, hT i (Finset.some_mem_insertNone.1 ho)])
    (by
      rw [Finset.sum_insertNone]
      change (1 : ℤ) • GarsideBaxter.Borel.qCharacter C q X +
        ∑ i ∈ s, -c i • GarsideBaxter.Borel.qCharacter C q (T i) = 0
      rw [hχ]
      simp [neg_smul])
    (weightCharacter C q ν)
  rw [Finset.sum_insertNone] at hrel
  simp only [Option.elim_none, Option.elim_some, one_smul, neg_smul, Finset.sum_neg_distrib,
    add_neg_eq_zero] at hrel
  simp only [transferCoefficient_def, ← smul_mul_assoc, ← Finset.sum_mul]
  congr 1
  induction Θ (imaginaryDegree C m) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  | tmul x y =>
    simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.lsmul_apply,
      weightTrace_eq, hrel, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_smul, smul_assoc]

/-- The weights of `L^+_{i,a}` lie in `-Q⁺`. -/
theorem isBelowZero_prefundamental {X : ModuleCat.{0} (borel C q)} {i : I} {a : ℂˣ}
    (hX : IsSimpleOfLWeight C q X (prefundamentalLWeight i a 1)) : IsBelowZero C q X := by
  intro ω hω
  obtain ⟨n, rfl⟩ := exists_eq_rootWeight_of_ne_bot hC hind hq hX hω
  exact ⟨Finsupp.equivFunOnFinite.symm n, by
    rw [GarsideBaxter.Borel.rootWeight, C.toWeight_neg]; simp⟩

include hdet hΘ
variable (L : I → ℂˣ → ModuleCat.{0} (borel C q))
  (hL : ∀ i a, IsSimpleOfLWeight C q (L i a) (prefundamentalLWeight i a 1))
include hL

/-- **The TQ relation between transfer coefficients.** -/
theorem transferCoefficient_tq (V : TypeOneModule C q) (S : Finset (I × ℂˣ)) (N : ℕ)
    (hS : ∀ x, x ∈ S ↔ ∃ M, (QuantumAffine.qCharacter C q V).coeff M ≠ 0 ∧ M x ≠ 0)
    (hN : ∀ M x, (QuantumAffine.qCharacter C q V).coeff M ≠ 0 → |M x| ≤ N)
    {Y : Finset (I → ℤ)} (hY : ∀ y, QuantumAffine.weightSpace C q V y ≠ ⊥ → y ∈ Y)
    (m : ℕ) (ν : I → ℤ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ y ∈ Y,
        LinearMap.toMatrix b b
            (twistedTrace C q Θ h (Borel.restrict C q V) W p.1 y) *
          (PowerSeries.coeff p.2 ((baxterFactors C q S fun _ => (N, N)).map fun x =>
            transferPowerSeries C q Θ h (L x.1 x.2) W b).prod).map (coeffAt C (y - ν)) =
      ∑ M ∈ (QuantumAffine.qCharacter C q V).coeff.support,
        (QuantumAffine.qCharacter C q V).coeff M •
          (LinearMap.toMatrix b b (cartanFactor C q h (monomialWeight M) W) *
            (PowerSeries.coeff m ((baxterFactors C q S fun x =>
              (((N : ℤ) + M x).toNat, ((N : ℤ) - M x).toNat)).map fun x =>
                transferPowerSeries C q Θ h (L x.1 x.2) W b).prod).map
              (coeffAt C (monomialWeight M - ν))) := by
  classical
  set LL : I × ℂˣ → ModuleCat.{0} (borel C q) := fun x => L x.1 x.2
  have hfac : ∀ l : List (I × ℂˣ), ∀ X ∈ l.map LL, IsCategoryO C q X ∧ IsBelowZero C q X := by
    intro l X hX
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hX
    exact ⟨GarsideBaxter.Borel.IsSimpleOfLWeight.isCategoryO hC hind hq
      (Baxter.isRationalLWeight_prefundamentalLWeight _ _) (hL _ _),
      isBelowZero_prefundamental hC hind hq (hL _ _)⟩
  have hex := fun l : List (I × ℂˣ) => exists_tensor_transferPowerSeries (h := h) hC hind hq b hΘ
    hdet (l.map LL) (hfac l)
  choose T' hT' hTO' hTb' hser using hex
  choose one honeO hone1 hone using fun y : I → ℤ =>
    Baxter.exists_constant_finrank_one hC hind hq (weightCharacter C q y)
  set e₀' : I × ℂˣ → ℕ × ℕ := fun _ => (N, N)
  set e : (I × ℂˣ →₀ ℤ) → I × ℂˣ → ℕ × ℕ := fun M x =>
    (((N : ℤ) + M x).toNat, ((N : ℤ) - M x).toNat)
  have hVO := Baxter.isCategoryO_restrict V
  obtain ⟨T₀, hT₀⟩ := GarsideBaxter.Borel.exists_tensorProduct hC hind hq
    ![QuantumAffine.Borel.restrict C q V, T' (baxterFactors C q S e₀')]
  choose TM hTM using fun M : I × ℂˣ →₀ ℤ => GarsideBaxter.Borel.exists_tensorProduct hC hind hq
    ![one (monomialWeight M), T' (baxterFactors C q S (e M))]
  have hwt : ∀ M, (QuantumAffine.qCharacter C q V).coeff M ≠ 0 →
      (fun i => ∑ x ∈ S, if x.1 = i then M x else 0) = monomialWeight M :=
    fun M hM => funext fun i => by
    rw [monomialWeight_apply, Finsupp.sum_of_support_subset _ (fun x hx => (hS x).2
      ⟨M, hM, Finsupp.mem_support_iff.1 hx⟩) _ fun x _ => by simp]
  obtain ⟨hT₀O, hTMO, hχ⟩ := Baxter.qCharacter_baxter hC hind hq
    (fun i a M hMO hM => ⟨Prefundamental.qCharacter_eq_lCharacterMul_of_shape hC hind hq hMO
      (fun j => Prefundamental.constantCoeff_prefundamentalLWeight i j a 1)
      fun _ hΦ => Prefundamental.exists_eq_mul_constantLWeight hC hind hq hM hMO hΦ,
      fun b M' _ hM' => Prefundamental.character_eq_of_prefundamental hC hind hq hM hM'⟩)
    V S N hS hN L hL one hone
    (QuantumAffine.Borel.restrict C q V :: (baxterFactors C q S e₀').map LL) T₀
    (List.Perm.of_eq (by simp [baxterFactors, e₀', LL, List.map_flatMap]))
    (Baxter.isTensorProduct_cons (M := (QuantumAffine.Borel.restrict C q V ::
      (baxterFactors C q S e₀').map LL).get) (hT' _) hT₀)
    (fun M => one (monomialWeight M) :: (baxterFactors C q S (e M)).map LL) TM
    (fun M hM => ⟨List.Perm.of_eq (by simp [hwt M hM, baxterFactors, e, LL, List.map_flatMap]),
      Baxter.isTensorProduct_cons (M := (one (monomialWeight M) ::
        (baxterFactors C q S (e M)).map LL).get) (hT' _) (hTM M)⟩)
  have key := congrArg (LinearMap.toMatrix b b)
    (transferCoefficient_eq_sum (Θ := Θ) (h := h) (W := W) hC hind hq _ _ hT₀O TM hTMO hχ m ν)
  have hlow : ∀ (l : List (I × ℂˣ)) (k : ℕ) (z : I → ℤ), LinearMap.toMatrix b b
      (twistedTrace C q Θ h (T' l) W k z) =
        (PowerSeries.coeff k (l.map fun x => transferPowerSeries C q Θ h (L x.1 x.2) W b).prod).map
          (coeffAt C (-z)) := by
    intro l k z
    have h' := coeffAt_transferSeriesMatrix (Θ := Θ) (h := h) hC hq b (hTb' l) k (-z)
    rw [neg_neg] at h'
    rw [← h', show (loweringSeries C b (twistedTrace C q Θ h (T' l) W k)) =
      PowerSeries.coeff k (transferPowerSeries C q Θ h (T' l) W b) by
        rw [transferPowerSeries, PowerSeries.coeff_mk], hser, List.map_map]
    rfl
  have hlhs : twistedTrace C q Θ h T₀ W m ν =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ y ∈ Y,
        twistedTrace C q Θ h (QuantumAffine.Borel.restrict C q V) W p.1 y *
          twistedTrace C q Θ h (T' (baxterFactors C q S e₀')) W p.2 (ν - y) := by
    have hmem : ∀ ω,
        QuantumAffine.Borel.weightSpace C q (QuantumAffine.Borel.restrict C q V) ω ≠ ⊥ →
        ∃ y, ω = weightCharacter C q y := fun _ =>
      Baxter.exists_eq_weightCharacter_of_weightSpace_restrict_ne_bot V
    rw [transferCoefficient_tensor hC hq hdet hΘ h hVO (hTO' _) hT₀O hT₀ hmem W m ν
      (S := Y.map ⟨fun y => (y, ν - y), fun _ _ he => congrArg Prod.fst he⟩)
      (fun p hp => by obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hp; exact add_sub_cancel y ν)
      fun y₁ y₂ hy h1 _ => Finset.mem_map.2 ⟨y₁, hY y₁ fun hbot => h1 (by
        rw [Baxter.weightSpace_restrict, hbot, Submodule.map_bot]),
          Prod.ext rfl (eq_sub_of_add_eq' hy).symm⟩]
    simp only [Finset.sum_map]
    rfl
  have hrhs : ∀ M, M ∈ (QuantumAffine.qCharacter C q V).coeff.support →
      twistedTrace C q Θ h (TM M) W m ν = cartanFactor C q h (monomialWeight M) W *
        twistedTrace C q Θ h (T' (baxterFactors C q S (e M))) W m
          (ν - monomialWeight M) := by
    intro M hM
    have huniq := (weightSpace_of_finrank_eq_one (hone1 (monomialWeight M))
      (Baxter.weightSpace_ne_bot_of_constant (hone (monomialWeight M)))).2
    rw [transferCoefficient_tensor hC hq hdet hΘ h (honeO _) (hTO' _) (hTMO M hM) (hTM M)
      (fun ω hω => ⟨_, huniq ω hω⟩) W m ν (S := {(monomialWeight M, ν - monomialWeight M)})
      (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact add_sub_cancel _ ν)
      fun y₁ y₂ hy h1 _ => Finset.mem_singleton.2 (by
        obtain rfl := weightCharacter_injective hq (huniq _ h1)
        exact Prod.ext rfl (eq_sub_of_add_eq' hy))]
    rw [Finset.sum_eq_single (0, m) (fun p hp hne => ?_) (by simp)]
    · rw [Finset.sum_singleton, transferCoefficient_constant hC hind hq hΘ (hone _),
        if_pos ⟨rfl, rfl⟩]
    · rw [Finset.sum_singleton, transferCoefficient_constant hC hind hq hΘ (hone _),
        if_neg fun h' => hne (Prod.ext h'.1 ?_), zero_mul]
      simpa [h'.1] using Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [hlhs, map_sum, map_sum] at key
  refine (Finset.sum_congr rfl fun p _ => ?_).trans
    (key.trans (Finset.sum_congr rfl fun M hM => ?_))
  · rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [LinearMap.toMatrix_mul, hlow, neg_sub]
  · rw [map_zsmul, hrhs M hM, LinearMap.toMatrix_mul, hlow, neg_sub]

variable {Ω : Type*} [Field Ω] [Algebra ℂ Ω] (φ : MvPowerSeries I ℂ →ₐ[ℂ] Ω) {v : I → Ωˣ}
  (hv : ∀ n : I → ℕ, ((∏ i, v i ^ C.toWeight (fun i => (n i : ℤ)) i : Ωˣ) : Ω) *
    ∏ i, φ (MvPowerSeries.X i) ^ n i = 1)
  {w : Fin D → Ω} (hw : w ≠ 0) {z : I → ℤ}
  (hz : ∀ y, ((LinearMap.toMatrix b b (cartanFactor C q h y W)).map (algebraMap ℂ Ω)).mulVec w =
    algebraMap ℂ Ω (Complex.exp (-h * (weightPairing C y z : ℂ))) • w)
  {θ : I → PowerSeries Ω}
  (hθ : ∀ j m, ((loweringSeries C b (twistedTrace C q Θ h (L j 1) W m)).map φ).mulVec w =
    PowerSeries.coeff m (θ j) • w)
  (V : TypeOneModule C q) {μ : ℕ → Ω}
  (hμ : ∀ m, (∑ y ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset,
    ((∏ i, v i ^ y i : Ωˣ) : Ω) • (LinearMap.toMatrix b b
      (twistedTrace C q Θ h (Borel.restrict C q V) W m y)).map (algebraMap ℂ Ω)).mulVec w =
        μ m • w)
include hv hw hz hθ hμ

/-- **The TQ relation between eigenvalues**, cross-multiplied. -/
theorem tq_mul (S : Finset (I × ℂˣ)) (N : ℕ)
    (hS : ∀ x, x ∈ S ↔ ∃ M, (QuantumAffine.qCharacter C q V).coeff M ≠ 0 ∧ M x ≠ 0)
    (hN : ∀ M x, (QuantumAffine.qCharacter C q V).coeff M ≠ 0 → |M x| ≤ N) :
    PowerSeries.mk μ * ∏ x ∈ S,
        PowerSeries.rescale (algebraMap ℂ Ω ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)) (θ x.1) ^ N *
          PowerSeries.rescale (algebraMap ℂ Ω ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)) (θ x.1) ^ N =
      ∑ M ∈ (QuantumAffine.qCharacter C q V).coeff.support,
        (QuantumAffine.qCharacter C q V).coeff M •
          (PowerSeries.C (((∏ i, v i ^ monomialWeight M i : Ωˣ) : Ω) *
              algebraMap ℂ Ω (Complex.exp (-h * (weightPairing C (monomialWeight M) z : ℂ)))) *
            ∏ x ∈ S,
              PowerSeries.rescale (algebraMap ℂ Ω ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)) (θ x.1) ^
                  ((N : ℤ) + M x).toNat *
                PowerSeries.rescale (algebraMap ℂ Ω ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)) (θ x.1) ^
                  ((N : ℤ) - M x).toNat) := by
  classical
  set α : I × ℂˣ → PowerSeries Ω := fun x => PowerSeries.rescale (algebraMap ℂ Ω (x.2 : ℂ)) (θ x.1)
  set P : List (I × ℂˣ) → PowerSeries (Matrix (Fin D) (Fin D) (MvPowerSeries I ℂ)) := fun l =>
    (l.map fun x => transferPowerSeries C q Θ h (L x.1 x.2) W b).prod
  set ψ : Matrix (Fin D) (Fin D) (MvPowerSeries I ℂ) →+* Matrix (Fin D) (Fin D) Ω :=
    (φ : MvPowerSeries I ℂ →+* Ω).mapMatrix
  have heig : ∀ (l : List (I × ℂˣ)) (k : ℕ),
      (ψ (PowerSeries.coeff k (P l))).mulVec w = PowerSeries.coeff k (l.map α).prod • w := by
    intro l k
    have := coeff_list_prod_mulVec (w := w)
      (fun x : I × ℂˣ => PowerSeries.map ψ (transferPowerSeries C q Θ h (L x.1 x.2) W b)) α l
      (fun x _ m => ?_) k
    · rw [← PowerSeries.coeff_map, map_list_prod, List.map_map]
      exact this
    · rw [PowerSeries.coeff_map, transferPowerSeries, PowerSeries.coeff_mk,
        transferSeriesMatrix_of_isGradingTwist
          (isGradingTwist_prefundamental hC hind hq x.1 (hL x.1 1) (hL x.1 x.2)) hΘ h W b m,
        PowerSeries.coeff_rescale, mul_smul, ← hθ x.1 m, RingHom.mapMatrix_apply,
        show (MvPowerSeries.C ((x.2 : ℂ) ^ m) : MvPowerSeries I ℂ) =
          algebraMap ℂ (MvPowerSeries I ℂ) ((x.2 : ℂ) ^ m) from rfl, algebraMap_smul,
        ← map_pow, algebraMap_smul, ← Matrix.smul_mulVec]
      congr 1
      ext r c
      exact map_smul φ _ _
  have hscal : ∀ (A : Matrix (Fin D) (Fin D) ℂ) (k : ℕ) (l : List (I × ℂˣ)),
      (ψ (A.map MvPowerSeries.C * PowerSeries.coeff k (P l))).mulVec w =
        PowerSeries.coeff k (l.map α).prod • (A.map (algebraMap ℂ Ω)).mulVec w := fun A k l => by
    rw [map_mul, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
    congr 2
    ext r c
    exact φ.commutes (A r c)
  set χ := (QuantumAffine.qCharacter C q V).coeff
  set Y₀ := (finite_setOf_weightSpace_ne_bot V hq).toFinset with hY₀
  set Y := Y₀ ∪ χ.support.image monomialWeight
  have hY : ∀ y, QuantumAffine.weightSpace C q V y ≠ ⊥ → y ∈ Y := fun y hy =>
    Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hy)
  set A : ℕ → (I → ℤ) → Matrix (Fin D) (Fin D) ℂ := fun k y =>
    LinearMap.toMatrix b b (twistedTrace C q Θ h (Borel.restrict C q V) W k y)
  set l₀ := baxterFactors C q S fun _ => (N, N)
  set lM : (I × ℂˣ →₀ ℤ) → List (I × ℂˣ) := fun M => baxterFactors C q S fun x =>
    (((N : ℤ) + M x).toNat, ((N : ℤ) - M x).toNat)
  set K : (I × ℂˣ →₀ ℤ) → Matrix (Fin D) (Fin D) ℂ := fun M =>
    LinearMap.toMatrix b b (cartanFactor C q h (monomialWeight M) W)
  -- the two sides as combinations of shifted series in the `y_i`
  have hmat : ∀ m, ∑ y ∈ Y, ((∏ i, v i ^ y i : Ωˣ) : Ω) •
      ψ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (A p.1 y).map MvPowerSeries.C * PowerSeries.coeff p.2 (P l₀)) =
      ∑ y ∈ Y, ((∏ i, v i ^ y i : Ωˣ) : Ω) • ψ (∑ M ∈ χ.support.filter (monomialWeight · = y),
        χ M • ((K M).map MvPowerSeries.C * PowerSeries.coeff m (P (lM M)))) := by
    intro m
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ψ, RingHom.mapMatrix_apply,
      Matrix.map_apply]
    refine sum_weight_mul_eq hC (φ : MvPowerSeries I ℂ →+* Ω) v hv Y _ _ fun ν => ?_
    simp only [finsum_coeff_eq_coeffAt hC]
    have key := congrFun (congrFun (transferCoefficient_tq (h := h) hC hind hq hdet hΘ b L hL V
      S N hS hN hY m ν) r) c
    rw [Finset.sum_comm] at key
    simp only [← map_coeffAt_C_mul, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      ← map_zsmul (coeffAt C _)] at key
    simp only [map_sum]
    refine key.trans (((Finset.sum_fiberwise_of_maps_to (g := monomialWeight)
      (t := Y) (fun M hM => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hM)) _).symm).trans
        ?_)
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun M hM => ?_
    simp only [K, (Finset.mem_filter.1 hM).2]
    rfl
  refine PowerSeries.ext fun m => smul_left_injective Ω hw ?_
  change PowerSeries.coeff m _ • w = PowerSeries.coeff m _ • w
  have hsum := congrArg (Matrix.mulVec · w) (hmat m)
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, map_sum, map_zsmul, hscal] at hsum
  simp only [map_sum, map_zsmul, PowerSeries.coeff_C_mul]
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, Finset.sum_smul]
  have h₀ : (l₀.map α).prod = ∏ x ∈ S,
      PowerSeries.rescale (algebraMap ℂ Ω ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)) (θ x.1) ^ N *
        PowerSeries.rescale (algebraMap ℂ Ω ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)) (θ x.1) ^ N := by
    simp [l₀, prod_map_baxterFactors, α]
  have hMp : ∀ M, (∏ x ∈ S,
      PowerSeries.rescale (algebraMap ℂ Ω ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)) (θ x.1) ^
          ((N : ℤ) + M x).toNat *
        PowerSeries.rescale (algebraMap ℂ Ω ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)) (θ x.1) ^
          ((N : ℤ) - M x).toNat) = ((lM M).map α).prod := fun M => by
    simp [lM, prod_map_baxterFactors, α]
  rw [← h₀]
  simp only [hMp]
  calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (μ p.1 * PowerSeries.coeff p.2 (l₀.map α).prod) • w
      = ∑ y ∈ Y, ((∏ i, v i ^ y i : Ωˣ) : Ω) • ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          PowerSeries.coeff p.2 (l₀.map α).prod • ((A p.1 y).map (algebraMap ℂ Ω)).mulVec w := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_comm, mul_smul, ← hμ p.1, Matrix.sum_mulVec, Finset.smul_sum,
          Finset.sum_subset (Finset.subset_union_left (s₂ := χ.support.image monomialWeight))]
        · exact Finset.sum_congr rfl fun y _ => by rw [Matrix.smul_mulVec, smul_comm]
        · intro y _ hy
          have hbot : QuantumAffine.weightSpace C q V y = ⊥ :=
            not_not.1 fun hne => hy ((Set.Finite.mem_toFinset _).2 hne)
          simp [transferCoefficient_eq_zero h _ W p.1 (by
            rw [Baxter.weightSpace_restrict, hbot, Submodule.map_bot] :
              QuantumAffine.Borel.weightSpace C q (QuantumAffine.Borel.restrict C q V) _ = ⊥)]
    _ = ∑ y ∈ Y, ((∏ i, v i ^ y i : Ωˣ) : Ω) • ∑ M ∈ χ.support.filter (monomialWeight · = y),
          χ M • (PowerSeries.coeff m ((lM M).map α).prod • ((K M).map (algebraMap ℂ Ω)).mulVec w) :=
        hsum
    _ = ∑ M ∈ χ.support, (χ M • (((∏ i, v i ^ monomialWeight M i : Ωˣ) : Ω) *
          algebraMap ℂ Ω (Complex.exp (-h * (weightPairing C (monomialWeight M) z : ℂ))) *
            PowerSeries.coeff m ((lM M).map α).prod)) • w := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := χ.support) (g := monomialWeight) (t := Y)
          fun M hM => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hM)]
        simp only [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun M hM => ?_
        rw [hz, (Finset.mem_filter.1 hM).2, smul_assoc, smul_smul, smul_comm, smul_smul]
        congr 2
        ring

/-- **The TQ relation between eigenvalues.** The eigenvalue series of `t_V` is the q-character of
`V` with `Y_{i,b}` replaced by `v_i q^{-(ω_i, z)} θ_i(b z / q_i) / θ_i(b z q_i)`. -/
theorem tq_eigen (hθ0 : ∀ j, PowerSeries.constantCoeff (θ j) ≠ 0) :
    HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.mk μ) =
      (QuantumAffine.qCharacter C q V).coeff.sum fun M c => (c : LaurentSeries Ω) *
        (HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.C
            (((∏ i, v i ^ monomialWeight M i : Ωˣ) : Ω) *
              algebraMap ℂ Ω (Complex.exp (-h * (weightPairing C (monomialWeight M) z : ℂ))))) *
          M.prod fun x e =>
            (HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.rescale
                (algebraMap ℂ Ω ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)) (θ x.1)) /
              HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.rescale
                (algebraMap ℂ Ω ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)) (θ x.1))) ^ e) := by
  classical
  set χ := (QuantumAffine.qCharacter C q V).coeff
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
  have key := congrArg (HahnSeries.ofPowerSeries ℤ Ω)
    (tq_mul hC hind hq hdet hΘ b L hL φ hv hw hz hθ V hμ S N hS hN)
  set P : I × ℂˣ → LaurentSeries Ω := fun x => HahnSeries.ofPowerSeries ℤ Ω
    (PowerSeries.rescale (algebraMap ℂ Ω ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)) (θ x.1))
  set Q : I × ℂˣ → LaurentSeries Ω := fun x => HahnSeries.ofPowerSeries ℤ Ω
    (PowerSeries.rescale (algebraMap ℂ Ω ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)) (θ x.1))
  have hne : ∀ x, P x ≠ 0 ∧ Q x ≠ 0 := fun x => by
    refine ⟨?_, ?_⟩ <;>
    · refine (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 fun h0 => hθ0 x.1 ?_
      simpa [PowerSeries.coeff_rescale] using congrArg (PowerSeries.coeff 0) h0
  have hD : ∏ x ∈ S, P x ^ N * Q x ^ N ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ =>
    mul_ne_zero (pow_ne_zero _ (hne x).1) (pow_ne_zero _ (hne x).2)
  simp only [map_mul (HahnSeries.ofPowerSeries ℤ Ω), map_prod,
    map_pow (HahnSeries.ofPowerSeries ℤ Ω),
    map_sum, map_zsmul] at key
  refine mul_right_cancel₀ hD (key.trans ?_)
  rw [Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [zsmul_eq_mul, mul_assoc, mul_assoc]
  congr 2
  rw [Finsupp.prod_of_support_subset M (fun x hx => (hS x).2
      ⟨M, Finsupp.mem_support_iff.1 hM, Finsupp.mem_support_iff.1 hx⟩) _ (fun x _ => zpow_zero _),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  obtain ⟨hp, hm⟩ : 0 ≤ (N : ℤ) + M x ∧ 0 ≤ (N : ℤ) - M x := by
    have := abs_le.1 (hN M x (Finsupp.mem_support_iff.1 hM))
    omega
  obtain ⟨hP, hQ⟩ := hne x
  change P x ^ _ * Q x ^ _ = (P x / Q x) ^ M x * (P x ^ N * Q x ^ N)
  generalize P x = a at hP ⊢
  generalize Q x = c at hQ ⊢
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hp,
    Int.toNat_of_nonneg hm, zpow_add₀ hP, zpow_sub₀ hQ, div_zpow]
  ring

end GarsideBaxter.Transfer
