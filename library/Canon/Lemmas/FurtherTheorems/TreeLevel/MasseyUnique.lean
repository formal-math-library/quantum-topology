/-
Massey products of a space whose group is free up to a term of the lower central series.
-/
import Canon.Lemmas.Checks.MasseyProduct
import Canon.Lemmas.FurtherTheorems.JohnsonMassey.CupCap
import Canon.Lemmas.FurtherTheorems.MasseyInvariant.Exact
import Canon.Lemmas.FurtherTheorems.TreeLevel.MasseyOfLabels

/-!
# Massey products of a space with an `n`-equivalence

Let `p : F → π₁(M)` be a homomorphism of a free group that is bijective modulo the `n`-th terms of
the lower central series, `n ≥ 2`.  The Massey products of fewer than `n` classes of `H¹(M; ℤ)`
vanish, so that the product of `n` classes is a single class.

## Main results

* `FurtherTheorems.TreeLevel.eq_zero_of_isMasseyProduct`: the products of less than `n` classes.
* `FurtherTheorems.TreeLevel.existsUnique_isMasseyProduct`: the products of `n` classes.
* `FurtherTheorems.TreeLevel.sum_kronecker_eq`: the values of these classes on a cycle.
* `FurtherTheorems.TreeLevel.sum_kronecker_cupProduct_eq`: the coefficients of the Massey invariant.
-/

open CategoryTheory AlgebraicTopology Simplicial
open AlgebraicTopology.Massey (level)
open FurtherTheorems.JohnsonMassey

namespace FurtherTheorems.TreeLevel

variable {M : Type} [TopologicalSpace M] [PathConnectedSpace M] {x : M} {F : Type} [Group F]
  {X : Type} (b : FreeGroupBasis X F) {p : F →* FundamentalGroup M x} {k : ℕ}

include b in
/-- **Short Massey products vanish.** -/
theorem eq_zero_of_isMasseyProduct
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    {n : ℕ} (hn : 1 < n) (hnk : n < k + 1) (v : Fin n → singularCohomologyB ℤ M ℤ 1)
    {m : singularCohomologyB ℤ M ℤ 2} (hm : IsMasseyProduct v m) : m = 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain ⟨ℓ, hℓ⟩ := EdgeLabel.exists_isLifting hp
    obtain ⟨θ, hθ, -, a, φ, hφm, hφ⟩ :=
      exists_isMasseyProduct_corner b hℓ (j := j) (by omega) (by omega) v
    refine (Checks.MasseyProduct.eq_of_isMasseyProduct hn
      (fun i h1 h2 v m h => ih i h2 h1 (h2.trans hnk) v h) hm hφm).trans ?_
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_singularCoboundaries_succ.2 ⟨a, ?_⟩)
    refine funext fun σ => (sub_zero _).symm.trans (Eq.trans ?_ (hφ σ).symm)
    refine congrArg (_ - ·) ?_
    have h := (Massey.map_lowerCentralSeries_le_level θ hθ (j + 1) _
      (Subgroup.lowerCentralSeries_antitone _ (by omega : j + 1 ≤ k) (hℓ.2 σ))) 0
        (Fin.last (j + 1)) (by simp)
    exact (h.1.trans (Matrix.one_apply_ne (Fin.last_pos).ne)).symm

include b in
/-- **The Massey product of `n` classes is a single class.** -/
theorem existsUnique_isMasseyProduct (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (v : Fin (k + 1) → singularCohomologyB ℤ M ℤ 1) : ∃! m, IsMasseyProduct v m :=
  Checks.MasseyProduct.existsUnique_isMasseyProduct (Nat.lt_succ_of_le hk)
    (fun _ h1 h2 v _ => eq_zero_of_isMasseyProduct b hp h1 h2 v) v

/-- **The dual basis.**  The first cohomology has the classes dual to the free basis. -/
theorem exists_dualClass [DecidableEq X] (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k))) :
    ∃ U : X → singularCohomologyB ℤ M ℤ 1, ∀ y z, singularCohomologyB.kronecker ℤ M ℤ 1 (U y)
      (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
        (Additive.ofMul (p (b z)))) = if z = y then 1 else 0 := by
  let e := MulEquiv.ofBijective _ (EdgeLabel.bijective_abelianization hk hp)
  let χ : X → (F →* Multiplicative ℤ) := fun y =>
    b.lift fun z => Multiplicative.ofAdd (if z = y then 1 else 0)
  let E := singularCohomologyOneEquivHom ℤ M ℤ x
  refine ⟨fun y => E.symm (MonoidHom.toAdditiveLeft
    (((Abelianization.lift (χ y)).comp e.symm.toMonoidHom).comp Abelianization.of)),
    fun y z => (kronecker_loopClass_eq _ _).trans
      ((DFunLike.congr_fun (E.apply_symm_apply _) _).trans ?_)⟩
  have h1 : e.symm (Abelianization.of (p (b z))) = Abelianization.of (b z) :=
    e.symm_apply_apply (Abelianization.of (b z))
  refine congrArg Multiplicative.toAdd ((congrArg (Abelianization.lift (χ y)) h1).trans ?_)
  rw [Abelianization.lift_apply_of]
  exact congrFun (b.lift.symm_apply_apply _) z

/-- **The values of the Massey products on a cycle.**  For a cycle `c` the values of the products
`⟨U_I⟩` are the coefficients of minus the Lie element of the defects of labels along `c`. -/
theorem sum_kronecker_eq [Fintype X] [DecidableEq X] (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    {Φ : Additive (Group.lowerCentralPiece F k) ≃+ FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    (hΦ : b.IsLieClassEquiv k Φ) {ℓ : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → F}
    {K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k)}
    (hℓ : EdgeLabel.IsLifting p k ℓ)
    (hK : ∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
      QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
          (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹))
    {U : X → singularCohomologyB ℤ M ℤ 1}
    (hU : ∀ y z, singularCohomologyB.kronecker ℤ M ℤ 1 (U y)
      (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
        (Additive.ofMul (p (b z)))) = if z = y then 1 else 0)
    {m : (Fin (k + 1) → X) → singularCohomologyB ℤ M ℤ 2}
    (hm : ∀ I, IsMasseyProduct (fun r => U (I r)) (m I))
    {c : singularChain M 2} (hc : singularChainBoundary M 2 c = 0) :
    ∑ I, singularCohomologyB.kronecker ℤ M ℤ 2 (m I) (cycleClass ℤ (singularChainComplexB ℤ M) 2
        ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) •
          (List.ofFn fun r => FreeAlgebra.ι ℤ (I r)).prod =
      -FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (K c)) := by
  rw [eq_sum_repr_smul_prod (FreeLieAlgebra.toFreeAlgebra_mem_gradedPart (Φ (K c)).2),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  obtain ⟨m', hm', hval⟩ := exists_isMasseyProduct_of_labels b hk hΦ hℓ hK hU I
  rw [← neg_smul, ← hval c hc, (existsUnique_isMasseyProduct b hk hp _).unique hm' (hm I)]

/-- **The coefficients of the Massey invariant.**  For a class `u` and a cycle `c` of the class
`u ∩ w`, the values of the products `u ∪ ⟨U_I⟩` on `w` are the coefficients of minus the Lie element
of the defects of labels along `c`. -/
theorem sum_kronecker_cupProduct_eq [Fintype X] [DecidableEq X] (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    {Φ : Additive (Group.lowerCentralPiece F k) ≃+ FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    (hΦ : b.IsLieClassEquiv k Φ) {ℓ : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → F}
    {K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k)}
    (hℓ : EdgeLabel.IsLifting p k ℓ)
    (hK : ∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
      QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
          (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹))
    {U : X → singularCohomologyB ℤ M ℤ 1}
    (hU : ∀ y z, singularCohomologyB.kronecker ℤ M ℤ 1 (U y)
      (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
        (Additive.ofMul (p (b z)))) = if z = y then 1 else 0)
    {m : (Fin (k + 1) → X) → singularCohomologyB ℤ M ℤ 2}
    (hm : ∀ I, IsMasseyProduct (fun r => U (I r)) (m I))
    {w : (singularHomologyB ℤ (2 + 1)).obj (TopCat.of M)} {u : singularCohomologyB ℤ M ℤ 1}
    {c : singularChain M 2} (hc : singularChainBoundary M 2 c = 0)
    (hu : IsCapProduct (p := 2) (q := 1) u w (cycleClass ℤ (singularChainComplexB ℤ M) 2
      ((singularChainLinearEquivFinsupp ℤ M 2).symm c))) :
    ∑ I, singularCohomologyB.kronecker ℤ M ℤ 3
        (cupProductB (LinearMap.mul ℤ ℤ) (p := 1) (q := 2) u (m I)) w •
          (List.ofFn fun r => FreeAlgebra.ι ℤ (I r)).prod =
      -FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (K c)) :=
  (Finset.sum_congr rfl fun I _ => congrArg (· • _)
    ((kronecker_cupProduct_comm u (m I) w).symm.trans
      (kronecker_cupProduct_eq_of_isCapProduct (m I) hu))).trans
      (sum_kronecker_eq b hk hp hΦ hℓ hK hU hm hc)

end FurtherTheorems.TreeLevel
