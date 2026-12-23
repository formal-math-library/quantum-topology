import Canon.Lemmas.GarsideBaxter.Baxter.TensorList
import Canon.Lemmas.GarsideBaxter.Borel.WeightSpaces
import Canon.Lemmas.GarsideBaxter.QChar.Subquotient
import Canon.Lemmas.GarsideBaxter.QChar.TensorDecomposition
import Mathlib.Algebra.Algebra.Equiv

/-!
# The action on a tensor product of two modules

A tensor product of `M` and `N` is an action on `N ⊗ M`, factors swapped, on which
`e ↦ e ⊗ k + 1 ⊗ e` and `k ↦ k ⊗ k` at every node.  Its weight spaces are the sums of the tensor
products of weight spaces, so it lies in category `O` when the factors do.

## Main statements

* `GarsideBaxter.QChar.exists_tensorAction`.
* `GarsideBaxter.QChar.weightSpace_eq_iSup_of_isTensorProduct`.
* `GarsideBaxter.QChar.isCategoryO_of_isTensorProduct`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO)
open GarsideBaxter.Borel (rootWeight Below)
open scoped ModuleCat

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The tensor product of two spaces, in the other order, as a tensor product of a family. -/
theorem exists_swapEquiv (M N : ModuleCat.{0} (borel C q)) :
    ∃ σ : N ⊗[ℂ] M ≃ₗ[ℂ] ⨂[ℂ] r, ↥(![M, N] r), ∀ n m,
      σ (n ⊗ₜ m) = PiTensorProduct.tprod ℂ (s := fun r => ↥(![M, N] r))
        (Fin.cons m (Fin.cons n isEmptyElim)) := by
  let S : Fin 2 → Type := fun r => ↥(![M, N] r)
  refine ⟨(TensorProduct.comm ℂ N M).trans ((TensorProduct.congr (LinearEquiv.refl ℂ _)
    (PiTensorProduct.subsingletonEquiv (s := fun r : Fin 1 => S r.succ) (0 : Fin 1)).symm).trans
      (Baxter.consEquiv S).symm), fun n m => ?_⟩
  change (Baxter.consEquiv S).symm (m ⊗ₜ[ℂ] (PiTensorProduct.subsingletonEquiv
    (s := fun r : Fin 1 => S r.succ) (0 : Fin 1)).symm n) = PiTensorProduct.tprod ℂ (s := S) _
  rw [LinearEquiv.symm_apply_eq, Baxter.consEquiv_tprod]
  change m ⊗ₜ[ℂ] (PiTensorProduct.subsingletonEquiv (s := fun r : Fin 1 => S r.succ)
    (0 : Fin 1)).symm n = _
  congr 1
  exact (LinearEquiv.symm_apply_eq _).2
    (PiTensorProduct.subsingletonEquiv_apply_tprod (s := fun r : Fin 1 => S r.succ) 0
      (Fin.tail (Fin.cons (α := S) m (Fin.cons n isEmptyElim)))).symm

/-- **The action on a tensor product**: with the factors swapped the coproduct is
`Δ e = e ⊗ k + 1 ⊗ e`, `Δ k = k ⊗ k`. -/
theorem exists_tensorAction {M N T : ModuleCat.{0} (borel C q)}
    (h : Borel.IsTensorProduct C q ![M, N] T) :
    ∃ (φ : N ⊗[ℂ] M ≃ₗ[ℂ] T) (ρ : borel C q →ₐ[ℂ] End ℂ (N ⊗[ℂ] M)),
      (∀ b x, φ (ρ b x) = b • φ x) ∧
      (∀ s i, ρ (Borel.k C q s i) = TensorProduct.map
        (Algebra.lsmul ℂ ℂ N (Borel.k C q s i)) (Algebra.lsmul ℂ ℂ M (Borel.k C q s i))) ∧
      (∀ i, ρ (Borel.e C q i) =
        TensorProduct.map (Algebra.lsmul ℂ ℂ N (Borel.e C q i))
          (Algebra.lsmul ℂ ℂ M (Borel.k C q 1 i)) +
        TensorProduct.map 1 (Algebra.lsmul ℂ ℂ M (Borel.e C q i))) ∧
      ∀ l j (hp : IsHighestRootPath C l j), ρ (GarsideBaxter.Borel.eNought C q ⟨(l, j), hp⟩) =
        TensorProduct.map (Algebra.lsmul ℂ ℂ N (GarsideBaxter.Borel.eNought C q ⟨(l, j), hp⟩))
          (Algebra.lsmul ℂ ℂ M (Borel.kZero C q 1)) +
        TensorProduct.map 1
          (Algebra.lsmul ℂ ℂ M (GarsideBaxter.Borel.eNought C q ⟨(l, j), hp⟩)) := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨σ, hσ⟩ := exists_swapEquiv M N
  set φ : N ⊗[ℂ] M ≃ₗ[ℂ] T := σ.trans ψ
  set ρ : borel C q →ₐ[ℂ] End ℂ (N ⊗[ℂ] M) :=
    ((φ.symm.conjAlgEquiv ℂ).toAlgHom).comp (Algebra.lsmul ℂ ℂ T)
  have hρ : ∀ b x, φ (ρ b x) = b • φ x := fun b x => by simp [ρ, LinearEquiv.conjAlgEquiv]
  have hρ' : ∀ b (f : End ℂ (N ⊗[ℂ] M)), (∀ n m, b • φ (n ⊗ₜ m) = φ (f (n ⊗ₜ m))) → ρ b = f :=
    fun b f hf => TensorProduct.ext' fun n m => φ.injective ((hρ b _).trans (hf n m))
  have hpair : ∀ n m, φ (n ⊗ₜ m) = ψ (PiTensorProduct.tprod ℂ (s := fun r => ↥(![M, N] r))
      (Fin.cons m (Fin.cons n isEmptyElim))) := fun n m => congrArg ψ (hσ n m)
  refine ⟨φ, ρ, hρ, fun s i => hρ' _ _ fun n m => ?_, fun i => hρ' _ _ fun n m => ?_,
    fun l j hp => hρ' _ _ fun n m => ?_⟩
  · rw [TensorProduct.map_tmul, hpair, hpair, (hψ _).1]
    congr 2
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  · rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add, hpair,
      hpair, hpair, (hψ _).2.1, Fin.sum_univ_two, add_comm]
    congr 1 <;> congr 2 <;> exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  · rw [GarsideBaxter.Borel.eNought, LinearMap.add_apply, TensorProduct.map_tmul,
      TensorProduct.map_tmul, map_add, hpair, hpair, hpair, (hψ _).2.2 l j hp, Fin.sum_univ_two,
      add_comm]
    congr 1 <;> congr 2 <;> exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

variable {M N T : ModuleCat.{0} (borel C q)} {φ : N ⊗[ℂ] M ≃ₗ[ℂ] T}
  (hk : ∀ i (n : N) (m : M), Borel.k C q 1 i • φ (n ⊗ₜ m) =
    φ ((Borel.k C q 1 i • n) ⊗ₜ (Borel.k C q 1 i • m)))

include hk in
/-- The product of weight vectors has the product weight. -/
theorem map_range_mapIncl_le_weightSpace (a b : I → ℂˣ) :
    (LinearMap.range (mapIncl (Borel.weightSpace C q N a) (Borel.weightSpace C q M b))).map
        (φ : N ⊗[ℂ] M →ₗ[ℂ] T) ≤ Borel.weightSpace C q T (a * b) := by
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul u v =>
    refine mem_weightSpace.2 fun i => ?_
    rw [LinearEquiv.coe_coe, mapIncl, TensorProduct.map_tmul, hk i,
      Submodule.subtype_apply, Submodule.subtype_apply, mem_weightSpace.1 u.2 i,
      mem_weightSpace.1 v.2 i, ← smul_tmul', tmul_smul, smul_smul, map_smul, Pi.mul_apply,
      Units.val_mul]

include hk in
/-- A tensor product of diagonalisable modules is diagonalisable, and its weight spaces are the
sums of the products of weight spaces. -/
theorem weightSpace_eq_iSup_of_isTensorProduct
    (hM : ⨆ ω, Borel.weightSpace C q M ω = ⊤) (hN : ⨆ ω, Borel.weightSpace C q N ω = ⊤) :
    (⨆ ω, Borel.weightSpace C q T ω) = ⊤ ∧ ∀ ν, Borel.weightSpace C q T ν =
      ⨆ (p : (I → ℂˣ) × (I → ℂˣ)) (_ : p.1 * p.2 = ν),
        (LinearMap.range (mapIncl (Borel.weightSpace C q N p.1)
          (Borel.weightSpace C q M p.2))).map (φ : N ⊗[ℂ] M →ₗ[ℂ] T) := by
  set P := fun p : (I → ℂˣ) × (I → ℂˣ) => (LinearMap.range (mapIncl (Borel.weightSpace C q N p.1)
    (Borel.weightSpace C q M p.2))).map (φ : N ⊗[ℂ] M →ₗ[ℂ] T)
  have hP : ⨆ p, P p = ⊤ := by
    rw [← Submodule.map_iSup, iSup_range_mapIncl_eq_top hN hM, Submodule.map_top,
      LinearMap.range_eq_top]
    exact φ.surjective
  refine ⟨eq_top_iff.2 (hP.ge.trans (iSup_le fun p => le_iSup_of_le (p.1 * p.2)
    (map_range_mapIncl_le_weightSpace hk p.1 p.2))), fun ν => le_antisymm (fun x hx => ?_)
    (iSup₂_le fun p hp => hp ▸ map_range_mapIncl_le_weightSpace hk p.1 p.2)⟩
  have hx' : x ∈ (⨆ (p : (I → ℂˣ) × (I → ℂˣ)) (_ : p.1 * p.2 = ν), P p) ⊔
      ⨆ (μ : I → ℂˣ) (_ : μ ≠ ν), Borel.weightSpace C q T μ := by
    refine (iSup_le fun p => ?_ : ⨆ p, P p ≤ _) (hP.symm ▸ Submodule.mem_top)
    rcases eq_or_ne (p.1 * p.2) ν with h | h
    · exact le_trans (le_iSup₂_of_le p h le_rfl) le_sup_left
    · exact le_trans ((map_range_mapIncl_le_weightSpace hk p.1 p.2).trans
        (le_iSup₂_of_le (p.1 * p.2) h le_rfl)) le_sup_right
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx'
  have ha' : a ∈ Borel.weightSpace C q T ν :=
    (iSup₂_le fun p hp => hp ▸ map_range_mapIncl_le_weightSpace hk p.1 p.2 :
      (⨆ (p : (I → ℂˣ) × (I → ℂˣ)) (_ : p.1 * p.2 = ν), P p) ≤ _) ha
  rw [Submodule.disjoint_def.1 (GarsideBaxter.Borel.iSupIndep_weightSpace C q T ν) b
    ((Submodule.add_mem_iff_right _ ha').1 hx) hb, add_zero]
  exact ha

/-- Finitely many pairs of weights of two objects of category `O` have a given product. -/
theorem finite_setOf_weight_pair (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hM : IsCategoryO C q M) (hN : IsCategoryO C q N) (ν : I → ℂˣ) :
    {p : (I → ℂˣ) × (I → ℂˣ) | p.1 * p.2 = ν ∧ Borel.weightSpace C q N p.1 ≠ ⊥ ∧
      Borel.weightSpace C q M p.2 ≠ ⊥}.Finite := by
  obtain ⟨S, hS⟩ := GarsideBaxter.Borel.exists_tops hM
  refine Set.Finite.of_finite_image (f := Prod.fst) ?_ fun p hp p' hp' h => Prod.ext h ?_
  · refine (S.finite_toSet.biUnion fun t _ =>
      GarsideBaxter.Borel.finite_setOf_below (V := N) hC hq hN (ν * t⁻¹)).subset ?_
    rintro _ ⟨⟨a, b⟩, ⟨rfl, ha, hb⟩, rfl⟩
    obtain ⟨t, ht, n, hn⟩ := hS b hb
    exact Set.mem_biUnion ht ⟨⟨n, by
      subst hn
      change a = _
      simp [mul_assoc, mul_comm, mul_left_comm]⟩, ha⟩
  · have h1 := hp.1.trans hp'.1.symm
    rw [h] at h1
    exact mul_left_cancel h1

include hk in
/-- **A tensor product of objects of category `O` is one.** -/
theorem isCategoryO_of_isTensorProduct (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hM : IsCategoryO C q M) (hN : IsCategoryO C q N) : IsCategoryO C q T := by
  classical
  obtain ⟨htop, heq⟩ := weightSpace_eq_iSup_of_isTensorProduct hk hM.1 hN.1
  refine ⟨htop, fun ν => ?_, ?_⟩
  · set F := (finite_setOf_weight_pair hC hq hM hN ν).toFinset with hF
    have hle : Borel.weightSpace C q T ν ≤
        (⨆ p : F, LinearMap.range (mapIncl (Borel.weightSpace C q N p.1.1)
          (Borel.weightSpace C q M p.1.2))).map (φ : N ⊗[ℂ] M →ₗ[ℂ] T) := by
      rw [heq]
      refine iSup₂_le fun p hp => ?_
      by_cases h : p ∈ F
      · exact Submodule.map_mono (le_iSup_of_le (⟨p, h⟩ : F) le_rfl)
      · rw [hF, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and] at h
        rw [range_mapIncl_eq_bot (or_iff_not_imp_left.2 fun h1 => not_not.1 fun h2 =>
          h hp ⟨h1, h2⟩), Submodule.map_bot]
        exact bot_le
    have : ∀ p : F, Module.Finite ℂ ↥(LinearMap.range (mapIncl (Borel.weightSpace C q N p.1.1)
        (Borel.weightSpace C q M p.1.2))) := fun p => by
      have := hN.2.1 p.1.1
      have := hM.2.1 p.1.2
      exact Module.Finite.range _
    exact Submodule.finiteDimensional_of_le hle
  · obtain ⟨S, hS⟩ := hM.2.2
    obtain ⟨S', hS'⟩ := hN.2.2
    refine ⟨(S' ×ˢ S).image fun t => t.1 * t.2, fun ν hν => ?_⟩
    obtain ⟨⟨a, b⟩, hp, ha, hb⟩ : ∃ p : (I → ℂˣ) × (I → ℂˣ), p.1 * p.2 = ν ∧
        Borel.weightSpace C q N p.1 ≠ ⊥ ∧ Borel.weightSpace C q M p.2 ≠ ⊥ := by
      by_contra hne
      push Not at hne
      refine hν (eq_bot_iff.2 ?_)
      rw [heq]
      refine iSup₂_le fun p hp => ?_
      rw [range_mapIncl_eq_bot (or_iff_not_imp_left.2 fun h1 => hne p hp h1), Submodule.map_bot]
    subst hp
    obtain ⟨t', ht', n', rfl⟩ := hS' a ha
    obtain ⟨t, ht, n, rfl⟩ := hS b hb
    refine ⟨t' * t, Finset.mem_image.2 ⟨(t', t), Finset.mem_product.2 ⟨ht', ht⟩, rfl⟩,
      n' + n, ?_⟩
    simp only [mul_mul_mul_comm t', ← Finset.prod_mul_distrib, ← mul_inv, ← pow_add, Pi.add_apply]

/-- A tensor product, in the sense of `IsTensorProduct`, of objects of `O` is in `O`. -/
theorem isCategoryO_tensorProduct (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {M N T : ModuleCat.{0} (borel C q)} (hM : IsCategoryO C q M) (hN : IsCategoryO C q N)
    (hT : Borel.IsTensorProduct C q ![M, N] T) : IsCategoryO C q T := by
  obtain ⟨φ, ρ, hρ, hk, -, -⟩ := exists_tensorAction hT
  exact isCategoryO_of_isTensorProduct (φ := φ)
    (fun i n m => by rw [← hρ, hk, TensorProduct.map_tmul]; rfl) hC hq hM hN

end GarsideBaxter.QChar
