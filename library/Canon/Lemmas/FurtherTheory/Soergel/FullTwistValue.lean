import Canon.Lemmas.Soergel.Yified.ElementaryTensor
import Canon.Lemmas.Soergel.YifiedOperators

/-!
# The dot-sliding homotopies of a word and of the full twist on two strands

The homotopies of the Rouquier complex of a word add up to zero. For two positive crossings of
two strands that of the first strand does not vanish on Hochschild cohomology, so the y-ified
differential takes a class `z` to `d z + (y 0 - y 1) ξ 0 z` with a second part that is not zero.

## Main results

* `FurtherTheory.sum_hochschildXi_rouquierAction`.
* `FurtherTheory.exists_yifiedD_fullTwist`.
* `FurtherTheory.sub_X_tmul_ne_zero`.
-/

open scoped TensorProduct
open Soergel BimoduleComplex TwistedAction

noncomputable section

namespace FurtherTheory

variable {k : Type} [CommRing k] {n : ℕ}

/-- The homotopies of a tensor product add up to zero when those of both factors do. -/
theorem sum_xi_tensor {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
    (S : TwistedAction M σ) (T : TwistedAction N τ) (hS : ∑ i, S.ξ i = 0)
    (hT : ∑ i, T.ξ i = 0) : ∑ i, (S.tensor T).ξ i = 0 := by
  refine tensor_ext _ _ fun m m' => ?_
  rw [LinearMap.sum_apply, LinearMap.zero_apply]
  change ∑ i, (tmulₗ M N (S.ξ i m) m' + tmulₗ M N (M.sign m) (T.ξ (σ i) m')) = 0
  rw [Finset.sum_add_distrib, ← LinearMap.sum_apply, ← map_sum, ← LinearMap.sum_apply, hS,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply, ← map_sum, ← LinearMap.sum_apply,
    Equiv.sum_comp σ T.ξ, hT, LinearMap.zero_apply, map_zero, add_zero]

/-- The homotopies of a word add up to zero. -/
theorem sum_xi_word : ∀ w : List (Fin (n - 1) × Bool), ∑ i, (TwistedAction.word k n w).ξ i = 0
  | [] => Finset.sum_eq_zero fun _ _ => rfl
  | a :: w => by
    have hc : ∀ i : Fin (n - 1), ∑ j, crossingCoeff i j = 0 := fun i => by
      have hne : lo n i ≠ hi n i := fun h => by simp [lo, hi, Fin.ext_iff] at h
      rw [Finset.sum_eq_add (lo n i) (hi n i) hne] <;>
        simp +contextual [crossingCoeff, hne.symm]
    have ha : ∑ i, (TwistedAction.letter k n a).ξ i = 0 := by
      obtain ⟨i, b⟩ := a
      cases b <;>
      · simp only [TwistedAction.letter, TwistedAction.positive, TwistedAction.negative,
          TwistedAction.ofCone]
        exact Finset.sum_smul.symm.trans ((congrArg (· • _) (hc _)).trans (zero_smul ℤ _))
    exact sum_xi_tensor _ _ ha (sum_xi_word w)

/-- On Hochschild cohomology the homotopies of a word add up to zero. -/
theorem sum_hochschildXi_rouquierAction (w : List (Fin (n - 1) × Bool)) :
    ∑ i, (rouquierAction k n w).hochschildXi Finset.univ i = 0 := by
  simp only [hochschildXi]
  rw [← map_sum]
  refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
  rw [AddSubmonoidClass.coe_finsetSum]
  exact sum_xi_word w

/-- A class of exterior degree zero on which an operator vanishes has a value that it kills. -/
theorem eq_zero_of_hochschildEnd_single (M : BimoduleComplex k n) (f : M.biCentralizer)
    (m : M.carrier) (h : M.koszulOn Finset.univ (Pi.single ⟨∅, Finset.empty_subset _⟩ m) = 0)
    (hz : M.hochschildEnd Finset.univ f (Submodule.Quotient.mk ⟨_, h⟩) = 0) : f.1 m = 0 := by
  rw [hochschildEnd_mk] at hz
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  have h₀ := congrFun hw ⟨∅, Finset.empty_subset _⟩
  have hzero : M.koszulOn Finset.univ w ⟨∅, Finset.empty_subset _⟩ = 0 := by
    rw [koszulOn, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply,
      if_neg (Finset.notMem_empty j), map_zero]
  have h₁ : (0 : M.carrier) = M.componentwise Finset.univ f.1
    (Pi.single ⟨∅, Finset.empty_subset _⟩ m)
      ⟨∅, Finset.empty_subset _⟩ := hzero.symm.trans h₀
  rw [componentwise_apply, Pi.single_eq_same] at h₁
  exact h₁.symm

/-- An element that every difference of the two actions kills is a cocycle of exterior degree
zero. -/
theorem koszulOn_single (M : BimoduleComplex k n) (m : M.carrier) (hm : ∀ j, M.theta j m = 0) :
    M.koszulOn Finset.univ (Pi.single ⟨∅, Finset.empty_subset _⟩ m) = 0 := by
  rw [koszulOn, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(commute_componentwise_wedge _ Finset.univ _ j).eq, Module.End.mul_apply]
  refine (congrArg _ (funext fun I => ?_)).trans (map_zero _)
  rw [componentwise_apply, Pi.single_apply]
  split
  · exact hm j
  · exact map_zero _

/-- For two positive crossings of two strands some class is not killed by the homotopy of the
first strand. -/
theorem exists_hochschildXi_fullTwist_ne_zero [Nontrivial k] :
    ∃ z, (rouquierAction k 2 [(0, true), (0, true)]).hochschildXi Finset.univ 0 z ≠ 0 := by
  classical
  let P := positiveEH k 2 0
  let R := Soergel.regular k 2
  let top : MvPolynomial (Fin 2) k →ₗ[k] P.carrier :=
    LinearMap.inr k _ _ ∘ₗ (unshift (Soergel.regular k 2) (-1) 1).symm.toLinearMap ∘ₗ
      ofPoly.toLinearMap
  let low : P.carrier →ₗ[k] MvPolynomial (Fin 2) k :=
    (mulMap k 2 0 : (soergel k 2 0).carrier →ₗ[k] MvPolynomial (Fin 2) k) ∘ₗ
      coneFst _ _ _ _ _
  let high : P.carrier →ₗ[k] MvPolynomial (Fin 2) k :=
    (ofPoly.symm.toLinearMap ∘ₗ (unshift (Soergel.regular k 2) (-1) 1).toLinearMap) ∘ₗ
      coneSnd _ _ _ _ _
  let L₂ : (P.tensor R).carrier →ₗ[k] MvPolynomial (Fin 2) k :=
    tensorLift P R ((LinearMap.mul k _).compl₁₂ high ofPoly.symm.toLinearMap) fun i a f => by
      change MvPolynomial.X i * high a * ofPoly.symm f =
        high a * (MvPolynomial.X i * ofPoly.symm f)
      ring
  let L : (P.tensor (P.tensor R)).carrier →ₗ[k] MvPolynomial (Fin 2) k :=
    tensorLift P (P.tensor R) ((LinearMap.mul k _).compl₁₂ low L₂) fun i a t => by
      have ha : low (P.xr i a) = MvPolynomial.X i * low a :=
        LinearMap.congr_fun (mulMap_comp_xr k 2 0 i) (coneFst _ _ _ _ _ a)
      have ht : L₂ ((P.tensor R).xl i t) = MvPolynomial.X i * L₂ t := by
        induction t using tensor_induction with
        | tmul c f => exact mul_assoc (MvPolynomial.X i) (high c) (ofPoly.symm f)
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]
      change low (P.xr i a) * L₂ t = low a * L₂ ((P.tensor R).xl i t)
      rw [ha, ht]
      ring
  let v := top 1
  let m := tmul P (P.tensor R) v (tmul P R v (ofPoly 1))
  have hv : ∀ j, P.xl j v = P.xr j v := fun j =>
    Prod.ext ((map_zero ((soergel k 2 0).xl j)).trans (map_zero ((soergel k 2 0).xr j)).symm) rfl
  have hm : ∀ j, (P.tensor (P.tensor R)).theta j m = 0 := fun j => by
    rw [theta, LinearMap.sub_apply, sub_eq_zero]
    simp only [m, tensor_xl_tmul, tensor_xr_tmul, hv, xr_tmul]
    rfl
  have h := koszulOn_single (rouquierEH k 2 [(0, true), (0, true)]) m hm
  refine ⟨Submodule.Quotient.mk ⟨_, h⟩, fun hz => ?_⟩
  have h0 := eq_zero_of_hochschildEnd_single _ _ m h hz
  have h1 : L ((rouquierAction k 2 [(0, true), (0, true)]).ξ 0 m) = L 0 := congrArg L h0
  rw [map_zero] at h1
  change low ((TwistedAction.positive k 2 0).ξ 0 v) * L₂ (tmul P R v (ofPoly 1)) +
    low (P.sign v) * _ = 0 at h1
  have hs : low (P.sign v) = 0 := by
    have hf : coneFst _ _ _ _ _ (P.sign v) = (0 : (soergel k 2 0).carrier) := by
      rw [show P.sign v = _ from cone_sign_apply _ _ _ _ _ v]
      exact ((map_add _ _ _).trans (congrArg₂ (· + ·)
        ((coneFst_coneInl _ _ _ _ _ _).trans (map_zero ((soergel k 2 0).sign)))
        (coneFst_coneInr _ _ _ _ _ _))).trans (add_zero 0)
    exact (congrArg (mulMap k 2 0) hf).trans (map_zero _)
  rw [hs, zero_mul, add_zero,
    show L₂ (tmul P R v (ofPoly 1)) = 1 from mul_one (1 : MvPolynomial (Fin 2) k), mul_one] at h1
  have h2 : low ((TwistedAction.positive k 2 0).ξ 0 v) =
      MvPolynomial.X 0 - MvPolynomial.X 1 := by
    have hc : crossingCoeff (n := 2) 0 0 = 1 := by decide
    simp only [TwistedAction.positive, TwistedAction.ofCone, hc, one_smul]
    change mulMap k 2 0 (unitMap k 2 0 (1 : MvPolynomial (Fin 2) k)) = _
    rw [mulMap_unitMap, mul_one]
    rfl
  rw [h2, sub_eq_zero] at h1
  exact absurd (MvPolynomial.X_injective h1) (by decide)

/-- For the positive full twist on two strands, whose closure has two components, the y-ified
differential of a class `z` is `d z + (y 0 - y 1) ξ 0 z`, and the second part is not zero. -/
theorem exists_yifiedD_fullTwist [Nontrivial k] :
    ∃ z : (rouquierEH k 2 [(0, true), (0, true)]).HochschildTotal Finset.univ,
      (rouquierAction k 2 [(0, true), (0, true)]).hochschildXi Finset.univ 0 z ≠ 0 ∧
      (rouquierAction k 2 [(0, true), (0, true)]).yifiedD
          ((1 : MvPolynomial _ k) ⊗ₜ[k] z) =
        (1 : MvPolynomial _ k) ⊗ₜ[k]
            (rouquierEH k 2 [(0, true), (0, true)]).hochschildDifferential Finset.univ z +
          (MvPolynomial.X (Quotient.mk _ 0) - MvPolynomial.X (Quotient.mk _ 1)) ⊗ₜ[k]
            (rouquierAction k 2 [(0, true), (0, true)]).hochschildXi Finset.univ 0 z := by
  obtain ⟨z, hz⟩ := exists_hochschildXi_fullTwist_ne_zero (k := k)
  refine ⟨z, hz, ?_⟩
  have hsum := LinearMap.congr_fun
    (sum_hochschildXi_rouquierAction (k := k) (n := 2) [(0, true), (0, true)]) z
  rw [LinearMap.sum_apply, Fin.sum_univ_two, LinearMap.zero_apply] at hsum
  rw [yifiedD, extensionDifferential, LinearMap.add_apply, scalarEnd_tmul, LinearMap.sum_apply,
    Fin.sum_univ_two, Module.End.mul_apply, Module.End.mul_apply, scalarEnd_tmul, scalarEnd_tmul,
    eq_neg_of_add_eq_zero_right hsum]
  simp [coeffMulX, coeffEnd_tmul, TensorProduct.add_tmul, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, sub_eq_add_neg]

/-- The two cycles of the full twist on two strands are different. -/
theorem fullTwist_cycles_ne :
    (Quotient.mk (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)])))⁻¹) 0) ≠
    Quotient.mk _ (1 : Fin 2) := fun h => by
  have h1 : (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)])))⁻¹ = 1 := by
    rw [← Braid.strandPerm_eq_toPerm_inv]
    decide
  have h2 := Quotient.exact h
  change Equiv.Perm.SameCycle _ 0 1 at h2
  rw [h1, Equiv.Perm.sameCycle_one] at h2
  exact absurd h2 (by decide)

/-- The difference of two variables keeps a vector that is not zero. -/
theorem sub_X_tmul_ne_zero {ι V : Type} [AddCommGroup V] [Module k V] {a b : ι} (h : a ≠ b)
    {v : V} (hv : v ≠ 0) :
    ((MvPolynomial.X a - MvPolynomial.X b : MvPolynomial ι k) ⊗ₜ[k] v) ≠ 0 := fun h0 => by
  classical
  have h1 := congrArg (fun t => constantPart _ _ (coeffDeriv _ a t)) h0
  refine hv ?_
  simpa [coeffDeriv, coeffEnd_tmul, constantPart_tmul, MvPolynomial.pderiv_X_of_ne h.symm] using h1

end FurtherTheory
