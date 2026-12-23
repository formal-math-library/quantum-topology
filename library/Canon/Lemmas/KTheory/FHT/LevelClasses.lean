/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.FreedHopkinsTeleman
import Canon.Lemmas.Verlinde.AlcoveComplex.Ring

/-!
# Maps out of the Verlinde ring and its classes

The classes of the weights of level `k` generate the Verlinde ring as a group, so a biadditive
relation that holds for the products of two classes holds for all products.  An isomorphism of
the cokernel of the complex of the alcove with a group gives, for either sign, an isomorphism of
the Verlinde ring with it that sends the class of `x` to the class of `x + ρ` and the values of
an invariant element `f` to the class of `e^ρ f`.

## Main results

* `Verlinde.closure_range_levelClass`: the classes generate the Verlinde ring.
* `Verlinde.forall_mul_of_levelClass`: a biadditive relation on products.
* `Verlinde.exists_addEquiv_of_quotient`: the isomorphism of an isomorphism of the cokernel.
-/

open QuantumGroup Verlinde.AlcoveComplex

noncomputable section

namespace Verlinde

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {k : J → ℕ}

/-- **The classes of level `k` generate the Verlinde ring as a group.** -/
theorem closure_range_levelClass (hC : ∀ j, (C j).IsSimple) :
    AddSubgroup.closure (Set.range (levelClass C k)) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨f, hf⟩ := (mem_range_valueMap_iff hC g.1).2 g.2
  obtain ⟨a, ha, r, hr, rfl⟩ := Submodule.mem_sup.mp
    ((isCompl_alcove_relations hC (ℓ := shiftedLevelInt C k)
      (fun j => Int.natCast_pos.mpr (shiftedLevel_pos j))).sup_eq_top.ge
        (Submodule.mem_top (x := f)))
  rw [map_add, relations_le_ker_valueMap hC hr, add_zero] at hf
  have hx : ∀ y ∈ a.support, ∀ j, y j - (C j).rho ∈ levelWeights (C j) (k j) := fun y hy j => by
    refine (mem_levelWeights_iff_forall_wallValue_pos hC j _).mpr fun i => ?_
    rw [sub_add_cancel]
    exact forall_wallValue_pos_of_supported ha (Finsupp.mem_support_iff.mp hy) j i
  have hg : g = ∑ y ∈ a.support.attach,
      a y.1 • levelClass C k fun j => ⟨_, hx y.1 y.2 j⟩ := Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum, ← hf]
    conv_lhs => rw [← Finsupp.sum_single a, map_finsuppSum, Finsupp.sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, AddSubgroupClass.coe_zsmul]
    refine congrArg (a y.1 • ·) (Eq.trans ?_
      (valueMap_single_add_rho hC fun j => y.1 j - (C j).rho))
    exact congrArg (fun z => valueMap C k (Finsupp.single z 1))
      (funext fun j => (sub_add_cancel (y.1 j) (C j).rho).symm)
  rw [hg]
  exact sum_mem fun y _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _

/-- **A biadditive relation on products.**  If `R` is additive in each of the first two places and
holds for the images of two classes and of their product, it holds for all elements. -/
theorem forall_mul_of_levelClass (hC : ∀ j, (C j).IsSimple) {A : Type*} [AddCommGroup A]
    (Φ : productRing C k →+ A) (R : A → A → A → Prop)
    (zero_left : ∀ b, R 0 b 0) (zero_right : ∀ a, R a 0 0)
    (add_left : ∀ {a a' b c c'}, R a b c → R a' b c' → R (a + a') b (c + c'))
    (add_right : ∀ {a b b' c c'}, R a b c → R a b' c' → R a (b + b') (c + c'))
    (neg_left : ∀ {a b c}, R a b c → R (-a) b (-c))
    (neg_right : ∀ {a b c}, R a b c → R a (-b) (-c))
    (gen : ∀ x x', R (Φ (levelClass C k x)) (Φ (levelClass C k x'))
      (Φ (levelClass C k x * levelClass C k x')))
    (u v : productRing C k) : R (Φ u) (Φ v) (Φ (u * v)) := by
  have hu : u ∈ AddSubgroup.closure (Set.range (levelClass C k)) :=
    closure_range_levelClass hC ▸ AddSubgroup.mem_top u
  induction hu using AddSubgroup.closure_induction generalizing v with
  | mem u hu =>
    obtain ⟨x, rfl⟩ := hu
    have hv : v ∈ AddSubgroup.closure (Set.range (levelClass C k)) :=
      closure_range_levelClass hC ▸ AddSubgroup.mem_top v
    induction hv using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨x', rfl⟩ := hv
      exact gen x x'
    | zero =>
      rw [mul_zero, map_zero]
      exact zero_right _
    | add a b _ _ ha hb =>
      rw [mul_add, map_add, map_add]
      exact add_right ha hb
    | neg a _ ha =>
      rw [mul_neg, map_neg, map_neg]
      exact neg_right ha
  | zero =>
    rw [zero_mul, map_zero]
    exact zero_left _
  | add a b _ _ ha hb =>
    rw [add_mul, map_add, map_add]
    exact add_left (ha v) (hb v)
  | neg a _ ha =>
    rw [neg_mul, map_neg, map_neg]
    exact neg_left (ha v)

/-- **An isomorphism of the Verlinde ring from one of the cokernel**, for either sign `ε`. -/
theorem exists_addEquiv_of_quotient (hC : ∀ j, (C j).IsSimple) {A : Type*} [AddCommGroup A]
    (Θ : (((∀ j, I j → ℤ) →₀ ℤ) ⧸ relations (invariants C (shiftedLevelInt C k))) ≃+ A)
    {ε : ℤ} (hε : ε * ε = 1) :
    ∃ Φ : productRing C k ≃+ A,
      (∀ x, Φ (levelClass C k x) = ε •
        Θ (Submodule.Quotient.mk (Finsupp.single ((fun j => (x j).1) + productRho C) 1))) ∧
      ∀ f, IsInvariant C f → ∀ g : productRing C k,
        (∀ σ, g.1 σ = productEval C k (fun j => (σ j).1 + (C j).rho) f) →
        Φ g = ε • Θ (Submodule.Quotient.mk (rhoShift C f)) := by
  obtain ⟨e, he, he'⟩ := exists_addEquiv_productRing hC (k := k)
  let m : A ≃+ A :=
    { toFun := fun a => ε • a
      invFun := fun a => ε • a
      left_inv := fun a => by simp only [smul_smul, hε, one_smul]
      right_inv := fun a => by simp only [smul_smul, hε, one_smul]
      map_add' := fun a b => smul_add ε a b }
  refine ⟨(e.symm.trans Θ).trans m, fun x => ?_, fun f hf g hg => ?_⟩
  · refine congrArg (fun a => ε • Θ a) ((AddEquiv.symm_apply_eq e).2 ?_)
    exact Subtype.ext (he fun j => (x j).1).symm
  · refine congrArg (fun a => ε • Θ a) ((AddEquiv.symm_apply_eq e).2 ?_)
    exact Subtype.ext (funext fun σ => (hg σ).trans (he' f hf σ).symm)

end Verlinde
