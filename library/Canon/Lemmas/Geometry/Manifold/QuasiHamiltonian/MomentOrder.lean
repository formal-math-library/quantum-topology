/-
Orders of the relation of a surface.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Moduli
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Orders of the relation of a surface

The relation of a surface is written in several orders. The substitution
`(Aᵢ, Bᵢ) ↦ (Bᵢ, Aᵢ⁻¹)` with the indices reversed carries `∏ ⁅Bᵢ, Aᵢ⁻¹⁆`, indices decreasing,
to `∏ ⁅aᵢ, bᵢ⁆`; conjugation by the product of the classes moves the classes from before the
commutators to after them. Both are homeomorphisms of the space that commute with conjugation,
so the fibres and their quotients correspond.

## Main results

* `LieGroup.exists_homeomorph_relation_decreasing`: the decreasing order.
* `LieGroup.exists_homeomorph_relation_classesFirst`: classes before handles.
* `LieGroup.exists_homeomorph_relation_fibre`: the fibres in the decreasing order.
* `LieGroup.exists_homeomorph_reducedSpace_of_equivariant`: reduced spaces of maps that correspond
  under an equivariant homeomorphism.
-/

open scoped commutatorElement

noncomputable section

namespace LieGroup

variable {G : Type*} [Group G] {g r : ℕ} {κ : Fin r → G}

/-- The product of the classes is equivariant for conjugation. -/
theorem prod_classes_smul (u : ConjAct G)
    (c : (j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) :
    (List.ofFn fun j => ((u • c) j).1).prod = u • (List.ofFn fun j => (c j).1).prod := by
  have : ∀ L : List G, (L.map (u • ·)).prod = u • L.prod := fun L =>
    (map_list_prod (MulDistribMulAction.toMonoidHom G u) L).symm
  rw [← this, List.map_ofFn]
  rfl

/-- The product of the commutators is equivariant for conjugation. -/
theorem prod_handles_smul (u : ConjAct G) (h : Fin g → G × G) :
    (List.ofFn fun i => ⁅((u • h) i).1, ((u • h) i).2⁆).prod =
      u • (List.ofFn fun i => ⁅(h i).1, (h i).2⁆).prod := by
  have : ∀ L : List G, (L.map (u • ·)).prod = u • L.prod := fun L =>
    (map_list_prod (MulDistribMulAction.toMonoidHom G u) L).symm
  rw [← this, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp [commutatorElement_def, smul_mul', smul_inv']

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The decreasing order**: an equivariant homeomorphism carries `∏ ⁅Bᵢ, Aᵢ⁻¹⁆`, indices
decreasing, followed by the classes, to `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ`. -/
theorem exists_homeomorph_relation_decreasing :
    ∃ e : ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) ≃ₜ
        ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))),
      (∀ (u : ConjAct G) p, e (u • p) = u • e p) ∧
      (∀ p, e p = (fun i => ((p.1 i.rev).2, (p.1 i.rev).1⁻¹), p.2)) ∧
      ∀ p, (List.ofFn fun i => ⁅((e p).1 i).1, ((e p).1 i).2⁆).prod *
          (List.ofFn fun j => ((e p).2 j).1).prod =
        ((List.ofFn fun i => ⁅(p.1 i).2, (p.1 i).1⁻¹⁆).reverse).prod *
          (List.ofFn fun j => (p.2 j).1).prod := by
  let e : ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) ≃ₜ
      ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) :=
    { toFun := fun p => (fun i => ((p.1 i.rev).2, (p.1 i.rev).1⁻¹), p.2)
      invFun := fun p => (fun i => ((p.1 i.rev).2⁻¹, (p.1 i.rev).1), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := Continuous.prodMk (continuous_pi fun i => by fun_prop)
        continuous_snd
      continuous_invFun := Continuous.prodMk (continuous_pi fun i => by fun_prop)
        continuous_snd }
  refine ⟨e, fun u p => ?_, fun p => rfl, fun p => ?_⟩
  · refine Prod.ext (funext fun i => ?_) rfl
    exact Prod.ext rfl (smul_inv' u _).symm
  · refine congrArg (· * _) (congrArg List.prod ?_)
    refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    show ⁅(p.1 (Fin.rev _)).2, (p.1 (Fin.rev _)).1⁻¹⁆ = _
    rw [show (Fin.rev ⟨n, by simpa using h₁⟩ : Fin g) = ⟨g - 1 - n, by simp at h₁; omega⟩ from
      Fin.ext (by simp only [Fin.val_rev]; omega)]

/-- **Classes before handles**: an equivariant homeomorphism carries `∏ cⱼ ∏ ⁅aᵢ, bᵢ⁆` to
`∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ`, namely conjugation by the product of the classes. -/
theorem exists_homeomorph_relation_classesFirst :
    ∃ e : ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) ≃ₜ
        ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))),
      (∀ (u : ConjAct G) p, e (u • p) = u • e p) ∧
      (∀ p, e p = ConjAct.toConjAct (List.ofFn fun j => (p.2 j).1).prod • p) ∧
      ∀ p, (List.ofFn fun i => ⁅((e p).1 i).1, ((e p).1 i).2⁆).prod *
          (List.ofFn fun j => ((e p).2 j).1).prod =
        (List.ofFn fun j => (p.2 j).1).prod *
          (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod := by
  let C : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) → G := fun p =>
    (List.ofFn fun j => (p.2 j).1).prod
  have hC : ∀ (u : ConjAct G) p, C (u • p) = u • C p := fun u p => prod_classes_smul u p.2
  have hCc : ∀ p, C (ConjAct.toConjAct (C p) • p) = C p := fun p => by
    rw [hC, ConjAct.toConjAct_smul]
    group
  have hCc' : ∀ p, C ((ConjAct.toConjAct (C p))⁻¹ • p) = C p := fun p => by
    rw [hC, ← map_inv, ConjAct.toConjAct_smul]
    group
  have hc : Continuous C := by
    simp only [C, List.ofFn_eq_map]
    exact continuous_list_prod _ fun j _ => by fun_prop
  have hact : Continuous fun q : G ×
      ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) =>
      ConjAct.toConjAct q.1 • q.2 := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun j => ?_)
    · exact Continuous.prodMk
        (((continuous_fst.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).fst)
          ).mul continuous_fst.inv)
        (((continuous_fst.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).snd)
          ).mul continuous_fst.inv)
    · refine continuous_induced_rng.2 ?_
      simp only [Function.comp_def, Pi.smul_apply, MulAction.orbit.coe_smul, ConjAct.toConjAct_smul]
      fun_prop
  let e : ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) ≃ₜ
      ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) :=
    { toFun := fun p => ConjAct.toConjAct (C p) • p
      invFun := fun p => (ConjAct.toConjAct (C p))⁻¹ • p
      left_inv := fun p => by
        dsimp only
        rw [hCc]
        exact inv_smul_smul (ConjAct.toConjAct (C p)) p
      right_inv := fun p => by
        dsimp only
        rw [hCc']
        exact smul_inv_smul (ConjAct.toConjAct (C p)) p
      continuous_toFun := hact.comp (hc.prodMk continuous_id)
      continuous_invFun := hact.comp (hc.inv.prodMk continuous_id) }
  refine ⟨e, fun u p => ?_, fun p => rfl, fun p => ?_⟩
  · show ConjAct.toConjAct (C (u • p)) • u • p = u • ConjAct.toConjAct (C p) • p
    rw [hC]
    refine ((mul_smul _ u p).symm.trans ?_).trans (mul_smul u _ p)
    refine congrArg (· • p) (ConjAct.ofConjAct.injective ?_)
    simp [ConjAct.smul_def]
  · show (List.ofFn fun i => ⁅((ConjAct.toConjAct (C p) • p.1) i).1,
        ((ConjAct.toConjAct (C p) • p.1) i).2⁆).prod * C (ConjAct.toConjAct (C p) • p) = _
    rw [hCc, prod_handles_smul, ConjAct.toConjAct_smul]
    simp [C, mul_assoc]

/-- **The fibres in the decreasing order**: they are homeomorphic to those of `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ`,
equivariantly for the centraliser of the value. -/
theorem exists_homeomorph_relation_fibre (μ : G) :
    ∃ e : {p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) //
          ((List.ofFn fun i => ⁅(p.1 i).2, (p.1 i).1⁻¹⁆).reverse).prod *
            (List.ofFn fun j => (p.2 j).1).prod = μ} ≃ₜ
        {p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) //
          (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod *
            (List.ofFn fun j => (p.2 j).1).prod = μ},
      ∀ (u : ConjAct G) p q, q.1 = u • p.1 → (e q).1 = u • (e p).1 := by
  obtain ⟨e, hu, -, he⟩ :=
    exists_homeomorph_relation_decreasing (g := g) (r := r) (κ := κ)
  exact ⟨e.subtype fun p => by rw [he], fun u p q hq => (congrArg e hq).trans (hu u p.1)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- An equivariant homeomorphism carrying one map to another identifies their reduced spaces. -/
theorem exists_homeomorph_reducedSpace_of_equivariant {M : Type*} [TopologicalSpace M]
    [MulAction G M] {Φ Ψ : M → G} (e : M ≃ₜ M) (hu : ∀ (u : G) x, e (u • x) = u • e x)
    (he : ∀ x, Φ (e x) = Ψ x) (μ : G) :
    ∃ f : reducedSpace Ψ μ ≃ₜ reducedSpace Φ μ, ∀ x : {x : M // Ψ x = μ},
      f (Quotient.mk _ x) = Quotient.mk _ ⟨e x.1, (he x.1).trans x.2⟩ := by
  let l : {x : M // Ψ x = μ} ≃ₜ {x : M // Φ x = μ} := e.subtype fun x => by rw [he]
  refine ⟨Homeomorph.Quotient.congr l fun a b => ?_, fun x => rfl⟩
  constructor
  · rintro ⟨u, hab⟩
    exact ⟨u, ((hu u.1 b.1).symm.trans (congrArg e hab))⟩
  · rintro ⟨u, hab⟩
    exact ⟨u, e.injective ((hu u.1 b.1).trans hab)⟩

end LieGroup

end
