import Canon.Lemmas.Comodule.GroupGrading

/-!
# Homogeneous parts of a comodule for a cocentral map to any group algebra

For a finite group, `FDComod.exists_decomposition_of_cocentral` decomposes every finite-dimensional
comodule into homogeneous ones. Here the group is arbitrary: only finitely many degrees occur in a
finite-dimensional comodule.
-/

open scoped TensorProduct

open CategoryTheory

universe u v w

noncomputable section

namespace FDComod

variable {k : Type u} [Field k] {Γ : Type w}

/-- An element of `M ⊗ k[Γ]` has finitely many coefficients, and it is the sum over them. -/
theorem exists_finset_sum_coeff_tmul_single {M : Type*} [AddCommGroup M] [Module k M]
    (t : M ⊗[k] MonoidAlgebra k Γ) :
    ∃ T : Finset Γ, ∀ U : Finset Γ, T ⊆ U →
      ∑ a ∈ U, TensorProduct.rid k M ((coeffFunctional k a).lTensor M t) ⊗ₜ[k]
        MonoidAlgebra.single a (1 : k) = t := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun U _ => by simp⟩
  | tmul m x =>
    refine ⟨x.coeff.support, fun U hU => ?_⟩
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, coeffFunctional_apply,
      TensorProduct.smul_tmul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [← TensorProduct.tmul_sum]
    congr 1
    apply MonoidAlgebra.ext
    ext b
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · exact (Finsupp.notMem_support_iff.1 fun h => hb (hU h)).symm
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨T, hT⟩ := hy
    refine ⟨S ∪ T, fun U hU => ?_⟩
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    rw [hS U (Finset.subset_union_left.trans hU), hT U (Finset.subset_union_right.trans hU)]

variable {A : Type v} [AddCommMonoid A] [Module k A] [Coalgebra k A]
  {p : A →ₗ[k] MonoidAlgebra k Γ}

/-- Only finitely many degrees occur in a finite-dimensional comodule. -/
theorem exists_finset_lTensor_coact (p : A →ₗ[k] MonoidAlgebra k Γ) (M : FDComod k A) :
    ∃ T : Finset Γ, ∀ m : M, p.lTensor M (M.coact m) =
      ∑ a ∈ T, act (degreeFunctional p a) M m ⊗ₜ[k] MonoidAlgebra.single a (1 : k) := by
  classical
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule k M).FG)
  choose T hT using fun m : M => exists_finset_sum_coeff_tmul_single (p.lTensor M (M.coact m))
  refine ⟨S.biUnion T, fun m => ?_⟩
  have hm : m ∈ Submodule.span k (S : Set M) := hS ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx =>
    refine (hT x _ (Finset.subset_biUnion_of_mem T hx)).symm.trans
      (Finset.sum_congr rfl fun a _ => ?_)
    rw [act_apply, degreeFunctional, LinearMap.lTensor_comp_apply]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul, Finset.sum_add_distrib]
  | smul c x _ hx => simp only [map_smul, hx, Finset.smul_sum, TensorProduct.smul_tmul']

variable [DecidableEq Γ]
  (hΔ : TensorProduct.map p p ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ p)
  (hε : Coalgebra.counit ∘ₗ p = Coalgebra.counit)
  (hc : p.rTensor A ∘ₗ Coalgebra.comul =
    p.rTensor A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ Coalgebra.comul)

omit [DecidableEq Γ] in
include hε in
/-- The projections onto the parts of the finitely many degrees that occur add up to the
identity. -/
theorem sum_finset_degreeProj (M : FDComod k A) {T : Finset Γ}
    (hT : ∀ m : M, p.lTensor M (M.coact m) =
      ∑ a ∈ T, act (degreeFunctional p a) M m ⊗ₜ[k] MonoidAlgebra.single a (1 : k)) :
    ∑ a ∈ T, degreeProj hc a M = 𝟙 M := by
  apply hom_ext
  rw [toLinearMap_sum]
  ext m
  have h1 := congrArg (fun t => TensorProduct.rid k M
    ((Coalgebra.counit (R := k) (A := MonoidAlgebra k Γ)).lTensor M t)) (hT m)
  simp only [← LinearMap.lTensor_comp_apply, hε, map_sum, LinearMap.lTensor_tmul,
    MonoidAlgebra.counit_single, CommSemiring.counit_apply, TensorProduct.rid_tmul, one_smul] at h1
  rw [counit_apply, TensorProduct.rid_tmul, one_smul] at h1
  rw [LinearMap.sum_apply]
  exact h1.symm

include hΔ in
/-- The image of the projection onto the part of degree `a` is homogeneous of degree `a`. -/
theorem hasDegree_image_of_mem (M : FDComod k A) {T : Finset Γ}
    (hT : ∀ m : M, p.lTensor M (M.coact m) =
      ∑ a ∈ T, act (degreeFunctional p a) M m ⊗ₜ[k] MonoidAlgebra.single a (1 : k)) {a : Γ}
    (ha : a ∈ T) (he : degreeProj hc a M ≫ degreeProj hc a M = degreeProj hc a M) :
    HasDegree p a (image (degreeProj hc a M) he) := by
  have key : ∀ b, imageι (degreeProj hc a M) he ≫ degreeProj hc b M =
      if a = b then imageι (degreeProj hc a M) he else 0 := by
    intro b
    calc imageι (degreeProj hc a M) he ≫ degreeProj hc b M
        = imageι (degreeProj hc a M) he ≫ degreeProj hc a M ≫ degreeProj hc b M := by
          rw [← Category.assoc, imageι_comp]
      _ = if a = b then imageι (degreeProj hc a M) he else 0 := by
          rw [degreeProj_comp_degreeProj hΔ]
          split_ifs
          · rw [imageι_comp]
          · rw [Limits.comp_zero]
  refine hasDegree_of_retract (imageι (degreeProj hc a M) he) (imageπ (degreeProj hc a M) he)
    (imageι_π _ _) fun y => ?_
  rw [hT, Finset.sum_eq_single a]
  · have h := congrArg (fun f => Hom.toLinearMap f y) (key a)
    simp only [if_true, toLinearMap_comp, toLinearMap_degreeProj, LinearMap.comp_apply] at h
    rw [h]
  · intro b _ hb
    have h := congrArg (fun f => Hom.toLinearMap f y) (key b)
    simp only [if_neg (Ne.symm hb), toLinearMap_comp, toLinearMap_degreeProj,
      LinearMap.comp_apply, toLinearMap_zero, LinearMap.zero_apply] at h
    rw [h, TensorProduct.zero_tmul]
  · exact fun h => absurd ha h

include hΔ hε hc in
/-- Every finite-dimensional comodule is a direct sum of finitely many homogeneous comodules, for a
cocentral map of the coalgebra to the group algebra of any group. -/
theorem exists_finite_decomposition_of_cocentral (M : FDComod k A) :
    ∃ (n : ℕ) (g : Fin n → Γ) (Y : Fin n → FDComod k A) (b : Limits.Bicone Y),
      (∀ i, HasDegree p (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt) := by
  have he : ∀ a, degreeProj hc a M ≫ degreeProj hc a M = degreeProj hc a M := fun a => by
    rw [degreeProj_comp_degreeProj hΔ, if_pos rfl]
  obtain ⟨T, hT⟩ := exists_finset_lTensor_coact p M
  let e : Fin T.card ≃ T := T.equivFin.symm
  let b : Limits.Bicone fun i => image (degreeProj hc (e i).1 M) (he (e i)) :=
    { pt := M
      π := fun i => imageπ (degreeProj hc (e i).1 M) (he (e i))
      ι := fun i => imageι (degreeProj hc (e i).1 M) (he (e i))
      ι_π := by
        intro i j
        by_cases hij : i = j
        · subst hij
          rw [dif_pos rfl, imageι_π]
          rfl
        · rw [dif_neg hij]
          calc imageι (degreeProj hc (e i).1 M) (he (e i)) ≫
                imageπ (degreeProj hc (e j).1 M) (he (e j))
              = imageι (degreeProj hc (e i).1 M) (he (e i)) ≫
                  (degreeProj hc (e i).1 M ≫ degreeProj hc (e j).1 M) ≫
                    imageπ (degreeProj hc (e j).1 M) (he (e j)) := by
                rw [Category.assoc, comp_imageπ, ← Category.assoc, imageι_comp]
            _ = 0 := by
                rw [degreeProj_comp_degreeProj hΔ,
                  if_neg fun h => hij (e.injective (Subtype.ext h)), Limits.zero_comp,
                  Limits.comp_zero] }
  refine ⟨_, fun i => (e i).1, _, b,
    fun i => hasDegree_image_of_mem hΔ hc M hT (e i).2 (he (e i)), ⟨?_⟩, ⟨Iso.refl M⟩⟩
  refine Limits.isBilimitOfTotal b ?_
  calc ∑ j, b.π j ≫ b.ι j = ∑ j, degreeProj hc (e j).1 M :=
        Finset.sum_congr rfl fun j _ => imageπ_ι _ _
    _ = ∑ a : T, degreeProj hc a.1 M := Equiv.sum_comp e fun a => degreeProj hc a.1 M
    _ = 𝟙 M := (Finset.sum_coe_sort T fun a => degreeProj hc a M).trans
        (sum_finset_degreeProj hε hc M hT)

/-- The line with the coaction `c ↦ c ⊗ a`, a comodule over the group algebra. -/
def degreeLine (k : Type u) [Field k] (a : Γ) : FDComod k (MonoidAlgebra k Γ) where
  carrier := k
  coact := (TensorProduct.mk k k (MonoidAlgebra k Γ)).flip (MonoidAlgebra.single a 1)
  coassoc := by
    ext
    simp
  counit := by
    ext
    simp

end FDComod
