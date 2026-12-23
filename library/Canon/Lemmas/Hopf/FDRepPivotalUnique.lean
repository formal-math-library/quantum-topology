import Canon.Lemmas.Hopf.FDRepSemisimple

/-!
# All pivotal structures on the representations of a Hopf algebra

A pivotal element of a Hopf algebra gives the category of finite-dimensional representations a
pivotal structure.  If the algebra is finite-dimensional, then every pivotal structure arises in
this way, from exactly one pivotal element.

## Main result

* `Hopf.FDRep.bijective_pivotalCategory`
-/

universe u v

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

namespace Hopf.FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

/-- The isomorphisms of a pivotal structure from the representations to their double duals are the
action of one element of the algebra, followed by evaluation. -/
theorem exists_pivotalIso_val_eq [Module.Finite k A] (P : PivotalCategoryB (FDRep k A)) :
    ∃ g : A, ∀ M : FDRep k A, (P.pivotalIso M).hom.1 = Module.Dual.eval k M.V ∘ₗ M.ρ g := by
  let T (M : FDRep k A) : M.V →ₗ[k] M.V :=
    (Module.evalEquiv k M.V).symm.toLinearMap ∘ₗ (P.pivotalIso M).hom.1
  have hT (M : FDRep k A) (m : M.V) : Module.Dual.eval k M.V (T M m) = (P.pivotalIso M).hom.1 m :=
    (Module.evalEquiv k M.V).apply_symm_apply _
  have hnat {M N : FDRep k A} (f : M ⟶ N) (m : M.V) : T N (f.1 m) = f.1 (T M m) := by
    apply (Module.evalEquiv k N.V).injective
    refine (hT N _).trans ?_
    have h := LinearMap.congr_fun (congrArg Subtype.val (P.pivotalIso_naturality f)) m
    rw [comp_val, comp_val, rightAdjointMate_val, rightAdjointMate_val] at h
    refine h.trans (LinearMap.ext fun (φ : Module.Dual k N.V) => ?_)
    exact LinearMap.congr_fun (hT M m).symm (φ ∘ₗ f.1)
  refine ⟨(regularEquiv k A).symm (T _ (regularEquiv k A 1)), fun M => LinearMap.ext fun m => ?_⟩
  have h := hnat ((homRegularEquiv M).symm m) (regularEquiv k A 1)
  rw [show ((homRegularEquiv M).symm m).1 (regularEquiv k A 1) = m from
    (homRegularEquiv M).apply_symm_apply m] at h
  exact (hT M m).symm.trans (congrArg (Module.Dual.eval k M.V) h)

/-- An element of the algebra whose action, followed by evaluation, is a pivotal structure is a
pivotal element. -/
theorem isPivotalElem_of_pivotalIso_val_eq [Module.Finite k A] {P : PivotalCategoryB (FDRep k A)}
    {g : A} (hg : ∀ M : FDRep k A, (P.pivotalIso M).hom.1 = Module.Dual.eval k M.V ∘ₗ M.ρ g) :
    IsPivotalElem k g := by
  have hS (x : A) : g * x = antipode k (antipode k x) * g := by
    have h := (P.pivotalIso (regular k A)).hom.2.apply x (regularEquiv k A 1)
    rw [hg, regular_ρ_apply, mul_one] at h
    apply (regularEquiv k A).injective
    apply (Module.evalEquiv k (regular k A).V).injective
    refine LinearMap.ext fun φ => ?_
    have h1 := LinearMap.congr_fun h φ
    change φ ((regular k A).ρ g (regularEquiv k A x)) =
      φ ((regular k A).ρ _ ((regular k A).ρ g (regularEquiv k A 1))) at h1
    rw [regular_ρ_apply, regular_ρ_apply, regular_ρ_apply, mul_one] at h1
    exact h1
  have hΔ : Coalgebra.comul (R := k) g = g ⊗ₜ[k] g := by
    have h := P.pivotalIso_tensor (regular k A) (regular k A)
    rw [doubleDualTensorHom, ← Category.assoc, ← Iso.eq_comp_inv] at h
    have h1 := congrArg Subtype.val h
    rw [comp_val, comp_val, rightAdjointMate_val, rightDualTensorIso_inv_val,
      rightDualTensorIso_inv_val, hg] at h1
    have h2 : tensorRep (regular k A).ρ (regular k A).ρ g
        (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1) =
          regularEquiv k A g ⊗ₜ[k] regularEquiv k A g := by
      apply (Module.evalEquiv k ((regular k A).V ⊗[k] (regular k A).V)).injective
      refine LinearMap.ext fun φ => ?_
      obtain ⟨t, rfl⟩ :=
        (TensorProduct.dualDistribEquiv k (regular k A).V (regular k A).V).surjective φ
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul φ ψ =>
        have h3 : TensorProduct.dualDistrib k _ _ (φ ⊗ₜ[k] ψ)
            (tensorRep (regular k A).ρ (regular k A).ρ g
              (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1)) =
            (show Module.Dual k (Module.Dual k (regular k A).V) from
              (P.pivotalIso (regular k A)).hom.1 (regularEquiv k A 1)) ψ *
            (show Module.Dual k (Module.Dual k (regular k A).V) from
              (P.pivotalIso (regular k A)).hom.1 (regularEquiv k A 1)) φ :=
          LinearMap.congr_fun (LinearMap.congr_fun h1
            (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1)) (ψ ⊗ₜ[k] φ)
        rw [hg] at h3
        refine h3.trans ((mul_comm _ _).trans ?_)
        change φ ((regular k A).ρ g (regularEquiv k A 1)) *
          ψ ((regular k A).ρ g (regularEquiv k A 1)) = φ _ * ψ _
        rw [regular_ρ_apply, mul_one]
      | add s t hs ht => simp only [map_add, hs, ht]
    have h3 (z : A ⊗[k] A) : Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map (regular k A).ρ (regular k A).ρ z)
          (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1) =
        TensorProduct.congr (regularEquiv k A) (regularEquiv k A) z := by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul a b =>
        change (regular k A).ρ a _ ⊗ₜ[k] (regular k A).ρ b _ = _
        rw [regular_ρ_apply, regular_ρ_apply, mul_one, mul_one, TensorProduct.congr_tmul]
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    rw [tensorRep_apply, h3] at h2
    exact (TensorProduct.congr (regularEquiv k A) (regularEquiv k A)).injective h2
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h := congrArg Subtype.val (P.pivotalIso (regular k A)).hom_inv_id
    rw [comp_val, hg, map_zero, LinearMap.comp_zero, LinearMap.comp_zero] at h
    have h1 := (regularEquiv k A).injective
      ((LinearMap.congr_fun h (regularEquiv k A 1)).symm.trans (map_zero (regularEquiv k A)).symm)
    exact one_ne_zero (α := k) (by
      rw [← Bialgebra.counit_one (R := k) (A := A), h1, map_zero])
  have hε : Coalgebra.counit (R := k) g = 1 := by
    have h := Coalgebra.rTensor_counit_comul (R := k) g
    rw [hΔ, LinearMap.rTensor_tmul] at h
    have h1 := congrArg (TensorProduct.lid k A) h
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at h1
    exact smul_left_injective k hg0 (h1.trans (one_smul k g).symm)
  have hgl : IsGroupLikeElem k g := ⟨hε, hΔ⟩
  exact ⟨hgl, fun x => by rw [hS, mul_assoc, hgl.mul_antipode_cancel, mul_one]⟩

/-- **The pivotal structures on the finite-dimensional representations of a finite-dimensional Hopf
algebra are those of its pivotal elements**, each of exactly one. -/
theorem bijective_pivotalCategory [Module.Finite k A] :
    Function.Bijective fun g : {g : A // IsPivotalElem k g} => pivotalCategory g.2 := by
  refine ⟨fun g g' h => Subtype.ext ?_, fun P => ?_⟩
  · have h1 := LinearMap.congr_fun (congrArg (fun P : PivotalCategoryB (FDRep k A) =>
      (P.pivotalIso (regular k A)).hom.1) h) (regularEquiv k A 1)
    have h2 : (regular k A).ρ g.1 (regularEquiv k A 1) =
        (regular k A).ρ g'.1 (regularEquiv k A 1) :=
      (Module.evalEquiv k (regular k A).V).injective h1
    rw [regular_ρ_apply, regular_ρ_apply, mul_one, mul_one] at h2
    exact (regularEquiv k A).injective h2
  · obtain ⟨g, hg⟩ := exists_pivotalIso_val_eq P
    have hp : IsPivotalElem k g := isPivotalElem_of_pivotalIso_val_eq hg
    refine ⟨⟨g, hp⟩, ?_⟩
    obtain ⟨p, _, _⟩ := P
    obtain rfl : pivotalIso hp = p := funext fun M => Iso.ext (hom_ext (hg M).symm)
    rfl

end Hopf.FDRep
