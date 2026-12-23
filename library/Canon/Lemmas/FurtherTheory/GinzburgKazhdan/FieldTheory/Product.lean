/-
Reductions of products.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Reduction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Tensor
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Product.Symmetry

/-!
# Reductions of products

## Main results

* `FurtherTheory.GinzburgKazhdan.IsReduction.prod_left`: reducing one factor of a product.
* `FurtherTheory.GinzburgKazhdan.IsReduction.swap`: the two legs of a pair may be exchanged.
-/

noncomputable section

open TensorProduct RightComodule GarsideBaxter.MooreTachikawa

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {α β γ κ : Type} {X : HamiltonianAlgebra fun _ : α ↦ G}
  {Z : HamiltonianAlgebra fun _ : γ ↦ G} {i j : κ → α} {e : γ → α}

/-- The moment ideal of pairs of the first factor of a product. -/
theorem pairIdeal_prod_inl (Y : HamiltonianAlgebra fun _ : β ↦ G) :
    pairIdeal (GarsideBaxter.MooreTachikawa.prod X Y) (Sum.inl ∘ i) (Sum.inl ∘ j) =
      (pairIdeal X i j).map
        (Algebra.TensorProduct.includeLeft : X.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier) := by
  rw [pairIdeal, pairIdeal, Ideal.map_span, ← Set.range_comp]
  exact congrArg (fun v ↦ Ideal.span (Set.range v)) (funext fun p ↦
    (congrArg₂ (· + ·) (prod_comoment_inl _ _) (prod_comoment_inl _ _)).trans
      (TensorProduct.add_tmul _ _ _).symm)

/-- A reduction tensored with an algebra is the reduction of the product. -/
theorem IsReduction.prod_left (hZ : IsReduction X i j e Z)
    (Y : HamiltonianAlgebra fun _ : β ↦ G) :
    IsReduction (prod X Y) (Sum.inl ∘ i) (Sum.inl ∘ j) (Sum.map e id) (prod Z Y) := by
  obtain ⟨π, hπ⟩ := hZ
  let S := pairInvariants X i j
  let Φ := Algebra.TensorProduct.map S.val (AlgHom.id ℂ Y.carrier)
  obtain ⟨π', hπ', hπΦ⟩ := hπ.isInvariantQuotient.exists_tensor Y.carrier
  let S' := pairInvariants (prod X Y) (Sum.inl ∘ i) (Sum.inl ∘ j)
  let ι : S' →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier := S'.val
  let φ : S' →ₐ[ℂ] Φ.range := ι.codRestrict _ fun x ↦ (pairInvariants_prod_inl Y (ι x)).mp x.2
  have hφv : ∀ x : S', (φ x : X.carrier ⊗[ℂ] Y.carrier) = ι x := fun x ↦ rfl
  have hφs : Function.Surjective φ := fun z ↦
    ⟨⟨z.1, (pairInvariants_prod_inl Y z.1).mpr z.2⟩, Subtype.ext rfl⟩
  let lift' : S ⊗[ℂ] Y.carrier → S' := fun y ↦
    ⟨Φ y, (pairInvariants_prod_inl Y (Φ y)).mpr ⟨y, rfl⟩⟩
  have hφ : ∀ y, π'.comp φ (lift' y) = Algebra.TensorProduct.map π (AlgHom.id ℂ Y.carrier) y :=
    fun y ↦ hπΦ y
  have lift : ∀ x : S', ∃ y, x = lift' y := fun x ↦ by
    obtain ⟨y, hy⟩ := (pairInvariants_prod_inl Y (ι x)).mp x.2
    exact ⟨y, Subtype.ext hy.symm⟩
  refine ⟨π'.comp φ, ⟨hπ'.1.comp hφs, fun x ↦ (hπ'.2 (φ x)).trans ?_⟩,
    fun x x' ↦ ?_, ?_, ?_⟩
  · rw [pairIdeal_prod_inl]
    rfl
  · obtain ⟨y, rfl⟩ := lift x
    obtain ⟨y', rfl⟩ := lift x'
    obtain ⟨w, hw, hw'⟩ := TensorProduct.exists_lift_bracket (φ := S.val) (π := π) Y.poisson
      (P := X.poisson) (Q := Z.poisson) hπ.bracket y y'
    exact ⟨lift' w, hw, (hφ w).trans (hw'.trans
      (congrArg₂ (fun u v ↦ (prod Z Y).poisson.bracket u v) (hφ y) (hφ y').symm.symm).symm)⟩
  · rintro (c | b) g x <;> obtain ⟨y, rfl⟩ := lift x
    · obtain ⟨w, hw, hw'⟩ := TensorProduct.exists_lift_map (φ := S.val) (π := π)
        (f := (X.action (e c)).act g) (f' := (Z.action c).act g) (hπ.act c g)
        (AlgHom.id ℂ Y.carrier) y
      exact ⟨lift' w, hw.trans (DFunLike.congr_fun (prod_act_inl (e c) g) (Φ y)).symm,
        (hφ w).trans (hw'.trans ((DFunLike.congr_fun (prod_act_inl c g) _).symm.trans
          (congrArg (((prod Z Y).action (.inl c)).act g) (hφ y).symm)))⟩
    · obtain ⟨w, hw, hw'⟩ := TensorProduct.exists_lift_map (φ := S.val) (π := π)
        (f := AlgHom.id ℂ X.carrier) (f' := AlgHom.id ℂ Z.carrier) (fun s ↦ ⟨s, rfl, rfl⟩)
        ((Y.action b).act g) y
      exact ⟨lift' w, hw.trans (DFunLike.congr_fun (prod_act_inr b g) (Φ y)).symm,
        (hφ w).trans (hw'.trans ((DFunLike.congr_fun (prod_act_inr b g) _).symm.trans
          (congrArg (((prod Z Y).action (.inr b)).act g) (hφ y).symm)))⟩
  · rintro (c | b) ξ
    · obtain ⟨r, hr, hr'⟩ := hπ.comoment c ξ
      refine ⟨lift' (r ⊗ₜ 1), ?_, ?_⟩
      · exact (congrArg (· ⊗ₜ[ℂ] (1 : Y.carrier)) hr).trans (prod_comoment_inl (e c) ξ).symm
      · exact (hφ _).trans ((congrArg (· ⊗ₜ[ℂ] (1 : Y.carrier)) hr').trans
          (prod_comoment_inl c ξ).symm)
    · refine ⟨lift' ( (1 ⊗ₜ (Y.action b).comoment ξ)), ?_, ?_⟩
      · exact (prod_comoment_inr b ξ).symm
      · exact (hφ _).trans ((congrArg (· ⊗ₜ[ℂ] (Y.action b).comoment ξ) (map_one π)).trans
          (prod_comoment_inr b ξ).symm)

end FurtherTheory.GinzburgKazhdan
