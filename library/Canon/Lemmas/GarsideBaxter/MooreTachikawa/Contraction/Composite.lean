/-
Composition as the contraction of a product.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Product
import Canon.Lemmas.FurtherNotions.Hamiltonian.MiddleGroups

/-!
# Composition as contraction

A contraction of a product along the middle factors is the quotient of the functions that the middle
factors fix by those that vanish on the zero locus, which is the composite through the reduced zero
locus.

## Main results

* `GarsideBaxter.MooreTachikawa.isReducedComposite_of_isContraction`: the bridge.
-/

noncomputable section

open TensorProduct RightComodule FurtherNotions.Hamiltonian

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α γ κ : Type}

/-- A contraction of a product along the middle factors is the composite through the reduced zero
locus. -/
theorem isReducedComposite_of_isContraction [Finite κ] [Algebra.Smooth ℂ G.functions]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    {X : HamiltonianAlgebra fun _ : α ⊕ κ ↦ G} {Y : HamiltonianAlgebra fun _ : κ ⊕ γ ↦ G}
    {Z : HamiltonianAlgebra fun _ : α ⊕ γ ↦ G}
    (hZ : IsContraction (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)
      (Sum.map Sum.inl Sum.inr) Z) :
    HamiltonianAlgebra.IsReducedComposite X.split Y.split Z.split := by
  obtain ⟨π, hπ⟩ := hZ
  have hJ : HamiltonianAlgebra.momentIdeal X.split Y.split =
      pairIdeal (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl) := by
    refine congrArg Ideal.span (Set.ext fun z ↦ ⟨?_, ?_⟩)
    · rintro ⟨⟨k, ξ⟩, rfl⟩
      exact ⟨(k, ξ), congrArg₂ (· + ·) (prod_comoment_inl _ ξ) (prod_comoment_inr _ ξ)⟩
    · rintro ⟨⟨k, ξ⟩, rfl⟩
      exact ⟨⟨k, ξ⟩, (congrArg₂ (· + ·) (prod_comoment_inl _ ξ) (prod_comoment_inr _ ξ)).symm⟩
  have hact : ∀ k g, HamiltonianAlgebra.diagonalAct X.split Y.split k g =
      pairAct (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl) k g := fun k g ↦ by
    refine Eq.trans ?_ (congrArg₂ AlgHom.comp (prod_act_inl (Sum.inr k) g)
      (prod_act_inr (Sum.inl k) g)).symm
    exact Algebra.TensorProduct.ext' fun u v ↦ rfl
  refine (isReducedComposite_iff_fixed (X := X.split) (Y := Y.split) (fun _ ↦ hμ)
    (S := pairInvariants (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)) fun z ↦
      mem_pairInvariants.trans (forall₂_congr fun k g ↦
        iff_of_eq (congrArg (fun f ↦ f z = z) (hact k g).symm))).2
        ⟨π, isSubquotient_outer_iff.2 ⟨fun x ↦ ?_, fun z ↦ ?_, fun z w _ _ ↦ hπ.bracket z w,
          fun a g z ↦ ?_, fun c g z ↦ ?_, fun a ξ ↦ ?_, fun c ξ ↦ ?_⟩⟩
  · exact (hπ.isInvariantQuotient.1 x).imp fun z hz ↦ ⟨z.2, hz⟩
  · rw [hJ]
    exact hπ.isInvariantQuotient.2 z
  · obtain ⟨r, hr, hr'⟩ := hπ.act (.inl a) g z
    exact ⟨r, hr.trans (DFunLike.congr_fun (prod_act_inl (Sum.inl a) g) _), hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.act (.inr c) g z
    exact ⟨r, hr.trans (DFunLike.congr_fun (prod_act_inr (Sum.inr c) g) _), hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.comoment (.inl a) ξ
    exact ⟨r, hr.trans (prod_comoment_inl _ ξ), hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.comoment (.inr c) ξ
    exact ⟨r, hr.trans (prod_comoment_inr _ ξ), hr'⟩

/-- The same for a coisotropic zero locus.  The closure of the radical under the bracket, which
makes the locus coisotropic, is not needed. -/
theorem IsContraction.isReducedComposite [Finite κ] [Algebra.Smooth ℂ G.functions]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    {X : HamiltonianAlgebra fun _ : α ⊕ κ ↦ G} {Y : HamiltonianAlgebra fun _ : κ ⊕ γ ↦ G}
    {Z : HamiltonianAlgebra fun _ : α ⊕ γ ↦ G}
    (_ : ∀ x ∈ (pairIdeal (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)).radical,
      ∀ y ∈ (pairIdeal (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)).radical,
        (prod X Y).poisson.bracket x y ∈
          (pairIdeal (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)).radical)
    (hZ : IsContraction (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)
      (Sum.map Sum.inl Sum.inr) Z) :
    HamiltonianAlgebra.IsReducedComposite X.split Y.split Z.split :=
  isReducedComposite_of_isContraction hμ hZ

end GarsideBaxter.MooreTachikawa
