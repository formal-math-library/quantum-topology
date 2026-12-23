/-
Symmetries of products of Hamiltonian algebras and of their contractions.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Product
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Associativity

/-!
# Symmetries of products and contractions

## Main results

* `GarsideBaxter.MooreTachikawa.prod_congr`, `prod_reindex`, `prod_comm`: products respect
  isomorphisms and relabellings and are commutative.
* `GarsideBaxter.MooreTachikawa.IsContraction.swap`: the two legs of a pair may be exchanged.
-/

noncomputable section

open RightComodule TensorProduct
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α α' β β' γ κ : Type}

/-- Products of isomorphic algebras are isomorphic. -/
theorem prod_congr {X X' : HamiltonianAlgebra fun _ : α ↦ G}
    {Y Y' : HamiltonianAlgebra fun _ : β ↦ G} (hX : X.Isomorphic X') (hY : Y.Isomorphic Y') :
    (prod X Y).Isomorphic (prod X' Y') := by
  obtain ⟨e, he, heact, hemom⟩ := isomorphic_iff.1 hX
  obtain ⟨f, hf, hfact, hfmom⟩ := isomorphic_iff.1 hY
  set E := Algebra.TensorProduct.congr e f with hE
  have hbr : ∀ u v : X.carrier ⊗[ℂ] Y.carrier,
      E ((X.poisson.tensorProduct Y.poisson).bracket u v) =
        (X'.poisson.tensorProduct Y'.poisson).bracket (E u) (E v) := fun u v ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [map_add, hv, hv']
      | tmul a' b' =>
        simp [hE, PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, he, hf]
  have hl : ∀ a g (u : X.carrier ⊗[ℂ] Y.carrier),
      E (Algebra.TensorProduct.map ((X.action a).act g) (AlgHom.id ℂ Y.carrier) u) =
        Algebra.TensorProduct.map ((X'.action a).act g) (AlgHom.id ℂ Y'.carrier) (E u) :=
    fun a g u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, hu, hu']
    | tmul x y => exact congrArg (· ⊗ₜ[ℂ] f y) (heact a g x)
  have hr : ∀ b g (u : X.carrier ⊗[ℂ] Y.carrier),
      E (Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ((Y.action b).act g) u) =
        Algebra.TensorProduct.map (AlgHom.id ℂ X'.carrier) ((Y'.action b).act g) (E u) :=
    fun b g u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, hu, hu']
    | tmul x y => exact congrArg (e x ⊗ₜ[ℂ] ·) (hfact b g y)
  refine isomorphic_iff.2 ⟨E, hbr, ?_, ?_⟩
  · rintro (a | b) g u
    · rw [prod_act_inl, prod_act_inl]
      exact hl a g u
    · rw [prod_act_inr, prod_act_inr]
      exact hr b g u
  · rintro (a | b) ξ
    · rw [prod_comoment_inl, prod_comoment_inl]
      exact congrArg₂ (· ⊗ₜ[ℂ] ·) (hemom a ξ) (map_one f)
    · rw [prod_comoment_inr, prod_comoment_inr]
      exact congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one e) (hfmom b ξ)

/-- The product of relabelled algebras is the relabelled product. -/
theorem prod_reindex (X : HamiltonianAlgebra fun _ : α ↦ G)
    (Y : HamiltonianAlgebra fun _ : β ↦ G) (σ : α' ≃ α) (τ : β' ≃ β) :
    (prod (X.reindex σ) (Y.reindex τ)).Isomorphic ((prod X Y).reindex (σ.sumCongr τ)) := by
  refine isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, ?_, ?_⟩
  · rintro (a | b) g u <;> rfl
  · rintro (a | b) ξ <;> rfl

/-- The braiding is an isomorphism of the products. -/
theorem prod_comm (X : HamiltonianAlgebra fun _ : α ↦ G)
    (Y : HamiltonianAlgebra fun _ : β ↦ G) :
    (prod X Y).Isomorphic ((prod Y X).reindex (Equiv.sumComm α β)) := by
  set E := Algebra.TensorProduct.comm ℂ X.carrier Y.carrier with hE
  have hl : ∀ a g (u : X.carrier ⊗[ℂ] Y.carrier),
      E (Algebra.TensorProduct.map ((X.action a).act g) (AlgHom.id ℂ Y.carrier) u) =
        Algebra.TensorProduct.map (AlgHom.id ℂ Y.carrier) ((X.action a).act g) (E u) :=
    fun a g u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, hu, hu']
    | tmul x y => simp [hE]
  have hr : ∀ b g (u : X.carrier ⊗[ℂ] Y.carrier),
      E (Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ((Y.action b).act g) u) =
        Algebra.TensorProduct.map ((Y.action b).act g) (AlgHom.id ℂ X.carrier) (E u) :=
    fun b g u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, hu, hu']
    | tmul x y => simp [hE]
  refine isomorphic_iff.2
      ⟨E, fun u v ↦ PoissonAlgebra.comm_tensorProduct_bracket X.poisson Y.poisson u v, ?_, ?_⟩
  · rintro (a | b) g u
    · show E _ = ((prod Y X).action (.inr a)).act g _
      rw [prod_act_inl, prod_act_inr]
      exact hl a g u
    · show E _ = ((prod Y X).action (.inl b)).act g _
      rw [prod_act_inl, prod_act_inr]
      exact hr b g u
  · rintro (a | b) ξ
    · show E _ = ((prod Y X).action (.inr a)).comoment ξ
      rw [prod_comoment_inl, prod_comoment_inr]
      rfl
    · show E _ = ((prod Y X).action (.inl b)).comoment ξ
      rw [prod_comoment_inl, prod_comoment_inr]
      rfl

/-- Exchanging the two legs of a pair does not change the contraction. -/
theorem IsContraction.swap {X : HamiltonianAlgebra fun _ : α ↦ G}
    {Z : HamiltonianAlgebra fun _ : γ ↦ G} {i j : κ → α} {e : γ → α}
    (h : IsContraction X i j e Z) (hij : ∀ k, i k ≠ j k) : IsContraction X j i e Z := by
  obtain ⟨π, hπ⟩ := h
  have hI : pairIdeal X j i = pairIdeal X i j :=
    congrArg (fun v ↦ Ideal.span (Set.range v)) (funext fun p ↦ add_comm _ _)
  have hS : ∀ z, z ∈ pairInvariants X j i ↔ z ∈ pairInvariants X i j := fun z ↦ by
    simp only [mem_pairInvariants]
    refine forall_congr' fun k ↦ forall_congr' fun g ↦ ?_
    exact iff_of_eq (congrArg (· = z) (X.act_comm (j k) (i k) (hij k).symm g g z))
  let φ : pairInvariants X j i →ₐ[ℂ] pairInvariants X i j :=
    Subalgebra.inclusion fun z hz ↦ (hS z).1 hz
  have hv : ∀ z, (φ z : X.carrier) = z := fun z ↦ Subalgebra.coe_inclusion _ z
  have hφ : Function.Surjective φ := fun z ↦
    ⟨⟨z.1, (hS _).2 z.2⟩, Subtype.ext (hv _)⟩
  have hφI : ∀ z, (φ z : X.carrier) ∈ (pairIdeal X i j).radical ↔
      (z : X.carrier) ∈ (pairIdeal X j i).radical := fun z ↦ by rw [hv, hI]
  refine ⟨π.comp φ, ⟨hπ.isInvariantQuotient.1.comp hφ, fun x ↦
    (hπ.isInvariantQuotient.2 (φ x)).trans (hφI x)⟩, fun x y ↦ ?_, fun b g x ↦ ?_,
    fun b ξ ↦ ?_⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.bracket (φ x) (φ y)
    obtain ⟨r, rfl⟩ := hφ r
    rw [hv, hv, hv] at hr
    exact ⟨r, hr, hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.act b g (φ x)
    obtain ⟨r, rfl⟩ := hφ r
    rw [hv, hv] at hr
    exact ⟨r, hr, hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.comoment b ξ
    obtain ⟨r, rfl⟩ := hφ r
    rw [hv] at hr
    exact ⟨r, hr, hr'⟩

end GarsideBaxter.MooreTachikawa
