import Canon.Lemmas.LanglandsStatement.TrivialGroupGrassmannian

/-!
# The sign of the root of a point of the Grassmannian

A point of the Grassmannian with a root has, over the identity of its chain, the automorphism
that changes the sign of the root.

## Main results

* `LanglandsTheory.Grassmannian.exists_involution_root_neg`: the change of sign.
* `LanglandsTheory.Grassmannian.exists_involution_ne_id`: it is not the identity.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open scoped TensorProduct

namespace LanglandsTheory.Grassmannian

open LanglandsStatement.FactorisationOperation LanglandsStatement.TrivialGroupChain

section General

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

/-- A point has a run. -/
theorem nonempty_rootSet (A : RootedGrassmannianPoint k H X n) :
    Nonempty (RootSet A.point.chain.operation) := by
  rw [A.operation_eq]
  exact ⟨⟨Set.univ, fun a _ => Subsingleton.elim (α := Fin 1) 0 a ▸ ⟨rfl, rfl⟩,
    ⟨(0 : Fin 1), trivial⟩, fun _ _ _ _ => trivial⟩⟩

/-- The change of the sign of the root. -/
private def rootNeg (A : RootedGrassmannianPoint k H X n) : A.point ⟶ A.point where
  chain := ChainPoint.Hom.id A.point.chain
  root h := -(RootedChainPoint.Hom.id A.point).root h
  span_root {D D'} h := by
    obtain rfl := RootSet.isComap_id_iff.1 h
    exact top_unique fun x _ => Submodule.subset_span ⟨-x, neg_neg x⟩
  root_square {D D'} h x y := by
    have e : ∀ a b : A.point.root D', (-a) ⊗ₜ[A.point.chain.algebra] (-b) = a ⊗ₜ b := fun a b => by
      rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    exact Eq.mpr (congrArg (ChainPoint.IsRunPushed _ h _)
      (congrArg (A.point.square D') (e _ _)))
      ((RootedChainPoint.Hom.id A.point).root_square h x y)
  root_mul _ _ _ h _ _ _ := absurd h (TrivialGroupChain.not_isSplit A)

/-- **Every point has an involutive automorphism over the identity of its chain that changes the
sign of the root.** -/
theorem exists_involution_root_neg (A : RootedGrassmannianPoint k H X n) :
    ∃ f : A ⟶ A, f.hom.chain = ChainPoint.Hom.id A.point.chain ∧ f ≫ f = 𝟙 A ∧
      ∀ D (h : RootSet.IsComap f.hom.chain.operation D D) (x : A.point.root D),
        f.hom.root h x = -x := by
  refine ⟨⟨rootNeg A, rfl, RootedGrassmannianPoint.frame_eq_id A⟩, rfl,
    RootedGrassmannianPoint.Hom.ext ?_, fun D h x => rfl⟩
  refine RootedChainPoint.Hom.ext' (ChainPoint.Hom.id_comp _) fun {D D'} h h' x => ?_
  obtain rfl := RootSet.isComap_id_iff.1 h'
  have hD : RootSet.IsComap (rootNeg A).chain.operation D D := RootSet.isComap_id_iff.2 rfl
  exact (RootedChainPoint.Hom.comp_root _ _ h hD hD x).trans (neg_neg x)

/-- **Where two is not zero it is not the identity.** -/
theorem exists_involution_ne_id (A : RootedGrassmannianPoint k H X n)
    (h2 : (2 : A.point.chain.algebra) ≠ 0) :
    ∃ f : A ⟶ A, f.hom.chain = ChainPoint.Hom.id A.point.chain ∧ f ≫ f = 𝟙 A ∧ f ≠ 𝟙 A := by
  obtain ⟨f, hc, hf, hneg⟩ := exists_involution_root_neg A
  refine ⟨f, hc, hf, fun e => h2 ?_⟩
  obtain ⟨D⟩ := nonempty_rootSet A
  subst e
  have := A.point.invertible D
  refine eq_of_smul_eq_smul (α := A.point.root D) fun x => ?_
  rw [zero_smul, two_smul]
  exact add_eq_zero_iff_eq_neg.2 (hneg D (RootSet.isComap_id_iff.2 rfl) x)

end General

end LanglandsTheory.Grassmannian

end
