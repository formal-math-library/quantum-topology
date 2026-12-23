import Canon.Lemmas.InfinityCat.Stable.BiCartesianCriterion
import Canon.Lemmas.InfinityCat.Stable.CofiberPullback

/-!
# Stability from invertible suspension

A pointed quasicategory with cofibres whose suspension is an equivalence is stable: every arrow is
the right edge of a cofibre square, and cofibre squares are pullback squares (Lurie, *Higher
algebra*, Proposition 1.4.2.11 and Corollary 1.4.2.27).

## Main result

* `InfinityCat.isStableCategory_of_suspension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {X : SSet.{u}} [Quasicategory X]

/-- **A pointed quasicategory with cofibres and invertible suspension is stable.** -/
theorem isStableCategory_of_suspension (h₀ : ∃ v, IsZeroVertex X v)
    (hcof : ∀ {x'' x : X _⦋0⦌} (g'' : Edge x'' x),
      ∃ (y'' y : X _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (f : Edge x y) (h : Edge x'' y)
        (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
        IsZeroVertex X y'' ∧ IsPushoutSquare τ₁ τ₂)
    (hS : IsEquivalence ((suspensionDiagrams X).ι ≫ evalAt X (unitSquareVertex 1 1))) :
    IsStableCategory X := by
  have hcof' : ∀ {x'' x : X _⦋0⦌} (g : Edge x'' x),
      ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
    intro x'' x g
    obtain ⟨y'', y, f'', g', f, h, τ₁, τ₂, hy, hpo⟩ := hcof g
    obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    obtain ⟨-, hv, hiff⟩ := NerveSquare.isPushoutSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
    refine ⟨z, ?_, hv.symm ▸ hy, hiff.2 hpo⟩
    rw [← τ₂.d₂, ← h₂]
    exact ((unitSquareTriangle 1 0).map z).d₂.symm
  have hR := hasLiftingProperty_rightSide h₀ hcof' hS
  have hpb := isPullbackSquare_of_cofiberSquare h₀ hcof' hS
  refine isStableCategory_of_biCartesian h₀ (fun {x y} g => ?_) fun {x y} f => ?_
  · obtain ⟨z, hg, hz, hpo⟩ := hcof' g
    exact ⟨z, hz, hpo, hpb z hz hpo, (Edge.id _).ofEq rfl (by rw [hg]),
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
  · have : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) :=
      ⟨fun x => x.2 (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩)⟩
    let P : ((ihom (Δ[1] ⊗ Δ[1] : SSet.{u})).obj X).Subcomplex :=
      fullSubcomplex _ {F | IsCoexactTriangle X F}
    obtain ⟨e⟩ := nonempty_hom_of_isEmpty (X := (∂Δ[0] : SSet.{u})) (P : SSet.{u})
    let t : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
      SSet.const (homVertexEquiv _ X (SSet.yonedaEquiv.symm f.edge))
    have := hR 0
    have sq : CommSq e (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
        (P.ι ≫ (MonoidalClosed.pre squareRightSide).app X) t := ⟨hom_ext_of_isEmpty_vertex _ _⟩
    let w := sq.lift.app _ (stdSimplex.obj₀Equiv.symm 0)
    obtain ⟨z, hw⟩ := (homVertexEquiv _ X).surjective w.1
    have e' : homOfVertex w.1 = z := hw ▸ (homVertexEquiv _ X).symm_apply_apply z
    obtain ⟨hz, hpo⟩ := (vertex_mem_fullSubcomplex_iff (P := {F | IsCoexactTriangle X F}) _).1 w.2
    rw [squareCorner, e'] at hz
    rw [e'] at hpo
    refine ⟨z, hz, hpo, hpb z hz hpo, (Edge.id _).ofEq rfl ?_,
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
    have h : squareRightSide ≫ z = SSet.yonedaEquiv.symm f.edge := by
      refine (homVertexEquiv _ X).injective ((pre_app_homVertexEquiv _ _).symm.trans ?_)
      rw [hw]
      exact (congrArg (fun φ => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) sq.fac_right).trans
        (SSet.const_app_vertex _ _)
    rw [← h]
    refine congrArg (homVertexEquiv _ X) (SSet.yonedaEquiv.injective ?_)
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

end InfinityCat
