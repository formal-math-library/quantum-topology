import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftComponents
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftTransport

/-!
# Squares of deformations and transports along isomorphisms

A square between the paths of two deformations gives an edge of their starts; moving both
deformations along isomorphisms of modules gives one between the new starts, over the conjugate.

## Main results

* `LanglandsSpectral.exists_startEdge_of_transports`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {T K : CommAlgCat.{u} k} {Y : Prestack k}
  {σ σ' : Y.points _⦋0⦌} {M N : SimplicialObject (ModuleCat.{u} T)}
  {M' N' : SimplicialObject (ModuleCat.{u} K)}

/-- The edge of animated algebras of a map of simplicial algebras. -/
abbrev algebraMapEdge {A B : SimplicialObject (CommAlgCat.{u} k)} (F : A ⟶ B) :=
  (nerve.edgeMk F).map (animatedAlgebras.ofSimplicialAlgebraFunctor k)

/-- An isomorphism gives an invertible class. -/
theorem isIso_algebraMapEdge {A B : SimplicialObject (CommAlgCat.{u} k)} (F : A ⟶ B) [IsIso F] :
    IsIso (edgeClass (algebraMapEdge F)) := by
  have := animatedAlgebras.quasicategory k
  exact (isInvertibleEdge_iff_isIso_class _).1 ((isInvertibleEdge_edgeMk_of_isIso F).map _)

/-- The classes of composites. -/
theorem edgeClass_algebraMapEdge_comp {A B C : SimplicialObject (CommAlgCat.{u} k)} (F : A ⟶ B)
    (G : B ⟶ C) :
    edgeClass (algebraMapEdge F) ≫ edgeClass (algebraMapEdge G) =
      edgeClass (algebraMapEdge (F ≫ G)) :=
  (imageClass_comp (animatedAlgebras.ofSimplicialAlgebraFunctor k) (arrowClass F)
    (arrowClass G)).symm.trans (congrArg (imageClass _) (arrowClass_comp F G).symm)

/-- **An edge of starts, moved along isomorphisms.** -/
theorem exists_startEdge_of_transports
    {z : (moduleFibre (deformationsOver T Y σ) M) _⦋0⦌}
    {z' : (moduleFibre (deformationsOver K Y σ') M') _⦋0⦌}
    {w : (moduleFibre (deformationsOver T Y σ) N) _⦋0⦌}
    {w' : (moduleFibre (deformationsOver K Y σ') N') _⦋0⦌}
    {f : M ⟶ N} [IsIso f] (hw : Transports (W := deformationsOver T Y σ) (arrowClass f) z w)
    {f' : M' ⟶ N'} (hw' : Transports (W := deformationsOver K Y σ') (arrowClass f') z' w')
    (H : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y.points) (h₀ : ι₀ ≫ H = deformationPath z)
    (h₁ : ι₁ ≫ H = deformationPath z') (ε : Edge σ σ')
    (hend : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫ H =
      SSet.yonedaEquiv.symm ε.edge)
    {F : ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule T)).obj M ⟶
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K)).obj M'}
    (hstart : SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H ≫ Y.proj) =
        (algebraMapEdge F).edge)
    {G : ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule T)).obj N ⟶
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K)).obj N'}
    (hG : F ≫ ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K)).map f' =
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule T)).map f ≫ G) :
    ∃ η : Edge (Y.points.δ 1 (SSet.yonedaEquiv (deformationPath w)))
        (Y.points.δ 1 (SSet.yonedaEquiv (deformationPath w'))),
      Y.proj.app _ η.edge = (algebraMapEdge G).edge ∧
        edgeClass η ≫ edgeClass (deformationEdge w') =
          edgeClass (deformationEdge w) ≫ edgeClass ε := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have proj : ∀ {a b : Y.points _⦋0⦌} {A B : SimplicialObject (CommAlgCat.{u} k)} {E : A ⟶ B}
      {η : Edge a b} (L : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y.points)
      (_ : η.edge = SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ L))
      (_ : SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ L ≫
        Y.proj) = (algebraMapEdge E).edge),
      Y.proj.app _ η.edge = (algebraMapEdge E).edge := fun L hη hL =>
    (congrArg (Y.proj.app _) hη).trans ((SSet.yonedaEquiv_comp _ Y.proj).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans hL))
  obtain ⟨H₁, a₀, a₁, aend, astart⟩ := exists_square_of_transports hw
  obtain ⟨η₁, hη₁, hc₁⟩ := exists_startEdge_of_square H₁ a₀ a₁ (Edge.id σ) aend
  obtain ⟨H₂, b₀, b₁, bend, bstart⟩ := exists_square_of_transports hw'
  obtain ⟨η₂, hη₂, hc₂⟩ := exists_startEdge_of_square H₂ b₀ b₁ (Edge.id σ') bend
  obtain ⟨η₀, hη₀, hc₀⟩ := exists_startEdge_of_square H h₀ h₁ ε hend
  have hiso := isIso_algebraMapEdge
    (((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule T)).map f)
  obtain ⟨η, hη, hc⟩ := exists_edge_conj Y.property η₁ η₂ _ _ (proj H₁ hη₁ astart)
    (proj H₂ hη₂ bstart) hiso η₀ (algebraMapEdge F) (algebraMapEdge G) (proj H hη₀ hstart)
    ((edgeClass_algebraMapEdge_comp _ G).trans
      ((congrArg (fun E => edgeClass (algebraMapEdge E)) hG.symm).trans
        (edgeClass_algebraMapEdge_comp F _).symm))
  refine ⟨η, hη, ?_⟩
  have := isIso_edgeClass_of_map Y.property η₁ _ (proj H₁ hη₁ astart) hiso
  have e₁ : edgeClass η₁ ≫ edgeClass (deformationEdge w) = edgeClass (deformationEdge z) :=
    hc₁.trans ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _))
  have e₂ : edgeClass η₂ ≫ edgeClass (deformationEdge w') = edgeClass (deformationEdge z') :=
    hc₂.trans ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _))
  refine (cancel_epi (edgeClass η₁)).1 ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc)).trans
    ((Category.assoc _ _ _).trans ((congrArg (edgeClass η₀ ≫ ·) e₂).trans
      (hc₀.trans ((congrArg (· ≫ edgeClass ε) e₁.symm).trans (Category.assoc _ _ _)))))

end LanglandsSpectral

end
