import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Universal arrows to a functor after an equivalence

A universal arrow to the composite of an equivalence `j` and a functor `H` is universal to `H`,
whether or not `j` is surjective on objects: an inverse of `j` carries it to such an arrow
followed by the component of an invertible transformation.

## Main results

* `InfinityCat.IsUniversalArrow.of_isEquivalence_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

namespace InfinityCat

/-- A universal arrow to the composite of an equivalence and a functor is universal to the
functor. -/
theorem IsUniversalArrow.of_isEquivalence_comp {C D E : SSet.{u}} [Quasicategory C]
    [Quasicategory D] [Quasicategory E] {j : D ⟶ E} (hj : IsEquivalence j) {H : E ⟶ C}
    {c : C _⦋0⦌} {d : D _⦋0⦌} {e : Edge c ((j ≫ H).app _ d)}
    (he : IsUniversalArrow (j ≫ H) e) : IsUniversalArrow H (d := j.app _ d) e := by
  obtain ⟨-, -, k, ⟨η, η₀, η₁, hη⟩, ⟨ε, ε₀, ε₁, hε⟩⟩ := id hj
  have hk : IsEquivalence k :=
    ⟨inferInstance, inferInstance, j, AreNaturallyEquivalent.symm ⟨ε, ε₀, ε₁, hε⟩,
      AreNaturallyEquivalent.symm ⟨η, η₀, η₁, hη⟩⟩
  let z := j.app _ d
  -- along the component of the unit of the equivalence
  let g₁ : Edge d (k.app _ z) := component η η₀ η₁ d
  have hg₁ : IsInvertibleEdge g₁ := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hη d)
  obtain ⟨e₁, he₁⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk e.toTruncated ≫
      HomotopyCategory.homMk (g₁.map (j ≫ H)).toTruncated)
  obtain ⟨s₁⟩ := (TwoCells.nonempty_compStruct_iff e (g₁.map (j ≫ H)) e₁).2 he₁.symm
  have hu₁ : IsUniversalArrow (j ≫ H) e₁ := he.of_isInvertibleEdge g₁ hg₁ s₁
  have hu₂ : IsUniversalArrow (k ≫ j ≫ H) (d := z) e₁ := hu₁.comp_of_compStruct
    (isUniversalArrow_id_of_isHomotopyEquivalence k fun w =>
      isFullyFaithful_iff.1 hk.isFullyFaithful_mapSpace z w)
    ((Edge.map_id (k.app _ z) (j ≫ H)).symm ▸ Edge.CompStruct.compId e₁)
  -- along the counit
  let g₂ : Edge (j.app _ (k.app _ z)) z := component ε ε₀ ε₁ z
  have hg₂ : IsInvertibleEdge g₂ := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hε z)
  obtain ⟨e₂, he₂⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk e₁.toTruncated ≫
      HomotopyCategory.homMk (g₂.map H).toTruncated)
  have hu₃ : IsUniversalArrow H (d := z) e₂ := by
    refine hu₂.of_isInvertibleTransformation (h := ε ≫ H) ?_ ?_ ?_ (η := g₂.map H) ?_ he₂.symm
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) ε₀).trans (Category.assoc _ _ _))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) ε₁).trans (Category.id_comp _))
    · intro x
      have := (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hε x) :
        IsInvertibleEdge (component ε ε₀ ε₁ x)).map H
      refine isInvertibleEdge_of_edge_eq ?_ this
      change SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ε ≫ H) =
        H.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ε))
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
    · change H.app _ (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ ε)) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
  -- the composite of the two components is invertible
  let g₁' : Edge z (j.app _ (k.app _ z)) := g₁.map j
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk g₁'.toTruncated ≫ HomotopyCategory.homMk g₂.toTruncated)
  obtain ⟨sg⟩ := (TwoCells.nonempty_compStruct_iff g₁' g₂ g).2 hg.symm
  have hgi : IsInvertibleEdge g := by
    refine (SSet.isInvertibleEdge_iff_isIso_homMk g).2 ?_ |> (isInvertibleEdge_iff_edge _).2
    have := (SSet.isInvertibleEdge_iff_isIso_homMk g₁').1
      ((isInvertibleEdge_iff_edge _).1 (hg₁.map j))
    have := (SSet.isInvertibleEdge_iff_isIso_homMk g₂).1 ((isInvertibleEdge_iff_edge _).1 hg₂)
    rw [hg]
    infer_instance
  obtain ⟨I⟩ := hgi.nonempty_invStruct
  refine hu₃.of_isInvertibleEdge I.inv ⟨g, g, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
    ((TwoCells.nonempty_compStruct_iff e₂ (I.inv.map H) e).2 ?_).some
  have e₁₂ : HomotopyCategory.homMk e₂.toTruncated = HomotopyCategory.homMk e.toTruncated ≫
      HomotopyCategory.homMk (g.map H).toTruncated := by
    exact he₂.trans ((congrArg (· ≫ _) he₁).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (HomotopyCategory.homMk_comp_homMk (sg.map H).toTruncated))))
  refine (congrArg (· ≫ _) e₁₂).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)))
  refine (HomotopyCategory.homMk_comp_homMk (I.homInvId.map H).toTruncated).trans ?_
  exact (congrArg (fun t => HomotopyCategory.homMk (Edge.toTruncated t)) (Edge.map_id _ _)).trans
    (HomotopyCategory.homMk_id _)

end InfinityCat
