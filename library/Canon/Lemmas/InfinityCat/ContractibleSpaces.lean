import Canon.Lemmas.DerivedGeometry.HomotopyGroups.BoundaryExtension
import Canon.Lemmas.InfinityCat.CatLimits.FullPartLimits
import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.InfinityCat.SpacesPoint
import Canon.Lemmas.InfinityCat.StronglyFinal

/-!
# Contractible spaces are final in the infinity-category of spaces

A nonempty Kan complex into which all maps from each sphere have one class is contractible, and a
contractible Kan complex is a strongly final object of the infinity-category of spaces.

## Main results

* `InfinityCat.isHomotopyEquivalence_toUnit_of_subsingleton_classes`
* `InfinityCat.isStronglyFinal_of_contractible`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet DerivedGeometry
open SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

/-- A nonempty Kan complex with one class of maps from each sphere is contractible. -/
theorem isHomotopyEquivalence_toUnit_of_subsingleton_classes {X : SSet.{u}} [KanComplex X]
    (x : X _⦋0⦌) (h : ∀ n : ℕ, Subsingleton (π₀ (sHom
      ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) X))) :
    IsHomotopyEquivalence (toUnit X) := by
  have hr : modelCategoryQuillen.I.rlp (toUnit X) := by
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {f _} _ => ?_⟩
    have hf : ExtendsToSimplex f := by
      obtain _ | n := n
      · refine ⟨SSet.const x, ?_⟩
        ext
      · exact (extendsToSimplex_iff_of_classOf_eq (g := SSet.const x)
          ((h n).elim _ _)).2 ⟨SSet.const x, SSet.comp_const _ _⟩
    obtain ⟨F, hF⟩ := hf
    exact ⟨⟨⟨F, hF, toUnit_unique _ _⟩⟩⟩
  rw [← rlp_monomorphisms] at hr
  obtain ⟨G, h₀, h₁, -, -⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms hr
    (⊥ : X.Subcomplex).ι (toUnit X ≫ SSet.const x) (𝟙 X)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _) (toUnit_unique _ _)
  exact ⟨SSet.const x, ⟨{ h := G, h₀ := h₀, h₁ := h₁
                          rel := by ext n ⟨⟨y, hy⟩, t⟩; exact hy.elim }⟩,
    ⟨SSet.RelativeMorphism.Homotopy.ofEq (congrArg SSet.RelativeMorphism.botEquiv.symm
      (toUnit_unique _ _))⟩⟩

/-- A contractible Kan complex is strongly final in the infinity-category of spaces. -/
theorem isStronglyFinal_of_contractible {v : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
    (h : IsHomotopyEquivalence (toUnit (v.obj ⟨⟨0⟩⟩).obj)) : IsStronglyFinal v := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let K : Kan.{u} := v.obj ⟨⟨0⟩⟩
  have : KanComplex K.obj := K.property
  obtain ⟨g, ⟨H⟩, -⟩ := h
  let P : Kan.{u} := SSet.kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩
  let f : P ⟶ K := ObjectProperty.homMk (toUnit _ ≫ g)
  have hf : IsHomotopyEquivalence f.hom := by
    refine ⟨(SSet.stdSimplex.isTerminalObj₀.from _ : K.obj ⟶ P.obj),
      ⟨SSet.RelativeMorphism.Homotopy.ofEq (congrArg SSet.RelativeMorphism.botEquiv.symm
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))⟩, ?_⟩
    have e : (SSet.stdSimplex.isTerminalObj₀.from _ : K.obj ⟶ P.obj) ≫ f.hom =
        toUnit K.obj ≫ g :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (toUnit_unique _ _))
    exact ⟨SSet.RelativeMorphism.Homotopy.mk H.h (H.h₀.trans e.symm) H.h₁ (by
      ext n ⟨⟨y, hy⟩, t⟩
      exact hy.elim)⟩
  obtain ⟨I⟩ := isInvertibleEdge_ofNerve f hf
  have hpt : IsStronglyFinal (X := SSet.infinityCategoryOfSpaces.{u})
      ((SSet.infinityCategoryOfSpaces.{u}).δ 1
        ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
    refine (congrArg (IsStronglyFinal (X := SSet.infinityCategoryOfSpaces.{u}))
      (SpacesPoint.vertex_ext ((SSet.infinityCategoryOfSpaces.{u}).δ 1
        ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
        SSet.kanComplexNerve.point.{u} rfl)).mpr ?_
    exact (isStronglyFinal_iff_isHomTerminal _).2 SSet.isHomTerminal_pt.{u}
  have hv := isStronglyFinal_of_isInvertibleEdge hpt
    (⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩ : IsInvertibleEdge (Edge.mk _ rfl rfl))
  exact (congrArg (IsStronglyFinal (X := SSet.infinityCategoryOfSpaces.{u}))
    (SpacesPoint.vertex_ext ((SSet.infinityCategoryOfSpaces.{u}).δ 0
      ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) v rfl)).mp hv

end InfinityCat

end
