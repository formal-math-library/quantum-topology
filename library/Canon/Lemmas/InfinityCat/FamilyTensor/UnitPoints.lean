import Canon.Lemmas.InfinityCat.FamilyTensor.ColourPoints

/-!
# Points of colours from a section isomorphic to the unit

Let a global section be isomorphic to the unit as a colour.  Maps from its values to those of
another section are then points of the values of colours of the latter, and maps that form squares
with the arrows of the sections give points that form squares with the arrows between values.

## Main results

* `InfinityCat.familyOver.exists_unitPoint`: the point of a map between values.
* `InfinityCat.familyOver.unitPoint_comp_valueArrow`: the squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.FreeSections

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

variable {B : Type u} [Category.{0} B] {X S : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}}
  [Quasicategory S] {hq : IsCoCartesianFamily q} {f : nerve B ⟶ S}
  {r : ∀ c : B, (sectionsCategory hq f (𝟙 (nerve B))).total ⟶
    (pointSections hq f (nerveEquiv.symm c)).total}
  (hr : ∀ c, IsRestriction hq f (𝟙 (nerve B)) (SSet.const (nerveEquiv.symm c))
    (SSet.const (nerveEquiv.symm c)) (r c))
  {s d : (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
  (η : colourAt (sectionsCategory hq f (𝟙 (nerve B))) s ≅
    𝟙_ (Colours (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 (nerve B))))))

/-- **A map between values is that of one point of colours.** -/
theorem exists_unitPoint {c : B} (u : valueObj s c ⟶ valueObj d c) :
    let G := colourFunctor (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 (nerve B))))
      (isOperatorCategory_homotopyIndex (pointSections hq f (nerveEquiv.symm c)))
      (ofSymMon (hr c).isSymmetricMonoidalFunctor)
    ∃! v : G.obj (𝟙_ _) ⟶ G.obj (colourAt (sectionsCategory hq f (𝟙 (nerve B))) d),
      (colourFibre hq f (nerveEquiv.symm c)).map (G.map η.hom ≫ v) =
        eqToHom (colourFibre_obj_eq_valueObj hr s c) ≫ u ≫
          eqToHom (colourFibre_obj_eq_valueObj hr d c).symm := by
  intro G
  obtain ⟨m, hm, hm'⟩ := existsUnique_colourHom hr u
  refine ⟨G.map η.inv ≫ m, ?_, fun v hv => ?_⟩
  · refine (congrArg (colourFibre hq f (nerveEquiv.symm c)).map ?_).trans hm
    rw [← Category.assoc, ← G.map_comp, η.hom_inv_id, G.map_id, Category.id_comp]
  · rw [← hm' _ hv, ← Category.assoc, ← G.map_comp, η.inv_hom_id, G.map_id, Category.id_comp]

/-- **Squares of maps between values give squares of points.** -/
theorem unitPoint_comp_valueArrow [Quasicategory (familyOver q f (NFin.pt 1))] {c c' : B}
    (θ : c ⟶ c') {u₀ : valueObj s c ⟶ valueObj d c} {u₁ : valueObj s c' ⟶ valueObj d c'}
    (hu : (fibreι (proj q f (NFin.pt 1)) c).map u₀ ≫
        (nerveHoFunctor (sectionMap q f (NFin.pt 1) (𝟙 _) d)).map θ =
      (nerveHoFunctor (sectionMap q f (NFin.pt 1) (𝟙 _) s)).map θ ≫
        (fibreι (proj q f (NFin.pt 1)) c').map u₁) :
    let G := fun c : B => colourFunctor
      (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 (nerve B))))
      (isOperatorCategory_homotopyIndex (pointSections hq f (nerveEquiv.symm c)))
      (ofSymMon (hr c).isSymmetricMonoidalFunctor)
    let A := valueArrow (hr c) (hr c') (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)
    ∀ (v₀ : (G c).obj (𝟙_ _) ⟶ (G c).obj (colourAt (sectionsCategory hq f (𝟙 (nerve B))) d))
      (v₁ : (G c').obj (𝟙_ _) ⟶ (G c').obj (colourAt (sectionsCategory hq f (𝟙 (nerve B))) d)),
      (colourFibre hq f (nerveEquiv.symm c)).map ((G c).map η.hom ≫ v₀) =
          eqToHom (colourFibre_obj_eq_valueObj hr s c) ≫ u₀ ≫
            eqToHom (colourFibre_obj_eq_valueObj hr d c).symm →
      (colourFibre hq f (nerveEquiv.symm c')).map ((G c').map η.hom ≫ v₁) =
          eqToHom (colourFibre_obj_eq_valueObj hr s c') ≫ u₁ ≫
            eqToHom (colourFibre_obj_eq_valueObj hr d c').symm →
      (pointValue hq f (nerveEquiv.symm c)).map v₀ ≫
          A.app (colourAt (sectionsCategory hq f (𝟙 (nerve B))) d) =
        A.app (𝟙_ _) ≫ (pointValue hq f (nerveEquiv.symm c')).map v₁ := by
  intro G A v₀ v₁ h₀ h₁
  have h := pointValue_map_comp_valueArrow hr θ (m₀ := (G c).map η.hom ≫ v₀)
    (m₁ := (G c').map η.hom ≫ v₁) h₀ h₁ hu
  let P := pointValue hq f (nerveEquiv.symm c)
  let P' := pointValue hq f (nerveEquiv.symm c')
  have : IsIso (P.map ((G c).map η.hom)) := inferInstance
  refine (cancel_epi (P.map ((G c).map η.hom))).1 ?_
  have hn : P.map ((G c).map η.hom) ≫ A.app (𝟙_ _) =
      A.app (colourAt (sectionsCategory hq f (𝟙 (nerve B))) s) ≫ P'.map ((G c').map η.hom) :=
    A.naturality η.hom
  rw [← Category.assoc, ← Category.assoc, hn, ← P.map_comp, Category.assoc, ← P'.map_comp]
  exact h

end InfinityCat.familyOver

end
