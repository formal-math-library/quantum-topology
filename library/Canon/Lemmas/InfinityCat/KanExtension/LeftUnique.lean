import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.KanExtension.ColimitUnique
import Canon.Lemmas.InfinityCat.KanExtension.InitialSection

/-!
# Left Kan extensions over a map are unique

Let a map on the nerve of a category have colimit cones over the base at the objects outside a class
`Y`.  It maps to every other map over the same map to the base to which its restriction to the full
subcategory on `Y` maps.  If the other map has colimit cones too and the restrictions are
equivalent over the base, so are the maps (Lurie, *Higher topos theory*, 4.3.2.15).

## Main results

* `InfinityCat.KanExtension.exists_transformation_of_isColimitOver`
* `InfinityCat.KanExtension.areNaturallyEquivalentOver_of_isColimitOver`
-/

universe u

open CategoryTheory Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed InfinityCat.NerveCone

noncomputable section

namespace InfinityCat.KanExtension

variable {Q : Type u} [Category.{0} Q] {Y : ObjectProperty Q} {X : SSet.{u}}

variable (Y) in
/-- The chains in `Y` are the chains of the full subcategory. -/
def chainsInIso : (chainsIn (fun b : Qᵒᵖ ↦ Y b.unop) : SSet.{u}) ≅ nerve Y.FullSubcategory where
  hom.app _ := ↾fun x ↦ ObjectProperty.lift Y x.1 x.2
  hom.naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  inv := Subcomplex.lift (nerveMap Y.ι) (by
    rintro d _ ⟨x, rfl⟩ i
    exact ((x : ComposableArrows Y.FullSubcategory _).obj i).property)

/-- **A left Kan extension maps to other maps** over the same map to the base. -/
theorem exists_transformation_of_isColimitOver {S : SSet.{u}} {q : X ⟶ S} [InnerFibration q]
    {F F' : nerve Q ⟶ X} (hFF' : F' ≫ q = F ≫ q)
    (hF : ∀ b, ¬ Y b → IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ F))
    {η : nerve Y.FullSubcategory ⊗ Δ[1] ⟶ X} (h₀ : ι₀ ≫ η = nerveMap Y.ι ≫ F)
    (h₁ : ι₁ ≫ η = nerveMap Y.ι ≫ F') (hη : η ≫ q = fst _ _ ≫ nerveMap Y.ι ≫ F ≫ q) :
    ∃ G : nerve Q ⊗ Δ[1] ⟶ X, ι₀ ≫ G = F ∧ ι₁ ≫ G = F' ∧ G ≫ q = fst _ _ ≫ F ≫ q ∧
      nerveMap Y.ι ▷ Δ[1] ≫ G = η := by
  obtain ⟨P, hP, ha, hb⟩ := exists_boundaryOne_family F F' (fst _ _ ≫ F ≫ q) rfl hFF'.symm
  have hP₀ : lift (𝟙 _) (const (boundaryVertex 0 0)) ≫ P = F := by
    have e : lift (𝟙 (nerve Q)) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        _ ◁ boundary.ι (1 : Fin 2) = lift (𝟙 _) (const (boundaryVertex 0 0)) := by
      refine (lift_whiskerLeft _ _ _).trans (congrArg (lift (𝟙 _)) ?_)
      exact (const_comp _ _).trans (congrArg const (boundary_ι_app_vertex 0 1 0))
    rw [← e, Category.assoc, ha, lift_fst_assoc, Category.id_comp]
  obtain ⟨G, hG, hGη, hGq⟩ := exists_extension_of_isColimitOver (q := q) (k := 0) Y (F ≫ q) P
    ((chainsInIso Y).hom ▷ _ ≫ η) (hP.trans rfl) (by rw [Category.assoc, hη]; rfl) (by
      refine curry_injective (boundary.hom_ext fun j ↦ ?_)
      rw [← curry_natural_left, ← curry_natural_left, ← MonoidalCategory.whiskerLeft_comp_assoc,
        boundary.ι_ι, whisker_exchange_assoc]
      fin_cases j
      · refine congrArg curry (Eq.trans (congrArg (_ ≫ ·) hb) ?_)
        exact ((congrArg (· ≫ (chainsInIso Y).hom ▷ Δ[1] ≫ η) (whiskerLeft_δ_zero_eq _)).trans
          ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
            ((ι₁_comp_assoc _ _).trans (congrArg ((chainsInIso Y).hom ≫ ·) h₁))))).symm
      · refine congrArg curry (Eq.trans (congrArg (_ ≫ ·) ha) ?_)
        exact ((congrArg (· ≫ (chainsInIso Y).hom ▷ Δ[1] ≫ η) (whiskerLeft_δ_one_eq _)).trans
          ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
            ((ι₀_comp_assoc _ _).trans (congrArg ((chainsInIso Y).hom ≫ ·) h₀))))).symm)
    fun b hb ↦ (congrArg (fun φ ↦ IsColimitOver q (nerveMap _ ≫ φ)) hP₀).mpr (hF b hb)
  obtain ⟨hG₀, hG₁⟩ := ends_of_boundaryOne hG ha hb
  refine ⟨G, hG₀, hG₁, hGq, ?_⟩
  have e : nerveMap Y.ι = (chainsInIso Y).inv ≫ (chainsIn fun b : Qᵒᵖ ↦ Y b.unop).ι := rfl
  rw [e, comp_whiskerRight_assoc, hGη, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

/-- **Left Kan extensions are unique.** -/
theorem areNaturallyEquivalentOver_of_isColimitOver {D : Type u} [Category.{0} D] {q : X ⟶ nerve D}
    (hq : IsCoCartesianFibration q) {F F' : nerve Q ⟶ X} (hFF' : F' ≫ q = F ≫ q)
    (hF : ∀ b, ¬ Y b → IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ F))
    (hF' : ∀ b, ¬ Y b → IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ F'))
    (h : AreNaturallyEquivalentOver q (nerveMap Y.ι ≫ F) (nerveMap Y.ι ≫ F')) :
    AreNaturallyEquivalentOver q F F' := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨η, h₀, h₁, hηq, hη⟩ := areNaturallyEquivalentOver_iff.1 h
  obtain ⟨G, hG₀, hG₁, hGq, hGη⟩ := exists_transformation_of_isColimitOver hFF' hF h₀ h₁ hηq
  -- the components in `Y`
  have hGY (b : Q) (hb : Y b) : IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (const (nerveEquiv.symm b)) (𝟙 Δ[1]) ≫ G)) := by
    have hb' : (nerveMap Y.ι).app (op ⦋0⦌) (nerveEquiv.symm (⟨b, hb⟩ : Y.FullSubcategory)) =
      nerveEquiv.symm b := ComposableArrows.ext₀ rfl
    rw [← component_whiskerRight _ G hb', hGη]
    exact isCoCartesianEdge_of_isInvertibleEdge hq.1 _ ((isInvertibleEdge_iff_edge _).1 (hη _))
  refine areNaturallyEquivalentOver_iff.2 ⟨G, hG₀, hG₁, hGq, fun v ↦
    (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_vertical hq hGq v ?_)⟩
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective v
  by_cases hb : Y b
  · exact hGY b hb
  · exact isCoCartesianEdge_component_apex hq (cone Y (ComposableArrows.mk₀ b)) G
      ((congrArg (fun φ ↦ IsColimitOver q (nerveMap _ ≫ φ)) hG₀).mpr (hF b hb))
      ((congrArg (fun φ ↦ IsColimitOver q (nerveMap _ ≫ φ)) hG₁).mpr (hF' b hb))
      fun k ↦ hGY k.left.obj k.left.property

end InfinityCat.KanExtension
