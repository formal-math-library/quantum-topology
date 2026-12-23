import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# Recognition of an equivalence on generators

Let `F ⊣ G` be an adjunction of quasicategories in which both functors preserve the colimits of a
class of shapes and `G` reflects invertible edges.  If a set of objects generates the source under
these colimits and the unit is invertible on it, then `F` is an equivalence: invertibility of
the unit passes to colimits, and a triangle identity carries it to the counit.  This is how an
Ind-completion, or a tensor product of two of them, is recognised.

See more: Gaitsgory–Rozenblyum, Chapter 1, Lemma 7.2.4 (3).

## Main results

* `InfinityCat.Adjunction.isInvertibleTransformation_unit_of_generated`
* `InfinityCat.Adjunction.isInvertibleTransformation_counit_of_reflects`
* `InfinityCat.Adjunction.isEquivalence_of_generated`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- If `F` and `G` preserve the colimits of shapes in `W`, and every property of objects that
holds on `S` and passes to colimits of these shapes holds everywhere, a unit invertible on `S`
is invertible. -/
theorem isInvertibleTransformation_unit_of_generated (adj : InfinityCat.Adjunction F G)
    (W : SSet.{u} → Prop)
    (hF : ∀ K, W K → PreservesColimitsOfShape K F.hom)
    (hG : ∀ K, W K → PreservesColimitsOfShape K G.hom) (S : Set (C.obj _⦋0⦌))
    (hgen : ∀ P : C.obj _⦋0⦌ → Prop, (∀ s ∈ S, P s) →
      (∀ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ C.obj) (x : C.obj _⦋0⦌), W K → IsColimitCocone h x →
        (∀ k : K _⦋0⦌, P ((ι₀ ≫ h).app _ k)) → P x) → ∀ x, P x)
    (hS : ∀ s ∈ S, IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ adj.unit)))) :
    IsInvertibleTransformation adj.unit := by
  have : SSet.Quasicategory C.obj := C.property
  refine hgen (fun x => IsInvertibleEdge
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ adj.unit)))) hS ?_
  intro K h x hK hh hk
  obtain ⟨hx, -⟩ := id hh
  refine IsColimitCocone.isInvertibleEdge_component adj.unit hx ?_ ?_ hk
  · rw [adj.ι₀_unit, Category.comp_id]
    exact hh
  · rw [adj.ι₁_unit]
    exact hG K hK _ _ (hF K hK h x hh)

/-- If the unit is invertible and the right adjoint reflects invertible edges, the counit is
invertible. -/
theorem isInvertibleTransformation_counit_of_reflects (adj : InfinityCat.Adjunction F G)
    (hunit : IsInvertibleTransformation adj.unit)
    (hG : ∀ {x y : D.obj _⦋0⦌} (e : Edge x y), IsInvertibleEdge (e.map G.hom) →
      IsInvertibleEdge e) :
    IsInvertibleTransformation adj.counit := by
  have : SSet.Quasicategory C.obj := C.property
  have : SSet.Quasicategory D.obj := D.property
  rw [adj.isInvertibleTransformation_counit_iff, NatTrans.isIso_iff_isIso_app]
  have hη := (TwoCells.isInvertibleTransformation_iff_isIso (f := 𝟙 C) (g := F ≫ G) adj.unit
    adj.ι₀_unit adj.ι₁_unit).1 hunit
  intro Y
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
  have tri := adj.homotopyCategoryAdjunction.right_triangle_components
    (Truncated.HomotopyCategory.mk y)
  have : IsIso (adj.homotopyCategoryAdjunction.unit.app
      ((HoCat.functor G).obj (Truncated.HomotopyCategory.mk y))) := hη _
  have hGε : IsIso ((HoCat.functor G).map
      (adj.homotopyCategoryAdjunction.counit.app (Truncated.HomotopyCategory.mk y))) :=
    IsIso.of_isIso_fac_left tri
  exact (isInvertibleEdge_iff_isIso_class _).1
    (hG _ ((isInvertibleEdge_iff_isIso_class _).2 hGε))

/-- A left adjoint is an equivalence if both functors preserve the colimits of shapes in `W`,
objects with invertible unit generate the source under these colimits, and the right adjoint
reflects invertible edges. -/
theorem isEquivalence_of_generated (adj : InfinityCat.Adjunction F G)
    (W : SSet.{u} → Prop)
    (hF : ∀ K, W K → PreservesColimitsOfShape K F.hom)
    (hG : ∀ K, W K → PreservesColimitsOfShape K G.hom) (S : Set (C.obj _⦋0⦌))
    (hgen : ∀ P : C.obj _⦋0⦌ → Prop, (∀ s ∈ S, P s) →
      (∀ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ C.obj) (x : C.obj _⦋0⦌), W K → IsColimitCocone h x →
        (∀ k : K _⦋0⦌, P ((ι₀ ≫ h).app _ k)) → P x) → ∀ x, P x)
    (hS : ∀ s ∈ S, IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ adj.unit))))
    (hrefl : ∀ {x y : D.obj _⦋0⦌} (e : Edge x y), IsInvertibleEdge (e.map G.hom) →
      IsInvertibleEdge e) :
    IsEquivalence F.hom :=
  have hη := adj.isInvertibleTransformation_unit_of_generated W hF hG S hgen hS
  ⟨C.property, D.property, G.hom, ⟨adj.unit, adj.ι₀_unit, adj.ι₁_unit, hη⟩,
    ⟨adj.counit, adj.ι₀_counit, adj.ι₁_counit,
      adj.isInvertibleTransformation_counit_of_reflects hη hrefl⟩⟩

end Adjunction

end InfinityCat
