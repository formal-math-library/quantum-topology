import Canon.Lemmas.InfinityCat.ConstantFamilyCoproducts
import Canon.Lemmas.InfinityCat.LocalObjects.UniversalArrow
import Canon.Lemmas.InfinityCat.MappingClasses

/-!
# Orthogonality and composition of families of arrows

An edge `f : a ⟶ b` is orthogonal to the fat slice over `z` exactly when composition with `f` is
a bijection on the classes of families of arrows into `z`, for every parameter.  When `f` is
induced from a coproduct by edges `λ s` to `b`, these are the tuples of composites with the `λ s`.

See more: Lurie, *Higher topos theory*, Definition 5.5.4.1.

## Main results

* `InfinityCat.isOrth_iff_bijective_constCls`
* `InfinityCat.exists_edge_isOrth_iff`: the edge out of a coproduct.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

open DiscreteDiagram (sset)

variable {C : SSet.{u}} [Quasicategory C]

/-- An edge is orthogonal to the fat slice over `z` exactly when composition with it is bijective
on the classes of families of arrows into `z`. -/
theorem isOrth_iff_bijective_constCls {a b : C _⦋0⦌} (f : Edge a b) (z : C _⦋0⦌) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
        (SSet.yonedaEquiv.symm f.edge)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ↔
      ∀ M : SSet.{u}, Function.Bijective
        fun m : (Truncated.HomotopyCategory.mk
            (V := (truncation 2).obj (SimplicialCategory.sHom M C))
            (MapEdge.mapVertex (SSet.const b)) ⟶
          Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const z))) =>
          constCls M f ≫ m := by
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap (G := 𝟙 C) f z
  refine (isHomotopyEquivalence_iff_isOrth (SSet.isFullInclusion_id C) hφ).symm.trans ?_
  have hcomp : ∀ {M : SSet.{u}} (ψ : M ⟶ SSet.mapSpace C b z),
      constCls M f ≫ MapSpace.cls ψ = MapSpace.cls (ψ ≫ φ) := fun {M} ψ => by
    obtain ⟨σ, h₂, h₀, h₁⟩ := hφ
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(ψ ▷ _) ≫ σ, ?_, ?_, ?_⟩
    · rw [whisker_exchange_assoc, h₂, CartesianMonoidalCategory.whiskerRight_snd_assoc]
      rfl
    · rw [whisker_exchange_assoc, h₀]
      simp only [MapSpace.family, Category.comp_id]
    · rw [whisker_exchange_assoc, h₁]
      simp only [MapSpace.family, comp_whiskerRight, Category.assoc]
  have hrep : ∀ {M : SSet.{u}} {x y : C _⦋0⦌} (w : Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj (SimplicialCategory.sHom M C))
      (MapEdge.mapVertex (SSet.const x)) ⟶
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const y))),
      ∃ ψ : M ⟶ SSet.mapSpace C x y, MapSpace.cls ψ = w := fun {M x y} w => by
    obtain ⟨h, h₀, h₁, rfl⟩ := MapEdge.exists_cls_eq w
    obtain ⟨ψ, rfl⟩ := MapSpace.exists_family_eq h h₀ h₁
    exact ⟨ψ, rfl⟩
  constructor
  · intro hf M
    obtain ⟨g, hg, hg'⟩ := (MapSpace.isHomotopyEquivalence_iff φ).1 hf
    refine ⟨fun m m' h => ?_, fun w => ?_⟩
    · obtain ⟨ψ, rfl⟩ := hrep m
      obtain ⟨χ, rfl⟩ := hrep m'
      have h' : MapSpace.cls (ψ ≫ φ) = MapSpace.cls (χ ≫ φ) :=
        (hcomp ψ).symm.trans (h.trans (hcomp χ))
      simpa only [Category.assoc, Category.comp_id] using
        ((MapSpace.comp_cls_eq hg ψ).symm.trans
          (by simpa only [Category.assoc] using MapSpace.cls_comp_eq h' g)).trans
          (MapSpace.comp_cls_eq hg χ)
    · obtain ⟨θ, rfl⟩ := hrep w
      refine ⟨MapSpace.cls (θ ≫ g), (hcomp _).trans ?_⟩
      refine ((congrArg MapSpace.cls (Category.assoc _ _ _)).trans
        (MapSpace.comp_cls_eq hg' θ)).trans (congrArg MapSpace.cls (Category.comp_id _))
  · intro h
    refine isHomotopyEquivalence_of_homotopy φ (fun K g g' hgg => ?_) fun K w => ?_
    · refine (MapSpace.nonempty_homotopy_iff g g').2 ((h K).1 ?_)
      exact (hcomp g).trans
        (((MapSpace.nonempty_homotopy_iff _ _).1 hgg).trans (hcomp g').symm)
    · obtain ⟨m, hm⟩ := (h K).2 (MapSpace.cls w)
      obtain ⟨ψ, rfl⟩ := hrep m
      exact ⟨ψ, (MapSpace.nonempty_homotopy_iff _ _).2 ((hcomp ψ).symm.trans hm)⟩

variable {I : Type u}

/-- Edges out of the summands of a coproduct are induced by an edge that is orthogonal to the fat
slice over `z` exactly when composition with them is bijective on families of arrows into `z`. -/
theorem exists_edge_isOrth_iff {x : I → C _⦋0⦌} {y b : C _⦋0⦌} {k : sset I ⊗ Δ[1] ⟶ C}
    (hk : IsColimitCocone k y) (e : ∀ s, Edge (x s) y)
    (hx : ∀ s : (sset I) _⦋0⦌, (ι₀ ≫ k).app _ s = x s)
    (he : ∀ s : (sset I) _⦋0⦌, (MapEdge.component k rfl rfl s).edge = (e s).edge)
    (f : Edge y b) (l : ∀ s, Edge (x s) b)
    (hl : ∀ s, Nonempty (Edge.CompStruct (e s) f (l s))) (z : C _⦋0⦌) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
        (SSet.yonedaEquiv.symm f.edge)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ↔
      ∀ M : SSet.{u}, Function.Bijective
        fun (m : Truncated.HomotopyCategory.mk
            (V := (truncation 2).obj (SimplicialCategory.sHom M C))
            (MapEdge.mapVertex (SSet.const b)) ⟶
          Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const z))) (s : I) =>
          constCls M (l s) ≫ m := by
  refine (isOrth_iff_bijective_constCls f z).trans (forall_congr' fun M => ?_)
  have hbij : Function.Bijective fun (w : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (SimplicialCategory.sHom M C))
        (MapEdge.mapVertex (SSet.const y)) ⟶
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const z))) (s : I) =>
        constCls M (e s) ≫ w := by
    refine Function.bijective_iff_existsUnique _ |>.2 fun v => ?_
    obtain ⟨w, hw, hu⟩ := existsUnique_constCls_comp hk e hx he M v
    exact ⟨w, funext hw, fun w' hw' => hu w' fun s => congrFun hw' s⟩
  rw [← hbij.of_comp_iff']
  refine Iff.of_eq (congrArg Function.Bijective (funext fun m => funext fun s => ?_))
  obtain ⟨c⟩ := hl s
  change constCls M (e s) ≫ constCls M f ≫ m = _
  rw [← Category.assoc, constCls_comp c]

end InfinityCat

end
