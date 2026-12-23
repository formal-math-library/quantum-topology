import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.FamilySections
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.StrictTriples

/-!
# Points, edges and restrictions of families over pairs

Restriction of the index and of the diagram of a family of torsors restricts its point and the
edges of transformations.  Vertices and edges of a space of maps over the base are maps and
homotopies, and restriction and composition act on them as on maps.

## Main results

* `DerivedGeometry.forget_prod_comp`
* `DerivedGeometry.TorsorValues.arrow_edge_congr`
* `InfinityCat.mono_nerveMap_id_prod`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration

noncomputable section

namespace InfinityCat

/-- Pairing with a faithful functor injective on objects is injective on simplices of nerves. -/
theorem mono_nerveMap_id_prod {C J J' : Type (u + 1)} [Category.{u} C] [Category.{u} J]
    [Category.{u} J'] (G : J' ⥤ J) [G.Faithful] (hG : Function.Injective G.obj) :
    Mono (nerveMap ((𝟭 C).prod G)) := by
  have : ∀ n, Mono ((nerveMap ((𝟭 C).prod G)).app n) := fun n =>
    (mono_iff_injective _).2 fun x y h => by
      have hobj : Function.Injective ((𝟭 C).prod G).obj := fun a b e =>
        Prod.ext (congrArg (fun z : C × J => z.1) e) (hG (congrArg (fun z : C × J => z.2) e))
      have : ((𝟭 C).prod G).Faithful := ⟨fun {a b} f g e => Prod.ext
        (congrArg (fun z => z.1) e) (G.map_injective (congrArg (fun z => z.2) e))⟩
      refine CategoryTheory.Functor.ext (fun i => hobj (Functor.congr_obj h i))
        fun i j f => ((𝟭 C).prod G).map_injective ?_
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact Functor.congr_hom h f
  exact NatTrans.mono_of_mono_app _

variable {B S X : SSet.{u}} {p : S ⟶ B} {r : X ⟶ B}

/-- The start of the homotopy of an edge is the map of its start. -/
theorem ι₀_mapOverEdge_comp {x y : (mapOver p r) _⦋0⦌} (e : SSet.Edge x y) :
    SSet.ι₀ ≫ e.edge.1 = mapOverVertex x := by
  rw [mapOverVertex, ← congrArg Subtype.val e.src_eq]
  change _ = lift (𝟙 S) _ ≫ (S ◁ SSet.stdSimplex.δ 1) ≫ e.edge.1
  rw [← Category.assoc _ (S ◁ _), lift_whiskerLeft, SSet.stdSimplex.δ_one_eq_const,
    SSet.comp_const]
  rfl

/-- The end of the homotopy of an edge is the map of its end. -/
theorem ι₁_mapOverEdge_comp {x y : (mapOver p r) _⦋0⦌} (e : SSet.Edge x y) :
    SSet.ι₁ ≫ e.edge.1 = mapOverVertex y := by
  rw [mapOverVertex, ← congrArg Subtype.val e.tgt_eq]
  change _ = lift (𝟙 S) _ ≫ (S ◁ SSet.stdSimplex.δ 0) ≫ e.edge.1
  rw [← Category.assoc _ (S ◁ _), lift_whiskerLeft, SSet.stdSimplex.δ_zero_eq_const,
    SSet.comp_const]
  rfl

/-- The map of a restricted vertex is the restricted map. -/
theorem mapOverVertex_precomp {S' : SSet.{u}} (i : S' ⟶ S) {p' : S' ⟶ B} (hi : i ≫ p = p')
    (x : (mapOver p r) _⦋0⦌) :
    mapOverVertex ((mapOver.precomp i hi r).app (op ⦋0⦌) x) = i ≫ mapOverVertex x := by
  change lift (𝟙 S') _ ≫ (i ▷ _) ≫ x.1 = _
  rw [mapOverVertex, lift_whiskerRight_assoc, comp_lift_assoc, Category.id_comp, Category.comp_id,
    SSet.comp_const]

/-- The map of a composed vertex is the composed map. -/
theorem mapOverVertex_postcomp {X' : SSet.{u}} {r' : X' ⟶ B} (g : X ⟶ X') (hg : g ≫ r' = r)
    (x : (mapOver p r) _⦋0⦌) :
    mapOverVertex ((mapOver.postcomp p g hg).app (op ⦋0⦌) x) = mapOverVertex x ≫ g :=
  (Category.assoc _ _ _).symm

/-- The vertex of a map has that map. -/
theorem mapOverVertex_vertexOfMap (f : S ⟶ X) (hf : f ≫ r = p) :
    mapOverVertex (vertexOfMap f hf) = f :=
  lift_fst_assoc _ _ _ |>.trans (Category.id_comp _)

end InfinityCat

namespace DerivedGeometry

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {C C' J J' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] [Category.{u} J]
  [Category.{u} J'] {r : C ⥤ CommAlgCat.{u} k} {q : J ⥤ CommAlgCat.{u} k}
  {r' : C' ⥤ CommAlgCat.{u} k} {q' : J' ⥤ CommAlgCat.{u} k}
  {Φ : C × J ⥤ LocallyTrivialTorsor k H}

/-- Restricting a family restricts the algebras at pairs. -/
theorem forget_prod_comp (F : C' ⥤ C) (hF : F ⋙ r = r') (G : J' ⥤ J) (hG : G ⋙ q = q')
    (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H = familyValues r q) :
    (F.prod G ⋙ Φ) ⋙ LocallyTrivialTorsor.forget k H = familyValues r' q' := by
  subst hF hG
  exact congrArg (F.prod G ⋙ ·) hΦ

namespace TorsorValues

variable {K : Type (u + 1)} [Category.{u} K] {D : K ⥤ CommAlgCat.{u} k}
  {G₀ G₁ G₀' G₁' : K ⥤ LocallyTrivialTorsor k H}
  {h₀ : G₀ ⋙ LocallyTrivialTorsor.forget k H = D} {h₁ : G₁ ⋙ LocallyTrivialTorsor.forget k H = D}
  {h₀' : G₀' ⋙ LocallyTrivialTorsor.forget k H = D}
  {h₁' : G₁' ⋙ LocallyTrivialTorsor.forget k H = D}
  {BG : Prestack k} (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)

/-- Transformations equal up to equalities of their ends give the same simplex. -/
theorem arrow_edge_congr {η : G₀ ⟶ G₁} {η' : G₀' ⟶ G₁'} (e₀ : G₀ = G₀') (e₁ : G₁' = G₁)
    (e : η = eqToHom e₀ ≫ η' ≫ eqToHom e₁) (hη : IsOverId h₀ h₁ η)
    (hη' : IsOverId h₀' h₁' η') :
    (arrow ψ hη).edge = (arrow ψ hη').edge := by
  subst e₀ e₁
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at e
  exact congrArg SSet.Edge.edge (arrow_congr ψ e hη hη')

/-- Points of equal functors are equal. -/
theorem point_congr (e : G₀ = G₁) : point ψ G₀ h₀ = point ψ G₁ h₁ := by
  subst e
  rfl

end TorsorValues

end DerivedGeometry

end
