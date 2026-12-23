import Canon.InfinityCat.Cofinal
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SpacesIsDiscrete

/-!
# Invertible edges of the infinity-category of spaces

Passing to homotopy classes of maps is constant on the edges of the mapping objects, so it gives
a map from the infinity-category of spaces to the nerve of the category of Kan complexes up to
homotopy.  An invertible edge is therefore a homotopy equivalence, and discreteness is carried
along invertible edges.

## Main results

* `InfinityCat.exists_isHomotopyEquivalence_of_isInvertibleEdge`
* `InfinityCat.IsInvertibleEdge.isDiscrete`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet CoherentNerve HomotopicalAlgebra

noncomputable section

namespace InfinityCat

open KanHomotopy

/-- Two maps of Kan complexes are related when they are homotopic. -/
def homotopicRel : HomRel Kan.{u} := fun _ _ f g => Nonempty (SSet.Homotopy f.hom g.hom)

/-- A homotopy followed by a map is a homotopy. -/
def homotopyComp {X Y Z : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) (p : Y ⟶ Z) :
    SSet.Homotopy (f ≫ p) (g ≫ p) where
  h := H.h ≫ p
  h₀ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) H.h₀)
  h₁ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) H.h₁)
  rel := by
    ext m ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- Homotopy is a congruence on Kan complexes. -/
instance : Congruence homotopicRel.{u} where
  equivalence {_ Y} :=
    have : Y.obj.KanComplex := Y.property
    ⟨fun _ => ⟨SSet.RelativeMorphism.Homotopy.refl _⟩, homotopy_symm, homotopy_trans⟩
  comp_left f _ _ h := ⟨homotopyPrecomp f.hom h.some⟩
  comp_right g h := ⟨homotopyComp h.some g.hom⟩

/-- An edge of a mapping object gives a homotopy between its ends. -/
theorem nonempty_homotopy_of_edge {X Y : Kan.{u}} (e : (sHom X Y) _⦋1⦌) :
    Nonempty (SSet.Homotopy ((homEquiv' X Y).symm ((sHom X Y).δ 1 e)).hom
      ((homEquiv' X Y).symm ((sHom X Y).δ 0 e)).hom) := by
  obtain ⟨f, hf⟩ := (homEquiv' X Y).surjective ((sHom X Y).δ 1 e)
  obtain ⟨g, hg⟩ := (homEquiv' X Y).surjective ((sHom X Y).δ 0 e)
  rw [← hf, ← hg, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let e' : Functor.HomObj X.obj Y.obj (coyoneda.obj (op (op ⦋1⦌))) := e
  refine ⟨{ h := { app := fun c => ↾fun w => e'.app c (stdSimplex.objEquiv w.2).op w.1
                   naturality := fun c c' φ => ?_ }
            h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · ext ⟨x, t⟩
    exact ConcreteCategory.congr_hom (e'.naturality φ (stdSimplex.objEquiv t).op) x
  · ext c x
    refine Eq.trans ?_ (congrArg
      (fun v : Functor.HomObj X.obj Y.obj (coyoneda.obj (op (op ⦋0⦌))) =>
        v.app c (SimplexCategory.const c.unop ⦋0⦌ 0).op x) hf).symm
    change e'.app c _ x = e'.app c _ x
    refine congrArg (fun θ => e'.app c θ x) (Quiver.Hom.unop_inj ?_)
    ext i : 3
    rfl
  · ext c x
    refine Eq.trans ?_ (congrArg
      (fun v : Functor.HomObj X.obj Y.obj (coyoneda.obj (op (op ⦋0⦌))) =>
        v.app c (SimplexCategory.const c.unop ⦋0⦌ 0).op x) hg).symm
    change e'.app c _ x = e'.app c _ x
    refine congrArg (fun θ => e'.app c θ x) (Quiver.Hom.unop_inj ?_)
    ext i : 3
    rfl
  · ext m ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- The class of a map up to homotopy is constant on edges. -/
theorem isConstantOnEdges_homotopicRel :
    IsConstantOnEdges (Quotient.functor homotopicRel.{u}) :=
  fun _ _ e => CategoryTheory.Quotient.sound _ (nonempty_homotopy_of_edge e)

/-- The map from spaces to the nerve of Kan complexes up to homotopy. -/
def homotopyClassMap : SSet.infinityCategoryOfSpaces.{u} ⟶
    (nerve (CategoryTheory.Quotient homotopicRel.{u}) : SSet.{u + 1}) where
  app d := ↾fun S => toNerveApp isConstantOnEdges_homotopicRel d.unop.len S
  naturality d d' g := by
    ext S
    exact toNerveApp_naturality isConstantOnEdges_homotopicRel g.unop S

/-- The Kan complex of an object of the infinity-category of spaces. -/
abbrev vertexKan (x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) : Kan.{u} :=
  (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) Kan.{u} from x).obj
    ⟨⟨0⟩⟩

/-- An invertible edge of spaces gives a homotopy equivalence of its ends. -/
theorem exists_isHomotopyEquivalence_of_isInvertibleEdge
    {x y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} {e : Edge x y} (he : IsInvertibleEdge e) :
    ∃ f : vertexKan x ⟶ vertexKan y, IsHomotopyEquivalence f.hom := by
  have h := (isInvertibleEdge_iff_isIso_homEquiv _).1 (he.map homotopyClassMap)
  let i : (Quotient.functor homotopicRel).obj (vertexKan x) ≅
      (Quotient.functor homotopicRel).obj (vertexKan y) := @asIso _ _ _ _ _ h
  obtain ⟨f, hf⟩ := (Quotient.functor homotopicRel).map_surjective i.hom
  obtain ⟨g, hg⟩ := (Quotient.functor homotopicRel).map_surjective i.inv
  have h₁ : (Quotient.functor homotopicRel).map (f ≫ g) =
      (Quotient.functor homotopicRel).map (𝟙 _) := by
    rw [Functor.map_comp, hf, hg, i.hom_inv_id, CategoryTheory.Functor.map_id]
  have h₂ : (Quotient.functor homotopicRel).map (g ≫ f) =
      (Quotient.functor homotopicRel).map (𝟙 _) := by
    rw [Functor.map_comp, hf, hg, i.inv_hom_id, CategoryTheory.Functor.map_id]
  exact ⟨f, g.hom, (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h₁,
    (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h₂⟩

/-- An object of spaces joined to a discrete one by an invertible edge is discrete. -/
theorem IsInvertibleEdge.isDiscrete {x y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
    {e : Edge x y} (he : IsInvertibleEdge e) (hx : SSet.infinityCategoryOfSpaces.IsDiscrete x) :
    SSet.infinityCategoryOfSpaces.IsDiscrete y := by
  obtain ⟨f, g, -, ⟨H⟩⟩ := exists_isHomotopyEquivalence_of_isInvertibleEdge he
  have : (vertexKan y).obj.KanComplex := (vertexKan y).property
  have : (simplexSpace x 0).KanComplex := (vertexKan x).property
  have : (simplexSpace y 0).KanComplex := (vertexKan y).property
  intro v n
  refine subsingleton_homotopyGroup_of_fillers n v fun m s hs => ?_
  obtain ⟨τ, hτ⟩ := exists_filler_of_subsingleton_homotopyGroup m (K := simplexSpace x 0) (g.app _ v) (hx _) (s ≫ g)
    fun w => congrArg (mapπ₀ g) (hs w)
  refine ((exists_extension_iff_of_homotopy _ (homotopyPrecomp s H)).1
    ⟨τ ≫ f.hom, ?_⟩).imp fun τ' hτ' => hτ'.trans (Category.comp_id s)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f.hom) hτ).trans (Category.assoc _ _ _))

end InfinityCat

end
