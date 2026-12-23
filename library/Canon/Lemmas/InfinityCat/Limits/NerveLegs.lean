import Canon.Lemmas.InfinityCat.Monadicity.OppositeCones
import Canon.Lemmas.InfinityCat.OppositeProducts
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Limit cones in the nerve of a category

A limit cone over a diagram `K ⟶ nerve D`, for any simplicial set `K`, is a universal family of
morphisms to the images of the vertices of `K`.  This is read off the colimit cocones of the
nerve of the opposite category.

## Main results

* `InfinityCat.exists_isLimitOfDiagram_nerve_iff`: the diagrams that have a limit cone.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory SSet.LeftExactCone

namespace InfinityCat

variable {D : Type (max u v)} [Category.{v} D] {K : SSet.{max u v}}

/-- The opposite of a morphism, read backwards, is the morphism. -/
theorem nerveOppositeIso_inv_app_mk₁ {a b : D} (f : a ⟶ b) :
    (nerveOppositeIso D).inv.app (op ⦋1⦌) (opObjEquiv.symm (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ f.op :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The edges of the nerve of `D`, turned round, are those of the nerve of the opposite. -/
theorem homEquiv_map_opFunctor_map (p : K ⟶ nerve D) {k k' : K.op _⦋0⦌} (e : SSet.Edge k k') :
    nerve.homEquiv (e.map (opFunctor.map p ≫ (nerveOppositeIso D).inv)) =
      (nerve.homEquiv ((unoppositeEdge e).map p)).op :=
  mk₁_injective ((mk₁_homEquiv_map _ e).trans ((congrArg ((nerveOppositeIso D).inv.app (op ⦋1⦌))
    (congrArg opObjEquiv.symm (mk₁_homEquiv_map p (unoppositeEdge e)).symm)).trans
      (nerveOppositeIso_inv_app_mk₁ _)))

/-- A diagram has a limit cone exactly when its opposite has a colimit cocone. -/
theorem exists_isLimitOfDiagram_iff_exists_isColimitCocone {X K : SSet.{u}} (p : K ⟶ X) :
    (∃ c, IsLimitOfDiagram p c) ↔
      ∃ c : (coconeSpace (opFunctor.map p)) _⦋0⦌, SSet.IsColimitCocone c := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (isLimitCone_iff_isColimitCocone_coneOpIso K p c).1 hc⟩
  · rintro ⟨c', hc'⟩
    obtain ⟨c, rfl⟩ := exists_cone_coneOpIso p c'
    exact ⟨c, (isLimitCone_iff_isColimitCocone_coneOpIso K p c).2 hc'⟩

/-- A diagram has a colimit cocone exactly when its image under an isomorphism has one. -/
theorem exists_isColimitCocone_comp_iso_iff {X Y K : SSet.{u}} (p : K ⟶ X) (e : X ≅ Y) :
    (∃ c : (coconeSpace (p ≫ e.hom)) _⦋0⦌, SSet.IsColimitCocone c) ↔
      ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c', -, -, hc'⟩ := mapsToColimit_of_isIso e.inv hc
    have h : (p ≫ e.hom) ≫ e.inv = p := by simp
    rw [← h]
    exact ⟨c', hc'⟩
  · rintro ⟨c, hc⟩
    obtain ⟨c', -, -, hc'⟩ := mapsToColimit_of_isIso e.hom hc
    exact ⟨c', hc'⟩

/-- **Limit cones in the nerve of a category, for any indexing simplicial set.**  A diagram
`p : K ⟶ nerve D` has a limit cone exactly when there is a universal family of morphisms to the
images of the vertices of `K` among those that are compatible with the edges of `K`. -/
theorem exists_isLimitOfDiagram_nerve_iff (p : K ⟶ nerve D) :
    (∃ c, IsLimitOfDiagram p c) ↔
      ∃ (a : D) (α : ∀ k : K _⦋0⦌, a ⟶ nerveEquiv (p.app _ k)),
        (∀ {k k' : K _⦋0⦌} (e : SSet.Edge k k'), α k ≫ nerve.homEquiv (e.map p) = α k') ∧
          ∀ (b : D) (β : ∀ k : K _⦋0⦌, b ⟶ nerveEquiv (p.app _ k)),
            (∀ {k k' : K _⦋0⦌} (e : SSet.Edge k k'), β k ≫ nerve.homEquiv (e.map p) = β k') →
              ∃! f : b ⟶ a, ∀ k, f ≫ α k = β k := by
  rw [exists_isLimitOfDiagram_iff_exists_isColimitCocone,
    ← exists_isColimitCocone_comp_iso_iff _ (nerveOppositeIso D).symm,
    exists_isColimitCocone_nerve_iff_exists_infinityCat]
  constructor
  · rintro ⟨h, x, hp, hh⟩
    obtain ⟨a, α, rfl, hα, hα'⟩ := exists_legs_of_cocone h hp x hh.1
    have hu := (isColimitCocone_nerve_iff_of_legs h hp hh.1 hα).1 hh
    refine ⟨a.unop, fun k => (α (opObjEquiv.symm k)).unop, fun {k k'} e => ?_, fun b β hβ => ?_⟩
    · exact congrArg Quiver.Hom.unop
        ((congrArg (· ≫ α _) (homEquiv_map_opFunctor_map p (oppositeEdge e)).symm).trans
          (hα' (oppositeEdge e)))
    · obtain ⟨f, hf, hf'⟩ := hu (op b) (fun k => (β (opObjEquiv k)).op) fun {k k'} e =>
        (congrArg (· ≫ (β (opObjEquiv k')).op) (homEquiv_map_opFunctor_map p e)).trans
          (congrArg Quiver.Hom.op (hβ (unoppositeEdge e)))
      exact ⟨f.unop, fun k => congrArg Quiver.Hom.unop (hf (opObjEquiv.symm k)), fun g hg =>
        congrArg Quiver.Hom.unop (hf' g.op fun k => congrArg Quiver.Hom.op (hg (opObjEquiv k)))⟩
  · rintro ⟨a, α, hα, hu⟩
    obtain ⟨h, hp, hx, hl⟩ := exists_cocone_of_legs
      (opFunctor.map p ≫ (nerveOppositeIso D).inv) (op a) (fun k => (α (opObjEquiv k)).op)
        fun {k k'} e =>
          (congrArg (· ≫ (α (opObjEquiv k')).op) (homEquiv_map_opFunctor_map p e)).trans
            (congrArg Quiver.Hom.op (hα (unoppositeEdge e)))
    refine ⟨h, nerveEquiv.symm (op a), hp, (isColimitCocone_nerve_iff_of_legs h hp hx hl).2
      fun b β hβ => ?_⟩
    obtain ⟨f, hf, hf'⟩ := hu b.unop (fun k => (β (opObjEquiv.symm k)).unop) fun {k k'} e =>
      congrArg Quiver.Hom.unop
        ((congrArg (· ≫ β _) (homEquiv_map_opFunctor_map p (oppositeEdge e)).symm).trans
          (hβ (oppositeEdge e)))
    exact ⟨f.op, fun k => congrArg Quiver.Hom.op (hf (opObjEquiv k)), fun g hg => congrArg
      Quiver.Hom.op (hf' g.unop fun k => congrArg Quiver.Hom.unop (hg (opObjEquiv.symm k)))⟩

end InfinityCat
