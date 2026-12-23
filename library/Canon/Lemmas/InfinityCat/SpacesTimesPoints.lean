import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.ColimitPoints
import Canon.Lemmas.InfinityCat.PointedTargets
import Canon.Lemmas.InfinityCat.SpacesTimes

/-!
# Points of products and of colimits of spaces

Pointed objects of spaces under product are families of spaces with a point of each member.  A point
of a product of spaces consists of points of the factors, and a point of a colimit of spaces is, up
to a path, one of a value of the diagram.  In terms of a forgetful functor from pointed objects: the
pointed objects over the target of such an edge come from its source.

## Main results

* `InfinityCat.SpacesTimes.liftsToTarget_of_active`
* `InfinityCat.SpacesTimes.exists_lift_leg`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite
open SimplicialCategory
open FurtherTheory.AnimatedEquivalence (onePoint)

noncomputable section

namespace InfinityCat

open CoherentNerve
open FurtherNotions hiding onePoint

/-- If `α` forgets no member of a family, a morphism from a family without members to the family
of the products comes from the family. -/
theorem CatFamily.exists_comp_collect_eq {X Z : CatFamily.{u}} {n : ℕ}
    {α : Fin X.card → Option (Fin n)} (hZ : Z.card = 0) (hα : ∀ i, α i ≠ none)
    (f : Z ⟶ X.collected α) : ∃ g : Z ⟶ X, g ≫ X.collect α = f := by
  obtain ⟨m, Z⟩ := Z
  obtain rfl : m = 0 := hZ
  choose j hj using fun i => Option.ne_none_iff_exists'.1 (hα i)
  refine ⟨homMk _ _ (fun a => Fin.elim0 a) fun i => piSSetLift (fun k => Fin.elim0 k.1) ≫
    operation f (j i) ≫ piSSetProj (X := fun i' : {i' : Fin X.card // α i' = some (j i)} =>
      X.member i'.1) ⟨i, hj i⟩, mapObj_ext (funext fun a => Fin.elim0 a) fun k c φ x => ?_⟩
  have hf : (f.2 k).1 = homEquiv' _ _ (operation f k) := ((homEquiv' _ _).apply_symm_apply _).symm
  rw [hf]
  refine funext fun i => ?_
  obtain ⟨i, hi⟩ := i
  obtain rfl : j i = k := Option.some.inj ((hj i).symm.trans hi)
  refine congrArg (fun y => (operation f (j i)).app c y ⟨i, hi⟩) ?_
  exact funext fun a => Fin.elim0 a.1

namespace SpacesTimes

/-- A morphism from a family to that of its products. -/
abbrev collectHom (X : SpaceFamily.{u}) {n : ℕ} (α : Fin X.obj.card → Option (Fin n)) :
    X ⟶ X.collected α :=
  ObjectProperty.homMk (X.obj.collect α)

/-- An edge from a family without members is that of a morphism. -/
theorem exists_nerveEdge_eq_of_zero {Y : SpaceFamily.{u}} {k : SpacesTimes.{u} _⦋1⦌}
    (hk : proj.{u}.app _ (SpacesTimes.{u}.δ 1 k) = NFin.pt 0)
    (hY : SpacesTimes.{u}.δ 0 k = objVertex Y) :
    ∃ (Z : SpaceFamily.{u}) (f : Z ⟶ Y), Z.obj.card = 0 ∧ (nerveEdge f).edge = k := by
  obtain ⟨Z, hZ⟩ := exists_eq_vertexOf (SpacesTimes.{u}.δ 1 k)
  obtain ⟨f, hf⟩ := exists_nerveEdge_eq (X := Z) (Y := Y) (Edge.mk k hZ hY)
  refine ⟨Z, f, ?_, hf⟩
  rw [hZ] at hk
  exact congrArg (fun x : ComposableArrows FinPtd.{u + 1} 0 => (x.obj 0).card) hk

variable {V' : SSet.{u + 1}} {q' : V' ⟶ NFin.{u + 1}} {U : V' ⟶ SpacesTimes.{u}}

/-- **Points of a product of spaces are points of the factors**: a coCartesian edge over an active
map to the set with one element lifts to every lift of its target to pointed objects. -/
theorem liftsToTarget_of_active (h : IsPointedObjects proj q' U) {f : SpacesTimes.{u} _⦋1⦌}
    (hf : IsCoCartesianEdge proj f) (h₁ : proj.app _ (SpacesTimes.{u}.δ 0 f) = NFin.pt 1)
    (hα : ∀ i, ComposableArrows.hom (show ComposableArrows FinPtd.{u + 1} 1 from proj.app _ f) i ≠
      none) : LiftsToTarget U f := by
  obtain ⟨X, hX⟩ := exists_eq_vertexOf (SpacesTimes.{u}.δ 1 f)
  have hs : NFin.δ 1 (proj.app _ f) = NFin.pt X.obj.card := by
    rw [← δ_naturality_apply, hX]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨l, α, hl⟩ := NFin.exists_mk₁_of_δ_one _ hs
  rw [hl] at hα
  let f₀ := (nerveEdge (collectHom X α)).edge
  have hf₀ : proj.app _ f₀ = proj.app _ f :=
    (toNerveApp_ofNerve_mk₁ SpaceFamily.isConstantOnEdges_indexFunctor _).trans hl.symm
  refine LiftsToTarget.of_isCoCartesianEdge h.2.2.1 (q := proj)
    isCoCartesianFibration_proj.1 (f := f₀)
    (isCoCartesianEdge_ofNerve_app_mk₁ _ SpaceFamily.isConstantOnEdges_indexFunctor proj
      (fun _ _ => rfl) _ (SpaceFamily.isStrictlyCoCartesian_homMk
        (X.obj.isStrictlyCoCartesian_collect α))) hf
    (hX.trans (nerveEdge (collectHom X α)).src_eq.symm) hf₀.symm fun o ho => ?_
  have ho' : q'.app _ o = NFin.pt 1 := by
    rw [← h₁, δ_naturality_apply, ← hf₀, ← δ_naturality_apply, ← ho]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h.2.1.1 _) _).symm
  refine h.exists_lift_to ho' (P := (· = f₀)) fun k hk hk' => ?_
  obtain ⟨Z, φ, hZ, rfl⟩ := exists_nerveEdge_eq_of_zero hk
    (hk'.trans (ho.trans (nerveEdge (collectHom X α)).tgt_eq))
  obtain ⟨g, hg⟩ := CatFamily.exists_comp_collect_eq hZ hα φ.hom
  obtain rfl : ObjectProperty.homMk g ≫ collectHom X α = φ := ObjectProperty.hom_ext _ hg
  exact ⟨(ofNerve SpaceFamily.{u}).app _ (ComposableArrows.mk₂ (ObjectProperty.homMk g)
      (collectHom X α)), (δ_naturality_apply (ofNerve SpaceFamily.{u}) 1 _).symm.trans
        (congrArg ((ofNerve SpaceFamily.{u}).app _) (nerve.δ₁_mk₂_eq _ _)),
      (δ_naturality_apply (ofNerve SpaceFamily.{u}) 0 _).symm.trans
        (congrArg ((ofNerve SpaceFamily.{u}).app _) (nerve.δ₀_mk₂_eq _ _))⟩

/-- A space goes to the family with this member. -/
abbrev single : EnrichedFunctor SSet.{u} Kan.{u} SpaceFamily.{u} :=
  ObjectTuple.ofObject.comp SSet.{u} (SpaceFamily.fam 1)

/-- A morphism from a family without members to a space is a point of the space. -/
theorem exists_comp_single_eq {Z : SpaceFamily.{u}} (hZ : Z.obj.card = 0) {X : Kan.{u}}
    (f : Z ⟶ single.obj X) :
    ∃ (v : Z ⟶ single.obj onePoint) (w : onePoint ⟶ X),
      v ≫ (CoherentNerve.underlying single).map w = f := by
  obtain ⟨⟨m, Z⟩, hZ'⟩ := Z
  obtain rfl : m = 0 := hZ
  let w : onePoint.{u}.obj ⟶ X.obj :=
    piSSetLift (fun k => Fin.elim0 k.1) ≫ CatFamily.operation f.hom (0 : Fin 1)
  refine ⟨ObjectProperty.homMk (CatFamily.homMk ⟨0, Z⟩ (single.obj onePoint.{u}).obj
    (fun a => Fin.elim0 a) fun _ => stdSimplex.isTerminalObj₀.from _),
    ObjectProperty.homMk w, ObjectProperty.hom_ext _ (CatFamily.mapObj_ext
      (funext fun a => Fin.elim0 a) fun k c φ x => ?_)⟩
  have hf : (f.hom.2 k).1 = homEquiv' _ _ (CatFamily.operation f.hom k) :=
    ((homEquiv' _ _).apply_symm_apply _).symm
  rw [hf]
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  change (CatFamily.operation f.hom (0 : Fin 1)).app c _ =
    (CatFamily.operation f.hom (0 : Fin 1)).app c _
  refine congrArg ((CatFamily.operation f.hom (0 : Fin 1)).app c) ?_
  exact funext fun a => Fin.elim0 a.1

/-- **A point of a colimit of spaces is one of a value of the diagram**: a pointed object over the
vertex of a colimit cocone is the target of an edge over an edge of the cocone. -/
theorem exists_lift_leg (h : IsPointedObjects proj q' U) {K : SSet.{u + 1}}
    {g : K ⊗ Δ[1] ⟶ (underlying proj.{u} : SSet.{u + 1})}
    {x : (underlying proj.{u} : SSet.{u + 1}) _⦋0⦌} (hg : IsColimitCocone g x) {o : V' _⦋0⦌}
    (ho : U.app _ o = x.1) :
    ∃ (v : K _⦋0⦌) (e : V' _⦋1⦌), U.app _ e = (cylinderLeg g hg.1 v).edge.1 ∧ V'.δ 0 e = o := by
  have hJ (n : ℕ) (y : (underlying proj.{u} : SSet.{u + 1}) _⦋n⦌) :
      (mapOfEnriched single.{u}).app _ (underlyingIso.{u}.inv.app _ y) = y.1 := by
    rw [← underlyingIso_hom_ι]
    exact congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app underlyingIso.{u}.inv_hom_id _) y)
  have hg' := hg.comp_iso underlyingIso.{u}.symm
  obtain ⟨X, hX⟩ := exists_eq_vertexOf (underlyingIso.{u}.inv.app _ x)
  have hxX : x.1 = objVertex (single.obj X) := by
    rw [← hJ, hX]
    exact map_app_objVertex single X
  have ho' : q'.app _ o = NFin.pt 1 := by
    rw [← (vertex_mem_fibre_iff _ _ _).1 x.2, ← ho]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h.2.1.1 _) _).symm
  obtain ⟨e', ⟨w, hw⟩, rfl⟩ := h.exists_lift_to ho' (P := fun f => ∃ w : onePoint ⟶ X,
    f = (mapOfEnriched single.{u}).app _ (nerveEdge w).edge) fun k hk hk' => by
      obtain ⟨Z, φ, hZ, rfl⟩ := exists_nerveEdge_eq_of_zero hk (hk'.trans (ho.trans hxX))
      obtain ⟨v, w, rfl⟩ := exists_comp_single_eq hZ φ
      exact ⟨(ofNerve SpaceFamily.{u}).app _ (ComposableArrows.mk₂ v _),
        (δ_naturality_apply (ofNerve SpaceFamily.{u}) 1 _).symm.trans
          (congrArg ((ofNerve SpaceFamily.{u}).app _) (nerve.δ₁_mk₂_eq _ _)), w,
        ((δ_naturality_apply (ofNerve SpaceFamily.{u}) 0 _).symm.trans
          (congrArg ((ofNerve SpaceFamily.{u}).app _) (nerve.δ₀_mk₂_eq _ _))).trans
            (nerveEdge_map single w).symm⟩
  obtain ⟨v, f, ⟨c⟩⟩ := hg'.exists_stage_point ((nerveEdge w).ofEq rfl hX.symm)
  obtain ⟨e, he, he'⟩ := h.2.2.1.exists_lift_of_comp (e' := e')
    (τ := (mapOfEnriched single.{u}).app _ c.simplex)
    (hw.trans (by rw [← δ_naturality_apply, c.d₁]; rfl))
  refine ⟨v, e, he.trans ?_, he'⟩
  rw [← δ_naturality_apply, c.d₀]
  exact hJ 1 (cylinderLeg g hg.1 v).edge

end SpacesTimes

end InfinityCat

end
