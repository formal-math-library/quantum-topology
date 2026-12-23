import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.OppositeProducts
import Canon.Lemmas.InfinityCat.OppositeTransformations
import Canon.Lemmas.InfinityCat.ComparisonMap

/-!
# Coproducts and families of arrows

A colimit cocone on a discrete diagram stays one among the constant maps out of any simplicial
set, as colimits of maps are taken vertex by vertex.  So families of arrows out of a coproduct
are compatible tuples of families, and dually for the families of arrows into a product.

See more: Lurie, *Higher topos theory*, Corollary 5.1.2.3.

## Main results

* `InfinityCat.existsUnique_constCls_comp`: families out of a coproduct.
* `InfinityCat.exists_unique_family_of_op`: families into a product.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite Limits

noncomputable section

namespace InfinityCat

open DiscreteDiagram (sset edgeAt)

variable {A : SSet.{u}} [Quasicategory A] {I : Type u}

omit [Quasicategory A] in
/-- The image of an edge among the constant maps out of `N` is the edge of its constant
transformation. -/
theorem constFunctor_app_edge (N : SSet.{u}) (e : A _⦋1⦌) :
    (constFunctor N A).app _ e = TwoCells.funSimplex (snd N Δ[1] ≫ SSet.yonedaEquiv.symm e) := by
  refine SSet.yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective ?_)
  rw [uncurry_yonedaEquiv_symm_funSimplex, ← SSet.yonedaEquiv_symm_comp,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd]

/-- A cocone followed by the constant maps is a colimit cocone if it is one. -/
theorem IsColimitCocone.comp_constFunctor {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ A} {y : A _⦋0⦌}
    (hh : IsColimitCocone h y) (N : SSet.{u}) :
    IsColimitCocone (h ≫ constFunctor N A) (MapEdge.mapVertex (SSet.const y)) := by
  refine isColimitCocone_of_evalAt ?_ fun l => ?_
  · rw [reassoc_of% hh.1]
    exact const_comp_constFunctor y
  · have e : constFunctor N A ≫ SSet.evalAt A l = 𝟙 A := by
      rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]
    rw [Category.assoc, e, Category.comp_id]
    rw [(evalAt_mapVertex (SSet.const y : N ⟶ A) l).trans (SSet.const_app_vertex y l)]
    exact hh

/-- Families of arrows out of a coproduct are tuples of families out of the summands. -/
theorem existsUnique_constCls_comp {k : sset I ⊗ Δ[1] ⟶ A} {y : A _⦋0⦌}
    (hk : IsColimitCocone k y) {x : I → A _⦋0⦌} (e : ∀ s, SSet.Edge (x s) y)
    (hx : ∀ s : (sset I) _⦋0⦌, (ι₀ ≫ k).app _ s = x s)
    (he : ∀ s : (sset I) _⦋0⦌, (MapEdge.component k rfl rfl s).edge = (e s).edge)
    (N : SSet.{u}) {z : A _⦋0⦌}
    (v : ∀ s, Truncated.HomotopyCategory.mk (V := (truncation 2).obj (SimplicialCategory.sHom N A))
        (MapEdge.mapVertex (SSet.const (x s))) ⟶
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const z))) :
    ∃! m, ∀ s, constCls N (e s) ≫ m = v s := by
  have hk' := hk.comp_constFunctor N
  obtain ⟨L⟩ := DiscreteDiagram.nonempty_isColimit_cofan hk'
  let p : (sset I) _⦋0⦌ → ((ihom N).obj A) _⦋0⦌ := fun s => MapEdge.mapVertex (SSet.const (x s))
  have hp : ∀ s, (ι₀ ≫ k ≫ constFunctor N A).app _ s = p s := fun s =>
    (congrArg ((constFunctor N A).app _) (hx s)).trans (by
      have h := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ (ihom N).obj A =>
        φ.app _ (stdSimplex.obj₀Equiv.symm 0))
        ((const_comp_constFunctor (K := Δ[0]) (L := N) (x s)))
      simp only [const_comp, SSet.const_app_vertex] at h
      exact h)
  have hy : ∀ s, (ι₁ ≫ k ≫ constFunctor N A).app _ s = MapEdge.mapVertex (SSet.const y) :=
    fun s => (congrArg (fun φ : sset I ⟶ _ => φ.app _ s) hk'.1).trans (SSet.const_app_vertex _ s)
  have gen : ∀ (p' : (sset I) _⦋0⦌ → ((ihom N).obj A) _⦋0⦌)
      (hp' : ∀ s, (ι₀ ≫ k ≫ constFunctor N A).app _ s = p' s)
      (v' : ∀ s, Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom N).obj A)) (p' s) ⟶
        Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const z))),
      ∃! m, ∀ s, Truncated.HomotopyCategory.homMk
        (edgeAt (k ≫ constFunctor N A) s (hp' s) (hy s)).toTruncated ≫ m = v' s := by
    intro p' hp' v'
    obtain rfl : (fun s => (ι₀ ≫ k ≫ constFunctor N A).app _ s) = p' := funext hp'
    exact ⟨L.desc (Cofan.mk _ v'), fun s => L.fac _ ⟨s⟩,
      fun m hm => L.hom_ext fun ⟨s⟩ => (hm s).trans (L.fac (Cofan.mk _ v') ⟨s⟩).symm⟩
  have key : ∀ s : (sset I) _⦋0⦌, Truncated.HomotopyCategory.homMk
      (edgeAt (k ≫ constFunctor N A) s (hp s) (hy s)).toTruncated = constCls N (e s) := fun s => by
    refine congrArg Truncated.HomotopyCategory.homMk (Truncated.Edge.ext ?_)
    change SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ k ≫ constFunctor N A) =
      TwoCells.funSimplex (constEdge N (e s))
    rw [← Category.assoc, SSet.yonedaEquiv_comp, constEdge, ← constFunctor_app_edge, ← he s]
    rfl
  obtain ⟨m, hm, hu⟩ := gen p hp v
  exact ⟨m, fun s => (key s) ▸ hm s, fun m' hm' => hu m' fun s => by rw [key s]; exact hm' s⟩

variable {B : SSet.{u}} [Quasicategory B]

/-- Families of arrows into a product are tuples of families into the factors. -/
theorem exists_unique_family_of_op {a b : B _⦋0⦌} {x : I → B _⦋0⦌} (e : ∀ s, SSet.Edge a (x s))
    {k : sset I ⊗ Δ[1] ⟶ B.op} (hk : IsColimitCocone k (opObjEquiv.symm a))
    (hx : ∀ s : (sset I) _⦋0⦌, (ι₀ ≫ k).app _ s = opObjEquiv.symm (x s))
    (he : ∀ s : (sset I) _⦋0⦌,
      (MapEdge.component k rfl rfl s).edge = (oppositeEdge (e s)).edge)
    (M : SSet.{u}) (v : ∀ s, M ⟶ SSet.mapSpace B b (x s)) :
    ∃ v₀ : M ⟶ SSet.mapSpace B b a,
      (∀ s, MapSpace.cls v₀ ≫ constCls M (e s) = MapSpace.cls (v s)) ∧
      ∀ w : M ⟶ SSet.mapSpace B b a,
        (∀ s, MapSpace.cls w ≫ constCls M (e s) = MapSpace.cls (v s)) →
          MapSpace.cls w = MapSpace.cls v₀ := by
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  let turn {y : B _⦋0⦌} (w : M ⟶ SSet.mapSpace B b y) :=
    MapEdge.cls (flipCylinder (MapSpace.family w))
      (ι₀_flipCylinder (MapSpace.ι₁_family w)) (ι₁_flipCylinder (MapSpace.ι₀_family w))
  have hc : ∀ (s : I), constCls M.op (oppositeEdge (e s)) =
      MapEdge.cls (flipCylinder (constEdge M (e s)))
        (ι₀_flipCylinder (ι₁_constEdge (e s))) (ι₁_flipCylinder (ι₀_constEdge (e s))) :=
    fun s => MapEdge.cls_congr (flipCylinder_snd (M := M) (e s).edge).symm
  have comp : ∀ (w : M ⟶ SSet.mapSpace B b a) (s : I),
      constCls M.op (oppositeEdge (e s)) ≫ turn w = turn (v s) ↔
        MapSpace.cls w ≫ constCls M (e s) = MapSpace.cls (v s) := fun w s => by
    rw [hc]
    exact cls_comp_cls_flipCylinder (MapSpace.family w) (constEdge M (e s))
      (MapSpace.family (v s)) _ _ _ _ _ _
  obtain ⟨m, hm, hu⟩ := existsUnique_constCls_comp hk (fun s => oppositeEdge (e s)) hx he M.op
    fun s => turn (v s)
  obtain ⟨g, g₀, g₁, rfl⟩ := MapEdge.exists_cls_eq m
  have hg₀ : ι₀ ≫ unflipCylinder g = SSet.const b := ι₀_unflipCylinder g₁
  have hg₁ : ι₁ ≫ unflipCylinder g = SSet.const a := ι₁_unflipCylinder g₀
  obtain ⟨v₀, hv₀⟩ := MapSpace.exists_family_eq (unflipCylinder g) hg₀ hg₁
  have hv : turn v₀ = MapEdge.cls g g₀ g₁ :=
    MapEdge.cls_congr ((congrArg flipCylinder hv₀).trans (flipCylinder_unflipCylinder g))
  refine ⟨v₀, fun s => (comp v₀ s).1 (by rw [hv]; exact hm s), fun w hw => ?_⟩
  have hwg : turn w = turn v₀ := (hu _ fun s => (comp w s).2 (hw s)).trans hv.symm
  have := (cls_comp_cls_flipCylinder (MapSpace.family w) (constEdge M (SSet.Edge.id a))
    (MapSpace.family v₀) (MapSpace.ι₀_family w) (MapSpace.ι₁_family w) (ι₀_constEdge _)
    (ι₁_constEdge _) (MapSpace.ι₀_family v₀) (MapSpace.ι₁_family v₀)).1 (by
      refine Eq.trans (congrArg (· ≫ _) ?_) ((Category.id_comp _).trans hwg)
      refine Eq.trans (MapEdge.cls_congr ?_) (constCls_id M.op (opObjEquiv.symm a))
      refine (flipCylinder_snd (M := M) _).trans (congrArg (fun q =>
        snd M.op Δ[1] ≫ SSet.yonedaEquiv.symm q) ?_)
      simp)
  rw [show MapEdge.cls (constEdge M (SSet.Edge.id a)) _ _ = 𝟙 _ from constCls_id M a,
    Category.comp_id] at this
  exact this

end InfinityCat

end
