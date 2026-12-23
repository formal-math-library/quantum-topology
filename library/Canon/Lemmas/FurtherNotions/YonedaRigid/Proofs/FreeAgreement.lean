import Canon.Lemmas.FurtherNotions.YonedaRigid.Proofs.EmbeddingUnique
import Canon.Lemmas.FurtherNotions.YonedaRigid.Proofs.FreeUniversal

/-!
# Yoneda embeddings through free simplicial categories

Let `u : S ⟶ N(C)` make `C` free on a simplicial set `S`, let `φ` be a simplicial functor from `C`
to a simplicial category `D` with Kan mapping objects that is a weak equivalence on mapping objects,
and let `f : S ⟶ K` be an inner anodyne map to a small `∞`-category.  Extend the values of `S` in
`D` to `K`.  The spaces of maps between the values of `K` in `D` then classify the twisted arrows of
`K`.  So the Yoneda embeddings of `K`, in the sense of twisted arrows, are the maps equivalent to
the embedding that these spaces of maps give.  In particular this holds if `C` is free on `K`.

## Main definitions and results

* `FurtherNotions.YonedaRigid.homOn`: the spaces of maps between the values of a map to a coherent
  nerve.
* `FurtherNotions.YonedaRigid.isClassifiedBySpaces_of_isFree_of_innerAnodyne`: they classify the twisted
  arrows.
* `FurtherNotions.YonedaRigid.isYonedaEmbedding_iff_of_isFree`: the two constructions of the embedding
  agree.
-/

universe w u v

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite CoherentNerve
open MonoidalClosed (curry)
open SSet hiding Kan
open InfinityCat hiding Kan
open InfinityFoundations
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.SpacesProduct (Kan edgeOfHom)
open InfinityCat.DiscretePoints (ptKan)

noncomputable section

namespace FurtherNotions.YonedaRigid

section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]

/-- The edge of the coherent nerve that a morphism gives by precomposition is its edge. -/
theorem precomposedEdge_eq {W m : D} (ξ : W ⟶ m) : precomposedEdge ξ = (nerveEdge ξ).edge := by
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) D :=
    precomposedEdge ξ
  have h : (underlying S).map (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩
      (Fin.zero_le (1 : Fin 2))) = ξ := by
    rw [underlying_map]
    refine (homEquiv' _ _).symm_apply_eq.2 ?_
    let w : (Chains (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩).obj (op ⦋0⦌) := homEquiv' _ _
      (edgePath _ _ (Fin.zero_le (1 : Fin 2)))
    have key : (⟨S.obj ⟨⟨0⟩⟩, S.obj ⟨⟨1⟩⟩, (S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) w⟩ :
        Σ A B : D, (sHom A B).obj (op ⦋0⦌)) = ⟨W, m, constSimplex ξ (op ⦋0⦌)⟩ := by
      refine (BottomAction.functor_sigma (C := D) _ _ (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩
        ((thr.{v, max u v} (𝟙 (Δ[1] : SSet.{max u v})) (SSet.yonedaEquiv (𝟙 _))).monotone
          (ULift.up_le.2 (Fin.zero_le 1))) w).trans ?_
      refine ((BottomTransfer.self W).sigma_bottomApp_zero_one rfl rfl _ _ _).trans ?_
      refine congrArg (fun z => (⟨W, m, z⟩ : Σ A B : D, (sHom A B).obj (op ⦋0⦌)))
        ((congrArg (sComp (constSimplex ξ (op ⦋0⦌))) ?_).trans (sComp_id _))
      exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (vertexOf_sigma m _ _ (Chains.push
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap w))).2)).2
    exact (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj key).2)).2).trans (constSimplex_zero ξ)
  exact (eq_ofOrderFunctor_mk₁ S).trans (congrArg
    (fun f => ofOrderFunctor (C := D) (CoherentNerve.down.{v} 1 ⋙ ComposableArrows.mk₁ f)) h)

end

variable {C D : Type (w + 1)} [Category.{w} C] [SimplicialCategory C] [Category.{w} D]
  [SimplicialCategory D] [∀ X Y : D, KanComplex (sHom X Y)] {K : SSet.{w + 1}}

/-- The spaces of maps between the values of a map `v` to the coherent nerve of a simplicial
category with Kan mapping objects. -/
def homOn (v : K ⟶ SimplicialNerve D) : K.op ⊗ K ⟶ kanComplexNerve.{w} :=
  (opFunctor.map v ▷ K) ≫ (SimplicialNerve D).op ◁ v ≫ homNerve D

/-- With the first vertex fixed these are the maps out of its value. -/
theorem lift_const_homOn {v : K ⟶ SimplicialNerve D} {c : K.op _⦋0⦌} {V : D}
    (hc : v.app _ (opObjEquiv c) = CoherentNerve.vertexOf V) :
    lift (SSet.const c) (𝟙 K) ≫ homOn v = v ≫ mapOfEnriched (mapsOutFunctor V) := by
  have h : (opFunctor.map v).app _ c = opObjEquiv.symm (CoherentNerve.vertexOf V) :=
    congrArg opObjEquiv.symm hc
  rw [homOn, CartesianMonoidalCategory.lift_whiskerRight_assoc, const_comp, h,
    CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp, ← lift_const_homNerve,
    ← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]

/-- The maps out of an object act on its identity by composition. -/
theorem orbit_mapsOutPoint (φ : EnrichedFunctor SSet.{w} C D) (x y : C) :
    orbit (φ.comp SSet.{w} (mapsOutFunctor (φ.obj x)))
      (SSet.yonedaEquiv (mapsOutPoint (φ.obj x) ptKan).hom) y = φ.map x y := by
  ext d f
  change sComp ((sHom (φ.obj x) (φ.obj x)).map _ (sId (φ.obj x) _))
    ((sHom (φ.obj x) (φ.obj y)).map (𝟙 d) ((φ.map x y).app d f)) = _
  rw [map_sId, sId_comp, CategoryTheory.Functor.map_id_apply]
  rfl

/-- Hence the identity is an element on which the maps out of the object act by weak equivalences,
if the simplicial functor is a weak equivalence on mapping objects. -/
theorem isWeakEquivalence_orbit_mapsOutPoint {φ : EnrichedFunctor SSet.{w} C D} {x y : C}
    (h : HigherCat.IsWeakEquivalence (φ.map x y)) :
    HigherCat.IsWeakEquivalence (orbit (φ.comp SSet.{w} (mapsOutFunctor (φ.obj x)))
      (SSet.yonedaEquiv (mapsOutPoint (φ.obj x) ptKan).hom) y) := by
  have e := orbit_mapsOutPoint φ x y
  generalize orbit (φ.comp SSet.{w} (mapsOutFunctor (φ.obj x)))
      (SSet.yonedaEquiv (mapsOutPoint (φ.obj x) ptKan).hom) y = g at e
  subst e
  exact h

variable [Quasicategory K]

/-- **The mapping-space functor through a free simplicial category.**  Let `C` be free on a
simplicial set `S`, and `v` an extension of the values of `S` along an inner anodyne map to a
quasicategory.  The spaces of maps between the values of `v` classify the twisted arrows. -/
theorem isClassifiedBySpaces_of_isFree_of_innerAnodyne {S : SSet.{w + 1}} {f : S ⟶ K}
    (hf : innerAnodyneExtensions f) (hK : HasSmallSimplices.{w} K) {u : S ⟶ SimplicialNerve C}
    (hu : IsFree u) (φ : EnrichedFunctor SSet.{w} C D)
    (hφ : ∀ x y, HigherCat.IsWeakEquivalence (φ.map x y)) {v : K ⟶ SimplicialNerve D}
    (hv : f ≫ v = u ≫ mapOfEnriched φ) : IsClassifiedBySpaces K.twistedDiagonal (homOn v) := by
  refine isClassifiedBySpaces_twistedDiagonal _
    (edgewiseSubdivision.map v ▷ Δ[1] ≫ twistedCone D ptKan) ?_ ?_ fun c η hη => ?_
  · rw [ι₀_comp_assoc, ι₀_twistedCone, SSet.comp_const]
    exact congrArg SSet.const (CoherentNerve.eq_vertexOf_obj _).symm
  · rw [ι₁_comp_assoc, ι₁_twistedCone, ← Category.assoc, TwistedArrow.map_comp_twistedDiagonal,
      homOn, Category.assoc, Category.assoc, whisker_exchange_assoc]
  · obtain ⟨s, hs⟩ := RelativeLocalization.surjective_app_of_innerAnodyne hf (opObjEquiv c)
    obtain ⟨x, hx⟩ := CoherentNerve.exists_eq_vertexOf (u.app _ s)
    replace hx : u.app _ s = objVertex x := hx
    let V : D := φ.obj x
    have hV : v.app _ (opObjEquiv c) = CoherentNerve.vertexOf V := by
      rw [← hs]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hv (op ⦋0⦌)) s).trans
        ((congrArg ((mapOfEnriched φ).app _) hx).trans (map_app_objVertex φ x))
    -- the identity is universal for the maps out of the value
    have key : ∀ (d : K _⦋0⦌) (_ : f.app _ s = d) (G : K ⟶ kanComplexNerve.{w})
        (_ : f ≫ G = u ≫ mapOfEnriched (φ.comp SSet.{w} (mapsOutFunctor V)))
        (η : SSet.Edge kanComplexNerve.point.{w} (G.app _ d)),
        η.edge = (edgeOfHom (mapsOutPoint V ptKan)).edge → IsUniversalArrow G η := by
      rintro _ rfl G hG η hη
      exact isUniversalArrow_of_isFree_of_innerAnodyne hf hK hu
        (φ.comp SSet.{w} (mapsOutFunctor V)) hG hx (t := mapsOutPoint V ptKan)
        (fun y => isWeakEquivalence_orbit_mapsOutPoint (hφ x y)) η hη
    refine key _ hs _ ?_ η (hη.trans ?_)
    · rw [lift_const_homOn hV, reassoc_of% hv, mapOfEnriched_comp]
    · rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, const_comp,
        TwistedArrow.map_idArrow, hV, lift_idArrow_twistedCone]
      exact precomposedEdge_eq (mapsOutPoint V ptKan)

/-- **Agreement with the Yoneda embedding through the simplicial category of a simplicial set.** -/
theorem isYonedaEmbedding_iff_of_isFree (hK : HasSmallSimplices.{w} K) {u : K ⟶ SimplicialNerve C}
    (hu : IsFree u) (φ : EnrichedFunctor SSet.{w} C D)
    (hφ : ∀ x y, HigherCat.IsWeakEquivalence (φ.map x y)) {j : K ⟶ presheaves.{w} K} :
    IsYonedaEmbedding j ↔ AreNaturallyEquivalent j (curry (homOn (u ≫ mapOfEnriched φ))) :=
  isYonedaEmbedding_iff (isClassifiedBySpaces_of_isFree_of_innerAnodyne
    (MorphismProperty.id_mem _ K) hK hu φ hφ (Category.id_comp _))

end FurtherNotions.YonedaRigid
