import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.CoherentNerveOp
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.PrLDuality.AdjointCategory
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# The antiequivalence of `PrL` and `PrR` from adjoint pairs

When both projections of the simplicial category of adjoint pairs lift against monomorphisms on
mapping objects, its coherent nerve maps by trivial fibrations to `PrL` and to the opposite of
`PrR`.  A section of the first followed by the second is an equivalence; it keeps the objects,
and it sends a morphism to the right member of an adjoint pair whose left member is the morphism.

## Main results

* `InfinityCat.exists_prL_op_equivalence_of_adjointPairs`.

See more: Lurie, *Higher topos theory*, Corollary 5.5.3.4.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory

namespace InfinityCat

open TwoCells (funSimplex)

/-- A simplex of dimension zero of the maps is the vertex of its member. -/
theorem homEquiv'_memberAt {A B : SSet.{u}} (h : A ⊗ Δ[0] ⟶ B) :
    homEquiv' A B (memberAt h (stdSimplex.obj₀Equiv.symm 0)) = funSimplex h := by
  apply Functor.functorHom_ext
  intro d f
  ext x
  exact congrArg (fun z => h.app d (x, z)) (point_obj_eq _ _)

/-- An identification of infinity-categories is inverse to the reversed one. -/
theorem eqToHom_hom_comp {A B : SSet.QCat.{u}} (h : A = B) :
    (eqToHom h).hom ≫ (eqToHom h.symm).hom = 𝟙 A.obj := by
  subst h
  exact Category.id_comp _

/-- An adjunction read between equal infinity-categories. -/
theorem nonempty_adjunction_eqToHom {A A' A'' B B' B'' : SSet.QCat.{u}} {F : A ⟶ B} {G : B ⟶ A}
    (a₀ : A' = A) (a₁ : B = B') (b₀ : A = A'') (b₁ : B'' = B) (c₀ : A'' = A') (c₁ : B' = B'')
    (h : Nonempty (Adjunction F G)) :
    Nonempty (Adjunction (eqToHom a₀ ≫ F ≫ eqToHom a₁)
      (eqToHom c₁ ≫ (eqToHom b₁ ≫ G ≫ eqToHom b₀) ≫ eqToHom c₀)) := by
  subst a₀ a₁ b₀ b₁
  exact h

/-- The functor of an edge whose simplex is given. -/
theorem exists_functor_eq_mapOf {x y : CatInfty.{u} _⦋0⦌} (E : Edge x y)
    {t : CatInfty.{u} _⦋1⦌} (ht : E.edge = t) :
    ∃ (h₀ : CatInfty.obj x = CatInfty.obj (CatInfty.{u}.δ 1 t))
      (h₁ : CatInfty.obj (CatInfty.{u}.δ 0 t) = CatInfty.obj y),
      CatInfty.functor E = eqToHom h₀ ≫ CatInfty.mapOf t ≫ eqToHom h₁ := by
  subst ht
  exact ⟨congrArg CatInfty.obj E.src_eq.symm, congrArg CatInfty.obj E.tgt_eq, rfl⟩

namespace AdjointObj

/-- The projection of the coherent nerve of adjoint pairs to `PrL`. -/
noncomputable def leftNerve : SimplicialNerve AdjointObj.{w, u} ⟶ PrL.{w, u} :=
  CoherentNerve.mapOfEnriched toLeft

/-- The projection of the coherent nerve of adjoint pairs to the opposite of `PrR`. -/
noncomputable def rightNerve : SimplicialNerve AdjointObj.{w, u} ⟶ PrR.{w, u}.op :=
  CoherentNerve.mapOfEnriched toRight ≫ (CoherentNerve.opNerveIso PresentableObjR.{w, u}).hom

/-- The adjoint pair of an edge of the coherent nerve of adjoint pairs. -/
noncomputable def edgePair (s : SimplicialNerve AdjointObj.{w, u} _⦋1⦌) :
    (sHom (C := AdjointObj.{w, u}) (EnrichedFunctor.obj s ⟨⟨0⟩⟩)
      (EnrichedFunctor.obj s ⟨⟨1⟩⟩)) _⦋0⦌ :=
  (s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _
    (homEquiv' _ _ (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))

/-- The functor of the image in `PrL` of an edge of adjoint pairs is the left member. -/
theorem mapOf_left (s : SimplicialNerve AdjointObj.{w, u} _⦋1⦌) :
    CatInfty.mapOf (PrL.inclusion.app _ (leftNerve.app _ s)) =
      ObjectProperty.homMk (memberAt (edgePair s).left (stdSimplex.obj₀Equiv.symm 0)) := by
  refine ObjectProperty.hom_ext _ ?_
  refine (CoherentNerve.underlying_map _ _).trans ?_
  refine (Equiv.symm_apply_eq _).2 (Subtype.ext ?_)
  exact (homEquiv'_memberAt _).symm

/-- The functor of the image in `PrR` of an edge of adjoint pairs is the right member. -/
theorem mapOf_right (s : SimplicialNerve AdjointObj.{w, u} _⦋1⦌) :
    CatInfty.mapOf (PrR.inclusion.app _ (opObjEquiv (rightNerve.app _ s))) =
      ObjectProperty.homMk (memberAt (edgePair s).right (stdSimplex.obj₀Equiv.symm 0)) := by
  refine ObjectProperty.hom_ext _ ?_
  refine (CoherentNerve.underlying_map _ _).trans ?_
  refine (Equiv.symm_apply_eq _).2 (Subtype.ext ?_)
  refine Eq.trans ?_ (homEquiv'_memberAt _).symm
  refine congrArg (fun z => funSimplex (AdjointFamily.right ((s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _ z))) ?_
  refine CoherentNerve.Chains.ext fun _ => ?_
  change CoherentNerve.revIdx '' ({⟨0⟩, ⟨1⟩} : Set (ULift.{u} (Fin 2))) = {⟨0⟩, ⟨1⟩}
  rw [Set.image_pair, Set.pair_comm]
  rfl

end AdjointObj

open AdjointObj in
/-- If both projections of adjoint pairs lift against monomorphisms on mapping objects and every
adjoint pair is an adjunction, then there is an equivalence from the opposite of `PrL` to `PrR`
that is the identity on objects and takes morphisms to right adjoints. -/
theorem exists_prL_op_equivalence_of_adjointPairs [Quasicategory PrL.{w, u}]
    (hL : ∀ X Y : AdjointObj.{w, u},
      (MorphismProperty.monomorphisms SSet.{u}).rlp (AdjointObj.leftMap.{w, u} X Y))
    (hR : ∀ X Y : AdjointObj.{w, u},
      (MorphismProperty.monomorphisms SSet.{u}).rlp (AdjointObj.rightMap.{w, u} X Y))
    (hAdj : ∀ (X Y : PresentableObj.{w, u}) (a : (adjointSpace.{w, u} X Y) _⦋0⦌),
      Nonempty (Adjunction
        (ObjectProperty.homMk (memberAt a.left (stdSimplex.obj₀Equiv.symm 0)) :
          (⟨X.carrier, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Y.carrier, inferInstance⟩)
        (ObjectProperty.homMk (memberAt a.right (stdSimplex.obj₀Equiv.symm 0))))) :
    ∃ (Φ : PrL.{w, u}.op ⟶ PrR.{w, u})
      (h : ∀ x : PrL.{w, u} _⦋0⦌,
        CatInfty.obj (PrR.inclusion.app _ (Φ.app _ (opObjEquiv.symm x))) =
          CatInfty.obj (PrL.inclusion.app _ x)),
      IsEquivalence Φ ∧
      ∀ (x y : PrL.{w, u} _⦋0⦌) (f : Edge x y),
        Nonempty (Adjunction (CatInfty.functor (f.map PrL.inclusion))
          (eqToHom (h y).symm ≫ CatInfty.functor (((opEdge f).map Φ).map PrR.inclusion) ≫
            eqToHom (h x))) := by
  have hl : trivialFibrations (leftNerve.{w, u}) :=
    CoherentNerve.rlp_monomorphisms_mapOfEnriched toLeft (fun X => ⟨X, rfl⟩) hL
  have hr : trivialFibrations (rightNerve.{w, u}) :=
    trivialFibrations_comp
      (CoherentNerve.rlp_monomorphisms_mapOfEnriched toRight (fun X => ⟨X.unop, rfl⟩) hR)
      (@trivialFibrations_of_isIso _ _ (CoherentNerve.opNerveIso PresentableObjR.{w, u}).hom
        (Iso.isIso_hom _))
  let s := trivialFibrationSection hl
  have hs : ∀ {d} (z : PrL.{w, u}.obj d), leftNerve.app d (s.app d z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (trivialFibrationSection_comp hl) _) z
  have hm := (isEquivalence_spanMap hl hr).op
  let Φ : PrL.{w, u}.op ⟶ PrR.{w, u} :=
    opFunctor.map (spanMap hl rightNerve) ≫ opFunctorCompOpFunctorIso.hom.app PrR.{w, u}
  have hΦ : IsEquivalence Φ := by
    have := hm.2.1
    exact hm.comp (isEquivalence_of_isIso _)
  have he : ∀ x : PrL.{w, u} _⦋0⦌,
      CatInfty.obj (PrR.inclusion.app _ (Φ.app _ (opObjEquiv.symm x))) =
        CatInfty.obj (PrL.inclusion.app _ x) := fun x =>
    congrArg (fun z => CatInfty.obj (PrL.inclusion.app _ z)) (hs x)
  refine ⟨Φ, he, hΦ, fun x y f => ?_⟩
  obtain ⟨a₀, a₁, hF⟩ := exists_functor_eq_mapOf (f.map PrL.inclusion)
    (t := PrL.inclusion.app _ (leftNerve.app _ (s.app _ f.edge)))
    (congrArg (fun z => PrL.inclusion.app _ z) (hs f.edge).symm)
  obtain ⟨b₁, b₀, hG⟩ := exists_functor_eq_mapOf (((opEdge f).map Φ).map PrR.inclusion)
    (t := PrR.inclusion.app _ (opObjEquiv (rightNerve.app _ (s.app _ f.edge)))) rfl
  rw [hF, hG, mapOf_left, mapOf_right]
  exact nonempty_adjunction_eqToHom a₀ a₁ b₀ b₁ (he x) (he y).symm
    (hAdj _ _ (edgePair (s.app _ f.edge)))

end InfinityCat
