import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.RaiseFullyFaithful
import Canon.Lemmas.InfinityCat.CatInftyTimes.Raise
import Canon.Lemmas.InfinityCat.PrLTensor.Proofs.PointArrow

/-!
# The point of the empty family of infinity-categories

A morphism from the empty family to a family of infinity-categories is an object of the product of
its members.  So the empty family has a universal arrow from the point to the products of the
members, and also to their opposites, for small families in the next universe.

## Main results

* `InfinityCat.CatFamily.isUniversalHom_toEmpty`
* `InfinityCat.CatInftyTimes.exists_isUniversalArrow_raise`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite SimplicialCategory CoherentNerve

noncomputable section

namespace InfinityCat

namespace CatFamily

/-- The family with no member. -/
def empty : CatFamily.{u} := ⟨0, Fin.elim0⟩

/-- The map to the product of the empty family. -/
def toEmpty (P : CatObj.{u}) : P ⟶ product.obj empty :=
  show P.carrier ⟶ piSSet empty.member from piSSetLift fun i : Fin 0 => i.elim0

/-- The morphisms from the empty family to a family are the points of its product. -/
theorem isUniversalHom_toEmpty {P : CatObj.{u}} [∀ c, Unique (P.carrier.obj c)] :
    IsUniversalHom product (toEmpty P) := fun Z d => by
  have (α : Fin empty.{u}.card → Option (Fin Z.card)) (j) (c : SimplexCategoryᵒᵖ) :
      Unique ((empty.{u}.inputs α j).obj c) :=
    ⟨⟨fun i => Fin.elim0 i.1⟩, fun _ => funext fun i => Fin.elim0 i.1⟩
  have key (s : (sHom empty Z).obj d) : pointValue (Z := P.carrier) (X := piSSet Z.member)
      (sComp (constSimplex (toEmpty P) d) ((product.map empty Z).app d s)).1 =
        fun j => pointValue (Z := empty.inputs s.1 j) (s.2 j).1 :=
    funext fun j => congrArg ((s.2 j).1.app d (𝟙 d)) (Subsingleton.elim _ _)
  refine ⟨fun s t h => ?_, fun w => ?_⟩
  · have h' := (key s).symm.trans ((congrArg (fun z => pointValue (Z := P.carrier)
      (X := piSSet Z.member) z.1) h).trans (key t))
    obtain ⟨α, s⟩ := s
    obtain ⟨β, t⟩ := t
    obtain rfl : α = β := funext fun i => Fin.elim0 i
    refine Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_))
    exact (pointSimplex_pointValue _).symm.trans
      ((congrArg pointSimplex (congrFun h' j)).trans (pointSimplex_pointValue _))
  · have hw (j : Fin Z.card) := ((coreMap (piSSetProj (X := Z.member) j)).app d
      ⟨_, pointValue_mem_core (Z := P.carrier) w.2⟩).2
    let s : (sHom empty Z).obj d := ⟨Fin.elim0, fun j => ⟨pointSimplex _,
      pointSimplex_mem_core (hw j)⟩⟩
    refine ⟨s, Subtype.ext ?_⟩
    exact (pointSimplex_pointValue (Z := P.carrier) (X := piSSet Z.member)
      _).symm.trans ((congrArg pointSimplex ((key s).trans
        (funext fun j => pointValue_pointSimplex _))).trans
          (pointSimplex_pointValue (Z := P.carrier) (X := piSSet Z.member) _))

end CatFamily

namespace CatInftyTimes

/-- The empty family has a universal arrow from the point to the products of the members. -/
theorem exists_isUniversalArrow_empty (c : CatInfty.{u} _⦋0⦌)
    [∀ n, Unique ((CatInfty.obj c).obj.obj n)] :
    ∃ e : Edge c (product.app _ (CoherentNerve.vertexOf CatFamily.empty)),
      IsUniversalArrow product e := by
  have : ∀ X Y : CatObj.{u}, KanComplex (sHom X Y) := Straightening.kanComplex_mappingSpace
  have hv {D : Type (u + 1)} [Category.{u} D] [SimplicialCategory D] (X : D) :
      objVertex X = CoherentNerve.vertexOf X := eq_vertexOf_obj (objVertex X)
  obtain ⟨P, rfl⟩ := exists_eq_vertexOf c
  have (n : SimplexCategoryᵒᵖ) : Unique (P.carrier.obj n) :=
    inferInstanceAs (Unique ((CatInfty.obj (CoherentNerve.vertexOf P)).obj.obj n))
  exact ⟨Edge.mk (nerveEdge (CatFamily.toEmpty P)).edge
    ((nerveEdge _).src_eq.trans (hv P)) ((nerveEdge _).tgt_eq.trans ((hv _).trans
      (eq_vertexOf_obj ((mapOfEnriched CatFamily.product.{u}).app _
        (CoherentNerve.vertexOf CatFamily.empty))).symm)),
    CatFamily.isUniversalHom_toEmpty.isUniversalArrow _ rfl⟩

/-- Over the pointed set with only the base point there is only the empty family. -/
theorem eq_vertexOf_empty {x : CatInftyTimes.{u} _⦋0⦌} (hx : proj.app _ x = NFin.pt 0) :
    x = CoherentNerve.vertexOf CatFamily.empty := by
  obtain ⟨⟨n, C⟩, rfl⟩ := exists_eq_vertexOf x
  have h : nerveEquiv.symm (FinPtd.of n) = NFin.pt 0 := (ComposableArrows.ext₀ rfl).trans hx
  obtain rfl : n = 0 := congrArg FinPtd.card (nerveEquiv.symm.injective h)
  exact congrArg _ (congrArg _ (Subsingleton.elim _ _))

/-- **The universal arrow from the point.**  The empty family of small infinity-categories has a
universal arrow from the point to the values of `T` at the products of the members, if `T` is an
equivalence that keeps the point. -/
theorem exists_isUniversalArrow_raise {T : CatInfty.{w + 1} ⟶ CatInfty.{w + 1}}
    (hT : IsEquivalence T) (c : CatInfty.{w + 1} _⦋0⦌) [∀ n, Unique ((CatInfty.obj c).obj.obj n)]
    {Z : SSet.{w + 1}} [∀ n, Unique (Z.obj n)] {k : (CatInfty.obj (T.app _ c)).obj ⟶ Z}
    (hk : IsEquivalence k) {D : SSet.uliftFunctor.{w + 2}.obj CatInftyTimes.{w} ⟶ CatInfty.{w + 1}}
    (hD : (raise.{w} ≫ product) ≫ T = D) {x : CatInftyTimes.{w} _⦋0⦌}
    (hx : proj.app _ x = NFin.pt 0) :
    ∃ η : Edge c (D.app _ ⟨x⟩), IsUniversalArrow D η := by
  subst hD
  have := Straightening.quasicategory_catInfty.{w + 1}
  have : Quasicategory CatInftyTimes.{w} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{w}))
  have : Quasicategory CatInftyTimes.{w + 1} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{w + 1}))
  obtain ⟨η, hη⟩ : ∃ η : Edge c (product.app _ (raise.{w}.app _ ⟨x⟩)),
      IsUniversalArrow product η := by
    have h : raise.{w}.app _ ⟨x⟩ = CoherentNerve.vertexOf CatFamily.empty :=
      eq_vertexOf_empty ((ConcreteCategory.congr_hom (NatTrans.congr_app raise_comp_proj _)
        ⟨x⟩).trans ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) hx).trans
          (ComposableArrows.ext₀ rfl)))
    rw [h]
    exact exists_isUniversalArrow_empty c
  let x' : (SSet.uliftFunctor.{w + 2}.obj CatInftyTimes.{w}) _⦋0⦌ := ⟨x⟩
  have h := (hη.precomp_of_isHomotopyEquivalence (d := x')
    (isFullyFaithful_iff.1 isFullyFaithful_raise.{w} x')).map_of_isEquivalence hT
  obtain ⟨f, hf⟩ := exists_isInvertibleEdge_of_isEquivalence_point c hk
  obtain ⟨η', hη'⟩ := TwoCells.exists_homMk_eq (E := CatInfty.{w + 1})
    (Truncated.HomotopyCategory.homMk f.toTruncated ≫
      Truncated.HomotopyCategory.homMk (η.map T).toTruncated)
  exact ⟨η', h.comp_left hf hη'.symm⟩

end CatInftyTimes

end InfinityCat

end
