import Canon.HigherFusion.Condensation.FreeCells
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherFusion.Condensation.DiscreteTargets
import Canon.Lemmas.HigherFusion.Condensation.ShapeNerve

/-!
# The space of coherent maps into discrete values

Let `F` be a diagram of simplicial sets and `V` a diagram of sets, viewed as a diagram of
discrete simplicial sets. The simplicial set of homotopy coherent natural transformations from
`F` to `V` is the set of strict ones, without higher simplices. In particular a diagram of sets
is isomorphic, level by level, to its maps out of the free cells.

## Main results

* `HigherFusion.bijective_coherentNat_of_natTrans`: a simplex of coherent transformations into a
  discrete diagram is the degeneracy of exactly one natural transformation.
* `HigherFusion.isIso_of_bijective_ofNatTrans`: a map from it to a set that is bijective on
  natural transformations is an isomorphism.
* `HigherFusion.Condensation.toMapsFromCells_evalAt`: the map classified by a simplex has that
  simplex as value at the generator.
* `HigherFusion.Condensation.isIso_toMapsFromCells_discrete`: a diagram of sets is isomorphic
  to its maps out of the free cells, and so is a simplicial set seen as a discrete space.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherFusion

variable {D : Type} [SmallCategory D] {F : D ⥤ SSet.{u}} {V : D ⥤ Type u}

/-- Two simplices of coherent transformations into a discrete diagram are equal if they have the
same values at the vertices of the source. -/
theorem coherentNat_ext_of_evalAt {L : SimplexCategoryᵒᵖ}
    {φ ψ : (coherentNat F (V ⋙ discrete)).obj L}
    (h : ∀ (d : D) (x : F.obj d _⦋0⦌), (coherentNat.evalAt d x).app L φ =
      (coherentNat.evalAt d x).app L ψ) : φ = ψ :=
  Subtype.ext (coherentFamily_ext_of_evalAt φ.2 ψ.2 fun d x =>
    SSet.yonedaEquiv.injective (h d x))

/-- Every simplex of the space of coherent transformations into a discrete diagram is the
degeneracy of the point of exactly one natural transformation. -/
theorem bijective_coherentNat_of_natTrans (L : SimplexCategoryᵒᵖ) :
    Function.Bijective fun α : F ⟶ V ⋙ discrete =>
      (coherentNat F (V ⋙ discrete)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op
        (coherentNat.ofNatTrans α) := by
  constructor
  · intro α β h
    ext1
    funext d
    refine discrete_hom_ext fun x => ?_
    have h' := congrArg (fun t => (coherentNat.evalAt (G := V ⋙ discrete) d x).app L t) h
    erw [discrete_app_map (S := V.obj d), discrete_app_map (S := V.obj d),
      coherentNat.evalAt_ofNatTrans, coherentNat.evalAt_ofNatTrans] at h'
    exact h'
  · intro φ
    obtain ⟨α, hα⟩ := exists_natTrans_eq_of_discrete
      ((coherentNat F (V ⋙ discrete)).map (SimplexCategory.const ⦋0⦌ L.unop 0).op φ)
    refine ⟨α, coherentNat_ext_of_evalAt fun d x => ?_⟩
    let e : coherentNat F (V ⋙ discrete) ⟶ discrete.obj (V.obj d) := coherentNat.evalAt d x
    exact (discrete_app_map e (SimplexCategory.const L.unop ⦋0⦌ 0).op
        (coherentNat.ofNatTrans α)).trans ((congrArg (e.app (op ⦋0⦌)) hα).trans
      (discrete_app_map e (SimplexCategory.const ⦋0⦌ L.unop 0).op φ))

/-- A map from the space of coherent transformations into a discrete diagram to a set is an
isomorphism as soon as it is bijective on natural transformations. -/
theorem isIso_of_bijective_ofNatTrans {S : Type u}
    (f : coherentNat F (V ⋙ discrete) ⟶ discrete.obj S)
    (h : Function.Bijective fun α : F ⟶ V ⋙ discrete =>
      f.app (op ⦋0⦌) (coherentNat.ofNatTrans α)) : IsIso f := by
  have : ∀ L, IsIso (f.app L) := fun L => by
    rw [isIso_iff_bijective]
    refine ((bijective_coherentNat_of_natTrans L).of_comp_iff _).1 ?_
    refine (congrArg Function.Bijective (funext fun α => ?_)).mpr h
    exact discrete_app_map f _ _
  exact NatIso.isIso_of_isIso_app f

end HigherFusion

namespace HigherFusion.Condensation

variable {N : ℕ}

/-- The map classified by a simplex has that simplex as value at the generator. -/
theorem toMapsFromCells_evalAt (C : NUpleSimplicialSpace.{u} N)
    (K : (Fin N → SimplexCategory)ᵒᵖ) :
    (toMapsFromCells C).app K ≫ coherentNat.evalAt
      (F := (representableFunctor.{u} N).obj K.unop) K (representableGenerator K.unop) =
      𝟙 (C.obj K) := by
  ext L y
  change SSet.yonedaEquiv ((cellFamily (SSet.yonedaEquiv.symm y)).evalAt K _) = y
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  ext J l
  change (C.map ((𝟙 K.unop).op ≫ 𝟙 K)).app J ((SSet.yonedaEquiv.symm y).app J l) = _
  rw [op_id, Category.comp_id, CategoryTheory.Functor.map_id]
  rfl

/-- Evaluation at the generator identifies the coherent maps from a free cell into a diagram of
sets with the value of the diagram. -/
theorem isIso_evalAt_representableGenerator (V : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u)
    (K : (Fin N → SimplexCategory)ᵒᵖ) :
    IsIso (coherentNat.evalAt (F := (representableFunctor.{u} N).obj K.unop)
      (G := V ⋙ discrete) K (representableGenerator K.unop)) := by
  refine isIso_of_bijective_ofNatTrans (S := V.obj K) _ ⟨fun α β h => ?_, fun v => ?_⟩
  · have h' := (coherentNat.evalAt_ofNatTrans α _ _).symm.trans
      (h.trans (coherentNat.evalAt_ofNatTrans β _ _))
    exact (eq_desc_generatorValue (a := K.unop) α).trans
      ((congrArg representable.desc h').trans (eq_desc_generatorValue (a := K.unop) β).symm)
  · exact ⟨representable.desc (C := V ⋙ discrete) v,
      (coherentNat.evalAt_ofNatTrans _ _ _).trans
        (generatorValue_desc (a := K.unop) (D := V ⋙ discrete) v)⟩

/-- A diagram of sets, seen as a discrete space, is isomorphic to its maps out of the free
cells. -/
theorem isIso_toMapsFromCells_discrete (V : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u) :
    IsIso (toMapsFromCells (V ⋙ discrete : NUpleSimplicialSpace.{u} N)) := by
  have : ∀ K, IsIso ((toMapsFromCells (V ⋙ discrete : NUpleSimplicialSpace.{u} N)).app K) :=
    fun K => by
      have hi := isIso_evalAt_representableGenerator V K
      have hid : IsIso ((toMapsFromCells (V ⋙ discrete : NUpleSimplicialSpace.{u} N)).app K ≫
          coherentNat.evalAt (F := (representableFunctor.{u} N).obj K.unop)
            (G := V ⋙ discrete) K (representableGenerator K.unop)) := by
        rw [toMapsFromCells_evalAt]
        infer_instance
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hi hid
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ this

/-- The discrete space of a simplicial set, for instance of the nerve of a category, is
isomorphic to its maps out of the free cells. -/
theorem isIso_toMapsFromCells_discreteSpace (S : SSet.{u}) :
    IsIso (toMapsFromCells (discreteSpace.obj S)) :=
  isIso_toMapsFromCells_discrete
    ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ S)

end HigherFusion.Condensation
