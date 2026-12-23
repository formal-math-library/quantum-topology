import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization
import Canon.Lemmas.InfinityCat.CatColimits.InvertingMaps
import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Lemmas.InfinityCat.SectionsSmall.TotalSpace
import Canon.Lemmas.SimplicialPresheaf.Cotensor

/-!
# Infinity-categories are the localisation of quasicategories

The simplicial category of quasicategories has powers by simplices: the simplices with invertible
edges and their transformations.  So its coherent nerve, the infinity-category of
infinity-categories, is the localisation of the category of quasicategories at the equivalences
(Lurie, *Higher algebra*, 1.3.4.7).

## Main definitions and result

* `InfinityCat.CatObj.equivalences`: the equivalences of quasicategories.
* `InfinityCat.CatObj.powers`: the powers.
* `InfinityCat.CatObj.isLocalizationAt_ofNerve`: the localisation.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet CoherentNerve
open SSet.MappingSpace (flipEquiv)

noncomputable section

namespace InfinityCat.CatObj

/-- The equivalences of quasicategories. -/
def equivalences : MorphismProperty CatObj.{u} := fun X Y f =>
  IsEquivalence (X := X.carrier) (Y := Y.carrier) f

/-- The simplices of dimension `m` with invertible edges, with their transformations. -/
def invertibleSimplices (C : SSet.{u}) (m : SimplexCategory) :
    ((ihom (SSet.stdSimplex.{u}.obj m)).obj C).Subcomplex :=
  fullSubcomplex _ (invertingVertices (fun _ => True) C)

section Core

variable {C X : SSet.{u}} {m : SimplexCategory}

/-- The value of an edge of a simplex of maps at an object. -/
theorem evalAt_map_flipEquiv (f : X ⟶ (ihom (SSet.stdSimplex.{u}.obj m)).obj C) (e : ⦋1⦌ ⟶ m)
    (y : X _⦋0⦌) :
    (SSet.evalAt C y).app (op ⦋1⦌)
        (((ihom X).obj C).map e.op (SSet.yonedaEquiv (flipEquiv _ C X f))) =
      (f.app (op ⦋0⦌) y).app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (SSet.stdSimplex.objEquiv.symm e) := by
  have h := congrArg (fun g : ((ihom (SSet.stdSimplex.{u}.obj m)).obj C).obj (op ⦋1⦌) =>
    g.app (op ⦋1⦌) (𝟙 _) (SSet.stdSimplex.objEquiv.symm e))
      (NatTrans.naturality_apply f (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)
  have hk : (SSet.stdSimplex.{u}.obj m).map (e.op ≫ 𝟙 _) (SSet.stdSimplex.objEquiv.symm (𝟙 m)) =
      SSet.stdSimplex.objEquiv.symm e :=
    SSet.stdSimplex.objEquiv.injective ((Category.comp_id (𝟙 _ ≫ e)).trans (Category.id_comp e))
  exact (congrArg ((f.app (op ⦋1⦌) (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)).app
    (op ⦋1⦌) (𝟙 _)) hk).trans (h.trans (congrArg (fun θ => (f.app (op ⦋0⦌) y).app _ θ
      (SSet.stdSimplex.objEquiv.symm e)) (Category.comp_id (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)))

/-- A simplex of maps lies in the core exactly when its values have invertible edges. -/
theorem mem_core_flipEquiv_iff [Quasicategory C]
    (f : X ⟶ (ihom (SSet.stdSimplex.{u}.obj m)).obj C) :
    SSet.yonedaEquiv (flipEquiv _ C X f) ∈ (core ((ihom X).obj C)).obj (op m) ↔
      SSet.Subcomplex.range f ≤ invertibleSimplices C m := by
  refine ⟨fun h => range_le_fullSubcomplex f fun y c _ => ?_, fun h e => ?_⟩
  · obtain ⟨e, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective c
    rw [← evalAt_map_flipEquiv]
    exact LocalizationExistence.isInvertibleEdge_app _ ((isInvertibleEdge_iff_edge _).1 (h e))
  · refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components _ fun y => ?_)
    refine (congrArg C.IsInvertibleEdge (evalAt_map_flipEquiv f e y)).mpr ?_
    exact (vertex_mem_fullSubcomplex_iff _).1 (h _ ⟨y, rfl⟩) _ trivial

end Core

variable (X Y : CatObj.{u}) (m : SimplexCategory)

/-- The power of an infinity-category by a simplex. -/
def power : CatObj.{u} :=
  ⟨(invertibleSimplices X.carrier m : SSet.{u}), quasicategory_fullSubcomplex _⟩

/-- The evaluation of a power. -/
def powerEval : (sHom (power X m) X).obj (op m) :=
  ⟨SSet.yonedaEquiv (flipEquiv _ X.carrier (power X m).carrier (invertibleSimplices _ m).ι),
    (mem_core_flipEquiv_iff _).2 fun _ => by
      rintro _ ⟨x, rfl⟩
      exact x.2⟩

variable {X Y m}

/-- The simplex of a map into a power. -/
theorem sComp_powerEval (f : X ⟶ power Y m) :
    (show (mappingSpace X Y : SSet.{u}).obj (op m) from
      sComp (constSimplex f (op m)) (powerEval Y m)).1 =
      SSet.yonedaEquiv (flipEquiv _ Y.carrier X.carrier
        ((show X.carrier ⟶ (invertibleSimplices Y.carrier m : SSet.{u}) from f) ≫
          (invertibleSimplices _ m).ι)) :=
  rfl

/-- The powers of infinity-categories by the simplices. -/
def powers : Powers CatObj.{u} where
  pow := power
  ev := powerEval
  bijective X Y m := by
    let E := (flipEquiv (SSet.stdSimplex.{u}.obj m) Y.carrier X.carrier).trans SSet.yonedaEquiv
    refine ⟨fun f g h => ?_, fun s => ?_⟩
    · exact (cancel_mono (invertibleSimplices Y.carrier m).ι).1
        (E.injective (congrArg (fun s : (mappingSpace X Y : SSet.{u}).obj (op m) => s.1) h))
    · obtain ⟨φ, hφ⟩ := E.surjective (show (mappingSpace X Y : SSet.{u}).obj (op m) from s).1
      have h : SSet.Subcomplex.range φ ≤ invertibleSimplices Y.carrier m :=
        (mem_core_flipEquiv_iff φ).1 (hφ ▸ (show (mappingSpace X Y : SSet.{u}).obj _ from s).2)
      exact ⟨SSet.Subcomplex.lift φ h, Subtype.ext hφ⟩

section Projections

variable (C : SSet.{u}) (m : SimplexCategory)

/-- The contraction of the simplices with invertible edges to their last vertices. -/
def toLast : (invertibleSimplices C m : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (SSet.stdSimplex.obj m)).obj C :=
  MonoidalClosed.curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ toLastVertex m.len)
    (snd _ _ ≫ fst _ _ ≫ (invertibleSimplices C m).ι) ≫
      (ihom.ev (SSet.stdSimplex.{u}.obj m)).app C)

/-- The constant simplices. -/
def constantSimplices : C ⟶ (ihom (SSet.stdSimplex.obj m)).obj C :=
  MonoidalClosed.curry (snd _ _)

/-- The edges of constant simplices are degenerate. -/
theorem constantSimplices_le :
    SSet.Subcomplex.range (constantSimplices C m) ≤ invertibleSimplices C m :=
  range_le_fullSubcomplex _ fun y _ _ => ⟨(Edge.InvStruct.invStructId y).ofEq
    (congrArg (fun θ => C.map θ y)
      (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)))⟩

/-- A constant simplex has its value at every vertex. -/
theorem constantSimplices_evalAt (t : (SSet.stdSimplex.{u}.obj m) _⦋0⦌) :
    constantSimplices C m ≫ SSet.evalAt C t = 𝟙 C := by
  ext c x
  exact Functor.map_id_apply C _ x

/-- The contraction begins at the identity. -/
theorem ι₀_toLast : ι₀ ≫ toLast C m = (invertibleSimplices C m).ι := by
  have h (r : SSet.stdSimplex.{u}.obj m ⊗ Δ[1] ⟶ SSet.stdSimplex.obj m) (hr : ι₀ ≫ r = 𝟙 _) :
      SSet.stdSimplex.{u}.obj m ◁ ι₀ ≫ lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ r)
        (snd _ _ ≫ fst _ _ ≫ (invertibleSimplices C m).ι) =
      SSet.stdSimplex.{u}.obj m ◁ (invertibleSimplices C m).ι := by
    ext c z
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hr c) z.1
    · rfl
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans
    ((MonoidalClosed.curry_eq_iff _ _).2 (Eq.trans ?_ (MonoidalClosed.uncurry_eq _).symm))
  exact congrArg (· ≫ (ihom.ev (SSet.stdSimplex.{u}.obj m)).app C) (h _ (ι₀_toLastVertex m.len))

/-- The contraction ends at the constant simplices. -/
theorem ι₁_toLast : ι₁ ≫ toLast C m = ((invertibleSimplices C m).ι ≫
    SSet.evalAt C (stdSimplex.obj₀Equiv.symm (Fin.last m.len))) ≫ constantSimplices C m := by
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans
    (Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_left _ _))
  ext c z
  exact congrArg (fun x => ((ihom.ev _).app C).app c (x, (invertibleSimplices C m).ι.app c z.2))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_toLastVertex m.len) c) z.1)

/-- The contraction to the last vertices is invertible at every simplex. -/
theorem isInvertibleTransformation_toLast [Quasicategory C] :
    IsInvertibleTransformation (toLast C m) := fun p => by
  refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components _ fun k => ?_)
  let e : (SSet.stdSimplex.{u}.obj m) _⦋1⦌ := (toLastVertex m.len).app (op ⦋1⦌)
    ((SSet.const k).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
      SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have h := (vertex_mem_fullSubcomplex_iff _).1 p.2 e trivial
  have h' := evalAt_map_flipEquiv (invertibleSimplices C m).ι (SSet.stdSimplex.objEquiv e) p
  refine (congrArg C.IsInvertibleEdge ?_).mpr h
  rfl

variable [Quasicategory C]

/-- A simplex with invertible edges is determined by its last vertex. -/
theorem isEquivalence_lift_constantSimplices :
    IsEquivalence (SSet.Subcomplex.lift _ (constantSimplices_le C m)) := by
  refine ⟨inferInstance, quasicategory_fullSubcomplex _, (invertibleSimplices C m).ι ≫
    SSet.evalAt C (stdSimplex.obj₀Equiv.symm (Fin.last m.len)), ?_,
      (areNaturallyEquivalent_of_comp_ι ⟨toLast C m,
        (ι₀_toLast C m).trans (Category.id_comp _).symm, ?_,
          isInvertibleTransformation_toLast C m⟩).symm⟩
  · rw [SSet.Subcomplex.lift_ι_assoc, constantSimplices_evalAt]
    exact areNaturallyEquivalent_refl _
  · exact ι₁_toLast C m

/-- Every vertex of a simplex with invertible edges determines it. -/
theorem isEquivalence_evalAt (t : (SSet.stdSimplex.{u}.obj m) _⦋0⦌) :
    IsEquivalence ((invertibleSimplices C m).ι ≫ SSet.evalAt C t) := by
  refine (isEquivalence_lift_constantSimplices C m).of_comp_left ?_
  rw [SSet.Subcomplex.lift_ι_assoc, constantSimplices_evalAt]
  exact isEquivalence_of_isIso (𝟙 C)

end Projections

/-- The projections of the powers are equivalences. -/
theorem equivalences_proj (X : CatObj.{u}) (m : SimplexCategory) (t : Fin (m.len + 1)) :
    equivalences (powers.proj X m t) :=
  isEquivalence_evalAt X.carrier m (stdSimplex.obj₀Equiv.symm t)

/-- **Infinity-categories are the localisation of quasicategories** at the equivalences. -/
theorem isLocalizationAt_ofNerve :
    IsLocalizationAt (nerveEdges equivalences.{u}) (ofNerve CatObj.{u}) :=
  have : (SimplicialNerve CatObj.{u}).Quasicategory := Straightening.quasicategory_catInfty
  isLocalizationAt_ofNerve_of_powers powers equivalences equivalences_proj
    fun _ _ f hf => isInvertibleEdge_ofNerve f hf

end InfinityCat.CatObj

end
