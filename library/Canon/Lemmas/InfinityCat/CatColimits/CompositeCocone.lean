import Canon.Lemmas.InfinityCat.CatColimits.MapCocone
import Canon.Lemmas.InfinityCat.CatColimits.TransportCocone

/-!
# Composing a cocone with maps out of its apex

A map out of the elements of a diagram into `L` that inverts the transport edges turns simplices
of the slice under `L` into simplices of the slice under the diagram, over the same simplices
of `CatInfty`: its strict cocone is glued to the cylinder of the simplex.

## Main definitions and results

* `InfinityCat.compositeCylinder`: the cylinder of a composite.
* `InfinityCat.compositeSlice`: the map of slices, with `InfinityCat.compositeSlice_forget` and
  `InfinityCat.compositeSlice_app_coconeVertex`.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

variable {K : SSet.{w}} {p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}} {C : Over K}
  {L : CatObj.{w}} (i : overElements p C ⟶ L.carrier)
  (hi : InvertsTransport (overDiagram p C) i) {m m' : SimplexCategory}

/-- The cylinder of a simplex under `L`, pulled back to a cylinder on the shape. -/
noncomputable def pulledCylinder (X : SSet.{w})
    (G : ((Δ[0] : SSet.{w + 1}) ⊗ SSet.stdSimplex.obj m) ⊗ Δ[1] ⟶ CatInfty.{w}) :
    SSet.uliftFunctor.{w + 1, w}.obj ((X ⊗ SSet.stdSimplex.obj m) ⊗ Δ[1]) ⟶ CatInfty.{w} :=
  (liftedCylinder X m).inv ≫ (stdSimplex.isTerminalObj₀.from _ ▷ _) ▷ Δ[1] ≫ G

/-- The pulled back cylinder of a simplex under `L` is based at `L`. -/
theorem isBasedAt_pulledCylinder (X : SSet.{w})
    {G : ((Δ[0] : SSet.{w + 1}) ⊗ SSet.stdSimplex.obj m) ⊗ Δ[1] ⟶ CatInfty.{w}}
    (h₀ : ι₀ ≫ G = fst _ _ ≫ apexMap L) :
    StrictCocone.IsBasedAt (pulledCylinder X G) (snd (X ⊗ SSet.stdSimplex.obj m) Δ[1]) L := by
  rintro d ⟨z, t⟩ ht
  obtain rfl : t = SSet.stdSimplex.const 1 0 d :=
    stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun k => ht ⟨k⟩)))
  let a : ((Δ[0] : SSet.{w + 1}) ⊗ SSet.stdSimplex.obj m).obj d :=
    ((stdSimplex.isTerminalObj₀.from (SSet.uliftFunctor.{w + 1, w}.obj X)).app d ⟨z.1⟩,
      stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) a

/-- The image of a point of a cylinder end in the cylinder end over a point. -/
noncomputable abbrev apexPoint (X : SSet.{w}) (d : SimplexCategoryᵒᵖ)
    (z : (SSet.uliftFunctor.{w + 1, w}.obj X ⊗ SSet.stdSimplex.{w + 1}.obj m).obj d) :
    ((Δ[0] : SSet.{w + 1}) ⊗ SSet.stdSimplex.{w + 1}.obj m).obj d :=
  ((stdSimplex.isTerminalObj₀.from _).app d z.1, z.2)

/-- The strict cocone of the map, on a cylinder over the shape. -/
noncomputable def compositeCocone (m : SimplexCategory) :
    StrictCocone
      (SSet.uliftFunctor.{w + 1, w}.map
        (fst (C.left ⊗ SSet.stdSimplex.{w}.obj m) (Δ[1] : SSet.{w}) ≫ fst C.left _) ≫
          overDiagram p C) L :=
  (coconeOfMap (overDiagram p C) i hi).comap _

variable (G : ((Δ[0] : SSet.{w + 1}) ⊗ SSet.stdSimplex.obj m) ⊗ Δ[1] ⟶ CatInfty.{w})
  (h₀ : ι₀ ≫ G = fst _ _ ≫ apexMap L)

/-- The cylinder of the composite of the cocone of the map with a simplex under `L`. -/
noncomputable def compositeCylinder :
    (SSet.uliftFunctor.{w + 1, w}.obj C.left ⊗ SSet.stdSimplex.{w + 1}.obj m) ⊗ Δ[1] ⟶
      CatInfty.{w} :=
  (liftedCylinder C.left m).hom ≫
    (compositeCocone i hi m).glue (isBasedAt_pulledCylinder C.left h₀)

theorem ι₀_compositeCylinder :
    ι₀ ≫ compositeCylinder i hi G h₀ = fst _ _ ≫ overDiagram p C :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    StrictCocone.glue_app_of_zero (compositeCocone i hi m) (isBasedAt_pulledCylinder C.left h₀) _
      (thr_of_const (L := C.left ⊗ SSet.stdSimplex.{w}.obj m)
        (z.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2)) 0)

theorem ι₁_compositeCylinder {v : SSet.stdSimplex.{w + 1}.obj m ⟶ CatInfty.{w}}
    (h₁ : ι₁ ≫ G = snd _ _ ≫ v) : ι₁ ≫ compositeCylinder i hi G h₀ = snd _ _ ≫ v :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
    (StrictCocone.glue_app_of_one (compositeCocone i hi m) (isBasedAt_pulledCylinder C.left h₀) _
      (thr_of_const (L := C.left ⊗ SSet.stdSimplex.{w}.obj m)
        (z.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2)) 1)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d)
        (apexPoint C.left d z))

/-- Composites commute with the simplicial operators. -/
theorem compositeCylinder_restrict (θ : m' ⟶ m)
    (h₀' : ι₀ ≫ ((Δ[0] : SSet.{w + 1}) ◁ SSet.stdSimplex.map θ) ▷ Δ[1] ≫ G =
      fst _ _ ≫ apexMap L) :
    (SSet.uliftFunctor.{w + 1, w}.obj C.left ◁ SSet.stdSimplex.map θ) ▷ Δ[1] ≫
        compositeCylinder i hi G h₀ =
      compositeCylinder i hi (((Δ[0] : SSet.{w + 1}) ◁ SSet.stdSimplex.map θ) ▷ Δ[1] ≫ G) h₀' := by
  refine (congrArg ((liftedCylinder C.left m').hom ≫ ·)
    ((compositeCocone i hi m).comp_glue (isBasedAt_pulledCylinder C.left h₀)
      ((C.left ◁ SSet.stdSimplex.map θ) ▷ Δ[1]))).trans ?_
  exact congrArg ((liftedCylinder C.left m').hom ≫ ·)
    (glue_congr L ((CategoryTheory.Functor.map_comp_assoc _ _ _ _).symm.trans (by
        rw [whiskerRight_fst_assoc, whiskerLeft_fst]; rfl))
      rfl (whiskerRight_snd _ _) fun _ _ _ _ _ => rfl)

/-- Composition with the cocone of the map, as a map of slices. -/
noncomputable def compositeSlice : altSlice (apexMap L) ⟶ altSlice (overDiagram p C) where
  app _ := ↾fun s => ⟨⟨compositeCylinder i hi s.1.1 s.2.1, s.1.2⟩,
    ι₀_compositeCylinder i hi s.1.1 s.2.1, ι₁_compositeCylinder i hi s.1.1 s.2.1 s.2.2⟩
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun s =>
    altSlice.obj_ext
      (compositeCylinder_restrict i hi s.1.1 s.2.1 φ.unop
        ((altSlice (apexMap L)).map φ s).2.1).symm rfl

/-- Composition keeps the simplices of `CatInfty`. -/
theorem compositeSlice_forget :
    compositeSlice i hi ≫ altSlice.forget (overDiagram p C) = altSlice.forget (apexMap L) :=
  rfl

/-- The composite with the identity of `L` is the cocone of the map. -/
theorem compositeSlice_app_coconeVertex :
    (compositeSlice i hi).app _ (altSlice.coconeVertexOf (p := apexMap L)
      (SSet.const (CoherentNerve.vertexOf (C := CatObj.{w}) L))
      (CoherentNerve.vertexOf (C := CatObj.{w}) L) (comp_const _ _) (comp_const _ _)) =
    altSlice.coconeVertexOf (mapCocone (overDiagram p C) i hi)
      (CoherentNerve.vertexOf (C := CatObj.{w}) L) (ι₀_mapCocone _ i hi) (ι₁_mapCocone _ i hi) := by
  refine altSlice.obj_ext ?_ rfl
  refine Eq.trans ?_ (congrArg ((liftedCylinder C.left ⦋0⦌).hom ≫ ·)
    (((coconeOfMap (overDiagram p C) i hi).comap (fst C.left Δ[1])).comp_glue
      (isBasedAt_constTime C.left L) (fst C.left (SSet.stdSimplex.{w}.obj ⦋0⦌) ▷ Δ[1]))).symm
  exact congrArg ((liftedCylinder C.left ⦋0⦌).hom ≫ ·)
    (glue_congr L (congrArg (fun f => SSet.uliftFunctor.{w + 1, w}.map f ≫ overDiagram p C)
      (whiskerRight_fst _ _).symm) rfl (whiskerRight_snd _ _).symm fun _ _ _ _ _ => rfl)

end InfinityCat
