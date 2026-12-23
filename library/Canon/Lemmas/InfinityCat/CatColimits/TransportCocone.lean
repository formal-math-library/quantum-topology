import Canon.Lemmas.InfinityCat.CatColimits.CoconeFamily
import Canon.Lemmas.InfinityCat.CatColimits.CoconeGlue
import Canon.Lemmas.InfinityCat.CatColimits.TransportFamily

/-!
# From maps out of elements to cocones

A simplex of maps out of the elements of a diagram that invert the transport edges is one map out
of the elements of the diagram on the product of its shape with the simplex.  The strict cocone of
this map, glued to the constant diagram at the target, is a cylinder, which is a simplex of
cocones.  This is natural in the simplex and in the shape.

## Main definitions and results

* `InfinityCat.liftedCylinder`: a cylinder in two universes.
* `InfinityCat.transportCylinder`: the cylinder of a simplex of maps out of elements.
* `InfinityCat.toCocones p T`: the natural map from maps out of elements to cocones.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

/-- The cylinder on a product with a simplex, in two universes. -/
noncomputable def liftedCylinder (X : SSet.{w}) (m : SimplexCategory) :
    (SSet.uliftFunctor.{w + 1, w}.obj X ⊗ SSet.stdSimplex.{w + 1}.obj m) ⊗ Δ[1] ≅
      SSet.uliftFunctor.{w + 1, w}.obj ((X ⊗ SSet.stdSimplex.{w}.obj m) ⊗ Δ[1]) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun z => ⟨((z.1.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1.2)),
        stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))⟩
      invFun := fun z => ((⟨z.down.1.1⟩, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.down.1.2)),
        stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.down.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => rfl

/-- The cylinders are natural in the shape and in the simplex. -/
theorem liftedCylinder_natural {X X' : SSet.{w}} (g : X ⟶ X') {m m' : SimplexCategory}
    (θ : m ⟶ m') :
    (SSet.uliftFunctor.{w + 1, w}.map g ⊗ₘ SSet.stdSimplex.map θ) ▷ (Δ[1] : SSet.{w + 1}) ≫
        (liftedCylinder X' m').hom =
      (liftedCylinder X m).hom ≫
        SSet.uliftFunctor.{w + 1, w}.map ((g ⊗ₘ SSet.stdSimplex.map θ) ▷ Δ[1]) :=
  rfl

variable {K : SSet.{w}} (p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}) (T : CatObj.{w})
  {C D : Over K} {m m' : SimplexCategory}

/-- The product of a shape with a simplex, over the base. -/
noncomputable abbrev prodOver (C : Over K) (m : SimplexCategory) : Over K :=
  Over.mk (fst C.left (SSet.stdSimplex.{w}.obj m) ≫ C.hom)

/-- The map out of the elements over a product with a simplex given by a simplex of maps. -/
noncomputable def flatMap (f : (transportMaps p T C : SSet.{w}).obj (op m)) :
    overElements p (prodOver C m) ⟶ T.carrier where
  app d := ↾fun c => transportValue f (stdSimplex.objEquiv c.1.2).op
    ((elementsRebase CatObj.forget p (fst C.left _) rfl).app d c)
  naturality d d' φ := ConcreteCategory.hom_ext _ _ fun c => by
    refine Eq.trans ?_ (transportValue_map p T f (stdSimplex.objEquiv c.1.2).op φ _)
    exact congrArg (transportValue f _)
      (NatTrans.naturality_apply (elementsRebase CatObj.forget p (fst C.left _) rfl) φ c)

/-- The map over a product with a simplex inverts the transport edges. -/
theorem invertsTransport_flatMap (f : (transportMaps p T C : SSet.{w}).obj (op m)) :
    InvertsTransport (overDiagram p (prodOver C m)) (flatMap p T f) :=
  fun c hc => isInvertibleEdge_app_of_mem_invertingMaps f.2 _ _
    ((isTransportEdge_elementsRebase CatObj.forget p _ rfl c).2 hc)

variable (g : C ⟶ D) (θ : m ⟶ m')

/-- The product of a map over the base with a map of simplices. -/
noncomputable abbrev prodMap : (prodOver C m).left ⟶ (prodOver D m').left :=
  g.left ⊗ₘ SSet.stdSimplex.map θ

theorem prodMap_over : prodMap g θ ≫ (prodOver D m').hom = (prodOver C m).hom :=
  (tensorHom_fst_assoc _ _ _).trans (congrArg (fst C.left _ ≫ ·) (Over.w g))

/-- The map of a restricted simplex is the restricted map. -/
theorem flatMap_restrict (f : (transportMaps p T D : SSet.{w}).obj (op m')) :
    elementsRebase CatObj.forget p (prodMap g θ) (prodMap_over g θ) ≫ flatMap p T f =
      flatMap p T ((transportRestrict p T g).app _
        ((transportMaps p T D : SSet.{w}).map θ.op f)) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun c => ?_)
  refine Eq.trans ?_ (transportValue_restrict p T g _ _ _).symm
  refine congrArg (transportValue f _) (elementsPull_ext CatObj.forget p _ rfl ?_)
  exact ((elementsPull_elementsRebase CatObj.forget p (fst D.left _) rfl _).trans
    (elementsPull_elementsRebase CatObj.forget p (prodMap g θ) (prodMap_over g θ) c)).trans
    ((elementsPull_elementsRebase CatObj.forget p g.left (Over.w g) _).trans
      (elementsPull_elementsRebase CatObj.forget p (fst C.left _) rfl c)).symm

/-- The second projection of a cylinder. -/
noncomputable abbrev cylinderTime (C : Over K) (m : SimplexCategory) :
    (prodOver C m).left ⊗ Δ[1] ⟶ Δ[1] :=
  snd _ _

/-- The constant diagram at the target is based at it. -/
theorem isBasedAt_const (C : Over K) (m : SimplexCategory) :
    StrictCocone.IsBasedAt
      (SSet.const (CoherentNerve.vertexOf (C := CatObj.{w}) T) :
        SSet.uliftFunctor.{w + 1, w}.obj ((prodOver C m).left ⊗ Δ[1]) ⟶ CatInfty.{w})
      (cylinderTime C m) T :=
  fun _ _ _ => rfl

/-- The strict cocone of a simplex of maps out of elements, on the cylinder. -/
noncomputable def cylinderCocone (f : (transportMaps p T C : SSet.{w}).obj (op m)) :
    StrictCocone (SSet.uliftFunctor.{w + 1, w}.map (fst (prodOver C m).left Δ[1]) ≫
      overDiagram p (prodOver C m)) T :=
  (coconeOfMap (overDiagram p (prodOver C m)) (flatMap p T f)
    (invertsTransport_flatMap p T f)).comap (fst _ _)

/-- The diagram on the cylinder glued from a simplex of maps out of elements. -/
noncomputable def glueTransport (f : (transportMaps p T C : SSet.{w}).obj (op m)) :
    SSet.uliftFunctor.{w + 1, w}.obj ((prodOver C m).left ⊗ Δ[1]) ⟶ CatInfty.{w} :=
  (cylinderCocone p T f).glue (isBasedAt_const T C m)

/-- The elements of a cocone over equal simplices are equal. -/
theorem coconeElement_congr {e d : SimplexCategoryᵒᵖ} {σ σ' : K.obj e} (h : σ = σ')
    (j : ULift.{w} (Fin (e.unop.len + 1)))
    (s : (Chains (↑j : WithTop (ULift.{w} (Fin (e.unop.len + 1)))) ⊤).obj d)
    (x : (CatObj.forget.obj ((coconeValue p σ).obj ⟨j⟩)).obj d)
    (x' : (CatObj.forget.obj ((coconeValue p σ').obj ⟨j⟩)).obj d) (hx : HEq x x') :
    coconeElement CatObj.forget p σ j s x = coconeElement CatObj.forget p σ' j s x' := by
  subst h
  rw [eq_of_heq hx]

/-- Simplices of cocones that take equal values at elements are equal. -/
theorem cocone_act_congr {L : SSet.{w}} {q : SSet.uliftFunctor.{w + 1, w}.obj L ⟶ CatInfty.{w}}
    {U U' : StrictCocone q T}
    (h : ∀ (e : SimplexCategoryᵒᵖ) (σ : L.obj e) (j : ULift.{w} (Fin (e.unop.len + 1)))
      (d : SimplexCategoryᵒᵖ)
      (s : (Chains (↑j : WithTop (ULift.{w} (Fin (e.unop.len + 1)))) ⊤).obj d),
      (U.app σ j s).1 = (U'.app σ j s).1) : U = U' := by
  refine StrictCocone.ext ?_
  funext e σ j d s
  exact Subtype.ext (h e σ j d s)

/-- Restriction of the strict cocone of a simplex of maps. -/
theorem cylinderCocone_restrict (f : (transportMaps p T D : SSet.{w}).obj (op m'))
    {e : SimplexCategoryᵒᵖ} (σ : ((prodOver C m).left ⊗ Δ[1]).obj e)
    (j : ULift.{w} (Fin (e.unop.len + 1))) {d : SimplexCategoryᵒᵖ}
    (s : (Chains (↑j : WithTop (ULift.{w} (Fin (e.unop.len + 1)))) ⊤).obj d) :
    (⟨_, (cylinderCocone p T f).app ((prodMap g θ ▷ Δ[1]).app e σ) j s⟩ :
        Σ A : CatObj.{w}, (sHom A T).obj d) =
      ⟨_, (cylinderCocone p T ((transportRestrict p T g).app _
        ((transportMaps p T D : SSet.{w}).map θ.op f))).app σ j s⟩ := by
  refine coconeFunctors_sigma_congr
    (congrArg (fun z => ((coconeValue p z).obj ⟨j⟩))
      (congrArg (fun φ : (prodOver C m).left ⟶ K => φ.app e σ.1) (prodMap_over g θ)))
    fun d' φ x x' hx => ?_
  change (flatMap p T f).app d' (coconeElement CatObj.forget (overDiagram p (prodOver D m'))
      ((prodMap g θ).app e σ.1) j ((Chains _ _).map φ s) x) =
    (flatMap p T ((transportRestrict p T g).app _
        ((transportMaps p T D : SSet.{w}).map θ.op f))).app d'
      (coconeElement CatObj.forget (overDiagram p (prodOver C m))
      σ.1 j ((Chains _ _).map φ s) x')
  rw [← flatMap_restrict p T g θ f]
  refine congrArg ((flatMap p T f).app d') (elementsPull_ext CatObj.forget p _ ?_ ?_)
  · exact (NatTrans.naturality_apply (prodMap g θ) (lastOperator _) σ.1).symm
  · refine (elementsPull_coconeElement CatObj.forget _ p _ j _ x).trans (Eq.trans ?_
      ((elementsPull_elementsRebase CatObj.forget p _ (prodMap_over g θ) _).trans
        (elementsPull_coconeElement CatObj.forget _ p _ j _ x')).symm)
    exact coconeElement_congr p
      (congrArg (fun φ : (prodOver C m).left ⟶ K => φ.app e σ.1) (prodMap_over g θ)) j _ x x'
      (Sigma.mk.inj_iff.1 hx).2

/-- Strict cocones with equal values glue to equal diagrams. -/
theorem glue_congr {L : SSet.{w}} {q q' : SSet.uliftFunctor.{w + 1, w}.obj L ⟶ CatInfty.{w}}
    (hq : q = q') {h h' : SSet.uliftFunctor.{w + 1, w}.obj L ⟶ CatInfty.{w}} (hh : h = h')
    {τ τ' : L ⟶ Δ[1]} (hτ : τ = τ') {U : StrictCocone q T} {U' : StrictCocone q' T}
    {H : StrictCocone.IsBasedAt h τ T} {H' : StrictCocone.IsBasedAt h' τ' T}
    (hU : ∀ (e : SimplexCategoryᵒᵖ) (σ : L.obj e) (j : ULift.{w} (Fin (e.unop.len + 1)))
      (d : SimplexCategoryᵒᵖ)
      (s : (Chains (↑j : WithTop (ULift.{w} (Fin (e.unop.len + 1)))) ⊤).obj d),
      (⟨_, U.app σ j s⟩ : Σ A : CatObj.{w}, (sHom A T).obj d) = ⟨_, U'.app σ j s⟩) :
    U.glue H = U'.glue H' := by
  subst hq hh hτ
  obtain rfl : U = U' := cocone_act_congr T fun e σ j d s =>
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 (hU e σ j d s)).2)
  rfl

/-- The diagram on a cylinder over the source is the restricted one. -/
theorem shape_restrict :
    SSet.uliftFunctor.{w + 1, w}.map (prodMap g θ ▷ Δ[1]) ≫
        SSet.uliftFunctor.{w + 1, w}.map (fst (prodOver D m').left Δ[1]) ≫
          overDiagram p (prodOver D m') =
      SSet.uliftFunctor.{w + 1, w}.map (fst (prodOver C m).left Δ[1]) ≫
        overDiagram p (prodOver C m) := by
  rw [← Functor.map_comp_assoc, whiskerRight_fst, Functor.map_comp_assoc]
  exact congrArg (_ ≫ ·) (overDiagram_comp p
    (Over.homMk (prodMap g θ) (prodMap_over g θ) : prodOver C m ⟶ prodOver D m'))

/-- The glued diagram of a restricted simplex is the restricted diagram. -/
theorem glueTransport_restrict (f : (transportMaps p T D : SSet.{w}).obj (op m')) :
    SSet.uliftFunctor.{w + 1, w}.map (prodMap g θ ▷ Δ[1]) ≫ glueTransport p T f =
      glueTransport p T ((transportRestrict p T g).app _
        ((transportMaps p T D : SSet.{w}).map θ.op f)) :=
  ((cylinderCocone p T f).comp_glue (isBasedAt_const T D m') (prodMap g θ ▷ Δ[1])).trans
    (glue_congr T (shape_restrict p g θ) rfl (whiskerRight_snd _ _)
      fun _ σ j _ s => cylinderCocone_restrict p T g θ f σ j s)

/-- The cylinder of a simplex of maps out of elements. -/
noncomputable def transportCylinder (f : (transportMaps p T C : SSet.{w}).obj (op m)) :
    (SSet.uliftFunctor.{w + 1, w}.obj C.left ⊗ SSet.stdSimplex.{w + 1}.obj m) ⊗ Δ[1] ⟶
      CatInfty.{w} :=
  (liftedCylinder C.left m).hom ≫ glueTransport p T f

/-- A simplex at time `i` lies over `i`. -/
theorem thr_of_const {L : SSet.{w}} {d : SimplexCategoryᵒᵖ} (z : L.obj d) (i : Fin 2)
    (k : ULift.{w} (Fin (d.unop.len + 1))) :
    thr.{w, w} (snd L (Δ[1] : SSet.{w}))
      ((z, SSet.stdSimplex.const 1 i d) : (L ⊗ (Δ[1] : SSet.{w})).obj d) k = i :=
  rfl

theorem ι₀_transportCylinder (f : (transportMaps p T C : SSet.{w}).obj (op m)) :
    ι₀ ≫ transportCylinder p T f = fst _ _ ≫ overDiagram p C := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact StrictCocone.glue_app_of_zero (cylinderCocone p T f) (isBasedAt_const T C m) _
    (thr_of_const (L := C.left ⊗ SSet.stdSimplex.{w}.obj m)
      (z.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2)) 0)

theorem ι₁_transportCylinder (f : (transportMaps p T C : SSet.{w}).obj (op m)) :
    ι₁ ≫ transportCylinder p T f =
      snd _ _ ≫ stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.{w + 1}.obj m) ≫ apexMap T := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact StrictCocone.glue_app_of_one (cylinderCocone p T f) (isBasedAt_const T C m) _
    (thr_of_const (L := C.left ⊗ SSet.stdSimplex.{w}.obj m)
      (z.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2)) 1)

theorem transportCylinder_restrict (f : (transportMaps p T D : SSet.{w}).obj (op m')) :
    (SSet.uliftFunctor.{w + 1, w}.map g.left ⊗ₘ SSet.stdSimplex.map θ) ▷ Δ[1] ≫
        transportCylinder p T f =
      transportCylinder p T ((transportRestrict p T g).app _
        ((transportMaps p T D : SSet.{w}).map θ.op f)) := by
  rw [transportCylinder, transportCylinder, ← glueTransport_restrict p T g θ f,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ glueTransport p T f) (liftedCylinder_natural g.left θ)

/-- The simplex of cocones of a simplex of maps out of elements. -/
noncomputable def transportHom (f : (transportMaps p T C : SSet.{w}).obj (op m)) :
    SSet.stdSimplex.{w + 1}.obj m ⟶ sliceOver (apexMap T) (overDiagram p C) :=
  sliceOver.hom (transportCylinder p T f) _ (ι₀_transportCylinder p T f)
    (ι₁_transportCylinder p T f)

/-- Restriction along a map of simplices, of a simplex of cocones of a simplex of maps. -/
theorem map_comp_transportHom (f : (transportMaps p T C : SSet.{w}).obj (op m')) :
    SSet.stdSimplex.map θ ≫ transportHom p T f =
      transportHom p T ((transportMaps p T C : SSet.{w}).map θ.op f) := by
  refine (sliceOver.comp_hom _ _ _ _ _).trans (coconeFamily_hom_congr ?_)
  have h := transportCylinder_restrict p T (𝟙 C) θ f
  rw [transportRestrict_id] at h
  rw [Over.id_left, CategoryTheory.Functor.map_id, id_tensorHom] at h
  exact h

/-- Restriction along a map over the base, of a simplex of cocones of a simplex of maps. -/
theorem transportHom_comp_restrict (f : (transportMaps p T D : SSet.{w}).obj (op m)) :
    transportHom p T f ≫ coconeRestrict p T g =
      transportHom p T ((transportRestrict p T g).app _ f) := by
  refine cylinder_restrict.2 ?_
  have h := transportCylinder_restrict p T g (𝟙 m) f
  have hid : SSet.stdSimplex.{w + 1}.map (𝟙 m) = 𝟙 _ := SSet.stdSimplex.map_id m
  rw [op_id, Functor.map_id_apply, hid, tensorHom_id] at h
  exact h

/-- The simplex of cocones as an element. -/
noncomputable def transportSimplex {d : SimplexCategoryᵒᵖ}
    (f : (transportMaps p T C : SSet.{w}).obj d) :
    (sliceOver (apexMap T) (overDiagram p C)).obj d :=
  SSet.yonedaEquiv (transportHom p T (m := d.unop) f)

theorem map_transportSimplex {d d' : SimplexCategoryᵒᵖ} (φ : d ⟶ d')
    (f : (transportMaps p T C : SSet.{w}).obj d) :
    (sliceOver (apexMap T) (overDiagram p C)).map φ (transportSimplex p T f) =
      transportSimplex p T ((transportMaps p T C : SSet.{w}).map φ f) := by
  exact (SSet.yonedaEquiv_naturality φ.unop (transportHom p T (m := d.unop) f)).trans
    (congrArg SSet.yonedaEquiv (map_comp_transportHom p T φ.unop f))

theorem app_transportSimplex {d : SimplexCategoryᵒᵖ}
    (f : (transportMaps p T D : SSet.{w}).obj d) :
    (coconeRestrict p T g).app d (transportSimplex p T f) =
      transportSimplex p T ((transportRestrict p T g).app d f) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (transportHom_comp_restrict p T g (m := d.unop) f))

variable (C) in
/-- The map from maps out of elements to cocones, on a shape. -/
noncomputable def toCoconesApp :
    SSet.uliftFunctor.{w + 1, w}.obj (transportMaps p T C : SSet.{w}) ⟶
      sliceOver (apexMap T) (overDiagram p C) where
  app _ := ↾fun f => transportSimplex p T f.down
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun f =>
    (map_transportSimplex p T φ f.down).symm

/-- The natural map from maps out of elements that invert transport to cocones. -/
noncomputable def toCocones :
    transportFamily p T ⋙ SSet.uliftFunctor.{w + 1, w} ⟶ coconeFamily p T where
  app C := toCoconesApp p T C.unop
  naturality _ _ g := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f =>
    (app_transportSimplex p T g.unop f.down).symm)

end InfinityCat
