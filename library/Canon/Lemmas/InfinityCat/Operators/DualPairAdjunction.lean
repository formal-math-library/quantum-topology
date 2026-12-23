import Canon.InfinityCat.ProjectionMap
import Canon.Lemmas.CategoryTheory.Monoidal.TensorTriangles
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor

/-!
# Tensoring with a dual pair is an adjunction of quasicategories

Let `a` and `b` be objects of the underlying infinity-category `U` of a symmetric monoidal
infinity-category whose classes are dual.  In the pointwise structure on functors `U ⟶ U` the
classes of `a ⊗ -` and `b ⊗ -` are the tensor products of the constants with the identity, and
restrictions along self-maps of `U` are monoidal and fix the constants.  So a unit and a counit are
given by natural homotopies, with invertible triangle composites, and `a ⊗ -` is left adjoint to
`b ⊗ -` as functors of quasicategories.

See more: Lurie, *Higher algebra*, Section 4.6.1.

## Main results

* `InfinityCat.Operators.exists_adjunction_of_exactPairing`: the adjunction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed (curry uncurry)

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K L M : SSet.{u}}

/-- Maps of total spaces with equal composites give equal composite functors. -/
theorem mapHomotopyCategory_congr_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) :
    Truncated.mapHomotopyCategory ((truncation 2).map f) ⋙
        Truncated.mapHomotopyCategory ((truncation 2).map g) =
      Truncated.mapHomotopyCategory ((truncation 2).map h) := by
  subst e
  exact Truncated.HomotopyCategory.functor_ext (fun _ => rfl)
    fun _ _ _ => (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- Constants restricted are constants. -/
theorem pointwiseConst_comp_pre (a : L ⟶ K) :
    (pointwiseConst C K).comp (pointwisePre C a) = pointwiseConst C L :=
  OperatorMap.ext' (mapHomotopyCategory_congr_comp (by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePreMap_fst C a)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pointwiseConstMap_fst C K)).trans ?_)).trans
          (pointwiseConstMap_fst C L).symm
      rw [MonoidalClosed.curry_pre_app, whiskerRight_snd]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePreMap_proj C a)).trans ?_)
      exact (pointwiseConstMap_proj C K).trans (pointwiseConstMap_proj C L).symm))

/-- Restriction along a composite is the composite of restrictions. -/
theorem pointwisePre_comp (b : M ⟶ L) (a : L ⟶ K) :
    (pointwisePre C a).comp (pointwisePre C b) = pointwisePre C (b ≫ a) :=
  OperatorMap.ext' (mapHomotopyCategory_congr_comp (by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePreMap_fst C b)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pointwisePreMap_fst C a)).trans ?_)).trans
          (pointwisePreMap_fst C (b ≫ a)).symm
      rw [Category.assoc, MonoidalClosed.pre_map, NatTrans.comp_app]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePreMap_proj C b)).trans ?_)
      exact (pointwisePreMap_proj C a).trans (pointwisePreMap_proj C (b ≫ a)).symm))

/-- Restriction along the identity is the identity. -/
theorem pointwisePre_id :
    pointwisePre C (𝟙 K) = OperatorMap.id (homotopyIndex (pointwise C K).proj) := by
  have e : pointwisePreMap C (𝟙 K) = 𝟙 _ := by
    apply pullback.hom_ext
    · refine (pointwisePreMap_fst C (𝟙 K)).trans ?_
      rw [MonoidalClosed.pre_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (pointwisePreMap_proj C (𝟙 K)).trans (Category.id_comp _).symm
  refine OperatorMap.ext' ?_
  change Truncated.mapHomotopyCategory ((truncation 2).map (pointwisePreMap C (𝟙 K))) = 𝟭 _
  rw [e]
  exact Truncated.HomotopyCategory.functor_ext (fun _ => rfl)
    fun _ _ _ => (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- The category of objects over `{*, 1}` of the pointwise structure on functors out of `K`. -/
abbrev DiagramColours (C : SymmetricMonoidalInfinityCategory.{u}) (K : SSet.{u}) :=
  Colours (isOperatorCategory_homotopyIndex (pointwise C K))

/-- Restriction on objects over `{*, 1}`. -/
noncomputable abbrev preFunctor (a : L ⟶ K) : DiagramColours C K ⥤ DiagramColours C L :=
  colourFunctor _ _ (pointwisePre C a)

/-- Constants on objects over `{*, 1}`. -/
noncomputable abbrev constFunctor (C : SymmetricMonoidalInfinityCategory.{u}) (K : SSet.{u}) :
    Colours (isOperatorCategory_homotopyIndex C) ⥤ DiagramColours C K :=
  colourFunctor _ _ (pointwiseConst C K)

/-- Restriction fixes constants, monoidally. -/
noncomputable def constPreIso (a : L ⟶ K) :
    constFunctor C K ⋙ preFunctor a ≅ constFunctor C L :=
  (colourFunctorComp _ _ _ (pointwiseConst C K) (pointwisePre C a)).symm ≪≫
    colourFunctorCongr _ _ (pointwiseConst_comp_pre a)

instance (a : L ⟶ K) : NatTrans.IsMonoidal (constPreIso (C := C) a).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    ((colourFunctorComp _ _ _ (pointwiseConst C K) (pointwisePre C a)).inv ≫
      (colourFunctorCongr _ _ (pointwiseConst_comp_pre a)).hom))

/-- The identification of constants is an equality of objects. -/
theorem constPreIso_app (a : L ⟶ K) (x : Colours (isOperatorCategory_homotopyIndex C)) :
    (constPreIso (C := C) a).hom.app x = eqToHom (congrArg
      (fun S : OperatorMap (homotopyIndex C.proj) (homotopyIndex (pointwise C L).proj) =>
        (colourFunctor (isOperatorCategory_homotopyIndex C)
          (isOperatorCategory_homotopyIndex (pointwise C L)) S).obj x)
      (pointwiseConst_comp_pre a)) := by
  refine (congrArg (_ ≫ ·) (colourFunctorCongr_app _ _ (pointwiseConst_comp_pre a) x)).trans ?_
  exact Category.id_comp _

/-- A morphism of maps is determined by the simplex of its edge. -/
theorem eq_diagramHom {x y : DiagramColours C K} {p q : K ⟶ (underlying C.proj : SSet.{u})}
    (h : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = q)
    (m : x ⟶ y) (hx : x = diagramColour p) (hy : y = diagramColour q)
    {a b : (pointwise C K).total _⦋0⦌} (E : Edge a b)
    (ha : x.1 = Truncated.HomotopyCategory.mk a) (hb : Truncated.HomotopyCategory.mk b = y.1)
    (hm : m.1 = eqToHom ha ≫ edgeClass _ E ≫ eqToHom hb)
    (hE : E.edge = (diagramEdge h h₀ h₁).edge) :
    m = eqToHom hx ≫ diagramHom h h₀ h₁ ≫ eqToHom hy.symm := by
  subst hx hy
  obtain rfl : a = diagram p :=
    E.src_eq.symm.trans ((congrArg _ hE).trans (diagramEdge h h₀ h₁).src_eq)
  obtain rfl : b = diagram q :=
    E.tgt_eq.symm.trans ((congrArg _ hE).trans (diagramEdge h h₀ h₁).tgt_eq)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Subtype.ext (hm.trans ((congrArg (eqToHom _ ≫ ·) (Category.comp_id _)).trans
    ((Category.id_comp _).trans (congrArg (edgeClass _) (Edge.ext hE)))))

/-- Restriction of the morphism of a homotopy. -/
theorem preFunctor_map_diagramHom (a : L ⟶ K) {p q : K ⟶ (underlying C.proj : SSet.{u})}
    (h : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = q)
    {p' q' : L ⟶ (underlying C.proj : SSet.{u})} (e₀ : ι₀ ≫ (a ▷ Δ[1]) ≫ h = p')
    (e₁ : ι₁ ≫ (a ▷ Δ[1]) ≫ h = q') (hx : (preFunctor a).obj (diagramColour p) = diagramColour p')
    (hy : (preFunctor a).obj (diagramColour q) = diagramColour q') :
    (preFunctor a).map (diagramHom h h₀ h₁) =
      eqToHom hx ≫ diagramHom ((a ▷ Δ[1]) ≫ h) e₀ e₁ ≫ eqToHom hy.symm := by
  refine eq_diagramHom _ e₀ e₁ _ hx hy ((diagramEdge h h₀ h₁).map (pointwisePreMap C a)) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm ?_
  exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (diagramMap_pre a h))

/-- The constant edge at the vertex of a map. -/
theorem const_diagram (p : K ⟶ (underlying C.proj : SSet.{u})) :
    (SSet.const (diagram p) : Δ[1] ⟶ (pointwise C K).total) = diagramMap (fst K Δ[1] ≫ p) := by
  have h := comp_diagramMap (SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[0])
    (fst K Δ[0] ≫ p)
  rw [whiskerLeft_fst_assoc] at h
  refine Eq.trans ?_ h
  rw [const_comp]
  refine congrArg SSet.const ?_
  exact congrArg ((diagramMap (fst K Δ[0] ≫ p)).app _)
    (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))

section Transformation

variable {s t : L ⟶ K} (u : L ⊗ Δ[1] ⟶ K) (u₀ : ι₀ ≫ u = s) (u₁ : ι₁ ≫ u = t)

/-- The transformation of restrictions of a homotopy, on objects over `{*, 1}`. -/
noncomputable abbrev preNatTrans : preFunctor (C := C) s ⟶ preFunctor t :=
  colourTrans _ _ (preTrans C u u₀ u₁) (map_preTrans C u u₀ u₁)

/-- The component of the transformation at a map is the composite homotopy. -/
theorem preNatTrans_app_diagramColour (p : K ⟶ (underlying C.proj : SSet.{u}))
    {p' q' : L ⟶ (underlying C.proj : SSet.{u})} (e₀ : ι₀ ≫ u ≫ p = p') (e₁ : ι₁ ≫ u ≫ p = q')
    (hx : (preFunctor s).obj (diagramColour p) = diagramColour p')
    (hy : (preFunctor t).obj (diagramColour p) = diagramColour q') :
    (preNatTrans u u₀ u₁).app (diagramColour p) =
      eqToHom hx ≫ diagramHom (u ≫ p) e₀ e₁ ≫ eqToHom hy.symm := by
  refine eq_diagramHom _ e₀ e₁ _ hx hy
    (homotopyEdge (pointwisePreHomotopy C u) (ι₀_pointwisePreHomotopy C u u₀)
      (ι₁_pointwisePreHomotopy C u u₁) (diagram p)) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm ?_
  refine congrArg SSet.yonedaEquiv ?_
  have hd := const_diagram (C := C) (K := K) p
  have hf : (SSet.const (diagram p) : Δ[1] ⟶ (pointwise C K).total) ≫ pointwiseFun C K =
      curry (fst K Δ[1] ≫ p ≫ (underlying C.proj).ι) :=
    (congrArg (· ≫ pointwiseFun C K) hd).trans
      ((diagramMap_fst _).trans (congrArg MonoidalClosed.curry (Category.assoc _ _ _)))
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.trans ?_ (diagramMap_fst _).symm
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry, ← Category.assoc]
    have e : L ◁ lift (SSet.const (diagram p)) (𝟙 Δ[1]) ≫
        lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ u) (snd _ _ ≫ fst _ _ ≫ pointwiseFun C K) =
        lift u (snd L Δ[1] ≫ SSet.const (diagram p) ≫ pointwiseFun C K) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc]
        refine (congrArg (· ≫ u) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)).trans
          (Category.id_comp u) <;> simp
      · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, lift_fst_assoc]
    rw [e, hf, ← lift_whiskerLeft, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      lift_fst_assoc, Category.assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (lift_fst_assoc _ _ _).trans ((congrArg (· ≫ _) hd).trans ?_)
    exact (diagramMap_proj _).trans (diagramMap_proj _).symm

end Transformation

/-- A composite of classes is invertible with that of edges with the same simplices. -/
theorem isIso_comp_congr {X : SSet.{u}} {a b c a' b' c' : X _⦋0⦌} {e : Edge a b} {f : Edge b c}
    {e' : Edge a' b'} {f' : Edge b' c'} (he : e.edge = e'.edge) (hf : f.edge = f'.edge)
    (h : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated ≫
      Truncated.HomotopyCategory.homMk f.toTruncated)) :
    IsIso (Truncated.HomotopyCategory.homMk e'.toTruncated ≫
      Truncated.HomotopyCategory.homMk f'.toTruncated) := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ he).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ he).trans e'.tgt_eq)
  obtain rfl : c = c' := f.tgt_eq.symm.trans ((congrArg _ hf).trans f'.tgt_eq)
  obtain rfl := SSet.Edge.ext he
  obtain rfl := SSet.Edge.ext hf
  exact h

/-- An invertible composite of morphisms of maps has invertible composites of components. -/
theorem isIso_component_comp {p q r : K ⟶ (underlying C.proj : SSet.{u})}
    (h h' : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = q)
    (h₀' : ι₀ ≫ h' = q) (h₁' : ι₁ ≫ h' = r)
    (H : IsIso (diagramHom h h₀ h₁ ≫ diagramHom h' h₀' h₁')) (z : K _⦋0⦌) :
    IsIso (Truncated.HomotopyCategory.homMk (MapEdge.component h h₀ h₁ z).toTruncated ≫
      Truncated.HomotopyCategory.homMk (MapEdge.component h' h₀' h₁' z).toTruncated) := by
  let g := Truncated.HomotopyCategory.homMk (MapEdge.component h h₀ h₁ z).toTruncated ≫
    Truncated.HomotopyCategory.homMk (MapEdge.component h' h₀' h₁' z).toTruncated
  have h₂ : IsIso (edgeClass C ((diagramEdge h h₀ h₁).map (pointwiseEvalMap C K z)) ≫
      edgeClass C ((diagramEdge h' h₀' h₁').map (pointwiseEvalMap C K z))) := by
    have h₃ := ((Functor.Fiber.fiberInclusion (p := homotopyIndex (pointwise C K).proj) ⋙
      Truncated.mapHomotopyCategory ((truncation 2).map (pointwiseEvalMap C K z))).mapIso
        (@asIso _ _ _ _ _ H)).isIso_hom
    exact (congrArg IsIso ((Functor.Fiber.fiberInclusion (p := homotopyIndex (pointwise C K).proj) ⋙
      Truncated.mapHomotopyCategory ((truncation 2).map (pointwiseEvalMap C K z))).map_comp
        (diagramHom h h₀ h₁) (diagramHom h' h₀' h₁'))).mp h₃
  have h₄ := isIso_comp_congr (evalMap_diagramEdge h h₀ h₁ z)
    (evalMap_diagramEdge h' h₀' h₁' z) h₂
  have h₅ : IsIso ((underlyingToColours C).map g).1 :=
    (congrArg IsIso (congrArg Subtype.val ((underlyingToColours C).map_comp _ _))).mpr h₄
  have : IsIso ((underlyingToColours C).map g) := @isIso_colourHom _ _ _ _ _ _ h₅
  exact isIso_of_reflects_iso g (underlyingToColours C)

/-- The object over `{*, 1}` of an object of the underlying infinity-category. -/
noncomputable abbrev objColour (x : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    Colours (isOperatorCategory_homotopyIndex C) :=
  (underlyingToColours C).obj (Truncated.HomotopyCategory.mk x)

/-- A constant as an object over `{*, 1}`. -/
theorem constFunctor_obj_objColour (x : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    (constFunctor C K).obj (objColour x) = diagramColour (SSet.const x) :=
  Subtype.ext (congrArg Truncated.HomotopyCategory.mk (diagram_const x))

/-- A constant homotopy of maps is the identity. -/
theorem diagramHom_fst (p : K ⟶ (underlying C.proj : SSet.{u})) :
    diagramHom (fst K Δ[1] ≫ p) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) = 𝟙 (diagramColour p) := by
  refine Subtype.ext ((congrArg (edgeClass _) (Edge.ext ?_)).trans
    (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj (pointwise C K).total) _))
  refine (congrArg SSet.yonedaEquiv (const_diagram p)).symm.trans ?_
  exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
    (pointwise C K).total.map φ.op (diagram p)) (Subsingleton.elim _ _)

/-- A morphism of maps given by a constant homotopy is an identification. -/
theorem diagramHom_comp_const (w : K ⊗ Δ[1] ⟶ L) (x : (underlying C.proj : SSet.{u}) _⦋0⦌)
    {p q : K ⟶ (underlying C.proj : SSet.{u})} (e₀ : ι₀ ≫ w ≫ SSet.const x = p)
    (e₁ : ι₁ ≫ w ≫ SSet.const x = q) (e : diagramColour p = diagramColour q) :
    diagramHom (w ≫ SSet.const x) e₀ e₁ = eqToHom e := by
  obtain rfl : p = SSet.const x := e₀.symm.trans (by simp only [comp_const])
  obtain rfl : q = SSet.const x := e₁.symm.trans (by simp only [comp_const])
  rw [eqToHom_refl, ← diagramHom_fst (SSet.const x)]
  congr 1

/-- Equal homotopies give equal morphisms. -/
theorem diagramHom_congr {h h' : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})} (e : h = h')
    {p p' q q' : K ⟶ (underlying C.proj : SSet.{u})} (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = q)
    (h₀' : ι₀ ≫ h' = p') (h₁' : ι₁ ≫ h' = q') (ep : diagramColour p = diagramColour p')
    (eq : diagramColour q' = diagramColour q) :
    diagramHom h h₀ h₁ = eqToHom ep ≫ diagramHom h' h₀' h₁' ≫ eqToHom eq := by
  subst e
  obtain rfl := h₀.symm.trans h₀'
  obtain rfl := h₁.symm.trans h₁'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

section SelfMaps

/-- The underlying infinity-category, as a simplicial set. -/
noncomputable abbrev underlyingSSet (C : SymmetricMonoidalInfinityCategory.{u}) : SSet.{u} :=
  (underlying C.proj : SSet.{u})

variable {F G : underlyingSSet C ⟶ underlyingSSet C}
  (v : underlyingSSet C ⊗ Δ[1] ⟶ underlyingSSet C)

theorem sandwich_unit {D : Type*} [Category D] {x y z M w t : D} (h₁ : x = y) (h₂ : y = z)
    (d : z ⟶ M) (h₃ : M = w) (h₄ : w = t) (h : M = t) :
    𝟙 x ≫ eqToHom h₁ ≫ (eqToHom h₂ ≫ d ≫ eqToHom h₃) ≫ eqToHom h₄ ≫ 𝟙 t =
      (eqToHom (h₁.trans h₂) ≫ d) ≫ eqToHom h := by
  subst h₁ h₂ h₃ h₄
  simp

theorem sandwich_counit {D : Type*} [Category D] {x y z M w t : D} (h₁ : x = y) (h₂ : y = z)
    (d : z ⟶ M) (h₃ : M = w) (h₄ : w = t) (h : x = z) :
    𝟙 x ≫ eqToHom h₁ ≫ (eqToHom h₂ ≫ d ≫ eqToHom h₃) ≫ eqToHom h₄ ≫ 𝟙 t =
      eqToHom h ≫ d ≫ eqToHom (h₃.trans h₄) := by
  subst h₁ h₂ h₃ h₄
  simp

section Unit

variable (v₀ : ι₀ ≫ v = 𝟙 _) (v₁ : ι₁ ≫ v = F ≫ G)

/-- The transformation of restrictions of a unit. -/
noncomputable def unitTrans :
    𝟭 (DiagramColours C (underlyingSSet C)) ⟶ preFunctor G ⋙ preFunctor F :=
  (colourFunctorId _).inv ≫ (colourFunctorCongr _ _ pointwisePre_id.symm).hom ≫
    preNatTrans v v₀ v₁ ≫ (colourFunctorCongr _ _ (pointwisePre_comp F G).symm).hom ≫
      (colourFunctorComp _ _ _ (pointwisePre C G) (pointwisePre C F)).hom

instance : NatTrans.IsMonoidal (unitTrans v v₀ v₁) := by
  unfold unitTrans
  infer_instance

theorem unitTrans_app (p : underlyingSSet C ⟶ underlyingSSet C)
    {q : underlyingSSet C ⟶ underlyingSSet C} (e₀ : ι₀ ≫ v ≫ p = p) (e₁ : ι₁ ≫ v ≫ p = q)
    (hy : (preFunctor F).obj ((preFunctor G).obj (diagramColour p)) = diagramColour q) :
    (unitTrans v v₀ v₁).app (diagramColour p) = diagramHom (v ≫ p) e₀ e₁ ≫ eqToHom hy.symm := by
  have hy' : (preFunctor (F ≫ G)).obj (diagramColour p) = diagramColour q :=
    (colour_pre _ p).trans (congrArg diagramColour ((reassoc_of% v₁) p ▸ e₁))
  simp only [unitTrans, NatTrans.comp_app, colourFunctorCongr_app,
    preNatTrans_app_diagramColour v v₀ v₁ p e₀ e₁
      ((colour_pre (𝟙 _) p).trans (congrArg diagramColour (Category.id_comp p))) hy']
  exact (sandwich_unit _ _ _ _ _ _).trans (congrArg (· ≫ eqToHom _) (Category.id_comp _))

end Unit

section Counit

variable (v₀ : ι₀ ≫ v = G ≫ F) (v₁ : ι₁ ≫ v = 𝟙 _)

/-- The transformation of restrictions of a counit. -/
noncomputable def counitTrans :
    preFunctor F ⋙ preFunctor G ⟶ 𝟭 (DiagramColours C (underlyingSSet C)) :=
  (colourFunctorComp _ _ _ (pointwisePre C F) (pointwisePre C G)).inv ≫
    (colourFunctorCongr _ _ (pointwisePre_comp G F)).hom ≫ preNatTrans v v₀ v₁ ≫
      (colourFunctorCongr _ _ pointwisePre_id).hom ≫ (colourFunctorId _).hom

instance : NatTrans.IsMonoidal (counitTrans v v₀ v₁) := by
  unfold counitTrans
  infer_instance

theorem counitTrans_app (p : underlyingSSet C ⟶ underlyingSSet C)
    {q : underlyingSSet C ⟶ underlyingSSet C} (e₀ : ι₀ ≫ v ≫ p = q) (e₁ : ι₁ ≫ v ≫ p = p)
    (hx : (preFunctor G).obj ((preFunctor F).obj (diagramColour p)) = diagramColour q) :
    (counitTrans v v₀ v₁).app (diagramColour p) = eqToHom hx ≫ diagramHom (v ≫ p) e₀ e₁ := by
  have hx' : (preFunctor (G ≫ F)).obj (diagramColour p) = diagramColour q :=
    (colour_pre _ p).trans (congrArg diagramColour ((reassoc_of% v₀) p ▸ e₀))
  simp only [counitTrans, NatTrans.comp_app, colourFunctorCongr_app,
    preNatTrans_app_diagramColour v v₀ v₁ p e₀ e₁ hx'
      ((colour_pre (𝟙 _) p).trans (congrArg diagramColour (Category.id_comp p)))]
  exact (sandwich_counit _ _ _ _ _ _).trans (congrArg (eqToHom _ ≫ ·) (Category.comp_id _))

end Counit

/-- Restriction carries the object of a map to that of the composite, named. -/
theorem preFunctor_obj {r p r' : underlyingSSet C ⟶ underlyingSSet C} (e : r ≫ p = r') :
    (preFunctor r).obj (diagramColour p) = diagramColour r' := by
  subst e
  exact colour_pre r p

/-- Restriction of a morphism that differs from that of a homotopy by identifications. -/
theorem map_eqToHom_comp_diagramHom {r p q p' q' : underlyingSSet C ⟶ underlyingSSet C}
    (w : underlyingSSet C ⊗ Δ[1] ⟶ underlyingSSet C) (w₀ : ι₀ ≫ w = p) (w₁ : ι₁ ≫ w = q)
    {x y : DiagramColours C (underlyingSSet C)} (hx : x = diagramColour p)
    (hy : diagramColour q = y) (e₀ : ι₀ ≫ (r ▷ Δ[1]) ≫ w = p') (e₁ : ι₁ ≫ (r ▷ Δ[1]) ≫ w = q')
    (hx' : (preFunctor r).obj x = diagramColour p')
    (hy' : diagramColour q' = (preFunctor r).obj y) :
    (preFunctor r).map (eqToHom hx ≫ diagramHom w w₀ w₁ ≫ eqToHom hy) =
      eqToHom hx' ≫ diagramHom ((r ▷ Δ[1]) ≫ w) e₀ e₁ ≫ eqToHom hy' := by
  subst hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact preFunctor_map_diagramHom r w w₀ w₁ e₀ e₁ hx' hy'.symm

/-- A unit that is an identification at `y` agrees with given identifications at an object
equal to `y`. -/
theorem app_comp_eqToHom_of_eqToHom {W D : Type*} [Category W] [Category D] {c : W ⥤ D}
    {P Q : D ⥤ D} (t : 𝟭 D ⟶ Q ⋙ P) {x : W} {y : D} (h : c.obj x = y) (i : y = P.obj (Q.obj y))
    (hy : t.app y = eqToHom i) (e₁ : (c ⋙ Q).obj x = c.obj x) (e₂ : (c ⋙ P).obj x = c.obj x) :
    t.app (c.obj x) ≫ P.map (eqToHom e₁) ≫ eqToHom e₂ = 𝟙 (c.obj x) := by
  subst h
  rw [hy, eqToHom_map]
  simp

/-- A counit that is an identification at `y` agrees with given identifications at an object
equal to `y`. -/
theorem app_eq_eqToHom_comp_of_eqToHom {W D : Type*} [Category W] [Category D] {c : W ⥤ D}
    {P Q : D ⥤ D} (t : P ⋙ Q ⟶ 𝟭 D) {x : W} {y : D} (h : c.obj x = y) (i : Q.obj (P.obj y) = y)
    (hy : t.app y = eqToHom i) (e₁ : (c ⋙ P).obj x = c.obj x) (e₂ : (c ⋙ Q).obj x = c.obj x) :
    t.app (c.obj x) = Q.map (eqToHom e₁) ≫ eqToHom e₂ := by
  subst h
  rw [hy, eqToHom_map]
  simp

theorem preFunctor_preFunctor_obj (r r' p : underlyingSSet C ⟶ underlyingSSet C) :
    (preFunctor r).obj ((preFunctor r').obj (diagramColour p)) = diagramColour (r ≫ r' ≫ p) :=
  (congrArg (preFunctor r).obj (preFunctor_obj rfl)).trans (preFunctor_obj rfl)

/-- The unit transformation is the identification at a map on which the homotopy is constant. -/
theorem unitTrans_app_fixed (v₀ : ι₀ ≫ v = 𝟙 _) (v₁ : ι₁ ≫ v = F ≫ G)
    (x : Colours (isOperatorCategory_homotopyIndex C))
    (p : underlyingSSet C ⟶ underlyingSSet C)
    (h : (constFunctor C (underlyingSSet C)).obj x = diagramColour p)
    (k₀ : ι₀ ≫ v ≫ p = p) (k₁ : ι₁ ≫ v ≫ p = F ≫ G ≫ p)
    (hq : diagramColour p = diagramColour (F ≫ G ≫ p))
    (hm : diagramHom (v ≫ p) k₀ k₁ = eqToHom hq) :
    (unitTrans v v₀ v₁).app ((constFunctor C (underlyingSSet C)).obj x) ≫
        (preFunctor F).map ((constPreIso G).hom.app x) ≫ (constPreIso F).hom.app x = 𝟙 _ := by
  have hy : (unitTrans v v₀ v₁).app (diagramColour p) =
      eqToHom (hq.trans (preFunctor_preFunctor_obj F G p).symm) := by
    rw [unitTrans_app v v₀ v₁ p k₀ k₁ (preFunctor_preFunctor_obj F G p), hm, eqToHom_trans]
  rw [constPreIso_app, constPreIso_app]
  exact app_comp_eqToHom_of_eqToHom (unitTrans v v₀ v₁) h _ hy _ _

/-- The counit transformation is the identification at a map on which the homotopy is
constant. -/
theorem counitTrans_app_fixed (v₀ : ι₀ ≫ v = G ≫ F) (v₁ : ι₁ ≫ v = 𝟙 _)
    (x : Colours (isOperatorCategory_homotopyIndex C))
    (p : underlyingSSet C ⟶ underlyingSSet C)
    (h : (constFunctor C (underlyingSSet C)).obj x = diagramColour p)
    (k₀ : ι₀ ≫ v ≫ p = G ≫ F ≫ p) (k₁ : ι₁ ≫ v ≫ p = p)
    (hq : diagramColour (G ≫ F ≫ p) = diagramColour p)
    (hm : diagramHom (v ≫ p) k₀ k₁ = eqToHom hq) :
    (counitTrans v v₀ v₁).app ((constFunctor C (underlyingSSet C)).obj x) =
      (preFunctor G).map ((constPreIso F).hom.app x) ≫ (constPreIso G).hom.app x := by
  have hy : (counitTrans v v₀ v₁).app (diagramColour p) =
      eqToHom ((preFunctor_preFunctor_obj G F p).trans hq) := by
    rw [counitTrans_app v v₀ v₁ p k₀ k₁ (preFunctor_preFunctor_obj G F p), hm, eqToHom_trans]
  rw [constPreIso_app, constPreIso_app]
  exact app_eq_eqToHom_comp_of_eqToHom (counitTrans v v₀ v₁) h _ hy _ _

/-- The unit transformation is the identification at a constant. -/
theorem unitTrans_app_const (v₀ : ι₀ ≫ v = 𝟙 _) (v₁ : ι₁ ≫ v = F ≫ G)
    (a : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    (unitTrans v v₀ v₁).app ((constFunctor C (underlyingSSet C)).obj (objColour a)) ≫
        (preFunctor F).map ((constPreIso G).hom.app (objColour a)) ≫
          (constPreIso F).hom.app (objColour a) = 𝟙 _ :=
  unitTrans_app_fixed v v₀ v₁ (objColour a) (SSet.const a) (constFunctor_obj_objColour a)
    (by simp only [comp_const]) (by simp only [comp_const])
    (congrArg diagramColour (by simp only [comp_const])) (diagramHom_comp_const v a _ _ _)

/-- The counit transformation is the identification at a constant. -/
theorem counitTrans_app_const (v₀ : ι₀ ≫ v = G ≫ F) (v₁ : ι₁ ≫ v = 𝟙 _)
    (b : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    (counitTrans v v₀ v₁).app ((constFunctor C (underlyingSSet C)).obj (objColour b)) =
      (preFunctor G).map ((constPreIso F).hom.app (objColour b)) ≫
        (constPreIso G).hom.app (objColour b) :=
  counitTrans_app_fixed v v₀ v₁ (objColour b) (SSet.const b) (constFunctor_obj_objColour b)
    (by simp only [comp_const]) (by simp only [comp_const])
    (congrArg diagramColour (by simp only [comp_const])) (diagramHom_comp_const v b _ _ _)

/-- The unit transformation at the identity. -/
theorem unitTrans_app_id (v₀ : ι₀ ≫ v = 𝟙 _) (v₁ : ι₁ ≫ v = F ≫ G)
    {m : diagramColour (𝟙 _) ⟶ (preFunctor F).obj (diagramColour G)}
    (h : (preFunctor F).obj (diagramColour G) = diagramColour (F ≫ G))
    (hv : diagramHom v v₀ v₁ = m ≫ eqToHom h)
    (hk : (preFunctor G).obj (diagramColour (𝟙 _)) = diagramColour G) :
    (unitTrans v v₀ v₁).app (diagramColour (𝟙 _)) =
      m ≫ (preFunctor F).map (eqToIso hk).inv := by
  rw [unitTrans_app v v₀ v₁ (𝟙 _) (q := F ≫ G) (by rw [Category.comp_id, v₀])
    (by rw [Category.comp_id, v₁])
    ((preFunctor_preFunctor_obj F G _).trans (by rw [Category.comp_id])),
    diagramHom_congr (Category.comp_id v) _ _ v₀ v₁ rfl rfl, hv]
  simp [eqToHom_map]

/-- The counit transformation at the identity. -/
theorem counitTrans_app_id (v₀ : ι₀ ≫ v = G ≫ F) (v₁ : ι₁ ≫ v = 𝟙 _)
    {m : (preFunctor G).obj (diagramColour F) ⟶ diagramColour (𝟙 _)}
    (h : diagramColour (G ≫ F) = (preFunctor G).obj (diagramColour F))
    (hv : diagramHom v v₀ v₁ = eqToHom h ≫ m)
    (hj : (preFunctor F).obj (diagramColour (𝟙 _)) = diagramColour F) :
    (counitTrans v v₀ v₁).app (diagramColour (𝟙 _)) =
      (preFunctor G).map (eqToIso hj).hom ≫ m := by
  rw [counitTrans_app v v₀ v₁ (𝟙 _) (q := G ≫ F) (by rw [Category.comp_id, v₀])
    (by rw [Category.comp_id, v₁])
    ((preFunctor_preFunctor_obj G F _).trans (by rw [Category.comp_id])),
    diagramHom_congr (Category.comp_id v) _ _ v₀ v₁ rfl rfl, hv]
  simp [eqToHom_map]

/-- The counit restricted along the left functor. -/
theorem preFunctor_map_counit (v₀ : ι₀ ≫ v = G ≫ F) (v₁ : ι₁ ≫ v = 𝟙 _)
    {m : (preFunctor G).obj (diagramColour F) ⟶ diagramColour (𝟙 _)}
    (h : diagramColour (G ≫ F) = (preFunctor G).obj (diagramColour F))
    (hv : diagramHom v v₀ v₁ = eqToHom h ≫ m)
    (e₀ : ι₀ ≫ (F ▷ Δ[1]) ≫ v = F ≫ G ≫ F) (e₁ : ι₁ ≫ (F ▷ Δ[1]) ≫ v = F)
    (hj : (preFunctor F).obj (diagramColour (𝟙 _)) = diagramColour F)
    (hx : (preFunctor F).obj ((preFunctor G).obj (diagramColour F)) = diagramColour (F ≫ G ≫ F)) :
    (preFunctor F).map m ≫ (eqToIso hj).hom = eqToHom hx ≫ diagramHom _ e₀ e₁ := by
  have e : m = eqToHom h.symm ≫ diagramHom v v₀ v₁ ≫ eqToHom rfl := by rw [hv]; simp
  rw [e, map_eqToHom_comp_diagramHom v v₀ v₁ _ _ e₀ e₁ hx hj.symm]
  simp

/-- The unit restricted along the right functor. -/
theorem preFunctor_map_unit (v₀ : ι₀ ≫ v = 𝟙 _) (v₁ : ι₁ ≫ v = F ≫ G)
    {m : diagramColour (𝟙 _) ⟶ (preFunctor F).obj (diagramColour G)}
    (h : (preFunctor F).obj (diagramColour G) = diagramColour (F ≫ G))
    (hv : diagramHom v v₀ v₁ = m ≫ eqToHom h)
    (e₀ : ι₀ ≫ (G ▷ Δ[1]) ≫ v = G) (e₁ : ι₁ ≫ (G ▷ Δ[1]) ≫ v = G ≫ F ≫ G)
    (hk : (preFunctor G).obj (diagramColour (𝟙 _)) = diagramColour G)
    (hy : (preFunctor G).obj ((preFunctor F).obj (diagramColour G)) = diagramColour (G ≫ F ≫ G)) :
    (eqToIso hk).inv ≫ (preFunctor G).map m = diagramHom _ e₀ e₁ ≫ eqToHom hy.symm := by
  have e : m = eqToHom rfl ≫ diagramHom v v₀ v₁ ≫ eqToHom h.symm := by rw [hv]; simp
  rw [e, map_eqToHom_comp_diagramHom v v₀ v₁ _ _ e₀ e₁ hk hy.symm]
  simp

/-- The triangle identities in the pointwise structure give invertible composites of the
homotopies. -/
theorem exists_homotopies_of_exactPairing
    {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C} (hT : C.IsTensorProduct T)
    (a b : (underlying C.proj : SSet.{u}) _⦋0⦌) [ExactPairing (objColour b) (objColour a)]
    (hF : F = lift (SSet.const a) (𝟙 _) ≫ T) (hG : G = lift (SSet.const b) (𝟙 _) ≫ T) :
    ∃ (v w : underlyingSSet C ⊗ Δ[1] ⟶ underlyingSSet C)
      (v₀ : ι₀ ≫ v = 𝟙 _) (v₁ : ι₁ ≫ v = F ≫ G) (w₀ : ι₀ ≫ w = G ≫ F) (w₁ : ι₁ ≫ w = 𝟙 _),
      IsIso (diagramHom (v ≫ F) (p := F) (q := F ≫ G ≫ F) (by rw [reassoc_of% v₀])
          (by rw [reassoc_of% v₁]) ≫
        diagramHom ((F ▷ Δ[1]) ≫ w) (p := F ≫ G ≫ F) (q := F)
          (by rw [ι₀_comp_assoc, w₀]) (by rw [ι₁_comp_assoc, w₁, Category.comp_id])) ∧
      IsIso (diagramHom ((G ▷ Δ[1]) ≫ v) (p := G) (q := G ≫ F ≫ G)
          (by rw [ι₀_comp_assoc, v₀, Category.comp_id]) (by rw [ι₁_comp_assoc, v₁]) ≫
        diagramHom (w ≫ G) (p := G ≫ F ≫ G) (q := G) (by rw [reassoc_of% w₀])
          (by rw [reassoc_of% w₁])) := by
  let : ExactPairing ((constFunctor C (underlyingSSet C)).obj (objColour b))
      ((constFunctor C (underlyingSSet C)).obj (objColour a)) :=
    Functor.Monoidal.mapExactPairing _ (objColour b) (objColour a)
  have hφ : ∀ x, Nonempty (diagramColour (lift (SSet.const x) (𝟙 _) ≫ T) ≅
      (constFunctor C (underlyingSSet C)).obj (objColour x) ⊗ diagramColour (𝟙 _)) := fun x =>
    ⟨(nonempty_diagramColour_tensor_iso hT (SSet.const x) (𝟙 _)).some.symm ≪≫
      whiskerRightIso (eqToIso (constFunctor_obj_objColour x).symm) _⟩
  obtain ⟨φ⟩ := hF.symm ▸ hφ a
  obtain ⟨ψ⟩ := hG.symm ▸ hφ b
  let eB := (constPreIso (C := C) F).app (objColour b)
  let fA := (constPreIso (C := C) G).app (objColour a)
  have hj : (preFunctor F).obj (diagramColour (𝟙 _)) = diagramColour F :=
    preFunctor_obj (Category.comp_id F)
  have hk : (preFunctor G).obj (diagramColour (𝟙 _)) = diagramColour G :=
    preFunctor_obj (Category.comp_id G)
  obtain ⟨v, v₀, v₁, hv⟩ := exists_diagramHom
    (TensorTriangles.unitMap eB φ ψ (eqToIso hj) ≫ eqToHom (preFunctor_obj rfl))
  obtain ⟨w, w₀, w₁, hw⟩ := exists_diagramHom
    (eqToHom (preFunctor_obj rfl).symm ≫ TensorTriangles.counitMap fA φ ψ (eqToIso hk))
  refine ⟨v, w, v₀, v₁, w₀, w₁, ?_⟩
  obtain ⟨hl, hr⟩ := TensorTriangles.triangles_fixed (c := constFunctor C (underlyingSSet C))
    (P := preFunctor F) (Q := preFunctor G) (objColour b) (objColour a)
    (constPreIso F) (constPreIso G) φ ψ (eqToIso hj) (eqToIso hk)
    (τ := unitTrans v v₀ v₁) (σ := counitTrans w w₀ w₁)
    (unitTrans_app_const v v₀ v₁ a) (counitTrans_app_const w w₀ w₁ b)
    (unitTrans_app_id v v₀ v₁ _ hv hk) (counitTrans_app_id w w₀ w₁ _ hw hj)
    (preFunctor_preFunctor_obj F G F).symm (preFunctor_preFunctor_obj G F G) _ _ _ _
    (unitTrans_app v v₀ v₁ F (by rw [reassoc_of% v₀]) (by rw [reassoc_of% v₁])
      (preFunctor_preFunctor_obj F G F))
    (preFunctor_map_counit w w₀ w₁ _ hw (by rw [ι₀_comp_assoc, w₀])
      (by rw [ι₁_comp_assoc, w₁, Category.comp_id]) hj (preFunctor_preFunctor_obj F G F))
    (preFunctor_map_unit v v₀ v₁ _ hv (by rw [ι₀_comp_assoc, v₀, Category.comp_id])
      (by rw [ι₁_comp_assoc, v₁]) hk (preFunctor_preFunctor_obj G F G))
    (counitTrans_app w w₀ w₁ G (by rw [reassoc_of% w₀]) (by rw [reassoc_of% w₁])
      (preFunctor_preFunctor_obj G F G))
  exact ⟨hl ▸ IsIso.id _, hr ▸ IsIso.id _⟩

end SelfMaps

/-- Tensoring with an object is left adjoint to tensoring with a dual of it. -/
theorem exists_adjunction_of_exactPairing
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    (a b : (underlying C.proj : SSet.{u}) _⦋0⦌) [ExactPairing (objColour b) (objColour a)] :
    Nonempty (InfinityCat.Adjunction (C := C.underlyingQCat) (D := C.underlyingQCat)
      (ObjectProperty.homMk (lift (SSet.const a) (𝟙 _) ≫ T))
      (ObjectProperty.homMk (lift (SSet.const b) (𝟙 _) ≫ T))) := by
  obtain ⟨v, w, v₀, v₁, w₀, w₁, hl, hr⟩ :=
    exists_homotopies_of_exactPairing (C := C) hT a b rfl rfl
  obtain ⟨adj, -⟩ := InfinityCat.Adjunction.exists_of_isIso_components
    (C := C.underlyingQCat) (D := C.underlyingQCat)
    (F := ObjectProperty.homMk (lift (SSet.const a) (𝟙 _) ≫ T))
    (G := ObjectProperty.homMk (lift (SSet.const b) (𝟙 _) ≫ T)) v w v₀ v₁ w₀ w₁
    (fun x => isIso_comp_congr (HoCat.component_comp_map v _ x)
      (HoCat.component_whiskerRight w _ x) (isIso_component_comp _ _ _ _ _ _ hl x))
    (fun y => isIso_comp_congr (HoCat.component_whiskerRight v _ y)
      (HoCat.component_comp_map w _ y) (isIso_component_comp _ _ _ _ _ _ hr y))
  exact ⟨adj⟩

end Operators

end InfinityCat
