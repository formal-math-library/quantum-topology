import Canon.InfinityCat.ClassifyingArrows
import Canon.Lemmas.HigherCat.MonoidalFunEval
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.DiagonalClassifying
import Canon.Lemmas.InfinityCat.FamiliesInvertible
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Maps out of the diagonal of a `Γ`-object as natural transformations

Let `F` be a `Γ`-object in simplicial spaces and `q : C ⟶ N(Fin_*)` an inner fibration.  A map
`H` over `N(Fin_*)` from the diagonal mapping simplex of `F` to `C` that sends the edges with
degenerate element to coCartesian edges and the edges with degenerate chain and constant cuts to
invertible edges gives a natural transformation from `F` to the `Γ`-object of `q`: an element of
bidegree `(k, l)` at `⟨m⟩` gives, for each chain of pointed maps out of `⟨m⟩`, its pushforward.

## Main results

* `InfinityCat.gammaDiagonal.toGammaClassifying H _`: the natural transformation.
* `InfinityCat.gammaDiagonal.toUnderlying_value`: its value at an element of `F⟨1⟩`, read in the
  underlying infinity-category, is the value of `H`.
* `InfinityCat.gammaDiagonal.vertexOf_evalObj`: so for objects, as values of the symmetric
  monoidal functor it gives.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open HigherCat (NUpleSimplicialSpace SegalGamma)

namespace InfinityCat

variable {X : NUpleSimplicialSpace.{w} 1}

/-- The simplex of the diagonal on a vertex of the space of a multi-index: the vertex repeated,
pulled back along the identity of the index. -/
def diagonalOfVertex {K : (Fin 1 → SimplexCategory)ᵒᵖ} (p : (X.obj K) _⦋0⦌) :
    (diagonal.obj X).obj (op (K.unop 0)) :=
  (X.map (indexHom (𝟙 (K.unop 0))).op).app (op (K.unop 0))
    ((X.obj K).map ((K.unop 0).const ⦋0⦌ 0).op p)

/-- The map to a classifying diagram at a vertex, read as a simplex. -/
theorem toClassifying_vertex {S : SSet.{w}} [Quasicategory S] (v : diagonal.obj X ⟶ S)
    (hv : ∀ y : (X.obj (op fun _ => ⦋0⦌)) _⦋1⦌,
      S.IsInvertibleEdge (v.app _ ((diagonalVertical X).app _ y)))
    {K : (Fin 1 → SimplexCategory)ᵒᵖ} (p : (X.obj K) _⦋0⦌) :
    yonedaEquiv ((homVertexEquiv _ _).symm (((toClassifying v hv).app K).app _ p).1) =
      v.app _ (diagonalOfVertex p) := by
  rw [toClassifying_app_coe]
  change yonedaEquiv ((homVertexEquiv (SSet.stdSimplex.{w}.obj (K.unop 0)) S).symm
    (yonedaEquiv (MonoidalClosed.curry (diagonalCell p ≫ v)))) = _
  have h : (homVertexEquiv _ _).symm (yonedaEquiv (MonoidalClosed.curry (diagonalCell p ≫ v))) =
      lift (𝟙 _) (SSet.const (SSet.yonedaEquiv (𝟙 _))) ≫ diagonalCell p ≫ v := by
    rw [show yonedaEquiv (MonoidalClosed.curry (diagonalCell p ≫ v)) =
        (MonoidalClosed.curry (diagonalCell p ≫ v)).app _ (SSet.yonedaEquiv (𝟙 _)) from
      (congrArg yonedaEquiv (Category.id_comp _)).symm.trans (yonedaEquiv_comp _ _),
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  rw [h, ← Category.assoc, yonedaEquiv_comp]
  refine congrArg (v.app _) ?_
  change (X.map (indexHom (𝟙 (K.unop 0))).op).app _
    ((X.obj K).map (((K.unop 0).const ⦋0⦌ 0) ≫ _).op p) = _
  rw [Subsingleton.elim (((K.unop 0).const ⦋0⦌ 0) ≫ _) ((K.unop 0).const ⦋0⦌ 0)]
  rfl

/-- A family over the targets whose vertices send edges to coCartesian edges consists of
coCartesian sections. -/
theorem range_lift_toUnit_le {B Y K Z : SSet.{w}} (q : Y ⟶ B) (g : K ⊗ 𝟙_ SSet.{w} ⟶ B)
    (a : Z ⟶ (ihom K).obj Y) (h : a ≫ (ihom K).map q = toUnit _ ≫ MonoidalClosed.curry g)
    (hv : ∀ (Δ : SimplexCategoryᵒᵖ) (z : Z.obj Δ) (v : ⦋0⦌ ⟶ Δ.unop) (e : K _⦋1⦌),
      IsCoCartesianEdge q (((homVertexEquiv K Y).symm
        (((ihom K).obj Y).map v.op (a.app Δ z))).app _ e)) :
    Subcomplex.range (lift a (toUnit Z)) ≤ coCartesianSections q g := by
  rintro Δ _ ⟨z, rfl⟩
  exact ⟨ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) z, fun v e => hv Δ z v e⟩

/-- The simplex of a vertex of a simplicial set of maps, after a map of the target. -/
theorem yonedaEquiv_homVertexEquiv_symm_map {Δ : SimplexCategory} {T U : SSet.{w}} (φ : T ⟶ U)
    (x : ((ihom (SSet.stdSimplex.{w}.obj Δ)).obj T) _⦋0⦌) :
    SSet.yonedaEquiv ((homVertexEquiv _ U).symm
        (((ihom (SSet.stdSimplex.{w}.obj Δ)).map φ).app _ x)) =
      φ.app _ (SSet.yonedaEquiv ((homVertexEquiv _ T).symm x)) :=
  (congrArg SSet.yonedaEquiv (homVertexEquiv_symm_map_app φ x)).trans (SSet.yonedaEquiv_comp _ _)

namespace gammaDiagonal

variable (F : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) {C : SSet.{w}} (q : C ⟶ NFin.{w})

/-- A map out of the diagonal mapping simplex sends the edges with degenerate element to
coCartesian edges. -/
def SendsPushesToCoCartesian (H : gammaDiagonal F ⟶ C) : Prop :=
  ∀ (c : ComposableArrows FinPtd.{w} 1) (z : ((gammaDiagonalDiagram F).obj (c.obj 0)) _⦋0⦌),
    IsCoCartesianEdge q (H.app (op ⦋1⦌) ⟨c, ((gammaDiagonalDiagram F).obj (c.obj 0)).σ 0 z⟩)

/-- A map out of the diagonal mapping simplex sends the edges with degenerate chain and constant
cuts to invertible edges. -/
def SendsPathsToInvertible (H : gammaDiagonal F ⟶ C) : Prop :=
  ∀ (a : NFin.{w} _⦋0⦌)
    (y : ((F.obj (FinPtd.toGamma.obj (a.obj 0))).obj (op fun _ => ⦋0⦌)) _⦋1⦌),
    C.IsInvertibleEdge
      (H.app (op ⦋1⦌) ⟨NFin.σ 0 a, (diagonalVertical _).app (op ⦋1⦌) y⟩)

variable {F q} {H : gammaDiagonal F ⟶ C}

/-- The vertices of the family of an element send edges to coCartesian edges. -/
theorem isCoCartesianEdge_under (hcc : SendsPushesToCoCartesian F q H) (m : SegalGamma)
    {Δ : SimplexCategoryᵒᵖ} (z : ((F ⋙ diagonal).obj m).obj Δ) (v : ⦋0⦌ ⟶ Δ.unop)
    (e : (gammaUnder.{w}.obj (op m)) _⦋1⦌) :
    IsCoCartesianEdge q (((homVertexEquiv _ C).symm
      (((ihom (gammaUnder.{w}.obj (op m))).obj C).map v.op
        ((MonoidalClosed.curry (under F m ≫ H)).app Δ z))).app _ e) := by
  rw [← NatTrans.naturality_apply, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
    MonoidalClosed.uncurry_curry, NatTrans.comp_app_apply, lift_id_const_app_one]
  have h := hcc ((gammaUnderForget m).app _ e)
    (((gammaDiagonalDiagram F).map (e.obj 0).hom).app _ (((F ⋙ diagonal).obj m).map v.op z))
  exact cast (congrArg (fun w => IsCoCartesianEdge q (H.app (op ⦋1⦌)
    ⟨(gammaUnderForget m).app _ e, w⟩)) (σ_naturality_apply
      ((gammaDiagonalDiagram F).map (e.obj 0).hom) 0 (((F ⋙ diagonal).obj m).map v.op z)).symm) h

/-- The section of an element: at a chain of pointed maps, the value of `H` at the element pushed
forward. -/
noncomputable def sectionsMap (hH : H ≫ q = base F) (hcc : SendsPushesToCoCartesian F q H)
    (m : SegalGamma) :
    (F ⋙ diagonal).obj m ⟶ (coCartesianSections q (gammaUnderTarget m) : SSet.{w}) :=
  Subcomplex.lift (lift (MonoidalClosed.curry (under F m ≫ H)) (toUnit _))
    (range_lift_toUnit_le q (gammaUnderTarget m) (MonoidalClosed.curry (under F m ≫ H))
      (by rw [← MonoidalClosed.curry_natural_right, Category.assoc, hH, under_base,
            ← MonoidalClosed.curry_natural_left, gammaUnderTarget, whiskerLeft_fst_assoc])
      fun _ z v e => isCoCartesianEdge_under hcc m z v e)

/-- The family of the sections is `H` at the pushforwards. -/
theorem sectionsMap_ι_fst (hH : H ≫ q = base F) (hcc : SendsPushesToCoCartesian F q H)
    (m : SegalGamma) :
    sectionsMap hH hcc m ≫ (coCartesianSections q (gammaUnderTarget m)).ι ≫ fst _ _ =
      MonoidalClosed.curry (under F m ≫ H) := by
  rw [sectionsMap, Subcomplex.lift_ι_assoc, lift_fst]

variable [InnerFibration q]

/-- Paths of elements go to invertible morphisms of sections. -/
theorem isInvertibleEdge_sectionsMap (hH : H ≫ q = base F)
    (hcc : SendsPushesToCoCartesian F q H) (hinv : SendsPathsToInvertible F H) (m : SegalGamma)
    (y : ((F.obj m).obj (op fun _ => ⦋0⦌)) _⦋1⦌) :
    (coCartesianSections q (gammaUnderTarget m) : SSet.{w}).IsInvertibleEdge
      ((sectionsMap hH hcc m).app _ ((diagonalVertical _).app _ y)) := by
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have : Quasicategory (𝟙_ SSet.{w}) := ⟨fun _ _ _ _ _ => ⟨toUnit _, toUnit_unique _ _⟩⟩
  refine isInvertibleEdge_coCartesianFamilies_of_forall
    (Edge.mk' ((sectionsMap hH hcc m).app _ ((diagonalVertical _).app _ y)))
    (z := (toUnit (Δ[0] : SSet.{w})).app _ (SSet.stdSimplex.obj₀Equiv.symm 0))
    rfl fun x => ?_
  rw [Edge.mk'_edge, ← NatTrans.comp_app_apply, comp_lift_const_assoc,
    ← MonoidalClosed.uncurry_natural_left, sectionsMap_ι_fst, MonoidalClosed.uncurry_curry,
    NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  refine cast (congrArg C.IsInvertibleEdge (congrArg (H.app _) (Sigma.ext ?_ ?_)))
    (hinv ((gammaUnderForget m).app _ x)
      (((F.map (FinPtd.toGamma.map (x.obj 0).hom)).app (op fun _ => ⦋0⦌)).app _ y))
  · exact (σ_naturality_apply (gammaUnderForget m) 0 x).symm.trans
      (congrArg ((gammaUnderForget m).app _) (const_app_one x _).symm)
  · refine heq_of_eq ?_
    exact congrArg (fun t => t.app (op ⦋1⦌) y)
      ((F.map (FinPtd.toGamma.map (x.obj 0).hom)).naturality
        (indexHom (K := fun _ => ⦋0⦌) (⦋1⦌.const ⦋0⦌ 0)).op).symm

/-- The natural transformation of a map out of the diagonal mapping simplex. -/
noncomputable def toGammaClassifying (hH : H ≫ q = base F)
    (hcc : SendsPushesToCoCartesian F q H) (hinv : SendsPathsToInvertible F H) :
    F ⟶ gammaClassifyingDiagram q :=
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have : Quasicategory (𝟙_ SSet.{w}) := ⟨fun _ _ _ _ _ => ⟨toUnit _, toUnit_unique _ _⟩⟩
  { app := fun m =>
      have : Quasicategory ((gammaSections q).obj m) :=
        quasicategory_coCartesianSections_of_innerFibration q (gammaUnderTarget m)
      toClassifying (sectionsMap hH hcc m) (isInvertibleEdge_sectionsMap hH hcc hinv m)
    naturality := fun m m' f => by
      have : Quasicategory ((gammaSections q).obj m') :=
        quasicategory_coCartesianSections_of_innerFibration q (gammaUnderTarget m')
      have : Quasicategory ((gammaSections q).obj m) :=
        quasicategory_coCartesianSections_of_innerFibration q (gammaUnderTarget m)
      refine comp_toClassifying _ _ (F.map f) ((gammaSections q).map f) ?_
      change diagonal.map (F.map f) ≫ sectionsMap hH hcc m' =
        sectionsMap hH hcc m ≫ gammaSectionsMap q f
      rw [← cancel_mono (coCartesianSections q (gammaUnderTarget m')).ι, Category.assoc,
        Category.assoc, gammaSectionsMap_ι]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (toUnit_unique _ _)
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        whiskerRight_fst, sectionsMap_ι_fst, reassoc_of% (sectionsMap_ι_fst hH hcc m),
        MonoidalClosed.curry_pre_app, ← MonoidalClosed.curry_natural_left,
        ← Category.assoc, ← Category.assoc]
      exact congrArg (fun t => MonoidalClosed.curry (t ≫ H)) (under_natural F f).symm }

/-- The simplices of the diagonal at `⟨1⟩`, over the identity. -/
def ofUnderlying (F : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) :
    diagonal.obj (F.obj (1 : ℕ)) ⟶ gammaDiagonal F :=
  lift (SSet.const gammaUnderId) (𝟙 _) ≫ under F (1 : ℕ)

/-- The value at an element of `F⟨1⟩`, read in the underlying infinity-category. -/
theorem toUnderlying_value (hH : H ≫ q = base F) (hcc : SendsPushesToCoCartesian F q H)
    (hinv : SendsPathsToInvertible F H) {K : (Fin 1 → SimplexCategory)ᵒᵖ}
    (p : ((F.obj (1 : ℕ)).obj K) _⦋0⦌) :
    (yonedaEquiv ((homVertexEquiv _ _).symm
      (((gammaClassifyingDiagram.toUnderlying q).app K).app (op ⦋0⦌)
        ((((toGammaClassifying hH hcc hinv).app (1 : ℕ)).app K).app (op ⦋0⦌) p)).1)).1 =
      H.app _ ((ofUnderlying F).app _ (diagonalOfVertex p)) := by
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have : Quasicategory (𝟙_ SSet.{w}) := ⟨fun _ _ _ _ _ => ⟨toUnit _, toUnit_unique _ _⟩⟩
  have := quasicategory_coCartesianSections_of_innerFibration q
    (gammaUnderTarget.{w} ((1 : ℕ) : SegalGamma))
  have e : sectionsMap hH hcc (1 : ℕ) ≫ gammaSections.toUnderlying q ≫
      (underlying q).ι = ofUnderlying F ≫ H := by
    change sectionsMap hH hcc (1 : ℕ) ≫ coCartesianSectionsEval q _ gammaUnderId = _
    rw [coCartesianSectionsEval, comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left,
      sectionsMap_ι_fst, MonoidalClosed.uncurry_curry, ofUnderlying, Category.assoc]
    rfl
  have h : yonedaEquiv ((homVertexEquiv _ _).symm
      (((gammaClassifyingDiagram.toUnderlying q).app K).app (op ⦋0⦌)
        ((((toGammaClassifying hH hcc hinv).app (1 : ℕ)).app K).app (op ⦋0⦌) p)).1) =
      (gammaSections.toUnderlying q).app _
        ((sectionsMap hH hcc (1 : ℕ)).app _ (diagonalOfVertex p)) := by
    refine Eq.trans ?_ (congrArg ((gammaSections.toUnderlying q).app _)
      (toClassifying_vertex (sectionsMap hH hcc (1 : ℕ))
        (isInvertibleEdge_sectionsMap hH hcc hinv _) p))
    exact yonedaEquiv_homVertexEquiv_symm_map (gammaSections.toUnderlying q) _
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e (op (K.unop 0)))
    (diagonalOfVertex p)
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at e'
  exact (congrArg Subtype.val h).trans e'

/-- The value at an object of the symmetric monoidal functor of `H`, read in the underlying
infinity-category, is the value of `H`. -/
theorem vertexOf_evalObj (hH : H ≫ q = base F) (hcc : SendsPushesToCoCartesian F q H)
    (hinv : SendsPathsToInvertible F H) (p : (F.obj (1 : ℕ)).Obj) :
    (classifyingSegalSpace.vertexOf (gammaClassifyingDiagram.toUnderlying q)
      ((HigherCat.symmMonoidalFun.evalObj (gammaClassifyingDiagram q) p).app (op ⦋0⦌)
        (HigherCat.symmMonoidalFun.ofNatTrans (toGammaClassifying hH hcc hinv)))).1 =
      H.app _ ((ofUnderlying F).app _ (diagonalOfVertex p)) := by
  rw [HigherCat.symmMonoidalFun.evalObj_app_ofNatTrans]
  exact toUnderlying_value hH hcc hinv (K := op (HigherCat.zeroIndex 1)) p

end gammaDiagonal

end InfinityCat
