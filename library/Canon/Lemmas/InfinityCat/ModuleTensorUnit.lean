import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleForgetConservative
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.InertOrNull
import Canon.Lemmas.InfinityCat.CommutativeModules.ModuleAtPoint
import Canon.Lemmas.InfinityCat.ModuleTensorUnique
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.PointedCuts
import Canon.Lemmas.InfinityCat.SplitOperadicColimit

/-!
# The algebra is the unit of the tensor product of its modules

The bar construction `[n] ↦ (A, A, …, A, N)` of a module `N` over a commutative algebra `A` is split
by the unit of the algebra, so its operadic colimit is `N`.  The unit followed by any edge over the
fold is a map of modules, so every module that is `A ⊗_A N` is equivalent to `N` as a module.

## Main results

* `InfinityCat.exists_regularPair`
* `InfinityCat.isModuleTensor_regularModule_left`
* `InfinityCat.isModuleTensor_regularModule_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace TwoPointed

/-- The set `⟨2⟩` with its two points marked. -/
def pair : TwoPointed.{u} :=
  MorphismProperty.Under.mk active (𝟙 (FinPtd.of.{u} 2))
    ⟨fun _ => Option.some_ne_none _, fun _ _ h => Option.some.inj h⟩

/-- The pointed set `⟨2⟩` marked at its second point. -/
def secondPoint : MarkedPointed.{u} :=
  second.obj pair

/-- The cocone of the active maps from the second marked point to `⟨1⟩`. -/
def secondToPoint : Cocone second.{u} where
  pt := Under.mk (𝟙 (FinPtd.of.{u} 1))
  ι :=
    { app := fun P => Under.homMk (toPoint.ι.app P).hom.right (funext fun _ => by
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (P.prop.1 (1 : Fin 2))
        change (P.hom (1 : Fin 2)).bind _ = _
        rw [hj]
        exact congrArg some (Subsingleton.elim (α := Fin 1) _ _))
      naturality := fun _ _ u => Under.UnderMorphism.ext
        (congrArg (fun g => g.hom.right) (toPoint.ι.naturality u)) }

end TwoPointed

open MarkedPointed TwoPointed

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  {N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌}
  {F : nerve MarkedPointed.{u} ⟶ (commutativeModulesOver q A : SSet.{u})}

/-- The diagram of the algebra and a module consists of the values of the module. -/
theorem modulePair_of_isPlacing (h : IsPlacing (values N) F)
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
    (hX : X.1 = F.app (op ⦋0⦌) (nerveEquiv.symm secondPoint)) :
    modulePair q A X = nerveMap second ≫ values N := by
  obtain ⟨x, hx⟩ := X
  subst hX
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine (h.map_eq (n := op ⦋0⦌) (nerveEquiv.symm secondPoint) _).trans
    (congrArg ((values N).app d) ?_)
  rfl

/-- The morphism from the second point of `⟨2⟩` to `⟨1⟩` over the fold. -/
def foldSecond : secondPoint.{u} ⟶ Under.mk (𝟙 (FinPtd.of.{u} 1)) :=
  secondToPoint.ι.app _

/-- The cocone of the edge over the fold consists of the values of the module. -/
theorem modulePairCocone_of_isPlacing (h : IsPlacing (values N) F)
    {X Y : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌} (f : Edge X Y)
    (hf : (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge)
    (hF : f.edge = F.app (op ⦋1⦌) (ComposableArrows.mk₁ foldSecond)) :
    modulePairCocone q A f hf = nerveCocone secondToPoint ≫ values N := by
  obtain ⟨e, rfl, rfl⟩ := f
  subst hF
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine (h.map_eq (n := op ⦋1⦌) (ComposableArrows.mk₁ foldSecond) _).trans
    (congrArg ((values N).app d) ?_)
  have hT : nerveCocone toPoint.{u} ≫ semiInertArrows.target = nerveCocone secondToPoint ≫ target :=
    (nerveHomotopy_whiskerRight _ _).trans
      (nerveHomotopy_whiskerRight secondToPoint.ι (Under.forget (FinPtd.of.{u} 1))).symm
  have key : ∀ (b : Fin 2) (P : TwoPointed.{u})
      (e : ((ComposableArrows.mk₁ foldSecond).obj b).right =
        ((transformationFunctor toPoint.ι).obj (b, P)).obj.left),
      HEq (((ComposableArrows.mk₁ foldSecond).obj b).hom ≫ eqToHom e ≫
          ((transformationFunctor toPoint.ι).obj (b, P)).obj.hom)
        ((transformationFunctor secondToPoint.ι).obj (b, P)).hom := fun b P _ =>
    match b with
    | 0 => HEq.rfl
    | 1 => HEq.rfl
  exact functor_ext_of_forget (J := Fin (d.unop.len + 1)) (congrArg (fun φ => φ.app d s) hT)
    fun _ => key _ _ _

/-- The maps to the augmentation are the active maps to `⟨1⟩`. -/
theorem nerveHomotopy_toAugmentation_comp_cuts :
    nerveMap BotDelta.addBot.{u}.op ▷ Δ[1] ≫ nerveHomotopy BotDelta.toAugmentation ≫
        nerveMap BotDelta.cuts =
      nerveMap TwoPointed.cuts ▷ Δ[1] ≫ nerveCocone secondToPoint := by
  have hpt : BotDelta.cuts.obj (op BotDelta.augmentation) = Under.mk (𝟙 (FinPtd.of.{u} 1)) :=
    obj_ext rfl (heq_of_eq (funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
  rw [nerveHomotopy_whiskerRight, nerveMap_whiskerRight_nerveHomotopy]
  refine Eq.trans ?_ (nerveMap_whiskerRight_nerveHomotopy _ _).symm
  refine nerveHomotopy_congr BotDelta.addBot_comp_cuts
    (CategoryTheory.Functor.hext (fun _ => hpt) fun _ _ _ => heq_hom hpt hpt ?_)
    fun X => heq_hom (Functor.congr_obj BotDelta.addBot_comp_cuts X) hpt ?_
  all_goals exact heq_of_eq (funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- The insertion of the second point of `⟨2⟩`. -/
def insertSecond : Under.mk (𝟙 (FinPtd.of.{u} 1)) ⟶ secondPoint :=
  Under.homMk (fun _ => some (1 : Fin 2)) rfl

/-- **The algebra and a module.**  An object over `⟨2⟩` with the algebra `A` and a module `N` as
members has an edge to `N` over the fold whose cocone is an operadic colimit diagram, and the unit
of the algebra is a section of this edge. -/
theorem exists_regularPair [IsSymmetricMonoidal q]
    (N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) :
    ∃ (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
      (e₀ : Edge X.1 (regularModule q A).1) (e₁ f : Edge X.1 N.1) (j : Edge N.1 X.1)
      (hf : (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge),
      (commutativeModulesOver.proj q A).app _ e₀.edge = (NFin.rho 2 0).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) e₀.edge ∧
        (commutativeModulesOver.proj q A).app _ e₁.edge = (NFin.rho 2 1).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) e₁.edge ∧
        IsOperadicColimit (nerveMap TwoPointed.cuts ≫ modulePair q A X)
          (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone q A f hf)
          ((moduleForget q A).app _ N) ∧
        (commutativeModulesOver.proj q A).app _ j.edge = (nerve.edgeMk insertSecond.right).edge ∧
        Nonempty (Edge.CompStruct j f (Edge.id N.1)) := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  obtain ⟨F, hF⟩ := exists_isPlacing N
  have hproj : ∀ {d : SimplexCategoryᵒᵖ} (g : (nerve MarkedPointed.{u}).obj d),
      (commutativeModulesOver.proj q A).app d (F.app d g) = target.app d g := fun g =>
    congrArg (fun φ => φ.app _ g) hF.1
  let x : (nerve MarkedPointed.{u}) _⦋0⦌ := nerveEquiv.symm secondPoint
  let X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌ :=
    ⟨F.app _ x, (vertex_mem_fibre_iff _ _ _).2 ((hproj x).trans (ComposableArrows.ext₀ rfl))⟩
  let e {b : MarkedPointed.{u}} (g : secondPoint ⟶ b)
      {Y : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌}
      (hY : F.app (op ⦋0⦌) (nerveEquiv.symm b) = Y) : Edge X.1 Y :=
    Edge.mk (F.app (op ⦋1⦌) (nerve.edgeMk g).edge) ((nerve.edgeMk g).map F).src_eq
      (((nerve.edgeMk g).map F).tgt_eq.trans hY)
  let g₀ : secondPoint.{u} ⟶ Under.mk (show FinPtd.of.{u} 1 ⟶ FinPtd.of 1 from fun _ => none) :=
    Under.homMk (FinPtd.rho.{u} 2 0) (funext fun _ => rfl)
  let g₁ : secondPoint.{u} ⟶ Under.mk (𝟙 (FinPtd.of.{u} 1)) :=
    Under.homMk (FinPtd.rho.{u} 2 1)
      (funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  have hA : F.app (op ⦋0⦌) (nerveEquiv.symm
      (Under.mk (show FinPtd.of.{u} 1 ⟶ FinPtd.of 1 from fun _ => none))) = (regularModule q A).1 :=
    (congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans
      ((congrArg (fun φ => φ.app (op ⦋0⦌) (NFin.pt 1)) hF.unmarked_comp).trans
        (regularAlgebra_app_pt_one A))
  have ht : ∀ {a b : MarkedPointed.{u}} (g : a ⟶ b),
      target.app (op ⦋1⦌) (nerve.edgeMk g).edge = (nerve.edgeMk g.right).edge := fun g =>
    nerveMap_app_mk₁ _ g
  have hi : ∀ i : Fin 2, NFin.IsInertEdge (NFin.rho.{u} 2 i).edge :=
    FoundationalLemmas.InfinityOperad.isInert_rho 2
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff insertSecond foldSecond (𝟙 _)).2
    (Under.UnderMorphism.ext (funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
  let s' := s.map F
  refine ⟨X, e g₀ hA, e g₁ hF.base_eq, e foldSecond hF.base_eq,
    Edge.mk (F.app (op ⦋1⦌) (nerve.edgeMk insertSecond).edge)
      (((nerve.edgeMk insertSecond).map F).src_eq.trans hF.base_eq)
      ((nerve.edgeMk insertSecond).map F).tgt_eq,
    (hproj _).trans (ht _), (hproj _).trans (ht _),
    hF.isCoCartesianEdge _ ((congrArg NFin.IsInertEdge (ht _)).mpr (hi 0)),
    (hproj _).trans (ht _),
    hF.isCoCartesianEdge _ ((congrArg NFin.IsInertEdge (ht _)).mpr (hi 1)), ?_,
    (hproj _).trans (ht _), ⟨Edge.CompStruct.mk s'.simplex s'.d₂ s'.d₀ (s'.d₁.trans ?_)⟩⟩
  · have hy : (nerveMap BotDelta.cuts ≫ values N).app (op ⦋0⦌)
        (nerveEquiv.symm (op BotDelta.augmentation)) = ((moduleForget q A).app _ N).1 := by
      refine congrArg (N.1.1.map.app (op ⦋0⦌)) (Subtype.ext (Prod.ext ?_ ?_))
      · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
      · refine Eq.trans ?_ (congrArg (semiInertArrows.diagonal.app (op ⦋0⦌))
          ((yonedaEquiv_const _).symm.trans (congrArg yonedaEquiv (chain_eq_const N).symm)))
        refine ComposableArrows.ext₀ (ObjectProperty.FullSubcategory.ext (congrArg Arrow.mk ?_))
        exact funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)
    refine (congrArg₂ (IsOperadicColimit · · _) ?_ ?_).mp
      (isOperadicColimit_splitAugmented (nerveMap BotDelta.cuts ≫ values N) _ hy)
    · refine Eq.trans ?_ (congrArg (_ ≫ ·) (modulePair_of_isPlacing hF X rfl).symm)
      exact congrArg (nerveMap · ≫ values N) BotDelta.addBot_comp_cuts
    · refine Eq.trans ?_ (congrArg (_ ≫ ·) (modulePairCocone_of_isPlacing hF _ _ rfl).symm)
      exact congrArg (· ≫ values N) nerveHomotopy_toAugmentation_comp_cuts
  · refine (congrArg (F.app (op ⦋1⦌)) (congrArg Edge.edge (nerve.edgeMk_id _))).trans ?_
    exact (σ_naturality_apply F 0 _).trans
      (congrArg ((commutativeModulesOver q A : SSet.{u}).σ 0) hF.base_eq)

/-- **The algebra is the unit.**  In a symmetric monoidal infinity-category a module `N` over a
commutative algebra `A` is the tensor product `A ⊗_A N`. -/
theorem isModuleTensor_regularModule_left [IsSymmetricMonoidal q]
    (N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) :
    IsModuleTensor q A (regularModule q A) N N := by
  obtain ⟨X, e₀, e₁, f, -, hf, h₀, c₀, h₁, c₁, h, -⟩ := exists_regularPair N
  exact ⟨inferInstance, X, e₀, e₁, f, hf, h₀, c₀, h₁, c₁, h⟩

/-- At the set `⟨2⟩` the cocone of an edge over the fold is the edge of `C` under it. -/
theorem component_modulePairCocone {X Y : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌}
    {f : Edge X Y} (hf : (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm TwoPointed.pair)) (𝟙 _) ≫
      modulePairCocone q A f hf) = (commutativeModules.forget q).app _ f.edge.1 := by
  refine congrArg (f.edge.1.map.app _) (Subtype.ext (Prod.ext rfl ?_))
  refine Eq.trans ?_ (congrArg (semiInertArrows.diagonal.app _) hf).symm
  exact ComposableArrows.ext₁ rfl rfl rfl

/-- In an infinity-category let `j` be a section of `f`.  If an edge `g` is `f` followed by an
invertible edge, then `j` followed by `g` is invertible. -/
theorem isInvertibleEdge_of_section {E : SSet.{u}} [Quasicategory E] {a b c : E _⦋0⦌} {j : Edge a b}
    {f : Edge b a} {w : Edge a c} {g : Edge b c} {v : Edge a c}
    (s : Edge.CompStruct j f (Edge.id a)) (t : Edge.CompStruct f w g) (r : Edge.CompStruct j g v)
    (hw : IsInvertibleEdge w) : IsInvertibleEdge v := by
  have hs := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩
  have ht := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩
  have hr := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨r⟩
  have hv : Truncated.HomotopyCategory.homMk v.toTruncated =
      Truncated.HomotopyCategory.homMk w.toTruncated := by
    rw [← hr, ← ht, ← Category.assoc, hs]
    exact (congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)
  rw [isInvertibleEdge_iff_edge, SSet.isInvertibleEdge_iff_isIso_homMk] at hw ⊢
  rwa [hv]

/-- The insertion of a point followed by an edge over the fold is a map of modules. -/
theorem exists_edge_of_insertSecond
    {X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌}
    {N Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌} {j : Edge N.1 X.1}
    {g : Edge X.1 Y.1} {v₀ : Edge N.1 Y.1} (r : Edge.CompStruct j g v₀)
    (hj : (commutativeModulesOver.proj q A).app _ j.edge = (nerve.edgeMk insertSecond.right).edge)
    (hg : (commutativeModulesOver.proj q A).app _ g.edge = (NFin.fold 2).edge) :
    ∃ v : Edge N Y, v.edge.1 = v₀.edge := by
  have hr : (commutativeModulesOver.proj q A).app _ r.simplex =
      ComposableArrows.mk₂ insertSecond.right (FinPtd.fold.{u} 2) := by
    refine nerve_ext_two (D := FinPtd.{u}) ?_ ?_
    · refine (δ_naturality_apply _ 2 _).symm.trans ((congrArg _ r.d₂).trans (hj.trans ?_))
      exact (nerve.δ₂_mk₂_eq _ _).symm
    · refine (δ_naturality_apply _ 0 _).symm.trans ((congrArg _ r.d₀).trans (hg.trans ?_))
      exact (nerve.δ₀_mk₂_eq _ _).symm
  refine exists_fibre_edge_of_app_eq v₀.edge v₀.src_eq v₀.tgt_eq ?_
  refine (congrArg _ r.d₁.symm).trans ((δ_naturality_apply _ 1 _).trans
    ((congrArg _ hr).trans ((nerve.δ₁_mk₂_eq _ _).trans ?_)))
  refine Eq.trans (congrArg ComposableArrows.mk₁ ?_)
    (nerve.σ_zero_nerveEquiv_symm (FinPtd.of.{u} 1)).symm
  exact funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- **The algebra is the unit.**  A module is `A ⊗_A N` exactly when it is equivalent to `N` as a
module over `A`. -/
theorem isModuleTensor_regularModule_iff [IsSymmetricMonoidal q]
    {N Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌} :
    IsModuleTensor q A (regularModule q A) N Y ↔ ∃ v : Edge N Y, IsInvertibleEdge v := by
  refine ⟨fun h => ?_, fun ⟨v, hv⟩ => (isModuleTensor_regularModule_left N).of_isInvertibleEdge hv⟩
  obtain ⟨X, e₀, e₁, f, j, hf, h₀, c₀, h₁, c₁, hc, hj, ⟨s⟩⟩ := exists_regularPair N
  obtain ⟨g, hg, hgc⟩ := h.exists_edge h₀ c₀ h₁ c₁
  have : Quasicategory (commutativeModulesOver q A : SSet.{u}) := quasicategory_modulesOver q A
  obtain ⟨v₀, ⟨r⟩⟩ := exists_compStruct j g
  obtain ⟨v, hv⟩ := exists_edge_of_insertSecond r hj hg
  refine ⟨v, FurtherTheory.isConservative_moduleForget A v ?_⟩
  -- the two operadic colimits are joined by an equivalence `w` with `f ≫ w = g`
  obtain ⟨w, T, hw, hT₂, hT₁, hT₀⟩ := exists_isInvertibleEdge_of_modulePairCocone hf hg
    ((isOperadicColimit_cuts_modulePair_iff hf).1 hc) hgc
  let Φ : (commutativeModulesOver q A : SSet.{u}) ⟶ C :=
    (commutativeModulesOver q A).ι ≫ commutativeModules.forget q
  let k : (nerve TwoPointed.{u}) _⦋0⦌ := nerveEquiv.symm TwoPointed.pair
  have face : ∀ (i : Fin 3) {F : nerve TwoPointed.{u} ⊗ Δ[1] ⟶ C},
      nerve TwoPointed.{u} ◁ stdSimplex.δ i ≫ T = F →
        C.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ T)) =
          SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ F) := fun i _ hF =>
    (component_whiskerLeft_δ T k i).symm.trans
      (congrArg (fun φ => SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ φ)) hF)
  let t : Edge.CompStruct (f.map Φ) (w.map (underlying q).ι) (g.map Φ) :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ T))
      ((face 2 hT₂).trans (component_modulePairCocone hf))
      ((face 0 hT₀).trans ((component_comp _ _ k).trans (congrArg ((underlying q).ι.app _)
        (component_snd_yonedaEquiv_symm w.edge k))))
      ((face 1 hT₁).trans (component_modulePairCocone hg))
  have hq : IsCoCartesianFibration q := IsSymmetricMonoidal.isCoCartesianFibration
  have : InnerFibration q := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory C := quasicategory_of_innerFibration q
  have hv' : IsInvertibleEdge (v₀.map Φ) := isInvertibleEdge_of_section
    ((Edge.map_id N.1 Φ) ▸ s.map Φ) t (r.map Φ) (hw.map _)
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (v.map (moduleForget q A)).edge) rfl
    (Straightening.isInvertibleEdge_fibre hq _
      ((congrArg (IsCoCartesianEdge q) (congrArg (Φ.app _) hv)).mpr
        (isCoCartesianEdge_of_isInvertibleEdge hq.1 _ ((isInvertibleEdge_iff_edge _).1 hv'))))

end InfinityCat
