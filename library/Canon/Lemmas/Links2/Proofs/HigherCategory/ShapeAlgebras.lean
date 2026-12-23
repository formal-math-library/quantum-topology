/-
The symmetric monoidal quasicategory of algebras of a shape and the official one.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.PackUnpack
import Canon.Lemmas.InfinityCat.ClassifyingEdgeValue
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.Links2.Proofs.HigherCategory.ShapeFamilies
import Canon.Lemmas.Links2.Proofs.HigherCategory.ShapeInert
import Canon.Published2.InfinityPreoperad.Algebras

/-!
# The algebras of a shape

A shape `p` over the multi-simplices gives an ∞-preoperad.  Its algebras in a symmetric monoidal
quasicategory `S` are, in the proofs, a symmetric monoidal quasicategory, that is a diagram over
pointed finite sets.  Officially they are a simplicial set over the nerve of pointed finite sets.
The relative nerve of the diagram is this simplicial set, and restriction to another shape is the
same for both.

## Main definitions

* `Published2.Links.ShapeAlgebras.algebrasIso`: the isomorphism over the nerve of pointed finite
  sets.

## Main results

* `Published2.Links.ShapeAlgebras.algebrasIso_restrict`: it is compatible with restriction.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite
  InfinityCat
open Canon (NerveSection SegalGamma MultiSimplex)
open Canon.SymmetricMonoidalQuasicategory (inertEdges)
open Published2.Links.ShapeFamilies Published2.Links.ShapeInert
open ChainFactorization (smashProj)

noncomputable section

namespace Published2.Links.ShapeAlgebras

/-- The smash product of inert maps is inert. -/
theorem isInert_smash {a b : FinPtd.{u} × FinPtd.{u}} (f : a ⟶ b) (h₁ : FinPtd.IsInert f.1)
    (h₂ : FinPtd.IsInert f.2) : FinPtd.IsInert (FinPtd.smash.map f) := by
  have key (x : Fin a.1.card) (y : Fin a.2.card) (x' : Fin b.1.card) (y' : Fin b.2.card) :
      FinPtd.smash.map f (finProdFinEquiv (x, y)) = some (finProdFinEquiv (x', y')) ↔
        f.1 x = some x' ∧ f.2 y = some y' := by
    simp [FinPtd.smash, Option.bind_eq_some_iff]
  refine finProdFinEquiv.forall_congr_right.1 fun ⟨x', y'⟩ => ?_
  obtain ⟨x, hx, hx'⟩ := h₁ x'
  obtain ⟨y, hy, hy'⟩ := h₂ y'
  refine ⟨finProdFinEquiv (x, y), (key x y x' y').2 ⟨hx, hy⟩,
    finProdFinEquiv.forall_congr_right.1 fun ⟨x₁, y₁⟩ h => ?_⟩
  have := (key x₁ y₁ x' y').1 h
  rw [hx' x₁ this.1, hy' y₁ this.2]

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}}

variable {r k : ℕ} {X X' : SSet.{0}} {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ}
  {v : (Δ[k] : SSet.{0}) ⟶ nerve SegalGamma}

/-- A marked edge of the shape gives an edge over an inert map at a vertex of a family. -/
theorem isInertEdge_familyMap
    (s : NerveSection (NerveSection.pairMap v p ≫ nerveMap (smashCells r)) S.diagram)
    {e : (SSet.uliftFunctor.{u, 0}.obj X) _⦋1⦌} (he : NFin.IsInertEdge ((cells p).app _ e))
    (w : ⦋0⦌ ⟶ ⦋k⦌) :
    NFin.IsInertEdge ((GoodMonoidal.total S).app _ ((familyMap (n := ⦋k⦌) s).app _
      ((e, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ w)) :
        (SSet.uliftFunctor.{u, 0}.obj X ⊗ Δ[k]) _⦋1⦌))) := by
  let c : ComposableArrows SegalGamma 1 :=
    v.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ w))
  have hc : c = (nerve SegalGamma).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      (v.app (op ⦋0⦌) (stdSimplex.objEquiv.symm w)) :=
    NatTrans.naturality_apply v (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.objEquiv.symm w)
  have h : FinPtd.IsInert (FinPtd.ofSegal.{u}.map c.hom) := by
    have h : ComposableArrows.hom ((nerve SegalGamma).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      (v.app (op ⦋0⦌) (stdSimplex.objEquiv.symm w))) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    rw [hc, h]
    exact fun j => ⟨j, rfl, fun i hi => Option.some.inj hi⟩
  let d : ComposableArrows FinPtd.{u} 1 := (cells p).app _ e
  exact isInert_smash (a := (FinPtd.ofSegal.{u}.obj c.left, d.left))
    (b := (FinPtd.ofSegal.{u}.obj c.right, d.right)) (FinPtd.ofSegal.{u}.map c.hom, d.hom) h he

variable (p S) in
/-- The official families of maps from a shape. -/
abbrev families : SSet.{u} :=
  InfinityPreoperad.families (preoperad p) (GoodMonoidal.total S)

variable (p S) in
/-- The official algebras of a shape. -/
abbrev algebras : (families S p).Subcomplex :=
  InfinityPreoperad.algebras (preoperad p) (GoodMonoidal.total S)

variable (p S) in
/-- The maps of the official families. -/
abbrev mapsOf : families S p ⟶ (ihom (SSet.uliftFunctor.{u, 0}.obj X)).obj
    (Export.relativeNerve (GoodMonoidal.diagram S)) :=
  pullback.fst _ _

/-- A family consists of algebras exactly when its section inverts the inert edges of the shape at
every vertex. -/
theorem mem_algebras_iff
    (s : NerveSection (NerveSection.pairMap v p ≫ nerveMap (smashCells r)) S.diagram)
    {x : (families S p) _⦋k⦌} (hx : (mapsOf S p).app _ x = mapSimplex (familyMap (n := ⦋k⦌) s)) :
    x ∈ (algebras S p).obj (op ⦋k⦌) ↔
      NerveSection.InvertsAtVertices (inertEdges p) (toGrid s) := by
  have key (w : ⦋0⦌ ⟶ ⦋k⦌) (e : (SSet.uliftFunctor.{u, 0}.obj X) _⦋1⦌) :
      ((homVertexEquiv _ _).symm ((mapsOf S p).app _ ((families S p).map w.op x))).app _ e =
        (familyMap (n := ⦋k⦌) s).app _
          ((e, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ w)) :
            (SSet.uliftFunctor.{u, 0}.obj X ⊗ Δ[k]) _⦋1⦌) := by
    rw [NatTrans.naturality_apply, hx, map_mapSimplex, mapSimplex,
      homVertexEquiv_symm_yonedaEquiv_curry]
    rfl
  constructor
  · intro h v e he
    obtain ⟨w, rfl⟩ := stdSimplex.objEquiv.symm.surjective v
    exact (isCoCartesianEdge_familyMap_iff s e _).1
      ((key w ⟨e⟩) ▸ (h w ⟨e⟩ he).2)
  · intro h w e he
    exact (congrArg (IsInertEdgeOver (GoodMonoidal.total S)) (key w e)).mpr
      ⟨isInertEdge_familyMap s ((preoperad p).isInertEdge e he) w,
        (isCoCartesianEdge_familyMap_iff s e.down _).2 (h (stdSimplex.objEquiv.symm w) e.down he)⟩

/-- The smash map on a simplex. -/
theorem smashMap_app (X : InfinityPreoperad.{u}) (s : NFin.{u} _⦋k⦌) :
    X.smashMap.app _ s = mapSimplex (X.carrier ◁ yonedaEquiv.symm s ≫
      (β_ X.carrier NFin.{u}).hom ≫ smashProj (𝟙 _) X.proj) := by
  unfold mapSimplex InfinityPreoperad.smashMap
  rw [MonoidalClosed.curry_natural_left, yonedaEquiv_comp, Equiv.apply_symm_apply]

section Chain

variable {c : ComposableArrows FinPtd.{u} k}

/-- The map of a section lies over the smash products. -/
theorem familyMap_total
    (s : NerveSection (NerveSection.pairMap (chainMap (n := ⦋k⦌) c) p ≫ nerveMap (smashCells r))
      S.diagram) :
    familyMap s ≫ GoodMonoidal.total S = SSet.uliftFunctor.{u, 0}.obj X ◁
      yonedaEquiv.symm (show NFin.{u} _⦋k⦌ from c) ≫
        (β_ _ NFin.{u}).hom ≫ smashProj (𝟙 _) (cells p) :=
  rfl

/-- Every map over the smash products is the one of a section. -/
theorem exists_familyMap_eq
    (m : SSet.uliftFunctor.{u, 0}.obj X ⊗ Δ[k] ⟶ Export.relativeNerve (GoodMonoidal.diagram S))
    (hm : m ≫ GoodMonoidal.total S = SSet.uliftFunctor.{u, 0}.obj X ◁
      yonedaEquiv.symm (show NFin.{u} _⦋k⦌ from c) ≫
        (β_ _ NFin.{u}).hom ≫ smashProj (𝟙 _) (cells p)) :
    ∃ s : NerveSection (NerveSection.pairMap (chainMap (n := ⦋k⦌) c) p ≫ nerveMap (smashCells r))
      S.diagram, familyMap s = m := by
  let j : NFin.{u} ⟶ nerve (AsSmall.{u} SegalGamma) :=
    { app := fun _ => ↾fun c => c ⋙ FinPtd.toSegal.{u} ⋙ AsSmall.up
      naturality := fun _ _ _ => rfl }
  obtain ⟨s, hs⟩ := HigherCategory.exists_sectionMap_eq
    (p := NerveSection.pairMap (chainMap (n := ⦋k⦌) c) p ≫ nerveMap (smashCells r)) (F := S.diagram)
    (SSet.uliftFunctor.{u, 0}.map (β_ _ _).inv ≫ (HigherCategory.uliftProdIso X ⦋k⦌).inv ≫ m ≫
      (totalIso S).inv)
    (congrArg (fun f => SSet.uliftFunctor.{u, 0}.map (β_ _ _).inv ≫
      (HigherCategory.uliftProdIso X ⦋k⦌).inv ≫ f ≫ j) hm)
  refine ⟨s, ?_⟩
  rw [familyMap, hs]
  simp

end Chain

variable (S p)

/-- The families of a simplex of algebras lie over the smash products. -/
theorem toFamilies_comp : toFamilies S p ≫ (ihom _).map (GoodMonoidal.total S) =
    GoodMonoidal.total (S.shapeAlgebras p) ≫ (preoperad p).smashMap := by
  refine SSet.hom_ext fun ⟨⟨k⟩⟩ => ConcreteCategory.hom_ext _ _ fun t => ?_
  refine (ihom_map_app_mapSimplex (GoodMonoidal.total S) (familyMap (familySection t))).trans ?_
  refine (congrArg mapSimplex (familyMap_total (familySection t))).trans ?_
  exact (smashMap_app (preoperad p) _).symm

/-- The simplices of algebras, as official families. -/
def toPairs : Export.relativeNerve (GoodMonoidal.diagram (S.shapeAlgebras p)) ⟶ families S p :=
  pullback.lift (toFamilies S p) (GoodMonoidal.total (S.shapeAlgebras p)) (toFamilies_comp S p)

/-- They lie over the same simplices of pointed finite sets. -/
theorem toPairs_snd :
    toPairs S p ≫ pullback.snd _ _ = GoodMonoidal.total (S.shapeAlgebras p) :=
  pullback.lift_snd _ _ _

variable {S p}

/-- The map of the family of a simplex of algebras. -/
theorem mapsOf_toPairs
    (t : Export.RelativeNerveSimplex (GoodMonoidal.diagram (S.shapeAlgebras p)) ⦋k⦌) :
    (mapsOf S p).app (op ⦋k⦌) ((toPairs S p).app (op ⦋k⦌) t) =
      mapSimplex (familyMap (familySection t)) :=
  have h : toPairs S p ≫ mapsOf S p = toFamilies S p := pullback.lift_fst _ _ _
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋k⦌)) t

/-- The pointed finite sets of the family of a simplex of algebras. -/
theorem snd_toPairs
    (t : Export.RelativeNerveSimplex (GoodMonoidal.diagram (S.shapeAlgebras p)) ⦋k⦌) :
    (pullback.snd _ _ : families S p ⟶ _).app (op ⦋k⦌) ((toPairs S p).app (op ⦋k⦌) t) =
      t.chain ⋙ ULiftHom.down :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (toPairs_snd S p) (op ⦋k⦌)) t

/-- A simplex of algebras is determined by its family. -/
theorem toPairs_injective
    {t t' : Export.RelativeNerveSimplex (GoodMonoidal.diagram (S.shapeAlgebras p)) ⦋k⦌}
    (h : (toPairs S p).app (op ⦋k⦌) t = (toPairs S p).app (op ⦋k⦌) t') : t = t' := by
  have h₁ := mapSimplex_injective ((mapsOf_toPairs t).symm.trans
    ((congrArg ((mapsOf S p).app _) h).trans (mapsOf_toPairs t')))
  have h₂ := (snd_toPairs t).symm.trans ((congrArg ((pullback.snd _ _ :
    families S p ⟶ _).app _) h).trans (snd_toPairs t'))
  obtain ⟨c, s, rfl⟩ : ∃ c s, ofSection c s = t := ⟨_, _, ofSection_simplexSection t⟩
  obtain ⟨c', s', rfl⟩ : ∃ c s, ofSection c s = t' := ⟨_, _, ofSection_simplexSection t'⟩
  obtain rfl : c = c' := h₂
  have h₃ : s.unpack = s'.unpack := congrArg toGrid (familyMap_injective h₁)
  rw [NerveSection.unpack_injective h₃]

/-- Every family of official algebras is the one of a simplex of algebras. -/
theorem exists_toPairs_eq {x : (families S p) _⦋k⦌} (hx : x ∈ (algebras S p).obj (op ⦋k⦌)) :
    ∃ t, (toPairs S p).app (op ⦋k⦌) t = x := by
  obtain ⟨m, hm⟩ := mapSimplex_surjective ((mapsOf S p).app _ x)
  let c : ComposableArrows FinPtd.{u} k := (pullback.snd _ _ : families S p ⟶ _).app _ x
  have hc : mapsOf S p ≫ (ihom _).map (GoodMonoidal.total S) =
      pullback.snd _ _ ≫ (preoperad p).smashMap := pullback.condition
  have h₁ : mapSimplex (m ≫ GoodMonoidal.total S) =
      (preoperad p).smashMap.app (op ⦋k⦌) c := by
    rw [← ihom_map_app_mapSimplex, hm]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋k⦌)) x
  obtain ⟨s, rfl⟩ := exists_familyMap_eq (c := c) m
    (mapSimplex_injective (h₁.trans (smashMap_app (preoperad p) c)))
  have hs := (mem_algebras_iff s hm.symm).1 hx
  have h₂ : familySection (ofSection c (NerveSection.pack (toGrid s) hs)) = s :=
    congrArg ofGrid (NerveSection.unpack_pack (toGrid s) hs)
  exact ⟨ofSection c (NerveSection.pack (toGrid s) hs), pullback_simplex_ext
    ((mapsOf_toPairs _).trans ((congrArg (fun u => mapSimplex (familyMap u)) h₂).trans hm))
    (snd_toPairs _)⟩

variable (S p)

/-- The comparison with the official algebras. -/
def toAlgebras : Export.relativeNerve (GoodMonoidal.diagram (S.shapeAlgebras p)) ⟶
    (algebras S p : SSet.{u}) :=
  Subcomplex.lift (toPairs S p) (by
    rintro ⟨⟨k⟩⟩ _ ⟨t, rfl⟩
    exact (mem_algebras_iff (familySection t) (mapsOf_toPairs t)).2
      (NerveSection.InvertsAtVertices.unpack (simplexSection t)))

/-- The comparison is an isomorphism. -/
theorem isIso_toAlgebras : IsIso (toAlgebras S p) := by
  have (k : SimplexCategoryᵒᵖ) : IsIso ((toAlgebras S p).app k) := by
    obtain ⟨⟨k⟩⟩ := k
    refine (isIso_iff_bijective _).2 ⟨fun t t' h => toPairs_injective (congrArg Subtype.val h),
      fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨t, rfl⟩ := exists_toPairs_eq hx
    exact ⟨t, rfl⟩
  exact NatIso.isIso_of_isIso_app _

/-- **The algebras of a shape are the official ones.**  The relative nerve of the symmetric monoidal
quasicategory of algebras of a shape is isomorphic to the total space of the official algebras of
the ∞-preoperad of the shape. -/
def algebrasIso : Export.relativeNerve (GoodMonoidal.diagram (S.shapeAlgebras p)) ≅
    (algebras S p : SSet.{u}) :=
  have := isIso_toAlgebras S p
  asIso (toAlgebras S p)

/-- The isomorphism lies over the nerve of pointed finite sets. -/
theorem algebrasIso_hom_proj :
    (algebrasIso S p).hom ≫ InfinityPreoperad.algebras.proj (preoperad p) (GoodMonoidal.total S) =
      GoodMonoidal.total (S.shapeAlgebras p) :=
  toPairs_snd S p

variable (φ : X' ⟶ X)

/-- A map of shapes, as a morphism of ∞-preoperads. -/
def shapeMap : preoperad.{u} (φ ≫ p) ⟶ preoperad.{u} p where
  map := SSet.uliftFunctor.map φ
  map_proj := rfl
  map_mem _ he := he

variable {S p} in
/-- The family of a simplex of algebras restricted to another shape. -/
theorem familyMap_restrict
    (t : Export.RelativeNerveSimplex (GoodMonoidal.diagram (S.shapeAlgebras p)) ⦋k⦌) :
    familyMap (familySection (S := S) (p := φ ≫ p) (Monadicity.mapSimplex (Functor.whiskerLeft
      (ULiftHom.down ⋙ FinPtd.toSegal) (S.shapeRestrict p φ)) t)) =
        SSet.uliftFunctor.{u, 0}.map φ ▷ Δ[k] ≫ familyMap (familySection t) := by
  have h := HigherCategory.uliftMap_sectionMap (familySection t) ((Δ[k] : SSet.{0}) ◁ φ)
  exact congrArg (fun f => (HigherCategory.uliftProdIso X' ⦋k⦌).hom ≫
    SSet.uliftFunctor.map (β_ _ _).hom ≫ f ≫ (totalIso S).hom) h.symm

/-- **Restriction of algebras to another shape is the official restriction.** -/
theorem algebrasIso_restrict :
    Monadicity.nerveMapNat (Functor.whiskerLeft (ULiftHom.down ⋙ FinPtd.toSegal)
      (S.shapeRestrict p φ)) ≫ (algebrasIso S (φ ≫ p)).hom =
    (algebrasIso S p).hom ≫
      InfinityPreoperad.algebras.restrict (GoodMonoidal.total S) (shapeMap p φ) := by
  refine SSet.hom_ext fun ⟨⟨k⟩⟩ => ConcreteCategory.hom_ext _ _ fun t =>
    Subtype.ext (pullback_simplex_ext ((mapsOf_toPairs _).trans ?_) ((snd_toPairs _).trans ?_))
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (InfinityPreoperad.families.restrict_fst (GoodMonoidal.total S) (shapeMap p φ)) (op ⦋k⦌))
      ((toPairs S p).app (op ⦋k⦌) t)
    refine (congrArg mapSimplex (familyMap_restrict φ t)).trans (Eq.symm (h.trans ?_))
    refine (congrArg (((MonoidalClosed.pre (SSet.uliftFunctor.{u, 0}.map φ)).app _).app (op ⦋k⦌))
      (mapsOf_toPairs t)).trans ?_
    exact pre_app_mapSimplex _ _
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (InfinityPreoperad.families.restrict_snd (GoodMonoidal.total S) (shapeMap p φ)) (op ⦋k⦌))
      ((toPairs S p).app (op ⦋k⦌) t)
    exact (h.trans (snd_toPairs t)).symm

end Published2.Links.ShapeAlgebras
