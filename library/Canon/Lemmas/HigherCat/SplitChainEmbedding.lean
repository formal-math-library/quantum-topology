import Canon.Lemmas.HigherCat.AlgUpleIso
import Canon.Lemmas.HigherCat.AlgUpleTruthValues
import Canon.Lemmas.HigherCat.ChainSpaceFamilies
import Canon.Lemmas.InfinityCat.TruthValuesSplitComposite

/-!
# Composite algebras of a split pullback as families of chains

In a pullback of the truth values along a functor split into `k` copies of the cut functor, a
chain of composite algebras of shape `I` is a family of `k` chains of composite monotone
predicates on the boxes of `I`, and an equivalence of chains is an identity.  So the uple space of
families of chains, with discrete levels, embeds as the uple space of composite algebras.

## Main results

* `InfinityCat.PropFam.Split.isAlgEmbedding_chainEmbedding`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  HigherCat

namespace InfinityCat.PropFam

/-- Lifts to the pairs with equal families are equal. -/
theorem Pair.lift_congr {B J : Type u} [Category.{0} B] [Category.{0} J] {Φ : B ⥤ FinPtd.{u}}
    {G : J ⥤ B} {fam fam' : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop} (h : fam = fam')
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'), Φ.map (G.map f) a = some a' → fam j a → fam j' a')
    (hfam' : ∀ {j j' : J} (f : j ⟶ j') (a a'),
      Φ.map (G.map f) a = some a' → fam' j a → fam' j' a') :
    Pair.lift G fam hfam = Pair.lift G fam' hfam' := by
  subst h
  rfl

namespace Split

variable {n k : ℕ} {Φ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}} (S : Split Φ (DeltaN.cut.{u} n) k)
  {C C₁ : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (baseMap Φ))
  {t₁ : C₁ ⟶ nerve PropFam.{u}} {p₁ : C₁ ⟶ NDelta.{u} n}
  (sq₁ : IsPullback t₁ p₁ proj.{u} (NDelta.cut.{u} n))

section Pairing

variable (I : Fin n → SimplexCategory) {m : ℕ}

/-- The functor to the pairs of a family of chains of predicates. -/
def chainPair (c : Fin k → ComposableArrows (CompPredLift.{u} n I) m) :
    Fin (m + 1) × (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ Pair Φ where
  obj rx := ⟨(Over.forget (DeltaN.of.{u} I)).op.obj rx.2,
    S.join fun β => boxFam I ((c β).obj rx.1).down.1 rx.2⟩
  map {rx rx'} f := ⟨(Over.forget (DeltaN.of.{u} I)).op.map f.2,
    (S.forall_imp_join_iff (b := (Over.forget (DeltaN.of.{u} I)).op.obj rx.2)
      (b' := (Over.forget (DeltaN.of.{u} I)).op.obj rx'.2) _ _ _).2
      fun β a a' h ha => leOfHom ((c β).map f.1) _
        (boxFam_mono ((c β).obj rx.1).down.2.1 f.2 a a' h ha)⟩
  map_id _ := Subtype.ext ((Over.forget (DeltaN.of.{u} I)).op.map_id _)
  map_comp _ _ := Subtype.ext ((Over.forget (DeltaN.of.{u} I)).op.map_comp _ _)

/-- The map of two variables of a family of chains. -/
noncomputable def chainPairing (c : Fin k → ComposableArrows (CompPredLift.{u} n I) m) :
    NDelta.over.{u} I ⊗ (Δ[m] : SSet.{u}) ⟶ C :=
  nerveChain (S.chainPair I c) ≫ pairMap sq

/-- The map of two variables of a family of chains lies over the projection. -/
theorem chainPairing_comp (c : Fin k → ComposableArrows (CompPredLift.{u} n I) m) :
    S.chainPairing sq I c ≫ p = fst _ _ ≫ NDelta.overProj I :=
  (Category.assoc _ _ _).trans ((congrArg (nerveChain (S.chainPair I c) ≫ ·)
    (pairMap_comp_snd sq)).trans
    (nerveChain_snd_comp (m := m) (Over.forget (DeltaN.of.{u} I)).op))

/-- The components of the map of a family of chains are the maps of the chains. -/
theorem chainPairing_comp_component (c : Fin k → ComposableArrows (CompPredLift.{u} n I) m)
    (β : Fin k) :
    S.chainPairing sq I c ≫ S.component sq sq₁ β = HigherCat.chainPairing sq₁ I (c β) := by
  let G : Fin (m + 1) × (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ (DeltaN.{u} n)ᵒᵖ :=
    CategoryTheory.Prod.snd _ _ ⋙ (Over.forget (DeltaN.of.{u} I)).op
  let fam₁ : ∀ rx, Fin ((DeltaN.cut.{u} n).obj (G.obj rx)).card → Prop :=
    fun rx => boxFam I ((c β).obj rx.1).down.1 rx.2
  let F := PropFam.chainPair I (fun r => ((c β).obj r).down.1) (fun r => ((c β).obj r).down.2.1)
    fun _ _ h => leOfHom ((c β).map (homOfLE h))
  have e : S.chainPair I c ⋙ S.pairComponent β = F :=
    Pair.lift_congr (G := G) (fam' := fam₁)
      (fam := fun rx => S.restr (S.join (b := G.obj rx) fun β' =>
        boxFam I ((c β').obj rx.1).down.1 rx.2) β)
      (funext fun rx => congrFun (S.restr_join (b := G.obj rx) _) β)
      (fun f => ((S.chainPair I c ⋙ S.pairComponent β).map f).2) fun f => (F.map f).2
  have e' : nerveChain (S.chainPair I c) ≫ nerveMap (S.pairComponent β) = nerveChain F :=
    e ▸ rfl
  exact (Category.assoc _ _ _).trans
    ((congrArg (nerveChain (S.chainPair I c) ≫ ·) (S.pairMap_comp_component sq sq₁ β)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pairMap (Φ := DeltaN.cut n) sq₁) e')))

include sq₁ in
/-- Over each vertex of the simplex the map of a family of chains is a composite algebra. -/
theorem range_curry_chainPairing_le (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (i : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p i r → HasGoodRelativeTensorProducts r)
    (c : Fin k → ComposableArrows (CompPredLift.{u} n I) m) :
    Subcomplex.range (MonoidalClosed.curry (S.chainPairing sq I c)) ≤ compositeAlg p I := by
  have key : ∀ y : (Δ[m] : SSet.{u}) _⦋0⦌, DeltaAlg.IsComposite p I
      ((homVertexEquiv _ C).symm ((MonoidalClosed.curry (S.chainPairing sq I c)).app _ y)) :=
    fun y => by
      obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      rw [homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry]
      refine (S.isComposite_iff sq sq₁ hp hgood _).2 ⟨?_, fun β => ?_⟩
      · exact (Category.assoc _ _ _).trans ((congrArg (CartesianMonoidalCategory.lift (𝟙 _)
          (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ ·) (S.chainPairing_comp sq I c)).trans
          ((lift_fst_assoc _ _ _).trans (Category.id_comp _)))
      · rw [Category.assoc, S.chainPairing_comp_component,
          HigherCat.lift_const_comp_chainPairing]
        exact (isComposite_boxAlg_iff sq₁ _).2 ((c β).obj r).down.2.2
  refine le_inf (le_inf ?_ ?_) ?_
  · exact range_le_fibre _ _ _ (curry_comp_of_comp_eq p _ _ (S.chainPairing_comp sq I c))
  · exact range_le_fullSubcomplex _ fun y => (key y).2.2.1
  · exact range_le_fullSubcomplex _ key

include sq in
/-- Maps to the simplicial set of composite algebras that agree on vertices are equal. -/
theorem compositeAlg_hom_ext {Y : SSet.{u}} (f g : Y ⟶ (compositeAlg p I : SSet.{u}))
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  rw [← cancel_mono (compositeAlg p I).ι]
  refine ihom_hom_ext_over p (fun Y f g h hv => pull_hom_ext sq h hv) _ _ ?_ fun y => ?_
  · rw [Category.assoc, Category.assoc, compositeAlg_ι_comp, comp_const, comp_const]
  · exact congrArg ((compositeAlg p I).ι.app _) (h y)

/-- The map of the component `β` between the simplicial sets of composite algebras. -/
noncomputable def compositeAlgComponent (β : Fin k) :
    (compositeAlg p I : SSet.{u}) ⟶ compositeAlg p₁ I :=
  Subcomplex.lift ((compositeAlg p I).ι ≫ (ihom (NDelta.over.{u} I)).map (S.component sq sq₁ β))
    (by
      have key : ∀ y : (compositeAlg p I : SSet.{u}) _⦋0⦌, DeltaAlg.IsComposite p₁ I
          ((homVertexEquiv _ C₁).symm (((compositeAlg p I).ι ≫
            (ihom (NDelta.over.{u} I)).map (S.component sq sq₁ β)).app _ y)) := fun y => by
        obtain ⟨A, hA⟩ := (homVertexEquiv (NDelta.over.{u} I) C).surjective
          ((compositeAlg p I).ι.app _ y)
        have hy : (compositeAlg p I).ι.app _ y ∈ (compositeAlg p I).obj (op ⦋0⦌) := y.2
        rw [← hA] at hy
        have e : ((compositeAlg p I).ι ≫
            (ihom (NDelta.over.{u} I)).map (S.component sq sq₁ β)).app _ y =
            homVertexEquiv _ _ (A ≫ S.component sq sq₁ β) :=
          (congrArg (((ihom (NDelta.over.{u} I)).map (S.component sq sq₁ β)).app _) hA.symm).trans
            (homVertexEquiv_comp _ _).symm
        rw [e, Equiv.symm_apply_apply]
        exact S.isComposite_comp_component sq sq₁
          ((homVertexEquiv_mem_compositeAlg_iff p I A).1 hy) β
      refine le_inf (le_inf ?_ ?_) ?_
      · refine range_le_fibre _ _ _ ?_
        rw [Category.assoc, ← Functor.map_comp]
        exact (congrArg (fun φ => (compositeAlg p I).ι ≫ (ihom (NDelta.over.{u} I)).map φ)
          (S.component_comp sq sq₁ β)).trans (compositeAlg_ι_comp I p)
      · exact range_le_fullSubcomplex _ fun y => (key y).2.2.1
      · exact range_le_fullSubcomplex _ key)

include S sq sq₁ in
/-- The two ends of an invertible edge of the simplicial set of composite algebras are equal. -/
theorem eq_of_isInvertibleEdge_compositeAlg {x y : (compositeAlg p I : SSet.{u}) _⦋0⦌}
    (e : Edge x y) (he : IsInvertibleEdge e) : x = y := by
  obtain ⟨A, hA⟩ := (homVertexEquiv (NDelta.over.{u} I) C).surjective
    ((compositeAlg p I).ι.app _ x)
  obtain ⟨B, hB⟩ := (homVertexEquiv (NDelta.over.{u} I) C).surjective
    ((compositeAlg p I).ι.app _ y)
  have hxm : (compositeAlg p I).ι.app _ x ∈ (compositeAlg p I).obj (op ⦋0⦌) := x.2
  have hym : (compositeAlg p I).ι.app _ y ∈ (compositeAlg p I).obj (op ⦋0⦌) := y.2
  rw [← hA] at hxm
  rw [← hB] at hym
  have hA' := ((homVertexEquiv_mem_compositeAlg_iff p I A).1 hxm).2.2.1.1
  have hB' := ((homVertexEquiv_mem_compositeAlg_iff p I B).1 hym).2.2.1.1
  refine Subtype.ext (hA.symm.trans ((congrArg (homVertexEquiv _ _) ?_).trans hB))
  refine S.hom_ext sq (Ψ := DeltaN.cut n) sq₁ (hA'.trans hB'.symm) fun β => ?_
  apply (homVertexEquiv _ _).injective
  rw [homVertexEquiv_comp, homVertexEquiv_comp, hA, hB]
  exact congrArg Subtype.val (HigherCat.eq_of_isInvertibleEdge_compositeAlg I sq₁
    (e.map (S.compositeAlgComponent sq sq₁ I β)) (he.map _))

end Pairing

/-! ### The embedding -/

section Embedding

/-- The vertex of the level `K` of the uple space of all maps of a family of chains. -/
noncomputable def chainVertex (K : Fin (n + 1) → SimplexCategory)
    (c : Fin k → (chainType.{u} n).obj (op K)) : (((algAmbient n).obj C).obj (op K)) _⦋0⦌ :=
  homVertexEquiv _ _ (MonoidalClosed.curry
    (S.chainPairing sq ((initFunctor n).obj K) (m := (K (Fin.last n)).len) c))

include sq₁ in
/-- Different families of chains give different vertices. -/
theorem chainVertex_injective (K : Fin (n + 1) → SimplexCategory) :
    Function.Injective (S.chainVertex sq K) := by
  intro c c' h
  have h1 : S.chainPairing sq ((initFunctor n).obj K) (m := (K (Fin.last n)).len) c =
      S.chainPairing sq ((initFunctor n).obj K) (m := (K (Fin.last n)).len) c' :=
    MonoidalClosed.curry_injective ((homVertexEquiv _ _).injective h)
  funext β
  refine predChainVertex_injective sq₁ K (congrArg (homVertexEquiv _ _)
    (congrArg MonoidalClosed.curry ?_))
  exact (S.chainPairing_comp_component sq sq₁ _ c β).symm.trans
    ((congrArg (· ≫ S.component sq sq₁ β) h1).trans
      (S.chainPairing_comp_component sq sq₁ _ c' β))

include sq₁ in
/-- The structure maps of the uple space of all maps send the vertex of a family of chains to
the vertex of the family of restricted chains. -/
theorem map_chainVertex {K K' : Fin (n + 1) → SimplexCategory} (f : K ⟶ K')
    (c : Fin k → (chainType.{u} n).obj (op K')) :
    (((algAmbient n).obj C).map f.op).app _ (S.chainVertex sq K' c) =
      S.chainVertex sq K (fun β => (chainType.{u} n).map f.op (c β)) := by
  have h1 : (((algAmbient n).obj C).map f.op).app _ (S.chainVertex sq K' c) =
      homVertexEquiv _ _ (stdSimplex.{u}.map (f (Fin.last n)) ≫
        MonoidalClosed.curry (S.chainPairing sq ((initFunctor n).obj K')
          (m := (K' (Fin.last n)).len) c) ≫
        (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map f))).app
          C) := rfl
  refine h1.trans (congrArg (homVertexEquiv _ _) ?_)
  refine ((congrArg (stdSimplex.{u}.map (f (Fin.last n)) ≫ ·)
    (MonoidalClosed.curry_pre_app _ _)).trans (MonoidalClosed.curry_natural_left _ _).symm).trans
      (congrArg MonoidalClosed.curry ?_)
  refine S.hom_ext sq (Ψ := DeltaN.cut n) sq₁ ?_ fun β => ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((congrArg (fun φ => _ ≫ _ ≫ φ) (S.chainPairing_comp sq _ c)).trans
        (Eq.trans ?_ (S.chainPairing_comp sq _ _).symm)))
    rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((congrArg (fun φ => _ ≫ _ ≫ φ) (S.chainPairing_comp_component sq sq₁ _ c β)).trans
        (Eq.trans ?_ (S.chainPairing_comp_component sq sq₁ _ _ β).symm)))
    exact HigherCat.whisker_comp_chainPairing sq₁ ((initFunctor n).map f)
      (m := (K (Fin.last n)).len) (m' := (K' (Fin.last n)).len) (f (Fin.last n)) (c β)

/-- The map from the uple space of families of chains to the uple space of all maps. -/
noncomputable def chainEmbedding :
    (chainType.{u} n ⋙ typePower k) ⋙ discrete ⟶ (algAmbient n).obj C where
  app K := discreteVertexMap (S.chainVertex sq K.unop)
  naturality K K' f := discrete_source_hom_ext fun c => by
    have h1 : (discreteVertexMap (S.chainVertex sq K'.unop)).app (op ⦋0⦌)
        ((chainType.{u} n ⋙ typePower k).map f c) =
          S.chainVertex sq K'.unop ((chainType.{u} n ⋙ typePower k).map f c) :=
      discreteVertexMap_app_zero _ _
    have h2 : (((algAmbient n).obj C).map f).app (op ⦋0⦌)
        ((discreteVertexMap (S.chainVertex sq K.unop)).app (op ⦋0⦌) c) =
        S.chainVertex sq K'.unop ((chainType.{u} n ⋙ typePower k).map f c) :=
      (congrArg ((((algAmbient n).obj C).map f).app (op ⦋0⦌))
        (discreteVertexMap_app_zero _ _)).trans (S.map_chainVertex sq
          (isPullback_deltaProj n) f.unop c)
    exact h1.trans h2.symm

include sq₁ in
/-- Every chain of maps of composite algebras is that of a family of chains. -/
theorem exists_chainVertex_eq (K : Fin (n + 1) → SimplexCategory)
    (v : ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
      (compositeAlg p ((initFunctor n).obj K) : SSet.{u})) _⦋0⦌) :
    ∃ c, S.chainVertex sq K c = ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map
      (compositeAlg p ((initFunctor n).obj K)).ι).app _ v := by
  obtain ⟨g, rfl⟩ := (homVertexEquiv _ _).surjective v
  let I := (initFunctor n).obj K
  choose c hc using fun β => exists_predChainVertex_eq sq₁ K
    (homVertexEquiv _ _ (g ≫ S.compositeAlgComponent sq sq₁ I β))
  refine ⟨c, (congrArg (homVertexEquiv _ _) ?_).trans (homVertexEquiv_comp _ _)⟩
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry]
  refine S.hom_ext sq (Ψ := DeltaN.cut n) sq₁ ((S.chainPairing_comp sq I c).trans
    (uncurry_comp_of_comp_eq_const p _ _ ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) (compositeAlg_ι_comp I p)).trans (comp_const _ _)))).symm) fun β => ?_
  refine (S.chainPairing_comp_component sq sq₁ I c β).trans
    (MonoidalClosed.curry_injective ?_)
  apply (homVertexEquiv _ _).injective
  refine (hc β).trans ((homVertexEquiv_comp _ _).symm.trans (congrArg (homVertexEquiv _ _) ?_))
  refine Eq.trans ?_ (MonoidalClosed.curry_natural_right _ _).symm
  refine Eq.trans ?_ (congrArg (fun φ => φ ≫ (ihom (NDelta.over.{u} I)).map (S.component sq sq₁ β))
    (MonoidalClosed.curry_uncurry _).symm)
  exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (Subcomplex.lift_ι _ _)).trans
    (Category.assoc _ _ _).symm)

include sq₁ in
/-- The families of chains, with discrete levels, embed as the uple space of composite
algebras. -/
theorem isAlgEmbedding_chainEmbedding (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (i : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p i r → HasGoodRelativeTensorProducts r) :
    IsAlgEmbedding p (S.chainEmbedding sq) := by
  intro K
  have hS : ∀ (Y : SSet.{u}) (f g : Y ⟶ (compositeAlg p ((initFunctor n).obj K) : SSet.{u})),
      (∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) → f = g :=
    fun Y f g h => compositeAlg_hom_ext sq _ f g h
  refine ⟨mono_discreteVertexMap (S.chainVertex_injective sq sq₁ K), le_antisymm ?_ ?_⟩
  · rintro Δ _ ⟨c, rfl⟩
    refine (algLevel p ((initFunctor n).obj K) (K (Fin.last n))).map _ ?_
    let g : stdSimplex.{u}.obj (K (Fin.last n)) ⟶
        (compositeAlg p ((initFunctor n).obj K) : SSet.{u}) :=
      Subcomplex.lift (MonoidalClosed.curry (S.chainPairing sq ((initFunctor n).obj K)
        (m := (K (Fin.last n)).len) c))
        (S.range_curry_chainPairing_le sq sq₁ _ hp hgood c)
    exact ⟨⟨homVertexEquiv _ _ g, vertex_mem_core _ _⟩, rfl⟩
  · rintro Δ _ ⟨s, rfl⟩
    have hx := eq_map_const_of_mem_core
      (fun Y f g h => ihom_hom_ext_of_forall_app_eq hS f g h)
      (fun x y e he => eq_of_isInvertibleEdge_ihom hS
        (fun _ _ => S.eq_of_isInvertibleEdge_compositeAlg sq sq₁ ((initFunctor n).obj K)) e he)
      s.1 s.2
    obtain ⟨c, hc⟩ := S.exists_chainVertex_eq sq sq₁ K
      (((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
        (compositeAlg p ((initFunctor n).obj K) : SSet.{u})).map
          (SimplexCategory.const ⦋0⦌ Δ.unop 0).op s.1)
    refine ⟨c, ?_⟩
    have h1 : ((S.chainEmbedding sq).app (op K)).app Δ c =
        (((algAmbient n).obj C).obj (op K)).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
          (S.chainVertex sq K c) := rfl
    exact h1.trans ((congrArg _ hc).trans ((NatTrans.naturality_apply
      ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map
        (compositeAlg p ((initFunctor n).obj K)).ι)
      (SimplexCategory.const Δ.unop ⦋0⦌ 0).op _).symm.trans
        (congrArg (((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map
          (compositeAlg p ((initFunctor n).obj K)).ι).app Δ) hx.symm)))

end Embedding

end Split

end InfinityCat.PropFam
