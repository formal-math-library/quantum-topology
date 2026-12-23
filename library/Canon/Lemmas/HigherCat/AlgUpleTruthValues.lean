import Canon.HigherCat.AlgUple
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.ChainSpace
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.TruthValuesPower
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.TruthValuesChains

/-!
# The uple space of composite algebras of the truth values

In a pullback `p` of the symmetric monoidal infinity-category of truth values along the nerve
of the cut functor, the truth values with `n` compatible tensor products, all of them the
disjunction, a composite algebra of shape `I` is a composite monotone predicate on the boxes of
`I`, a chain of maps of composite algebras is a chain of implications, and an equivalence of
chains is an identity.  So the uple space of composite algebras of `p` is the uple space of
chains of composite monotone predicates, with discrete levels.

## Main definitions and results

* `HigherCat.ihom_hom_ext_over`: maps to a simplicial set of maps, over a base, are determined
  by their vertices if maps to the target over the base are.
* `HigherCat.compositeAlg_hom_ext`, `HigherCat.eq_of_isInvertibleEdge_compositeAlg`: maps to the
  simplicial set of composite algebras of truth values are determined by their vertices, and
  its invertible edges are loops.
* `HigherCat.chainEmbedding`, `HigherCat.isAlgEmbedding_chainEmbedding`: the map sending a
  chain of predicates to the chain of maps of algebras that it gives embeds the chains as the
  uple space of composite algebras.
* `HigherCat.isAlgUple_chainSpace`: the uple space of chains of composite monotone predicates
  is the uple space of composite algebras.
* `HigherCat.not_isNFoldSegal_chainSpace_succ`: with at least one tensor product it is not a
  fold Segal space, since the implication from `False` to `True` is a map of algebras that is
  not an identity.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace HigherCat

/-! ### Maps to a simplicial set of maps, over a base -/

section Relative

variable {A T B Z : SSet.{u}}

/-- If two maps to `T` with the same composite to `B` are equal as soon as they agree on
vertices, then two maps to the simplicial set of maps from `A` to `T` with the same composite
to the simplicial set of maps from `A` to `B` are equal as soon as they agree on vertices. -/
theorem ihom_hom_ext_over (q : T ⟶ B)
    (hT : ∀ (Y : SSet.{u}) (f g : Y ⟶ T), f ≫ q = g ≫ q →
      (∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) → f = g)
    (f g : Z ⟶ (ihom A).obj T) (hq : f ≫ (ihom A).map q = g ≫ (ihom A).map q)
    (h : ∀ z : Z _⦋0⦌, f.app _ z = g.app _ z) : f = g := by
  apply MonoidalClosed.uncurry_injective
  refine hT _ _ _ ?_ ?_
  · rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, hq]
  · rintro ⟨a, z⟩
    rw [app_pair_eq_lift_const_comp_app, app_pair_eq_lift_const_comp_app,
      ← homVertexEquiv_symm_app, ← homVertexEquiv_symm_app, h z]

/-- The constant map at the vertex of a map `π` from `A` to `T`, to the simplicial set of maps
from `A` to `T`, is the map of two variables that forgets the second and applies `π`. -/
theorem const_homVertexEquiv (π : A ⟶ T) :
    (SSet.const (homVertexEquiv A T π) : Z ⟶ (ihom A).obj T) =
      MonoidalClosed.curry (fst A Z ≫ π) := by
  have h0 : homVertexEquiv A T π = yonedaEquiv (MonoidalClosed.curry (fst A Δ[0] ≫ π)) := by
    apply Functor.functorHom_ext
    intro Y f
    rfl
  have h1 : MonoidalClosed.curry (fst A Δ[0] ≫ π) =
      SSet.const (yonedaEquiv (MonoidalClosed.curry (fst A Δ[0] ≫ π))) :=
    yonedaEquiv.injective (yonedaEquiv_const _).symm
  have h2 : (SSet.const (homVertexEquiv A T π) : Z ⟶ (ihom A).obj T) =
      stdSimplex.isTerminalObj₀.from Z ≫ MonoidalClosed.curry (fst A Δ[0] ≫ π) := by
    rw [h1, comp_const, ← h0]
  rw [h2, ← MonoidalClosed.curry_natural_left, ← Category.assoc, whiskerLeft_fst]

/-- The map of two variables of a map to the simplicial set of maps from `A` to `T` whose
composite to the simplicial set of maps from `A` to `B` is constant at the vertex of `π` lies
over `π`. -/
theorem uncurry_comp_of_comp_eq_const (q : T ⟶ B) (π : A ⟶ B) (f : Z ⟶ (ihom A).obj T)
    (h : f ≫ (ihom A).map q = SSet.const (homVertexEquiv A B π)) :
    MonoidalClosed.uncurry f ≫ q = fst A Z ≫ π := by
  rw [← MonoidalClosed.uncurry_natural_right, h, const_homVertexEquiv,
    MonoidalClosed.uncurry_curry]

/-- The map to the simplicial set of maps from `A` to `T` of a map of two variables lying over
`π` has constant composite to the simplicial set of maps from `A` to `B`, at the vertex of
`π`. -/
theorem curry_comp_of_comp_eq (q : T ⟶ B) (π : A ⟶ B) (G : A ⊗ Z ⟶ T)
    (h : G ≫ q = fst A Z ≫ π) :
    MonoidalClosed.curry G ≫ (ihom A).map q = SSet.const (homVertexEquiv A B π) := by
  rw [const_homVertexEquiv, ← h, MonoidalClosed.curry_natural_right]

end Relative

/-! ### The simplicial set of composite algebras of truth values -/

section CompositeAlg

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (I : Fin n → SimplexCategory)

/-- The inclusion of the simplicial set of composite algebras of shape `I`, followed by
composition with `p`, is constant at the vertex of the projection from the nerve of the
opposite of `Δⁿ_{/I}`. -/
theorem compositeAlg_ι_comp (p : C ⟶ NDelta.{u} n) :
    (compositeAlg p I).ι ≫ (ihom (NDelta.over.{u} I)).map p =
      SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} I)) := by
  have hle : compositeAlg p I ≤ fibre ((ihom (NDelta.over.{u} I)).map p)
      (homVertexEquiv _ _ (NDelta.overProj.{u} I)) := fun Δ s hs => hs.1.1
  rw [← Subcomplex.homOfLE_ι hle, Category.assoc, fibre_ι_comp, comp_const]

variable (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n))

include sq in
/-- In a pullback of the truth values along the nerve of the cut functor, two maps to the
simplicial set of composite algebras of shape `I` that agree on vertices are equal. -/
theorem compositeAlg_hom_ext {Y : SSet.{u}} (f g : Y ⟶ (compositeAlg p I : SSet.{u}))
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  rw [← cancel_mono (compositeAlg p I).ι]
  refine ihom_hom_ext_over p
    (fun Y f g h hv => PropFam.pull_hom_ext (Φ := DeltaN.cut n) sq h hv) _ _ ?_ fun y => ?_
  · rw [Category.assoc, Category.assoc, compositeAlg_ι_comp, comp_const, comp_const]
  · exact congrArg ((compositeAlg p I).ι.app _) (h y)

include sq in
/-- In a pullback of the truth values along the nerve of the cut functor, the two ends of an
invertible edge of the simplicial set of composite algebras of shape `I` are equal: two maps
of algebras in opposite directions are implications in both directions. -/
theorem eq_of_isInvertibleEdge_compositeAlg {x y : (compositeAlg p I : SSet.{u}) _⦋0⦌}
    (e : Edge x y) (he : IsInvertibleEdge e) : x = y := by
  obtain ⟨g, -, -, -⟩ := he
  have hp : ∀ z : (compositeAlg p I : SSet.{u}) _⦋0⦌,
      (homVertexEquiv _ C).symm ((compositeAlg p I).ι.app _ z) ≫ p = NDelta.overProj.{u} I :=
    fun z => by
      have hz : (compositeAlg p I).ι.app _ z ∈ (compositeAlg p I).obj (op ⦋0⦌) := z.2
      rw [← (homVertexEquiv _ C).apply_symm_apply ((compositeAlg p I).ι.app _ z)] at hz
      exact ((homVertexEquiv_mem_compositeAlg_iff p I _).1 hz).2.2.1.1
  have hι : (compositeAlg p I).ι.app _ x = (compositeAlg p I).ι.app _ y := by
    apply (homVertexEquiv _ C).symm.injective
    refine PropFam.pull_hom_ext (Φ := DeltaN.cut n) sq ((hp x).trans (hp y).symm) fun a => ?_
    let F : (compositeAlg p I : SSet.{u}) ⟶ C :=
      lift (SSet.const a) (𝟙 _) ≫ MonoidalClosed.uncurry (compositeAlg p I).ι
    have hF : F ≫ p = SSet.const ((NDelta.overProj.{u} I).app _ a) := by
      rw [Category.assoc, uncurry_comp_of_comp_eq_const p _ _ (compositeAlg_ι_comp I p),
        lift_fst_assoc, const_comp]
    have key : ∀ z : (compositeAlg p I : SSet.{u}) _⦋0⦌, F.app _ z =
        ((homVertexEquiv _ C).symm ((compositeAlg p I).ι.app _ z)).app _ a := fun z => by
      rw [homVertexEquiv_symm_app]
      exact lift_const_comp_app_comm _ a z
    rw [← key x, ← key y]
    exact PropFam.app_eq_of_comp_eq_const (Φ := DeltaN.cut n) sq F _ hF e g
  exact Subtype.ext hι

end CompositeAlg

end HigherCat

namespace HigherCat

open InfinityCat.PropFam

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n))

/-! ### The map of two variables of a chain -/

section ChainMap

variable (I : Fin n → SimplexCategory) {m : ℕ}

/-- The map of two variables of a chain of composite predicates on the boxes of `I`: over the
`r`-th vertex of the simplex it is the algebra of the `r`-th predicate. -/
noncomputable def chainPairing (c : ComposableArrows (CompPredLift.{u} n I) m) :
    NDelta.over.{u} I ⊗ (Δ[m] : SSet.{u}) ⟶ C :=
  chainMap sq I (fun r => (c.obj r).down.1) (fun r => (c.obj r).down.2.1)
    fun _ _ h => leOfHom (c.map (homOfLE h))

/-- The map of two variables of a chain lies over the projection from the nerve of the
opposite of `Δⁿ_{/I}`. -/
theorem chainPairing_comp (c : ComposableArrows (CompPredLift.{u} n I) m) :
    chainPairing sq I c ≫ p = fst _ _ ≫ NDelta.overProj I :=
  chainMap_comp sq I _ _ _

/-- Over the `r`-th vertex of the simplex, the map of two variables of a chain is the algebra
of the `r`-th predicate of the chain. -/
theorem lift_const_comp_chainPairing (c : ComposableArrows (CompPredLift.{u} n I) m)
    (r : Fin (m + 1)) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ chainPairing sq I c =
      boxAlg sq I (c.obj r).down.1 (c.obj r).down.2.1 :=
  lift_const_comp_chainMap sq I _ _ _ r

/-- The map to the simplicial set of maps given by a chain of composite predicates lands in
the simplicial set of composite algebras. -/
theorem range_curry_chainPairing_le (c : ComposableArrows (CompPredLift.{u} n I) m) :
    Subcomplex.range (MonoidalClosed.curry (chainPairing sq I c)) ≤ compositeAlg p I := by
  have key : ∀ y : (Δ[m] : SSet.{u}) _⦋0⦌, DeltaAlg.IsComposite p I
      ((homVertexEquiv _ C).symm ((MonoidalClosed.curry (chainPairing sq I c)).app _ y)) :=
    fun y => by
      obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      rw [homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry, lift_const_comp_chainPairing]
      exact (isComposite_boxAlg_iff sq _).2 (c.obj r).down.2.2
  refine le_inf (le_inf ?_ ?_) ?_
  · exact range_le_fibre _ _ _ (curry_comp_of_comp_eq p _ _ (chainPairing_comp sq I c))
  · exact range_le_fullSubcomplex _ fun y => (key y).2.2.1
  · exact range_le_fullSubcomplex _ key

/-- Restricting the map of two variables of a chain of composite predicates on the boxes of
`I'` along a morphism `g` from `I` to `I'` and a map `φ` of simplices gives the map of two
variables of the chain restricted along `g` and reindexed along `φ`. -/
theorem whisker_comp_chainPairing {I I' : Fin n → SimplexCategory} (g : I ⟶ I') {m m' : ℕ}
    (φ : ⦋m⦌ ⟶ ⦋m'⦌) (c : ComposableArrows (CompPredLift.{u} n I') m') :
    NDelta.over.{u} I ◁ stdSimplex.{u}.map φ ≫
        nerveMap (Over.map ((DeltaN.lift.{u} n).map g)).op ▷ (Δ[m'] : SSet.{u}) ≫
          chainPairing sq I' c =
      chainPairing sq I ((nerveMap (CompPredLift.restrict.{u}
        ((DeltaN.lift.{u} n).map g)).monotone.functor).app (op ⦋m⦌)
        ((nerve (CompPredLift.{u} n I')).map φ.op c)) :=
  (congrArg (NDelta.over.{u} I ◁ stdSimplex.{u}.map φ ≫ ·)
    (whiskerRight_comp_chainMap sq ((DeltaN.lift.{u} n).map g) _ _ _)).trans
      (whiskerLeft_comp_chainMap sq I φ _ _ _)

end ChainMap

/-! ### The embedding of the chains -/

section Embedding

/-- The vertex of the level `K` of the uple space of all maps given by a chain of composite
predicates. -/
noncomputable def predChainVertex (K : Fin (n + 1) → SimplexCategory)
    (c : (chainType.{u} n).obj (op K)) : (((algAmbient n).obj C).obj (op K)) _⦋0⦌ :=
  homVertexEquiv _ _ (MonoidalClosed.curry
    (chainPairing sq ((initFunctor n).obj K) (m := (K (Fin.last n)).len) c))

/-- Different chains give different vertices. -/
theorem predChainVertex_injective (K : Fin (n + 1) → SimplexCategory) :
    Function.Injective (predChainVertex sq K) := by
  intro c c' h
  have h1 : chainPairing sq ((initFunctor n).obj K) (m := (K (Fin.last n)).len) c =
      chainPairing sq ((initFunctor n).obj K) (m := (K (Fin.last n)).len) c' :=
    MonoidalClosed.curry_injective ((homVertexEquiv _ _).injective h)
  refine functor_ext_of_preorder fun r => ?_
  have h2 := (lift_const_comp_chainPairing sq ((initFunctor n).obj K) c r).symm.trans
    ((congrArg (fun G => lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ G) h1).trans
      (lift_const_comp_chainPairing sq ((initFunctor n).obj K) c' r))
  exact congrArg ULift.up (Subtype.ext (boxAlg_injective sq _ h2))

/-- The structure maps of the uple space of all maps send the vertex of a chain to the vertex
of the chain restricted along the first `n` coordinates and reindexed along the last. -/
theorem map_predChainVertex {K K' : Fin (n + 1) → SimplexCategory} (f : K ⟶ K')
    (c : (chainType.{u} n).obj (op K')) :
    (((algAmbient n).obj C).map f.op).app _ (predChainVertex sq K' c) =
      predChainVertex sq K ((chainType.{u} n).map f.op c) := by
  have h1 : (((algAmbient n).obj C).map f.op).app _ (predChainVertex sq K' c) =
      homVertexEquiv _ _ (stdSimplex.{u}.map (f (Fin.last n)) ≫
        MonoidalClosed.curry (chainPairing sq ((initFunctor n).obj K')
          (m := (K' (Fin.last n)).len) c) ≫
        (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map f))).app
          C) := rfl
  refine h1.trans (congrArg (homVertexEquiv _ _) ?_)
  refine ((congrArg (stdSimplex.{u}.map (f (Fin.last n)) ≫ ·)
    (MonoidalClosed.curry_pre_app _ _)).trans (MonoidalClosed.curry_natural_left _ _).symm).trans
      (congrArg MonoidalClosed.curry ?_)
  exact whisker_comp_chainPairing sq ((initFunctor n).map f) (m := (K (Fin.last n)).len)
    (m' := (K' (Fin.last n)).len) (f (Fin.last n)) c

/-- The map from the uple space of chains of composite predicates, with discrete levels, to
the uple space of all maps, that sends a chain to its vertex. -/
noncomputable def chainEmbedding : chainSpace.{u} n ⟶ (algAmbient n).obj C where
  app K := discreteVertexMap (predChainVertex sq K.unop)
  naturality K K' f := discrete_source_hom_ext fun c => by
    have h1 : (discreteVertexMap (predChainVertex sq K'.unop)).app (op ⦋0⦌)
        ((chainType.{u} n).map f c) = predChainVertex sq K'.unop ((chainType.{u} n).map f c) :=
      discreteVertexMap_app_zero _ _
    have h2 : (((algAmbient n).obj C).map f).app (op ⦋0⦌)
        ((discreteVertexMap (predChainVertex sq K.unop)).app (op ⦋0⦌) c) =
        predChainVertex sq K'.unop ((chainType.{u} n).map f c) :=
      (congrArg ((((algAmbient n).obj C).map f).app (op ⦋0⦌))
        (discreteVertexMap_app_zero _ _)).trans (map_predChainVertex sq f.unop c)
    exact h1.trans h2.symm

/-- Every chain of maps of composite algebras is the chain of a chain of composite
predicates: its algebras are the algebras of monotone predicates on boxes, composite because
the algebras are, and its maps are implications. -/
theorem exists_predChainVertex_eq (K : Fin (n + 1) → SimplexCategory)
    (v : ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
      (compositeAlg p ((initFunctor n).obj K) : SSet.{u})) _⦋0⦌) :
    ∃ c, predChainVertex sq K c = ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map
      (compositeAlg p ((initFunctor n).obj K)).ι).app _ v := by
  obtain ⟨g, rfl⟩ := (homVertexEquiv _ _).surjective v
  let G : NDelta.over.{u} ((initFunctor n).obj K) ⊗ (Δ[(K (Fin.last n)).len] : SSet.{u}) ⟶ C :=
    MonoidalClosed.uncurry (g ≫ (compositeAlg p ((initFunctor n).obj K)).ι)
  have hG : G ≫ p = fst _ _ ≫ NDelta.overProj ((initFunctor n).obj K) :=
    uncurry_comp_of_comp_eq_const p _ _
      ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (compositeAlg_ι_comp _ p)).trans
        (comp_const _ _)))
  have hcomp : ∀ r : Fin ((K (Fin.last n)).len + 1), DeltaAlg.IsComposite p
      ((initFunctor n).obj K) (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ G) :=
    fun r => by
      have hz : (g ≫ (compositeAlg p ((initFunctor n).obj K)).ι).app _
          (stdSimplex.obj₀Equiv.symm r) ∈
            (compositeAlg p ((initFunctor n).obj K)).obj (op ⦋0⦌) :=
        (g.app _ (stdSimplex.obj₀Equiv.symm r)).2
      rw [← (homVertexEquiv _ C).apply_symm_apply ((g ≫ (compositeAlg p _).ι).app _ _)] at hz
      exact (homVertexEquiv_symm_app _ _) ▸ (homVertexEquiv_mem_compositeAlg_iff p _ _).1 hz
  obtain ⟨P, hmono, hle, hGP⟩ := exists_eq_chainMap sq _ G hG fun r => (hcomp r).2.2.1
  have hcl : ∀ r ξ, P r ξ → ∃ (a : DeltaN.ActCell ξ) (c : DeltaN.Cell a.mid.shape),
      P r (DeltaN.cellHom.{u} a.mid.shape c ≫ a.cell) := fun r =>
    (isComposite_boxAlg_iff sq (hmono r)).1
      ((lift_const_comp_chainMap sq _ P hmono hle r) ▸ hGP ▸ hcomp r)
  refine ⟨(Monotone.functor (f := fun r => (ULift.up ⟨P r, hmono r, hcl r⟩ :
    CompPredLift.{u} n ((initFunctor n).obj K))) fun r r' h => hle r r' h), ?_⟩
  exact congrArg (homVertexEquiv _ _) ((congrArg MonoidalClosed.curry hGP.symm).trans
    (MonoidalClosed.curry_uncurry _))

/-- In a pullback of the truth values along the nerve of the cut functor, the map that sends
a chain of composite predicates to its vertex embeds the uple space of chains, with discrete
levels, as the uple space of composite algebras: every chain of composite algebras is the
chain of a chain of predicates, and an equivalence of chains is an identity. -/
theorem isAlgEmbedding_chainEmbedding : IsAlgEmbedding p (chainEmbedding sq) := by
  intro K
  have hS : ∀ (Y : SSet.{u}) (f g : Y ⟶ (compositeAlg p ((initFunctor n).obj K) : SSet.{u})),
      (∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) → f = g :=
    fun Y f g h => compositeAlg_hom_ext _ sq f g h
  refine ⟨mono_discreteVertexMap (predChainVertex_injective sq K), le_antisymm ?_ ?_⟩
  · rintro Δ _ ⟨c, rfl⟩
    refine (algLevel p ((initFunctor n).obj K) (K (Fin.last n))).map _ ?_
    let g : stdSimplex.{u}.obj (K (Fin.last n)) ⟶
        (compositeAlg p ((initFunctor n).obj K) : SSet.{u}) :=
      Subcomplex.lift (MonoidalClosed.curry (chainPairing sq ((initFunctor n).obj K)
        (m := (K (Fin.last n)).len) c)) (range_curry_chainPairing_le sq _ c)
    exact ⟨⟨homVertexEquiv _ _ g, vertex_mem_core _ _⟩, rfl⟩
  · rintro Δ _ ⟨s, rfl⟩
    have hx := eq_map_const_of_mem_core
      (fun Y f g h => ihom_hom_ext_of_forall_app_eq hS f g h)
      (fun x y e he => eq_of_isInvertibleEdge_ihom hS
        (fun _ _ => eq_of_isInvertibleEdge_compositeAlg ((initFunctor n).obj K) sq) e he) s.1 s.2
    obtain ⟨c, hc⟩ := exists_predChainVertex_eq sq K
      (((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
        (compositeAlg p ((initFunctor n).obj K) : SSet.{u})).map
          (SimplexCategory.const ⦋0⦌ Δ.unop 0).op s.1)
    refine ⟨c, ?_⟩
    have h1 : ((chainEmbedding sq).app (op K)).app Δ c =
        (((algAmbient n).obj C).obj (op K)).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
          (predChainVertex sq K c) := rfl
    exact h1.trans ((congrArg _ hc).trans ((NatTrans.naturality_apply
      ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map
        (compositeAlg p ((initFunctor n).obj K)).ι)
      (SimplexCategory.const Δ.unop ⦋0⦌ 0).op _).symm.trans
        (congrArg (((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map
          (compositeAlg p ((initFunctor n).obj K)).ι).app Δ) hx.symm)))

include sq in
/-- In a pullback of the truth values along the nerve of the cut functor, the uple space of
chains of composite predicates on boxes, with discrete levels, is the uple space of composite
algebras. -/
theorem isAlgUple_chainSpace : IsAlgUple p (chainSpace.{u} n) :=
  ⟨chainEmbedding sq, isAlgEmbedding_chainEmbedding sq⟩

end Embedding

end HigherCat

/-! ### The chains are not a fold Segal space -/

namespace InfinityCat.PropFam

variable {n : ℕ}

/-- The constant predicate at a truth value on the boxes of `I` is monotone and composite. -/
def CompPred.const (n : ℕ) (I : Fin n → SimplexCategory) (a : Prop) : CompPred.{u} n I :=
  ⟨fun _ => a, fun _ _ _ h => h,
    fun ξ h => ⟨DeltaN.ActCell.padded ξ, fun _ => ⟨0, Nat.succ_pos _⟩, h⟩⟩

/-- The structure map of the chains of composite predicates along a morphism from a
multi-index whose last entry is not `[0]` to one whose last entry is `[0]` is not surjective:
a chain in its image is constant, and the chain from the constant predicate at `False` to the
constant predicate at `True` is not. -/
theorem not_surjective_chainType_map {K K' : Fin (n + 1) → SimplexCategory} (f : K' ⟶ K)
    (h0 : (K (Fin.last n)).len = 0) (h1 : (K' (Fin.last n)).len ≠ 0) :
    ¬ Function.Surjective ((chainType.{u} n).map f.op) := by
  intro hs
  let c : (chainType.{u} n).obj (op K') :=
    Monotone.functor (f := fun i : Fin ((K' (Fin.last n)).len + 1) =>
      (ULift.up (CompPred.const n ((HigherCat.initFunctor n).obj K') (i ≠ 0)) :
        CompPredLift.{u} n ((HigherCat.initFunctor n).obj K')))
      fun i j hij _ hi hj => hi (le_antisymm (hj ▸ hij) (Fin.zero_le i))
  obtain ⟨c₀, hc₀⟩ := hs c
  have hsub : Subsingleton (Fin ((K (Fin.last n)).len + 1)) := by
    rw [h0]
    exact Fin.subsingleton_one
  let ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of ((HigherCat.initFunctor n).obj K') :=
    fun k => SimplexCategory.const _ _ 0
  have key : ∀ i : Fin ((K' (Fin.last n)).len + 1), (c.obj i).down.1 ξ = (c.obj 0).down.1 ξ :=
    fun i => by
      rw [← hc₀]
      exact congrArg (fun j : Fin ((K (Fin.last n)).len + 1) => (c₀.obj j).down.1
        (ξ ≫ (DeltaN.lift.{u} n).map ((HigherCat.initFunctor n).map f))) (hsub.elim _ _)
  have hl : Fin.last (K' (Fin.last n)).len ≠ 0 := fun h => h1 (congrArg Fin.val h)
  exact (key (Fin.last _)).mp hl rfl

end InfinityCat.PropFam

namespace HigherCat

open InfinityCat.PropFam

/-- With at least one tensor product, the uple space of chains of composite predicates is not
a fold Segal space: the chain from the constant predicate at `False` to the constant predicate
at `True`, a map of algebras over the point that is not an identity, is not degenerate. -/
theorem not_isNFoldSegal_chainSpace_succ (n : ℕ) : ¬ IsNFoldSegal (chainSpace.{u} (n + 1)) := by
  intro h
  let k' : Fin (n + 1 + 1) → SimplexCategory := fun _ => ⦋1⦌
  have h1 := h.2 0 (zeroIndex _) k'
  have h2 : Function.Bijective ((chainType.{u} (n + 1)).map
      ((freezeFunctor 0 (zeroIndex _)).map (toZero k')).op) :=
    (isWeakEquivalence_discrete_map_iff _).1 h1
  refine not_surjective_chainType_map _ ?_ ?_ h2.2
  · rw [freezeFunctor_obj_apply]
    split_ifs <;> rfl
  · rw [freezeFunctor_obj_apply, if_neg (Fin.not_lt_zero _),
      if_neg (Fin.last_pos' (n := n + 1)).ne']
    exact Nat.one_ne_zero

end HigherCat
