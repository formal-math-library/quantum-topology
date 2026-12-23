import Canon.Lemmas.InfinityCat.OrderedMonoidAlgebra
import Canon.Lemmas.HigherCat.AlgUpleTruthValues
import Canon.Lemmas.HigherCat.BimoduleChains

/-!
# The uple space of composite algebras of an ordered monoid

In the monoidal infinity-category of an ordered monoid `M` a composite algebra of shape `[k]` is
a chain of `k` composable bimodules, a map of composite algebras is an inequality, and an
equivalence is an identity.  So the uple space of composite algebras is the bisimplicial set of
chains of chains of bimodules, with discrete levels.

## Main definitions and results

* `InfinityCat.MonoidBar.bimodulePairing`: the map of two variables of a chain of chains.
* `HigherCat.bimoduleEmbedding`: the map to the uple space of all maps, with
  `HigherCat.bimoduleEmbedding_app` and `HigherCat.isAlgEmbedding_bimoduleEmbedding`.
* `HigherCat.isAlgUple_bimoduleChainSet`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace MonoidBar

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]
  {I : Fin 1 → SimplexCategory}

omit [MulLeftMono M] [MulRightMono M] in
/-- The products in a chain of bimodules are at most its entries. -/
theorem mul_le_of_bimoduleChain (P : HigherCat.BimoduleChain M (I 0).len)
    (i j l : Fin ((I 0).len + 1)) (h : i ≤ j) (h' : j ≤ l) : P.1 i j * P.1 j l ≤ P.1 i l :=
  (P.2.2.2 i j l h h').le

variable {m : ℕ}

/-- The functor of a chain of chains of bimodules. -/
def bimodulePairFunctor (c : Fin (m + 1) →o HigherCat.BimoduleChain M (I 0).len) :
    Fin (m + 1) × (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ OrderedElements (orderedBarFunctor M) :=
  OrderedElements.lift _ (CategoryTheory.Prod.snd _ _ ⋙ (Over.forget _).op)
    (fun rx => stepFam (c rx.1).1 (places rx.2))
    fun {i _} f => ((barMap_stepFam_le (c i.1).2.2.1 (mul_le_of_bimoduleChain (c i.1)) _ _).trans_eq
      (congrArg (stepFam (c i.1).1) (places_comp f.2))).trans
        fun _ => c.monotone (leOfHom f.1) _ _

/-- The map of two variables of a chain of chains of bimodules. -/
def bimodulePairing (c : Fin (m + 1) →o HigherCat.BimoduleChain M (I 0).len) :
    NDelta.over.{u} I ⊗ (Δ[m] : SSet.{u}) ⟶ nerve (OrderedElements (orderedBarFunctor M)) :=
  nerveChain (bimodulePairFunctor c)

/-- The map of a chain of chains lies over the projection. -/
theorem bimodulePairing_comp (c : Fin (m + 1) →o HigherCat.BimoduleChain M (I 0).len) :
    bimodulePairing c ≫ orderedBarProj M = fst _ _ ≫ NDelta.overProj I :=
  nerveChain_snd_comp (m := m) (Over.forget (DeltaN.of.{u} I)).op

/-- Over a vertex of the simplex the map of a chain of chains is the algebra of that chain. -/
theorem lift_const_comp_bimodulePairing (c : Fin (m + 1) →o HigherCat.BimoduleChain M (I 0).len)
    (r : Fin (m + 1)) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ bimodulePairing c =
      orderedAlg I (c r).1 (c r).2.2.1 (mul_le_of_bimoduleChain (c r)) :=
  (lift_const_comp_nerveChain (bimodulePairFunctor c) r).trans
    (congrArg nerveMap (OrderedElements.functor_ext _ rfl fun _ => rfl))

/-- The restriction of the map of a chain of chains is the map of the restricted chain. -/
theorem whisker_comp_bimodulePairing {I' : Fin 1 → SimplexCategory}
    (g : DeltaN.of.{u} I ⟶ DeltaN.of I') {m' : ℕ} (φ : ⦋m⦌ ⟶ ⦋m'⦌)
    (c : Fin (m' + 1) →o HigherCat.BimoduleChain M (I' 0).len) :
    NDelta.over.{u} I ◁ stdSimplex.{u}.map φ ≫
        nerveMap (Over.map g).op ▷ (Δ[m'] : SSet.{u}) ≫ bimodulePairing c =
      bimodulePairing
        (((HigherCat.BimoduleChain.reindex (g 0).toOrderHom).comp c).comp φ.toOrderHom) := by
  refine OrderedElements.nerve_hom_ext _ ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (bimodulePairing_comp c))))).trans
      (Eq.trans ?_ (bimodulePairing_comp _).symm)
    rw [whiskerRight_fst_assoc, whiskerLeft_fst_assoc]
    rfl
  · rintro ⟨x, v⟩
    apply nerveEquiv.injective
    show OrderedElements.mk _ _ = OrderedElements.mk _ _
    refine congrArg (OrderedElements.mk _) (funext fun j => ?_)
    exact (HigherCat.BimoduleChain.reindex_apply (g 0).toOrderHom _
      ((places (nerveEquiv x)).monotone (Fin.castSucc_lt_succ).le)).symm

/-- A map of two variables over the projection whose algebras are composite is the map of a
chain of chains of bimodules. -/
theorem exists_eq_bimodulePairing
    (G : NDelta.over.{u} I ⊗ (Δ[m] : SSet.{u}) ⟶ nerve (OrderedElements (orderedBarFunctor M)))
    (hG : G ≫ orderedBarProj M = fst _ _ ≫ NDelta.overProj I)
    (hc : ∀ r : Fin (m + 1), DeltaAlg.IsComposite (orderedBarProj M) I
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ G)) :
    ∃ c, G = bimodulePairing c := by
  choose W h₁ h₂ h₀ hW using fun r => exists_eq_orderedAlg _ (hc r).2.2.1
  let P : Fin (m + 1) → HigherCat.BimoduleChain M (I 0).len := fun r =>
    ⟨W r, h₀ r, h₁ r, mul_eq_of_isComposite_orderedAlg (W r) (h₁ r) (h₂ r) (hW r ▸ hc r)⟩
  have hval : ∀ (x : (Over (DeltaN.of.{u} I))ᵒᵖ) (r : Fin (m + 1)),
      G.app (op ⦋0⦌) (nerveEquiv.symm x, stdSimplex.obj₀Equiv.symm r) =
        nerveEquiv.symm ((chainFunctor I (W r) (h₁ r) (h₂ r)).obj x) := fun x r => by
    refine Eq.trans ?_ ((congrArg (fun A : NDelta.over.{u} I ⟶ _ =>
      A.app (op ⦋0⦌) (nerveEquiv.symm x)) (hW r)).trans (nerveMap_app_mk₀ _ _))
    exact congrArg (G.app (op ⦋0⦌)) (Prod.ext rfl rfl)
  have hmono : Monotone P := fun r r' hrr' => HigherCat.BimoduleChain.le_of_forall fun i j hij => by
    let x := edgeObj.{u} (I := I) i j hij
    have hF : (lift (SSet.const (nerveEquiv.symm x)) (𝟙 (Δ[m] : SSet.{u})) ≫ G) ≫
        orderedBarProj M = SSet.const (nerveEquiv.symm (op (DeltaN.corolla.{u} 1))) := by
      rw [Category.assoc, hG, lift_fst_assoc]
      exact (const_comp (Z := NDelta.{u} 1) _ _).trans rfl
    exact OrderedElements.val_le_of_edge _ _ hF
      (x := stdSimplex.obj₀Equiv.symm r) (y := stdSimplex.obj₀Equiv.symm r')
      { edge := stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe r r' hrr')
        src_eq := by
          apply stdSimplex.obj₀Equiv.injective
          rw [Equiv.apply_symm_apply]
          rfl
        tgt_eq := by
          apply stdSimplex.obj₀Equiv.injective
          rw [Equiv.apply_symm_apply]
          rfl }
      ((congrArg (G.app (op ⦋0⦌)) (Prod.ext rfl rfl)).trans (hval x r))
      ((congrArg (G.app (op ⦋0⦌)) (Prod.ext rfl rfl)).trans (hval x r'))
      (0 : Fin 1)
  refine ⟨⟨P, hmono⟩, OrderedElements.nerve_hom_ext _
    (hG.trans (bimodulePairing_comp _).symm) ?_⟩
  rintro ⟨x, v⟩
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  refine (hval x r).trans ?_
  have h := congrArg (fun A : NDelta.over.{u} I ⟶ nerve (OrderedElements (orderedBarFunctor M)) =>
    A.app (op ⦋0⦌) (nerveEquiv.symm x)) (lift_const_comp_bimodulePairing ⟨P, hmono⟩ r)
  refine (nerveMap_app_mk₀ _ _).symm.trans (h.symm.trans ?_)
  exact congrArg ((bimodulePairing _).app (op ⦋0⦌)) (Prod.ext rfl rfl)

/-- Two maps to the composite algebras that agree on vertices are equal. -/
theorem compositeAlg_hom_ext_orderedBar {Y : SSet.{u}}
    (f g : Y ⟶ (compositeAlg (orderedBarProj M) I : SSet.{u}))
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  rw [← cancel_mono (compositeAlg (orderedBarProj M) I).ι]
  refine HigherCat.ihom_hom_ext_over (orderedBarProj M)
    (fun Y f g h hv => OrderedElements.nerve_hom_ext _ h hv) _ _ ?_ fun y => ?_
  · rw [Category.assoc, Category.assoc, HigherCat.compositeAlg_ι_comp, comp_const, comp_const]
  · exact congrArg ((compositeAlg (orderedBarProj M) I).ι.app _) (h y)

/-- The ends of an invertible edge of the composite algebras are equal. -/
theorem eq_of_isInvertibleEdge_compositeAlg_orderedBar
    {x y : (compositeAlg (orderedBarProj M) I : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge e) : x = y := by
  obtain ⟨g, -, -, -⟩ := he
  have hp : ∀ z : (compositeAlg (orderedBarProj M) I : SSet.{u}) _⦋0⦌,
      (homVertexEquiv _ _).symm ((compositeAlg (orderedBarProj M) I).ι.app _ z) ≫
        orderedBarProj M = NDelta.overProj.{u} I := fun z => by
    have hz : (compositeAlg (orderedBarProj M) I).ι.app _ z ∈
        (compositeAlg (orderedBarProj M) I).obj (op ⦋0⦌) := z.2
    rw [← (homVertexEquiv _ _).apply_symm_apply
      ((compositeAlg (orderedBarProj M) I).ι.app _ z)] at hz
    exact ((HigherCat.homVertexEquiv_mem_compositeAlg_iff _ I _).1 hz).2.2.1.1
  apply Subtype.ext
  apply (homVertexEquiv _ _).symm.injective
  refine OrderedElements.nerve_hom_ext _ ((hp x).trans (hp y).symm) fun a => ?_
  let F : (compositeAlg (orderedBarProj M) I : SSet.{u}) ⟶
      nerve (OrderedElements (orderedBarFunctor M)) :=
    lift (SSet.const a) (𝟙 _) ≫ MonoidalClosed.uncurry (compositeAlg (orderedBarProj M) I).ι
  obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective ((NDelta.overProj.{u} I).app _ a)
  have hF : F ≫ orderedBarProj M = SSet.const (nerveEquiv.symm b) := by
    rw [Category.assoc, HigherCat.uncurry_comp_of_comp_eq_const _ _ _
      (HigherCat.compositeAlg_ι_comp I _), lift_fst_assoc, const_comp, hb]
  have key : ∀ z : (compositeAlg (orderedBarProj M) I : SSet.{u}) _⦋0⦌, F.app _ z =
      ((homVertexEquiv _ _).symm ((compositeAlg (orderedBarProj M) I).ι.app _ z)).app _ a :=
    fun z => by
      rw [homVertexEquiv_symm_app]
      exact lift_const_comp_app_comm _ a z
  refine (key x).symm.trans (Eq.trans ?_ (key y))
  let F' := Subcomplex.lift F (range_le_fibre _ _ _ hF)
  have hx := OrderedElements.eq_mk_fibreVal _ (F'.app _ x)
  have hy := OrderedElements.eq_mk_fibreVal _ (F'.app _ y)
  have h := le_antisymm (OrderedElements.val_le_of_edge _ F hF e hx hy)
    (OrderedElements.val_le_of_edge _ F hF g hy hx)
  rw [h] at hx
  exact hx.trans hy.symm

end MonoidBar

end InfinityCat

namespace HigherCat

open InfinityCat InfinityCat.MonoidBar

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- The map to the simplicial set of maps of a chain of chains lands in the composite
algebras. -/
theorem range_curry_bimodulePairing_le (I : Fin 1 → SimplexCategory) {m : ℕ}
    (c : Fin (m + 1) →o BimoduleChain M (I 0).len) :
    Subcomplex.range (MonoidalClosed.curry (bimodulePairing c)) ≤
      compositeAlg (orderedBarProj M) I := by
  have key : ∀ y : (Δ[m] : SSet.{u}) _⦋0⦌, DeltaAlg.IsComposite (orderedBarProj M) I
      ((homVertexEquiv _ _).symm ((MonoidalClosed.curry (bimodulePairing c)).app _ y)) :=
    fun y => by
      obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      rw [homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry, lift_const_comp_bimodulePairing]
      exact isComposite_orderedAlg _ _ _ (c r).2.2.2
  refine le_inf (le_inf ?_ ?_) ?_
  · exact range_le_fibre _ _ _ (curry_comp_of_comp_eq _ _ _ (bimodulePairing_comp c))
  · exact range_le_fullSubcomplex _ fun y => (key y).2.2.1
  · exact range_le_fullSubcomplex _ key

/-- The vertex of the uple space of all maps given by a chain of chains of bimodules. -/
noncomputable def bimoduleVertex (K : Fin (1 + 1) → SimplexCategory)
    (c : (bimoduleChainSet M).obj (op K)) :
    (((algAmbient 1).obj (nerve (OrderedElements (orderedBarFunctor M)))).obj (op K)) _⦋0⦌ :=
  homVertexEquiv _ _ (MonoidalClosed.curry
    (bimodulePairing (I := (initFunctor 1).obj K) (m := (K (Fin.last 1)).len) c))

/-- Different chains give different vertices. -/
theorem bimoduleVertex_injective (K : Fin (1 + 1) → SimplexCategory) :
    Function.Injective (bimoduleVertex (M := M) K) := by
  intro c c' h
  have h1 := MonoidalClosed.curry_injective ((homVertexEquiv _ _).injective h)
  refine OrderHom.ext _ _ (funext fun r => BimoduleChain.ext_of_le fun i j hij => ?_)
  exact eq_of_orderedAlg_eq ((lift_const_comp_bimodulePairing _ r).symm.trans
    ((congrArg (fun G => lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ G) h1).trans
      (lift_const_comp_bimodulePairing _ r))) hij

/-- The structure maps send the vertex of a chain to the vertex of its restriction. -/
theorem map_bimoduleVertex {K K' : Fin (1 + 1) → SimplexCategory} (f : K ⟶ K')
    (c : (bimoduleChainSet M).obj (op K')) :
    (((algAmbient 1).obj (nerve (OrderedElements (orderedBarFunctor M)))).map f.op).app _
        (bimoduleVertex K' c) = bimoduleVertex K ((bimoduleChainSet M).map f.op c) := by
  have h1 : (((algAmbient 1).obj (nerve (OrderedElements (orderedBarFunctor M)))).map f.op).app _
        (bimoduleVertex K' c) =
      homVertexEquiv _ _ (stdSimplex.{u}.map (f (Fin.last 1)) ≫
        MonoidalClosed.curry (bimodulePairing (I := (initFunctor 1).obj K')
          (m := (K' (Fin.last 1)).len) c) ≫
        (MonoidalClosed.pre ((NDelta.overFunctor.{u} 1).map ((initFunctor 1).map f))).app
          (nerve (OrderedElements (orderedBarFunctor M)))) := rfl
  refine h1.trans (congrArg (homVertexEquiv _ _) ?_)
  refine ((congrArg (stdSimplex.{u}.map (f (Fin.last 1)) ≫ ·)
    (MonoidalClosed.curry_pre_app _ _)).trans (MonoidalClosed.curry_natural_left _ _).symm).trans
      (congrArg MonoidalClosed.curry ?_)
  exact whisker_comp_bimodulePairing ((DeltaN.lift.{u} 1).map ((initFunctor 1).map f))
    (m := (K (Fin.last 1)).len) (m' := (K' (Fin.last 1)).len) (f (Fin.last 1)) c

variable (M) in
/-- The map from the chains of chains of bimodules, with discrete levels, to the uple space of
all maps. -/
noncomputable def bimoduleEmbedding : bimoduleChainSet M ⋙ discrete ⟶
    (algAmbient 1).obj (nerve (OrderedElements (orderedBarFunctor M))) where
  app K := discreteVertexMap (bimoduleVertex K.unop)
  naturality K K' f := discrete_source_hom_ext fun c => by
    have h1 : (discreteVertexMap (bimoduleVertex K'.unop)).app (op ⦋0⦌)
        ((bimoduleChainSet M).map f c) =
          bimoduleVertex K'.unop ((bimoduleChainSet M).map f c) :=
      discreteVertexMap_app_zero _ _
    have h2 : (((algAmbient 1).obj (nerve (OrderedElements (orderedBarFunctor M)))).map f).app
        (op ⦋0⦌) ((discreteVertexMap (bimoduleVertex K.unop)).app (op ⦋0⦌) c) =
        bimoduleVertex K'.unop ((bimoduleChainSet M).map f c) :=
      (congrArg ((((algAmbient 1).obj _).map f).app (op ⦋0⦌))
        (discreteVertexMap_app_zero _ _)).trans (map_bimoduleVertex f.unop c)
    exact h1.trans h2.symm

/-- The embedding sends a chain to the point of its map of two variables. -/
theorem bimoduleEmbedding_app (K : Fin (1 + 1) → SimplexCategory)
    (c : (bimoduleChainSet M).obj (op K)) :
    ((bimoduleEmbedding M).app (op K)).app (op ⦋0⦌) c = bimoduleVertex K c :=
  discreteVertexMap_app_zero _ _

/-- Every chain of maps of composite algebras is the chain of a chain of chains of
bimodules. -/
theorem exists_bimoduleVertex_eq (K : Fin (1 + 1) → SimplexCategory)
    (v : ((ihom (stdSimplex.{u}.obj (K (Fin.last 1)))).obj
      (compositeAlg (orderedBarProj M) ((initFunctor 1).obj K) : SSet.{u})) _⦋0⦌) :
    ∃ c, bimoduleVertex K c = ((ihom (stdSimplex.{u}.obj (K (Fin.last 1)))).map
      (compositeAlg (orderedBarProj M) ((initFunctor 1).obj K)).ι).app _ v := by
  obtain ⟨g, rfl⟩ := (homVertexEquiv _ _).surjective v
  let G : NDelta.over.{u} ((initFunctor 1).obj K) ⊗ (Δ[(K (Fin.last 1)).len] : SSet.{u}) ⟶
      nerve (OrderedElements (orderedBarFunctor M)) :=
    MonoidalClosed.uncurry (g ≫ (compositeAlg (orderedBarProj M) ((initFunctor 1).obj K)).ι)
  have hG : G ≫ orderedBarProj M = fst _ _ ≫ NDelta.overProj ((initFunctor 1).obj K) :=
    uncurry_comp_of_comp_eq_const _ _ _
      ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (compositeAlg_ι_comp _ _)).trans
        (comp_const _ _)))
  have hcomp : ∀ r : Fin ((K (Fin.last 1)).len + 1), DeltaAlg.IsComposite (orderedBarProj M)
      ((initFunctor 1).obj K) (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ G) :=
    fun r => by
      have hz : (g ≫ (compositeAlg (orderedBarProj M) ((initFunctor 1).obj K)).ι).app _
          (stdSimplex.obj₀Equiv.symm r) ∈
            (compositeAlg (orderedBarProj M) ((initFunctor 1).obj K)).obj (op ⦋0⦌) :=
        (g.app _ (stdSimplex.obj₀Equiv.symm r)).2
      rw [← (homVertexEquiv _ _).apply_symm_apply
        ((g ≫ (compositeAlg (orderedBarProj M) _).ι).app _ _)] at hz
      exact (homVertexEquiv_symm_app _ _) ▸ (homVertexEquiv_mem_compositeAlg_iff _ _ _).1 hz
  obtain ⟨c, hc⟩ := exists_eq_bimodulePairing G hG hcomp
  exact ⟨c, congrArg (homVertexEquiv _ _) ((congrArg MonoidalClosed.curry hc.symm).trans
    (MonoidalClosed.curry_uncurry _))⟩

variable (M) in
/-- The chains of chains of bimodules embed as the uple space of composite algebras. -/
theorem isAlgEmbedding_bimoduleEmbedding :
    IsAlgEmbedding (orderedBarProj M) (bimoduleEmbedding M) := by
  intro K
  have hS : ∀ (Y : SSet.{u}) (f g : Y ⟶
      (compositeAlg (orderedBarProj M) ((initFunctor 1).obj K) : SSet.{u})),
      (∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) → f = g :=
    fun Y f g h => compositeAlg_hom_ext_orderedBar f g h
  refine ⟨mono_discreteVertexMap (bimoduleVertex_injective K), le_antisymm ?_ ?_⟩
  · rintro Δ _ ⟨c, rfl⟩
    refine (algLevel (orderedBarProj M) ((initFunctor 1).obj K) (K (Fin.last 1))).map _ ?_
    let g : stdSimplex.{u}.obj (K (Fin.last 1)) ⟶
        (compositeAlg (orderedBarProj M) ((initFunctor 1).obj K) : SSet.{u}) :=
      Subcomplex.lift (MonoidalClosed.curry (bimodulePairing (I := (initFunctor 1).obj K)
        (m := (K (Fin.last 1)).len) c)) (range_curry_bimodulePairing_le ((initFunctor 1).obj K) (m := (K (Fin.last 1)).len) c)
    exact ⟨⟨homVertexEquiv _ _ g, vertex_mem_core _ _⟩, rfl⟩
  · rintro Δ _ ⟨s, rfl⟩
    have hx := eq_map_const_of_mem_core
      (fun Y f g h => ihom_hom_ext_of_forall_app_eq hS f g h)
      (fun x y e he => eq_of_isInvertibleEdge_ihom hS
        (fun _ _ => eq_of_isInvertibleEdge_compositeAlg_orderedBar) e he) s.1 s.2
    obtain ⟨c, hc⟩ := exists_bimoduleVertex_eq K
      (((ihom (stdSimplex.{u}.obj (K (Fin.last 1)))).obj
        (compositeAlg (orderedBarProj M) ((initFunctor 1).obj K) : SSet.{u})).map
          (SimplexCategory.const ⦋0⦌ Δ.unop 0).op s.1)
    refine ⟨c, ?_⟩
    have h1 : ((bimoduleEmbedding M).app (op K)).app Δ c =
        (((algAmbient 1).obj (nerve (OrderedElements (orderedBarFunctor M)))).obj (op K)).map
          (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (bimoduleVertex K c) := rfl
    exact h1.trans ((congrArg _ hc).trans ((NatTrans.naturality_apply
      ((ihom (stdSimplex.{u}.obj (K (Fin.last 1)))).map
        (compositeAlg (orderedBarProj M) ((initFunctor 1).obj K)).ι)
      (SimplexCategory.const Δ.unop ⦋0⦌ 0).op _).symm.trans
        (congrArg (((ihom (stdSimplex.{u}.obj (K (Fin.last 1)))).map
          (compositeAlg (orderedBarProj M) ((initFunctor 1).obj K)).ι).app Δ) hx.symm)))

variable (M) in
/-- The chains of chains of bimodules are the uple space of composite algebras. -/
theorem isAlgUple_bimoduleChainSet :
    IsAlgUple (orderedBarProj M) (bimoduleChainSet M ⋙ discrete) :=
  ⟨bimoduleEmbedding M, isAlgEmbedding_bimoduleEmbedding M⟩

end HigherCat
