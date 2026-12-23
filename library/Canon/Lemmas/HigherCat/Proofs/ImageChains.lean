import Canon.Bridge.Proofs.InfinityCat.ClassifyingZigzag
import Canon.Lemmas.PointedMorita.Proofs.FibrewiseComplete
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.LevelwiseEquivalent

/-!
# Rows that present the same higher category have equivalent images

Let symmetric monoidal rows present a symmetric monoidal `(∞, 1 + m)`-category `S`.  The objects and
cells of `S` form the fibres over `⟨1⟩` of the images of the row at `(0, …, 0)`, infinity-categories
that depend on the multi-index of the row.  Their classifying diagrams are the levels of `S⟨1⟩` up
to natural weak equivalences, so the rows that present `S` have equivalent images, compatibly with
the maps between the rows.

## Main definitions and results

* `HigherCat.Bridge.imageChains π`: the classifying diagrams of the images.
* `HigherCat.Bridge.exists_imageChains`: they are the levels of the `Γ`-object of the rows at `⟨1⟩`.
* `HigherCat.Bridge.exists_imageFibre_equivalences`: the images are equivalent.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace HigherCat.Bridge

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- Evaluation at the only object of the shape is natural in the length of the chains. -/
theorem algAmbient_map_eval {A B X : SSet.{u}} (ψ : A ⟶ B) (f : B ⟶ X)
    {u u' : Fin (0 + 1) → SimplexCategory} (h : u ⟶ u') :
    ((algAmbient 0).map ψ).app (op u') ≫ ((algAmbient 0).obj B).map h.op ≫
      (ihom (SSet.stdSimplex.{u}.obj (u (Fin.last 0)))).map (evalAt (overIdentity _) B ≫ f) =
    (ihom (SSet.stdSimplex.{u}.obj (u' (Fin.last 0)))).map
        (evalAt (overIdentity _) A ≫ ψ ≫ f) ≫
      (MonoidalClosed.pre (SSet.stdSimplex.{u}.map (h (Fin.last 0)))).app X := by
  let κ : NDelta.over.{u} ((initFunctor 0).obj u) ⟶ NDelta.over.{u} ((initFunctor 0).obj u') :=
    (NDelta.overFunctor.{u} 0).map ((initFunctor 0).map h)
  have hκ : (MonoidalClosed.pre κ).app B ≫ evalAt (overIdentity _) B =
      evalAt (overIdentity _) B := by
    have e : (MonoidalClosed.pre κ).app B ≫
        lift (SSet.const (overIdentity ((initFunctor 0).obj u))) (𝟙 _) =
          lift (SSet.const (overIdentity _)) (𝟙 _) ≫ _ ◁ (MonoidalClosed.pre κ).app B :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [evalAt, evalAt, ← Category.assoc, e, Category.assoc, ← MonoidalClosed.uncurry_natural_left,
      Category.comp_id, MonoidalClosed.uncurry_pre, ← MonoidalClosed.uncurry_id_eq_ev,
      CartesianMonoidalCategory.lift_whiskerRight_assoc]
    exact congrArg (fun c => lift c _ ≫ _) (NDelta.hom_over_zero_ext _ _ _ _)
  show (ihom _).map ((ihom _).map ψ) ≫ ((ihom _).map ((MonoidalClosed.pre κ).app B) ≫
    (MonoidalClosed.pre _).app _) ≫ (ihom _).map (evalAt _ B ≫ f) = _
  rw [Category.assoc, ← NatTrans.naturality]
  simp only [← CategoryTheory.Functor.map_comp_assoc]
  congr 2
  rw [reassoc_of% hκ, ← Category.assoc, evalAt_naturality, Category.assoc]

/-- Evaluation of levels is natural in all indices. -/
theorem levelEval_map {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)}
    (ι : Y ⟶ rowsAmbient 𝒱 0) (k : ℕ) {K K' : Fin (0 + 1 + m) → SimplexCategory} (g : K ⟶ K') :
    (Y.obj (k : SegalGamma)).map g.op ≫ levelEval ι k (K := K) rfl rfl =
      levelEval ι k (K := K') rfl rfl ≫
        (ihom _).map (𝒱.map ((dropFunctor (0 + 1) m).map g).op) ≫ (MonoidalClosed.pre
          (SSet.stdSimplex.{u}.map ((takeFunctor (0 + 1) m).map g (Fin.last 0)))).app _ := by
  refine ((congrArg (_ ≫ ·) (levelEval_rfl ι k K)).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (levelInto_naturality ι k g))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))).trans
        ((congrArg (· ≫ _) (levelEval_rfl ι k K')).trans (Category.assoc _ _ _)).symm
  refine (Category.assoc _ _ _).trans ((algAmbient_map_eval _ (rowEval 𝒱 k _) _).trans ?_)
  refine Eq.trans (congrArg (· ≫ _) ((congrArg _ ?_).trans ((ihom _).map_comp _ _)))
    (Category.assoc _ _ _)
  exact (congrArg (_ ≫ ·) (rowEval_naturality k _)).trans (Category.assoc _ _ _).symm

variable (π) in
/-- The chains of maps in the fibres over `⟨1⟩` of the images of the row at `(0, …, 0)`, as a
`(1 + m)`-uple simplicial space. -/
def imageChains : NUpleSimplicialSpace.{u} (0 + 1 + m) :=
  Functor.prod' (dropFunctor (0 + 1) m).op (takeFunctor (0 + 1) m).op ⋙
    Functor.uncurry.obj (SSet.fibreDiagram (imageRowProj π) (NFin.pt 1) ⋙ classifyingSegalSpace)

/-- The maps into the images, of which the chains are the core. -/
abbrev imageMaps (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (K : Fin (0 + 1 + m) → SimplexCategory) :
    SSet.{u} :=
  (ihom (SSet.stdSimplex.{u}.obj ((takeFunctor (0 + 1) m).obj K (Fin.last 0)))).obj
    (imageFibre π 1 ((dropFunctor (0 + 1) m).obj K) : SSet.{u})

/-- The chains of maps in the images among those in the rows. -/
def imageChainsIncl (K : Fin (0 + 1 + m) → SimplexCategory) : (imageChains π).obj (op K) ⟶
    (ihom (SSet.stdSimplex.{u}.obj ((takeFunctor (0 + 1) m).obj K (Fin.last 0)))).obj
      (𝒱.obj (op ((dropFunctor (0 + 1) m).obj K))) :=
  (InfinityCat.core (imageMaps π K)).ι ≫ (ihom _).map (imageFibreIncl π 1 _)

instance (K : Fin (0 + 1 + m) → SimplexCategory) : Mono (imageChainsIncl (π := π) K) :=
  inferInstanceAs (Mono ((InfinityCat.core (imageMaps π K)).ι ≫
    (ihom _).map (imageFibreIncl π 1 ((dropFunctor (0 + 1) m).obj K))))

/-- The inclusions of the chains are natural. -/
theorem imageChains_map_incl {K K' : Fin (0 + 1 + m) → SimplexCategory} (g : K ⟶ K') :
    (imageChains π).map g.op ≫ imageChainsIncl K = imageChainsIncl K' ≫
      (ihom _).map (𝒱.map ((dropFunctor (0 + 1) m).map g).op) ≫ (MonoidalClosed.pre
        (SSet.stdSimplex.{u}.map ((takeFunctor (0 + 1) m).map g (Fin.last 0)))).app _ := by
  let w := (dropFunctor (0 + 1) m).map g
  let t := SSet.stdSimplex.{u}.map ((takeFunctor (0 + 1) m).map g (Fin.last 0))
  show (InfinityCat.coreMap ((ihom _).map (imageFibreMap π 1 w)) ≫
    InfinityCat.coreMap ((MonoidalClosed.pre t).app _)) ≫ (InfinityCat.core (imageMaps π K)).ι ≫
      (ihom _).map (imageFibreIncl π 1 _) = ((InfinityCat.core (imageMaps π K')).ι ≫
        (ihom _).map (imageFibreIncl π 1 _)) ≫ (ihom _).map (𝒱.map w.op) ≫
          (MonoidalClosed.pre t).app _
  have e : (ihom _).map (imageFibreMap π 1 w) ≫ (MonoidalClosed.pre t).app _ ≫
      (ihom _).map (imageFibreIncl π 1 _) = (ihom _).map (imageFibreIncl π 1 _) ≫
        (ihom _).map (𝒱.map w.op) ≫ (MonoidalClosed.pre t).app _ := by
    rw [← NatTrans.naturality, ← Category.assoc, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, imageFibreMap_incl]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (InfinityCat.coreMap_ι _)).trans (Category.assoc _ _ _)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (InfinityCat.coreMap_ι _)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans (Category.assoc _ _ _).symm)

/-- The levels of a `Γ`-object of rows at `⟨1⟩` are the chains of maps in the images. -/
theorem exists_imageChains (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)} (hY : IsAlgRows π 0 Y) :
    ∃ E : Y.obj (1 : ℕ) ⟶ imageChains π, ∀ K, IsWeakEquivalence (E.app K) := by
  obtain ⟨ι, hι⟩ := hY
  have := fun l => quasicategory_imageFibre hπ 1 l
  choose E hE hE' using fun K : Fin (0 + 1 + m) → SimplexCategory =>
    exists_levelEquiv hπ hι 1 (K := K) rfl rfl
  let c (K : Fin (0 + 1 + m) → SimplexCategory) :
      (SSet.core (imageMaps π K) : SSet.{u}) ⟶ (imageChains π).obj (op K) :=
    Subcomplex.homOfLE (core_eq_core (imageMaps π K)).ge
  have hc (K) : IsIso (c K) := ⟨Subcomplex.homOfLE (core_eq_core (imageMaps π K)).le, rfl, rfl⟩
  have he (K) : (E K ≫ c K) ≫ imageChainsIncl K = levelEval ι 1 (K := K) rfl rfl := hE' K
  refine ⟨{ app K := E K.unop ≫ c K.unop, naturality := ?_ }, fun K =>
    (hE K.unop).comp (isWeakEquivalence_of_isIso _)⟩
  rintro ⟨K'⟩ ⟨K⟩ ⟨g : K ⟶ K'⟩
  refine (cancel_mono (imageChainsIncl K)).1 ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (he K))).trans
    ((levelEval_map ι 1 g).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
  refine (congrArg (· ≫ _) (he K').symm).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (imageChains_map_incl g).symm))

variable {𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u}}
  {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)}

/-- Rows that present the same functor have weakly equivalent chains of maps in the images. -/
theorem exists_imageChains_cospan (h : IsRowPresentation π S) (h' : IsRowPresentation π' S) :
    ∃ (X : NUpleSimplicialSpace.{u} (0 + 1 + m)) (a : imageChains π ⟶ X) (b : imageChains π' ⟶ X),
      ∀ K, IsWeakEquivalence (a.app K) ∧ IsWeakEquivalence (b.app K) := by
  obtain ⟨hπ, Y, B, i, j, hY, hw⟩ := h
  obtain ⟨hπ', Y', B', i', j', hY', hw'⟩ := h'
  obtain ⟨E, hE⟩ := exists_imageChains hπ hY
  obtain ⟨E', hE'⟩ := exists_imageChains hπ' hY'
  refine PrTensor.exists_cospan_of_eqvGen ?_
  exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨E, hE⟩)) (.trans _ _ _
    (.rel _ _ ⟨j.app _, fun K => (hw _ K).2⟩) (.trans _ _ _
      (.symm _ _ (.rel _ _ ⟨i.app _, fun K => (hw _ K).1⟩)) (.trans _ _ _
        (.rel _ _ ⟨i'.app _, fun K => (hw' _ K).1⟩) (.trans _ _ _
          (.symm _ _ (.rel _ _ ⟨j'.app _, fun K => (hw' _ K).2⟩)) (.rel _ _ ⟨E', hE'⟩)))))

variable (m) in
/-- A multi-index is given by its first entry and the others. -/
theorem exists_appendIndices :
    ∃ Φ : (Fin m → SimplexCategory)ᵒᵖ × (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⥤
        (Fin (0 + 1 + m) → SimplexCategory)ᵒᵖ,
      Φ ⋙ Functor.prod' (dropFunctor (0 + 1) m).op (takeFunctor (0 + 1) m).op = 𝟭 _ := by
  let ψ : (Fin m → SimplexCategory) × (Fin (0 + 1) → SimplexCategory) ⥤
      (Fin (0 + 1 + m) → SimplexCategory) :=
    Functor.pi' fun j => Fin.addCases
      (fun i => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin (0 + 1) => SimplexCategory) i)
      (fun i => CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun _ : Fin m => SimplexCategory) i) j
  have h₁ : ψ ⋙ dropFunctor (0 + 1) m = CategoryTheory.Prod.fst _ _ := by
    refine Functor.pi_ext _ _ fun i => ?_
    show ψ ⋙ (dropFunctor (0 + 1) m ⋙ Pi.eval _ i) = _
    rw [dropFunctor, Functor.pi'_eval, Functor.pi'_eval, Fin.addCases_right]
  have h₂ : ψ ⋙ takeFunctor (0 + 1) m = CategoryTheory.Prod.snd _ _ := by
    refine Functor.pi_ext _ _ fun i => ?_
    show ψ ⋙ (takeFunctor (0 + 1) m ⋙ Pi.eval _ i) = _
    rw [takeFunctor, Functor.pi'_eval, Functor.pi'_eval, Fin.addCases_left]
  refine ⟨(prodOpEquiv _).inverse ⋙ ψ.op, ?_⟩
  show (prodOpEquiv _).inverse ⋙ Functor.prod' (ψ ⋙ dropFunctor (0 + 1) m).op
    (ψ ⋙ takeFunctor (0 + 1) m).op = _
  rw [h₁, h₂]
  rfl

/-- Rows that present the same functor have equivalent images. -/
theorem exists_imageFibre_equivalences (h : IsRowPresentation π S) (h' : IsRowPresentation π' S) :
    ∃ φ : ∀ l : Fin m → SimplexCategory, (imageFibre π 1 l : SSet.{u}) ⟶ imageFibre π' 1 l,
      (∀ l, IsEquivalence (φ l)) ∧ ∀ {l l' : Fin m → SimplexCategory} (w : l ⟶ l'),
        AreNaturallyEquivalent (imageFibreMap π 1 w ≫ φ l) (φ l' ≫ imageFibreMap π' 1 w) := by
  obtain ⟨X, a, b, hab⟩ := exists_imageChains_cospan h h'
  obtain ⟨Φ, hΦ⟩ := exists_appendIndices m
  let P := SSet.fibreDiagram (imageRowProj π) (NFin.pt 1)
  let P' := SSet.fibreDiagram (imageRowProj π') (NFin.pt 1)
  have key (P : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (a : Functor.prod'
      (dropFunctor (0 + 1) m).op (takeFunctor (0 + 1) m).op ⋙
        Functor.uncurry.obj (P ⋙ classifyingSegalSpace) ⟶ X)
      (ha : ∀ K, IsWeakEquivalence (a.app K)) :
      ∃ c : P ⋙ classifyingSegalSpace ⟶ Functor.curry.obj (Φ ⋙ X),
        ∀ l K, IsWeakEquivalence ((c.app l).app K) := by
    let G := Functor.uncurry.obj (P ⋙ classifyingSegalSpace)
    have e : G = Φ ⋙ Functor.prod' (dropFunctor (0 + 1) m).op (takeFunctor (0 + 1) m).op ⋙ G := by
      rw [← Functor.assoc, hΦ, Functor.id_comp]
    have e' : P ⋙ classifyingSegalSpace = Functor.curry.obj G :=
      (Functor.curry_obj_uncurry_obj _).symm
    refine ⟨eqToHom e' ≫ Functor.curry.map (eqToHom e ≫ Functor.whiskerLeft Φ a), fun l K => ?_⟩
    rw [NatTrans.comp_app, NatTrans.comp_app]
    have h₁ : IsIso ((eqToHom e').app l) := inferInstance
    have h₂ : IsIso (((eqToHom e').app l).app K) := inferInstance
    have h₃ : IsIso ((eqToHom e).app (l, K)) := inferInstance
    exact (isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_of_isIso _).comp (ha _))
  obtain ⟨c, hc⟩ := key P a fun K => (hab K).1
  obtain ⟨c', hc'⟩ := key P' b fun K => (hab K).2
  obtain ⟨φ, hφ, nat⟩ := exists_equivalences_of_classifyingDiagram (P := P) (P' := P')
    (fun l => quasicategory_imageFibre h.1 1 l.unop)
    (fun l => quasicategory_imageFibre h'.1 1 l.unop) c' c (𝟙 _) (𝟙 _) hc' hc
    (fun _ _ => isWeakEquivalence_id _) fun _ _ => isWeakEquivalence_id _
  exact ⟨fun l => φ (op l), fun l => hφ (op l), fun w => nat w.op⟩

end HigherCat.Bridge
