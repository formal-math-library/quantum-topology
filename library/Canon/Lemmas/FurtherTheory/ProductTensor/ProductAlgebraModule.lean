import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.FurtherTheory.ProductTensor.Product
import Canon.Lemmas.FurtherTheory.ProductTensor.Transport
import Canon.Lemmas.InfinityCat.RightSelfTensored
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Pairs

/-!
# Product algebras as right modules

The product `B` of two monoidal infinity-categories `B₀` and `B₁` is their fibre product over
`N(Δᵒᵖ)`.  As a right module over `A`, by a monoidal functor `A ⟶ B`, it is the product of the right
modules `B₀` and `B₁`.  So relative tensor products with `B` are products of such with `B₀` and
`B₁`.

## Main results

* `FurtherTheory.rightModuleMap`: a monoidal functor is a map of right modules.
* `FurtherTheory.isPullback_rightModuleMap`: the product of the two right modules.
* `FurtherTheory.isStableRelativeTensor_productAlgebra`: relative tensor products.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FurtherTheory

variable {A B B' : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {q' : B' ⟶ NDelta.{u} 1} {β : B ⟶ B'}

/-- The map of the right actions of two monoidal infinity-categories on themselves given by a
monoidal functor. -/
def rightSelfTensoredMap (hβ : IsMonoidalFunctor q q' β) :
    (rightSelfTensored q : SSet.{u}) ⟶ rightSelfTensored q' :=
  Subcomplex.lift ((rightSelfTensored q).ι ≫ (ihom (Δ[1] : SSet.{u})).map β)
    (rightSelfTensored.range_le _ (by
      simp only [Category.assoc]
      rw [← Functor.map_comp, hβ.1, rightSelfTensored.ι_map, reassoc_of% map_arrowEnd β 1,
        reassoc_of% hβ.1, rightSelfTensored.toBase]
      rfl) fun y => by
      change IsCoCartesianEdge q' (ihomEdge
        (((ihom (Δ[1] : SSet.{u})).map β).app _ ((rightSelfTensored q).ι.app _ y)))
      rw [ihomEdge_map_app]
      exact hβ.2 _ (rightSelfTensored.isCoCartesianEdge_vertex y))

theorem rightSelfTensoredMap_toOperad (hβ : IsMonoidalFunctor q q' β) :
    rightSelfTensoredMap hβ ≫ rightSelfTensored.toOperad q' = rightSelfTensored.toOperad q ≫ β := by
  rw [rightSelfTensoredMap, rightSelfTensored.toOperad, Subcomplex.lift_ι_assoc, Category.assoc,
    map_arrowEnd, rightSelfTensored.toOperad, Category.assoc]

/-- A monoidal functor `β : B ⟶ B'` as a map of right modules over `A`. -/
def rightModuleMap (f : A ⟶ B) (hβ : IsMonoidalFunctor q q' β) :
    rightModuleOfFunctor q f ⟶ rightModuleOfFunctor q' (f ≫ β) :=
  pullback.map _ _ _ _ (𝟙 A) (rightSelfTensoredMap hβ) β (Category.id_comp _).symm
    (rightSelfTensoredMap_toOperad hβ).symm

theorem rightModuleMap_toAlgebra (f : A ⟶ B) (hβ : IsMonoidalFunctor q q' β) :
    rightModuleMap f hβ ≫ rightModuleOfFunctor.toAlgebra q' (f ≫ β) =
      rightModuleOfFunctor.toAlgebra q f :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem rightModuleMap_arrow (f : A ⟶ B) (hβ : IsMonoidalFunctor q q' β) :
    rightModuleMap f hβ ≫ rightModuleOfFunctor.arrow q' (f ≫ β) =
      rightModuleOfFunctor.arrow q f ≫ (ihom (Δ[1] : SSet.{u})).map β := by
  rw [rightModuleOfFunctor.arrow, rightModuleOfFunctor.arrow, Category.assoc, ← Category.assoc,
    rightModuleMap, pullback.map, pullback.lift_snd, Category.assoc, rightSelfTensoredMap,
    Subcomplex.lift_ι]

/-- Maps into a right module are given by their families in `A` and their edges in `B`. -/
theorem rightModuleOfFunctor_hom_ext {f : A ⟶ B} {X : SSet.{u}}
    {x y : X ⟶ rightModuleOfFunctor q f}
    (h : x ≫ rightModuleOfFunctor.toAlgebra q f = y ≫ rightModuleOfFunctor.toAlgebra q f)
    (h' : x ≫ rightModuleOfFunctor.arrow q f = y ≫ rightModuleOfFunctor.arrow q f) : x = y :=
  pullback.hom_ext h ((cancel_mono (rightSelfTensored q).ι).1 (by
    rwa [Category.assoc, Category.assoc]))

/-- The edge of an object of a right module lies over a marked edge. -/
theorem rightModuleOfFunctor_arrow_map (f : A ⟶ B) :
    rightModuleOfFunctor.arrow q f ≫ (ihom (Δ[1] : SSet.{u})).map q =
      rightModuleOfFunctor.toAlgebra q f ≫ f ≫ q ≫ NDelta.markedFirstArrow := by
  rw [rightModuleOfFunctor.arrow, Category.assoc, rightSelfTensored.ι_map,
    rightSelfTensored.toBase, rightModuleOfFunctor.toAlgebra, pullback.condition_assoc,
    Category.assoc]

/-- The edge of an object of a right module ends at the image of its family in `A`. -/
theorem rightModuleOfFunctor_arrow_arrowEnd (f : A ⟶ B) :
    rightModuleOfFunctor.arrow q f ≫ arrowEnd B 1 = rightModuleOfFunctor.toAlgebra q f ≫ f := by
  rw [rightModuleOfFunctor.arrow, Category.assoc, rightModuleOfFunctor.toAlgebra,
    pullback.condition]
  rfl

/-- The edges of the objects of a right module are coCartesian. -/
theorem isCoCartesianEdge_rightModuleOfFunctor_arrow (f : A ⟶ B)
    (x : (rightModuleOfFunctor q f) _⦋0⦌) :
    IsCoCartesianEdge q (ihomEdge ((rightModuleOfFunctor.arrow q f).app _ x)) :=
  rightSelfTensored.isCoCartesianEdge_vertex
    ((pullback.snd f (rightSelfTensored.toOperad q)).app _ x)

variable {B₀ B₁ : SSet.{u}} {q₀ : B₀ ⟶ NDelta.{u} 1} {q₁ : B₁ ⟶ NDelta.{u} 1} {β₀ : B ⟶ B₀}
  {β₁ : B ⟶ B₁}

/-- **A product of monoidal infinity-categories is the product of the two right modules.** -/
theorem isPullback_rightModuleMap (sq : IsPullback β₀ β₁ q₀ q₁)
    (h₀ : IsMonoidalFunctor q q₀ β₀) (h₁ : IsMonoidalFunctor q q₁ β₁) (f : A ⟶ B) :
    IsPullback (rightModuleMap f h₀) (rightModuleMap f h₁)
      (rightModuleOfFunctor.toAlgebra q₀ (f ≫ β₀))
      (rightModuleOfFunctor.toAlgebra q₁ (f ≫ β₁)) := by
  obtain ⟨rfl, -⟩ := id h₀
  have sq' := sq.map (ihom (Δ[1] : SSet.{u}))
  have hw := (rightModuleMap_toAlgebra f h₀).trans (rightModuleMap_toAlgebra f h₁).symm
  have key : ∀ s : PullbackCone (rightModuleOfFunctor.toAlgebra q₀ (f ≫ β₀))
      (rightModuleOfFunctor.toAlgebra q₁ (f ≫ β₁)), ∃ l : s.pt ⟶ rightModuleOfFunctor (β₀ ≫ q₀) f,
      l ≫ rightModuleMap f h₀ = s.fst ∧ l ≫ rightModuleMap f h₁ = s.snd := fun s => by
    have hs : (s.fst ≫ rightModuleOfFunctor.arrow _ _) ≫ (ihom (Δ[1] : SSet.{u})).map q₀ =
        (s.snd ≫ rightModuleOfFunctor.arrow _ _) ≫ (ihom (Δ[1] : SSet.{u})).map q₁ := by
      rw [Category.assoc, Category.assoc, rightModuleOfFunctor_arrow_map,
        rightModuleOfFunctor_arrow_map, reassoc_of% s.condition, Category.assoc, Category.assoc,
        reassoc_of% sq.w]
    let k := sq'.lift _ _ hs
    have hk₀ : k ≫ (ihom (Δ[1] : SSet.{u})).map β₀ = _ := sq'.lift_fst _ _ hs
    have hk₁ : k ≫ (ihom (Δ[1] : SSet.{u})).map β₁ = _ := sq'.lift_snd _ _ hs
    have hk : k ≫ arrowEnd B 1 = (s.fst ≫ rightModuleOfFunctor.toAlgebra _ _) ≫ f := by
      refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, ← map_arrowEnd, reassoc_of% hk₀, rightModuleOfFunctor_arrow_arrowEnd,
          Category.assoc, Category.assoc]
      · rw [Category.assoc, ← map_arrowEnd, reassoc_of% hk₁, rightModuleOfFunctor_arrow_arrowEnd,
          s.condition, Category.assoc, Category.assoc]
    have hr : Subcomplex.range k ≤ rightSelfTensored (β₀ ≫ q₀) :=
      rightSelfTensored.range_le k (by
        rw [Functor.map_comp, reassoc_of% hk₀, rightModuleOfFunctor_arrow_map, reassoc_of% hk]
        simp only [Category.assoc]) fun y => by
        refine isCoCartesianEdge_comp_of_isPullback sq ?_ ?_
        · rw [← ihomEdge_map_app, ← NatTrans.comp_app_apply, hk₀]
          exact isCoCartesianEdge_rightModuleOfFunctor_arrow _ _
        · rw [← ihomEdge_map_app, ← NatTrans.comp_app_apply, hk₁]
          exact isCoCartesianEdge_rightModuleOfFunctor_arrow _ _
    have hc : (s.fst ≫ rightModuleOfFunctor.toAlgebra _ _) ≫ f =
        Subcomplex.lift k hr ≫ rightSelfTensored.toOperad (β₀ ≫ q₀) := by
      rw [rightSelfTensored.toOperad, Subcomplex.lift_ι_assoc, hk]
    have hl : pullback.lift _ _ hc ≫ rightModuleOfFunctor.arrow _ _ = k := by
      rw [rightModuleOfFunctor.arrow, pullback.lift_snd_assoc, Subcomplex.lift_ι]
    refine ⟨pullback.lift (s.fst ≫ rightModuleOfFunctor.toAlgebra _ _) (Subcomplex.lift k hr) hc,
      rightModuleOfFunctor_hom_ext ?_ ?_, rightModuleOfFunctor_hom_ext ?_ ?_⟩
    · rw [Category.assoc, rightModuleMap_toAlgebra]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, rightModuleMap_arrow, reassoc_of% hl, hk₀]
    · rw [Category.assoc, rightModuleMap_toAlgebra, ← s.condition]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, rightModuleMap_arrow, reassoc_of% hl, hk₁]
  choose l hl₀ hl₁ using key
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw l hl₀ hl₁ fun s m hm₀ hm₁ =>
    rightModuleOfFunctor_hom_ext ?_ (sq'.hom_ext ?_ ?_)⟩⟩
  · rw [← rightModuleMap_toAlgebra f h₀, reassoc_of% hm₀, reassoc_of% hl₀]
  · rw [Category.assoc, Category.assoc, ← rightModuleMap_arrow f h₀, reassoc_of% hm₀,
      reassoc_of% hl₀]
  · rw [Category.assoc, Category.assoc, ← rightModuleMap_arrow f h₁, reassoc_of% hm₁,
      reassoc_of% hl₁]

variable {p : A ⟶ NDelta.{u} 1} {N T₀ T₁ : SSet.{u}} {l : N ⟶ A}

/-- Composites of maps of right modules give composites of maps of bar constructions. -/
theorem moduleBarMap_comp {M M' M'' : SSet.{u}} {r : M ⟶ A} {r' : M' ⟶ A} {r'' : M'' ⟶ A}
    {F : M' ⟶ M} {G : M'' ⟶ M'} {H : M'' ⟶ M} (hF : F ≫ r = r') (hG : G ≫ r' = r'')
    (h : G ≫ F = H) (hH : H ≫ r = r'') :
    moduleBarMap l hG ≫ moduleBarMap l hF = moduleBarMap l hH := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, moduleBarMap_fst, reassoc_of% moduleBarMap_fst hG, h, moduleBarMap_fst]
  · rw [Category.assoc, moduleBarMap_snd, moduleBarMap_snd, moduleBarMap_snd]

/-- **Relative tensor products with a product of algebras are products.** -/
theorem isStableRelativeTensor_productAlgebra (sq : IsPullback β₀ β₁ q₀ q₁)
    (h₀ : IsMonoidalFunctor q q₀ β₀) (h₁ : IsMonoidalFunctor q q₁ β₁) (f : A ⟶ B)
    (hr₀ : IsPresentablyLeftTensored.{w} (reversedMonoidal p)
      (rightModuleOfFunctor.toAlgebra q₀ (f ≫ β₀)))
    (hr₁ : IsPresentablyLeftTensored.{w} (reversedMonoidal p)
      (rightModuleOfFunctor.toAlgebra q₁ (f ≫ β₁)))
    (hl : IsLeftTensored p l)
    {P₀ : pullback (rightModuleOfFunctor.toAlgebra q₀ (f ≫ β₀)) l ⟶ T₀}
    {P₁ : pullback (rightModuleOfFunctor.toAlgebra q₁ (f ≫ β₁)) l ⟶ T₁}
    (hP₀ : IsStableRelativeTensor.{w} p _ l P₀) (hP₁ : IsStableRelativeTensor.{w} p _ l P₁)
    (hT : ∃ _ : (T₀ ⊗ T₁).Quasicategory, InfinityCat.IsPresentable.{w} (T₀ ⊗ T₁))
    (hTs : SSet.IsStableCategory (T₀ ⊗ T₁)) :
    IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra q f) l
      (lift (moduleBarMap l (rightModuleMap_toAlgebra f h₀) ≫ P₀)
        (moduleBarMap l (rightModuleMap_toAlgebra f h₁) ≫ P₁)) := by
  have sq' := isPullback_rightModuleMap sq h₀ h₁ f
  obtain ⟨hM, hf, -⟩ := isLinearFunctor_fst_snd hl.isDeltaMonoidal.isCoCartesianFibration
    hr₀.1 hr₁.1
  have he : sq'.isoPullback.hom ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.toAlgebra _ _ =
      rightModuleOfFunctor.toAlgebra q f := by
    rw [← Category.assoc, sq'.isoPullback_hom_fst, rightModuleMap_toAlgebra]
  have h := isStableRelativeTensor_moduleBarMap_comp hM
    (fun e he => RightTensored.isCoCartesianEdge_map hr₀.1 _ (hf.2 e he)) hl sq'.isoPullback he
    (isStableRelativeTensor_product hr₀ hr₁ hl hP₀ hP₁ hT hTs)
  rwa [comp_lift,
    reassoc_of% moduleBarMap_comp (l := l) rfl he sq'.isoPullback_hom_fst
      (rightModuleMap_toAlgebra f h₀),
    reassoc_of% moduleBarMap_comp (l := l) pullback.condition.symm he sq'.isoPullback_hom_snd
      (rightModuleMap_toAlgebra f h₁)] at h

end FurtherTheory
