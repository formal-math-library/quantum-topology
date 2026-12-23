import Canon.FurtherTheory.ExternalProduct
import Canon.Lemmas.FurtherTheory.ExternalProduct.CoCartesianEdges
import Canon.Lemmas.FurtherTheory.ExternalProduct.Entries

/-!
# Maps of bar constructions

Let `B` and `C` be tensored over `A`, and `B'` and `C'` over `A'`, through monoidal functors, and
let `φ : A ⟶ A'`, `β : B ⟶ B'` and `γ : C ⟶ C'` be compatible with these.  The map of bar
constructions `FurtherTheory.barMap` is `φ`, `β` and `γ` on the entries; it preserves coCartesian
edges and over `[0]` it is the pair of `β` and `γ`.

## Main results

* `FurtherTheory.isCoCartesianEdge_barMap`
* `FurtherTheory.fibreMap_barMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet InfinityCat

noncomputable section

namespace FurtherTheory

variable {A A' B B' C C' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {p' : A' ⟶ NDelta.{u} 1}
  {qB : B ⟶ NDelta.{u} 1} {qB' : B' ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qC' : C' ⟶ NDelta.{u} 1} {F : A ⟶ B} {F' : A' ⟶ B'} {G : A ⟶ C} {G' : A' ⟶ C'} {φ : A ⟶ A'}
  {β : B ⟶ B'} {γ : C ⟶ C'}

/-- The objects acted on, under a monoidal functor. -/
theorem selfTensoredMap_source (hβ : IsMonoidalFunctor qB qB' β) :
    selfTensoredMap hβ ≫ selfTensored.source qB' = selfTensored.source qB ≫ β := by
  rw [selfTensoredMap, selfTensored.source, Subcomplex.lift_ι_assoc, Category.assoc,
    map_arrowEnd, selfTensored.source, Category.assoc]

variable (hβ : IsMonoidalFunctor qB qB' β) (hγ : IsMonoidalFunctor qC qC' γ)
  (hF : F ≫ β = φ ≫ F') (hG : G ≫ γ = φ ≫ G')

/-- The map of bar constructions on the acting objects. -/
theorem barMap_scalars : barMap φ β γ hβ hγ hF hG ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ pullback.fst _ _ ≫ φ :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (pullback.fst _ _ ≫ ·) (pullback.lift_fst _ _ _)))

/-- The map of bar constructions on the first entry. -/
theorem barMap_first :
    barMap φ β γ hβ hγ hF hG ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ selfTensored.source _ =
      pullback.fst _ _ ≫ pullback.snd _ _ ≫ selfTensored.source _ ≫ β := by
  rw [← selfTensoredMap_source (ModuleReversal.isMonoidalFunctor_reversed hβ)]
  exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (pullback.fst _ _ ≫ ·) ((pullback.lift_snd_assoc _ _ _ _).trans
      (Category.assoc _ _ _))))

/-- The map of bar constructions on the last entry. -/
theorem barMap_last :
    barMap φ β γ hβ hγ hF hG ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫ selfTensored.source _ =
      pullback.snd _ _ ≫ pullback.snd _ _ ≫ selfTensored.source _ ≫ γ := by
  rw [← selfTensoredMap_source hγ]
  exact (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (pullback.snd _ _ ≫ ·) ((pullback.lift_snd_assoc _ _ _ _).trans
      (Category.assoc _ _ _))))

/-- The map of bar constructions lies over `N(Δᵒᵖ)`. -/
theorem barMap_barToBase (hφ : φ ≫ p' = p) :
    barMap φ β γ hβ hγ hF hG ≫ barToBase p' _ _ = barToBase p _ _ := by
  subst hφ
  have h := congrArg (· ≫ p') (barMap_scalars hβ hγ hF hG)
  simpa only [barToBase, Category.assoc] using h

/-- **The map of bar constructions over `[0]`**, where the objects are pairs, is the pair of the two
functors. -/
theorem fibreMap_barMap (hφ : φ ≫ p' = p)
    {e : (fibre (barToBase p (pullback.fst F (selfTensored.toOperad (reversedMonoidal qB)))
      (pullback.fst G (selfTensored.toOperad qC))) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
        (deltaUnderlying 1 qB : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u})}
    (he : e ≫ ((deltaUnderlying 1 qB).ι ⊗ₘ (deltaUnderlying 1 qC).ι) =
      (fibre _ _).ι ≫ lift
        (pullback.fst _ _ ≫ pullback.snd _ _ ≫ selfTensored.source (reversedMonoidal qB))
        (pullback.snd _ _ ≫ pullback.snd _ _ ≫ selfTensored.source qC))
    {e' : (fibre (barToBase p' (pullback.fst F' (selfTensored.toOperad (reversedMonoidal qB')))
      (pullback.fst G' (selfTensored.toOperad qC'))) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
        (deltaUnderlying 1 qB' : SSet.{u}) ⊗ (deltaUnderlying 1 qC' : SSet.{u})}
    (he' : e' ≫ ((deltaUnderlying 1 qB').ι ⊗ₘ (deltaUnderlying 1 qC').ι) =
      (fibre _ _).ι ≫ lift
        (pullback.fst _ _ ≫ pullback.snd _ _ ≫ selfTensored.source (reversedMonoidal qB'))
        (pullback.snd _ _ ≫ pullback.snd _ _ ≫ selfTensored.source qC')) :
    fibreMap (barMap φ β γ hβ hγ hF hG) (barMap_barToBase hβ hγ hF hG hφ) _ ≫ e' =
      e ≫ (fibreMap β hβ.1 _ ⊗ₘ fibreMap γ hγ.1 _) := by
  have := mono_ι_tensorHom_ι (deltaUnderlying 1 qB') (deltaUnderlying 1 qC')
  have h₁ : fibreMap β hβ.1 (NDelta.corolla 1) ≫ (deltaUnderlying 1 qB').ι =
    (deltaUnderlying 1 qB).ι ≫ β := Subcomplex.lift_ι _ _
  have h₂ : fibreMap γ hγ.1 (NDelta.corolla 1) ≫ (deltaUnderlying 1 qC').ι =
    (deltaUnderlying 1 qC).ι ≫ γ := Subcomplex.lift_ι _ _
  rw [← cancel_mono ((deltaUnderlying 1 qB').ι ⊗ₘ (deltaUnderlying 1 qC').ι), Category.assoc,
    Category.assoc, he', tensorHom_comp_tensorHom, h₁, h₂, ← tensorHom_comp_tensorHom,
    reassoc_of% he]
  rw [fibreMap, Subcomplex.lift_ι_assoc, Category.assoc]
  refine congrArg ((fibre _ _).ι ≫ ·) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc, barMap_first]
    simp only [Category.assoc]
  · rw [Category.assoc, Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc, barMap_last]
    simp only [Category.assoc]

/-- **The map of bar constructions preserves coCartesian edges.** -/
theorem isCoCartesianEdge_barMap (hA : IsDeltaMonoidal 1 p) (hA' : IsDeltaMonoidal 1 p')
    (hB : IsDeltaMonoidal 1 qB) (hB' : IsDeltaMonoidal 1 qB') (hC : IsDeltaMonoidal 1 qC)
    (hC' : IsDeltaMonoidal 1 qC') (hF₀ : IsMonoidalFunctor p qB F)
    (hF₁ : IsMonoidalFunctor p' qB' F') (hG₀ : IsMonoidalFunctor p qC G)
    (hG₁ : IsMonoidalFunctor p' qC' G') (hφ : IsMonoidalFunctor p p' φ) {e}
    (he : IsCoCartesianEdge (barToBase p _ _) e) :
    IsCoCartesianEdge (barToBase p' _ _) ((barMap φ β γ hβ hγ hF hG).app _ e) := by
  obtain ⟨h₁, h₂, h₃⟩ := (isCoCartesianEdge_bar_iff hA hB hC hF₀ hG₀ e).1 he
  refine (isCoCartesianEdge_bar_iff hA' hB' hC' hF₁ hG₁ _).2 ⟨?_, ?_, ?_⟩
  · exact (congrArg (fun m => m.app _ e) (barMap_scalars hβ hγ hF hG)).symm ▸ hφ.2 _ h₁
  · exact (congrArg (fun m => m.app _ e) (barMap_first hβ hγ hF hG)).symm ▸ hβ.2 _ h₂
  · exact (congrArg (fun m => m.app _ e) (barMap_last hβ hγ hF hG)).symm ▸ hγ.2 _ h₃

end FurtherTheory
