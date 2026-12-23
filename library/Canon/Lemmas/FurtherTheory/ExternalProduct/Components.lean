import Canon.Lemmas.FurtherTheory.ExternalProduct.BarMap

/-!
# The components of a functor of bar constructions

An object `(b, a₁, …, aₙ, c)` of a two-sided bar construction is given by the family `a₁, …, aₙ`, by
an edge out of `(b, a₁, …, aₙ)` and by an edge out of `(a₁, …, aₙ, c)`.  Functors `φ`, `β` and `γ`
are applied to these three components, and so their maps of bar constructions compose.

## Main results

* `FurtherTheory.bar_hom_ext`
* `FurtherTheory.barMap_firstEdge`, `FurtherTheory.barMap_lastEdge`
* `FurtherTheory.barMap_comp_barMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat

namespace FurtherTheory

variable {A A' A'' B B' B'' C C' C'' E : SSet.{u}} {qB : B ⟶ NDelta.{u} 1}
  {qB' : B' ⟶ NDelta.{u} 1} {qB'' : B'' ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qC' : C' ⟶ NDelta.{u} 1} {qC'' : C'' ⟶ NDelta.{u} 1}

/-- A monoidal functor, applied to the edges that give the action of `B` on itself. -/
theorem selfTensoredMap_ι {β : B ⟶ B'} (h : IsMonoidalFunctor qB qB' β) :
    selfTensoredMap h ≫ (selfTensored qB').ι =
      (selfTensored qB).ι ≫ (ihom (Δ[1] : SSet.{u})).map β :=
  Subcomplex.lift_ι _ _

/-- Maps to a bar construction agree if their three components do. -/
theorem bar_hom_ext {F : A ⟶ B} {G : A ⟶ C}
    {a b : E ⟶ pullback (pullback.fst F (selfTensored.toOperad qB))
      (pullback.fst G (selfTensored.toOperad qC))}
    (h₀ : a ≫ pullback.fst _ _ ≫ pullback.fst _ _ = b ≫ pullback.fst _ _ ≫ pullback.fst _ _)
    (h₁ : a ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ (selfTensored qB).ι =
      b ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ (selfTensored qB).ι)
    (h₂ : a ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫ (selfTensored qC).ι =
      b ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫ (selfTensored qC).ι) : a = b := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
  · simpa only [Category.assoc] using h₀
  · rw [← cancel_mono (selfTensored qB).ι]
    simpa only [Category.assoc] using h₁
  · rw [Category.assoc, Category.assoc, ← pullback.condition]
    exact h₀
  · rw [← cancel_mono (selfTensored qC).ι]
    simpa only [Category.assoc] using h₂

variable {F : A ⟶ B} {G : A ⟶ C} {F' : A' ⟶ B'} {G' : A' ⟶ C'} {F'' : A'' ⟶ B''} {G'' : A'' ⟶ C''}
  {φ : A ⟶ A'} {β : B ⟶ B'} {γ : C ⟶ C'} (hβ : IsMonoidalFunctor qB qB' β)
  (hγ : IsMonoidalFunctor qC qC' γ) (hF : F ≫ β = φ ≫ F') (hG : G ≫ γ = φ ≫ G')

/-- The edge that gives the first entry. -/
@[reassoc]
theorem barMap_firstEdge : barMap φ β γ hβ hγ hF hG ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫
      (selfTensored (reversedMonoidal qB')).ι =
    pullback.fst _ _ ≫ pullback.snd _ _ ≫ (selfTensored (reversedMonoidal qB)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map β := by
  rw [barMap, pullback.lift_fst_assoc, Category.assoc, pullback.lift_snd_assoc, Category.assoc,
    selfTensoredMap_ι]

/-- The edge that gives the last entry. -/
@[reassoc]
theorem barMap_lastEdge : barMap φ β γ hβ hγ hF hG ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫
      (selfTensored qC').ι =
    pullback.snd _ _ ≫ pullback.snd _ _ ≫ (selfTensored qC).ι ≫
      (ihom (Δ[1] : SSet.{u})).map γ := by
  rw [barMap, pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd_assoc, Category.assoc,
    selfTensoredMap_ι]

/-- **Functors of bar constructions compose.** -/
theorem barMap_comp_barMap {φ' : A' ⟶ A''} {β' : B' ⟶ B''} {γ' : C' ⟶ C''}
    (hβ' : IsMonoidalFunctor qB' qB'' β') (hγ' : IsMonoidalFunctor qC' qC'' γ')
    (hF' : F' ≫ β' = φ' ≫ F'') (hG' : G' ≫ γ' = φ' ≫ G'') {φ'' : A ⟶ A''} {β'' : B ⟶ B''}
    {γ'' : C ⟶ C''} (hβ'' : IsMonoidalFunctor qB qB'' β'') (hγ'' : IsMonoidalFunctor qC qC'' γ'')
    (hF'' : F ≫ β'' = φ'' ≫ F'') (hG'' : G ≫ γ'' = φ'' ≫ G'') (h₀ : φ ≫ φ' = φ'')
    (h₁ : β ≫ β' = β'') (h₂ : γ ≫ γ' = γ'') :
    barMap φ β γ hβ hγ hF hG ≫ barMap φ' β' γ' hβ' hγ' hF' hG' =
      barMap φ'' β'' γ'' hβ'' hγ'' hF'' hG'' := by
  subst h₀ h₁ h₂
  refine bar_hom_ext ?_ ?_ ?_
  · rw [Category.assoc, barMap_scalars, reassoc_of% barMap_scalars, barMap_scalars]
  · rw [Category.assoc, barMap_firstEdge, barMap_firstEdge_assoc, barMap_firstEdge,
      Functor.map_comp]
  · rw [Category.assoc, barMap_lastEdge, barMap_lastEdge_assoc, barMap_lastEdge, Functor.map_comp]

end FurtherTheory
