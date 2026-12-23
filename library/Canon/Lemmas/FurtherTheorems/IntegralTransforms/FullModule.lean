import Canon.FurtherTheory.ExternalProduct
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.FullInclusions

/-!
# Modules of full monoidal parts

Let `i : A' ⟶ A` and `j : B' ⟶ B` be full inclusions of monoidal infinity-categories and
`f : A ⟶ B` a monoidal functor that carries `A'` to `B'`.  Then `B'`, as a module over `A'`, is a
full part of `B`, as a module over `A`.

## Main results

* `FurtherTheorems.IntegralTransforms.isFullInclusion_selfTensoredMap`
* `FurtherTheorems.IntegralTransforms.isFullInclusion_module`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

section Module

variable {A A' B B' : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {q' : B' ⟶ NDelta.{u} 1} {i : A' ⟶ A}
  {j : B' ⟶ B}

open FurtherTheory (selfTensoredMap selfTensoredMap_toOperad)

/-- The action of a monoidal infinity-category on itself, along a monoidal functor, on edges. -/
theorem selfTensoredMap_ι (hm : IsMonoidalFunctor q' q j) :
    selfTensoredMap hm ≫ (selfTensored q).ι = (selfTensored q').ι ≫
      (ihom (Δ[1] : SSet.{u})).map j :=
  Subcomplex.lift_ι _ _

/-- The action of a full monoidal part on itself consists of the edges with both ends in the
part. -/
theorem exists_selfTensoredMap_lift (hj : IsFullInclusion j) (hm : IsMonoidalFunctor q' q j)
    {T : SSet.{u}} (f : T ⟶ selfTensored q)
    (h₀ : ∀ t : T _⦋0⦌, ∃ b, j.app _ b = (f ≫ selfTensored.source q).app _ t)
    (h₁ : ∀ t : T _⦋0⦌, ∃ b, j.app _ b = (f ≫ selfTensored.toOperad q).app _ t) :
    ∃ g, g ≫ selfTensoredMap hm = f := by
  obtain ⟨g, hg⟩ := (hj.ihom (Δ[1] : SSet.{u})).exists_lift (f ≫ (selfTensored q).ι) fun t => by
    refine hj.exists_ihom_app_eq _ fun k => ?_
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    match k with
    | 0 => exact h₀ t
    | 1 => exact h₁ t
  have hmap := map_arrowEnd j (1 : Fin 2)
  refine ⟨Subcomplex.lift g (selfTensored.range_le g ?_ fun t => ?_),
    (cancel_mono (selfTensored q).ι).1 ?_⟩
  · have e₁ : g ≫ (ihom (Δ[1] : SSet.{u})).map q' = f ≫ selfTensored.toBase q ≫
        NDelta.markedArrow := by
      rw [← hm.1, Functor.map_comp, reassoc_of% hg, selfTensored.ι_map]
    have e₂ : g ≫ arrowEnd B' 1 ≫ q' = f ≫ selfTensored.toBase q := by
      rw [← hm.1, ← reassoc_of% hmap, reassoc_of% hg]
      simp only [selfTensored.toBase, selfTensored.toOperad, Category.assoc]
    rw [e₁, ← Category.assoc, e₂, Category.assoc]
  · have h := isCoCartesianEdge_of_isFullInclusion hj (p := q) (e := ihomEdge (g.app _ t)) (by
      rw [← ihomEdge_ihomMap, ← NatTrans.comp_app_apply, hg]
      exact selfTensored.isCoCartesianEdge_vertex _)
    rwa [hm.1] at h
  · rw [Category.assoc, selfTensoredMap_ι, Subcomplex.lift_ι_assoc, hg]

/-- The action of a full monoidal part on itself is a full part of the action. -/
theorem isFullInclusion_selfTensoredMap (hj : IsFullInclusion j) (hm : IsMonoidalFunctor q' q j) :
    IsFullInclusion (selfTensoredMap hm) where
  mono := by
    have := (hj.ihom (Δ[1] : SSet.{u})).mono
    have h : Mono (selfTensoredMap hm ≫ (selfTensored q).ι) := by
      rw [selfTensoredMap_ι]
      exact mono_comp _ _
    exact mono_of_mono _ (selfTensored q).ι
  exists_lift {T} f hf := by
    have e : selfTensoredMap hm ≫ selfTensored.source q = selfTensored.source q' ≫ j := by
      rw [selfTensored.source, ← Category.assoc, selfTensoredMap_ι, Category.assoc, map_arrowEnd]
      rfl
    refine exists_selfTensoredMap_lift hj hm f (fun t => ?_) fun t => ?_
    · obtain ⟨s, hs⟩ := hf t
      exact ⟨_, (congrArg (fun φ => φ.app _ s) e).symm.trans
        (congrArg ((selfTensored.source q).app _) hs)⟩
    · obtain ⟨s, hs⟩ := hf t
      exact ⟨_, (congrArg (fun φ => φ.app _ s) (selfTensoredMap_toOperad hm)).symm.trans
        (congrArg ((selfTensored.toOperad q).app _) hs)⟩

variable {f : A ⟶ B} {f' : A' ⟶ B'}

open leftModuleOfFunctor

variable {S : leftModuleOfFunctor q' f' ⟶ leftModuleOfFunctor q f}

/-- **Modules of full monoidal parts are full parts.**  The objects of the part are those whose
scalars and whose entries lie in the parts. -/
theorem isFullInclusion_module (hi : IsFullInclusion i) (hj : IsFullInclusion j)
    (hm : IsMonoidalFunctor q' q j) (w : f' ≫ j = i ≫ f)
    (h₁ : S ≫ toAlgebra q f = toAlgebra q' f' ≫ i)
    (h₂ : S ≫ arrow q f = arrow q' f' ≫ (ihom (Δ[1] : SSet.{u})).map j) :
    IsFullInclusion S ∧ ∀ m : (leftModuleOfFunctor q f) _⦋0⦌, (∃ m', S.app _ m' = m) ↔
      (∃ a, i.app _ a = (toAlgebra q f).app _ m) ∧ ∃ b, j.app _ b = (source q f).app _ m := by
  have hs := isFullInclusion_selfTensoredMap hj hm
  have := hj.mono
  have w' : selfTensored.toOperad q' ≫ j = selfTensoredMap hm ≫ selfTensored.toOperad q :=
    (selfTensoredMap_toOperad hm).symm
  have hS : S = pullback.map f' (selfTensored.toOperad q') f (selfTensored.toOperad q) i
      (selfTensoredMap hm) j w w' := by
    refine pullback.hom_ext ?_ ((cancel_mono (selfTensored q).ι).1 ?_)
    · exact h₁.trans (pullback.lift_fst _ _ _).symm
    · refine (Category.assoc _ _ _).trans (h₂.trans ?_)
      rw [pullback.lift_snd, Category.assoc, selfTensoredMap_ι]
      exact Category.assoc _ _ _
  have hS' := hi.pullbackMap hs w w'
  have h₀ : S ≫ source q f = source q' f' ≫ j := by
    have e : ∀ {D E : SSet.{u}} (d : D ⟶ NDelta.{u} 1) (g : E ⟶ D),
        source d g = arrow d g ≫ arrowEnd D 0 := fun d g => (Category.assoc _ _ _).symm
    rw [e, e, reassoc_of% h₂, map_arrowEnd, Category.assoc]
  refine ⟨hS ▸ hS', fun m => ⟨?_, fun ⟨⟨a, ha⟩, b, hb⟩ => ?_⟩⟩
  · rintro ⟨m', rfl⟩
    exact ⟨⟨_, (congrArg (fun φ => φ.app _ m') h₁).symm⟩,
      _, (congrArg (fun φ => φ.app _ m') h₀).symm⟩
  · have hc : ∀ {Y Z : SSet.{u}} (y : Y _⦋0⦌) (g : Y ⟶ Z) (t : (Δ[0] : SSet.{u}) _⦋0⦌),
        (SSet.const y ≫ g).app _ t = g.app _ y := fun y g t =>
      congrArg (g.app _) (const_app_zero y t)
    let y := (pullback.snd f (selfTensored.toOperad q)).app _ m
    have hy : j.app _ (f'.app _ a) = (selfTensored.toOperad q).app _ y :=
      (congrArg (fun φ => φ.app _ a) w).trans ((congrArg (f.app _) ha).trans
        (congrArg (fun φ => φ.app _ m)
          (pullback.condition (f := f) (g := selfTensored.toOperad q))))
    obtain ⟨v, hv⟩ := exists_selfTensoredMap_lift hj hm (SSet.const y : Δ[0] ⟶ _)
      (fun t => ⟨b, hb.trans (hc y (selfTensored.source q) t).symm⟩)
      fun t => ⟨f'.app _ a, hy.trans (hc y (selfTensored.toOperad q) t).symm⟩
    obtain ⟨g, hg⟩ := hi.exists_pullbackMap_lift hs w w' (SSet.const m : Δ[0] ⟶ _)
      (fun t => ⟨a, ha.trans (hc _ _ t).symm⟩) fun t => ⟨v.app _ t, (congrArg (fun φ => φ.app _ t)
        hv).trans ((const_app_zero _ t).trans (hc _ _ t).symm)⟩
    refine ⟨g.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
    rw [hS]
    exact (congrArg (fun φ => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) hg).trans (const_app_zero m _)

end Module

end FurtherTheorems.IntegralTransforms
