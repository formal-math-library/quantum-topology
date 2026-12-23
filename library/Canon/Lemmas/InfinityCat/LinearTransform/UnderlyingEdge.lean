import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.SupSquare

/-!
# Edges of tensored infinity-categories of monoidal functors

The map of `LC^⊗` to `C` that forgets the marked object is an inner fibration.  An edge of `C`, as
tensored over `A` through a monoidal functor, that lies over a degenerate edge of `A` is invertible
as soon as the edge of its marked objects is.

## Main results

* `InfinityCat.selfTensored.innerFibration_toOperad`
* `InfinityCat.leftModuleOfFunctor.isInvertibleEdge_of_source`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite

namespace InfinityCat

namespace selfTensored

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- Forgetting the marked object is an inner fibration. -/
theorem innerFibration_toOperad [InnerFibration p] : InnerFibration (toOperad p) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_arrows_inner (q := p) Λ[_, i]
    (SSet.innerAnodyneExtensions.horn_ι h0 hn) (uncurry (u ≫ (selfTensored p).ι)) v
    (uncurry (v ≫ p ≫ NDelta.markedArrow))
    (by rw [lift_const_uncurry, Category.assoc]; exact sq.w)
    (by
      rw [← uncurry_natural_right, Category.assoc, ι_map, ← uncurry_natural_left, toBase]
      congr 1
      simp only [← Category.assoc, sq.w])
    (by simp only [lift_const_uncurry, Category.assoc, NDelta.markedArrow_arrowEnd_one,
      Category.comp_id])
  have hend : curry l ≫ arrowEnd C 1 = v := by rw [curry_arrowEnd, hl₂]
  have hhorn : Λ[_, i].ι ≫ curry l = u ≫ (selfTensored p).ι := by
    rw [← curry_natural_left, hl₁, curry_uncurry]
  have hle : Subcomplex.range (curry l) ≤ selfTensored p := by
    refine range_le (curry l) ?_ fun y => ?_
    · rw [← curry_natural_right, hl₃, curry_uncurry, reassoc_of% hend, Category.assoc]
    · obtain ⟨z, rfl⟩ : ∃ z : (Λ[_, i] : SSet.{u}) _⦋0⦌, (Λ[_, i]).ι.app _ z = y :=
        ⟨⟨y, by rw [SSet.horn_obj_zero]; trivial⟩, rfl⟩
      rw [← NatTrans.comp_app_apply, hhorn]
      exact isCoCartesianEdge_vertex (u.app _ z)
  refine ⟨⟨⟨Subcomplex.lift (curry l) hle, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (selfTensored p).ι, Category.assoc, Subcomplex.lift_ι, hhorn]
  · rw [toOperad, ← Category.assoc, Subcomplex.lift_ι, hend]

end selfTensored

namespace leftModuleOfFunctor

variable {A B : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- An edge over a degenerate edge of `A` is invertible if the edge of marked objects is. -/
theorem isInvertibleEdge_of_source (hq : IsCoCartesianFibration q)
    (ε : Δ[1] ⟶ leftModuleOfFunctor q f) (a : A _⦋0⦌) (hε : ε ≫ toAlgebra q f = SSet.const a)
    (hinv : B.IsInvertibleEdge (SSet.yonedaEquiv (ε ≫ source q f))) :
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv ε)) := by
  have := quasicategory_nDelta_one.{u}
  have := hq.1
  have : InnerFibration (selfTensored.toOperad q) := selfTensored.innerFibration_toOperad
  let ε' : Δ[1] ⟶ (selfTensored q : SSet.{u}) := ε ≫ pullback.snd _ _
  have hε' : ε' ≫ selfTensored.toOperad q = SSet.const (f.app _ a) := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ f) hε).trans (const_comp _ _)
  have hdeg : (selfTensored.toBase q).app _ (SSet.yonedaEquiv ε') =
      (NDelta.{u} 1).σ 0 (q.app _ (f.app _ a)) := by
    rw [← SSet.yonedaEquiv_comp, selfTensored.toBase, ← Category.assoc, hε', const_comp]
    exact yonedaEquiv_const_edge _
  have hco : IsCoCartesianEdge q ((selfTensored.source q).app _ (SSet.yonedaEquiv ε')) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
    exact isCoCartesianEdge_of_isInvertibleEdge hq.1
      (Edge.mk' (SSet.yonedaEquiv (ε ≫ source q f))) hinv
  have := (selfTensored.isCoCartesianFibration_toBase hq).1
  obtain ⟨I⟩ := (selfTensored.isCoCartesianEdge_toBase hq hco).invStruct_of_degenerate hdeg
  obtain ⟨e₁, he₁, hi⟩ := exists_invertible_fibre_edge (q := selfTensored.toOperad q)
    (s := f.app _ a) (f := Edge.mk' (SSet.yonedaEquiv ε'))
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩ (by
      rw [Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hε']
      exact yonedaEquiv_const_edge _)
  let φ : (fibre (selfTensored.toOperad q) (f.app _ a) : SSet.{u}) ⟶ leftModuleOfFunctor q f :=
    pullback.lift (SSet.const a) (fibre _ _).ι (by rw [const_comp, fibre_ι_comp])
  refine isInvertibleEdge_of_edge_eq ?_ (hi.map φ)
  apply SSet.yonedaEquiv.symm.injective
  refine pullback.hom_ext ?_ ?_
  · refine Eq.trans ?_ ((congrArg (· ≫ toAlgebra q f) (Equiv.symm_apply_apply _ ε)).trans hε).symm
    rw [Edge.map_edge, ← yonedaEquiv_symm_comp, Category.assoc, pullback.lift_fst, comp_const]
  · refine Eq.trans ?_ (congrArg (· ≫ pullback.snd _ _) (Equiv.symm_apply_apply _ ε)).symm
    rw [Edge.map_edge, ← yonedaEquiv_symm_comp, Category.assoc, pullback.lift_snd,
      yonedaEquiv_symm_comp]
    exact (congrArg SSet.yonedaEquiv.symm he₁).trans (Equiv.symm_apply_apply _ ε')

end leftModuleOfFunctor

end InfinityCat
