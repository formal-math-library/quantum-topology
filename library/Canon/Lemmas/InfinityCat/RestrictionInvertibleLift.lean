import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension

/-!
# Restriction along a monomorphism is an isofibration

For a monomorphism of simplicial sets `i : P ⟶ Q` and a quasicategory `Y` restriction along `i`
from `Fun(Q, Y)` to `Fun(P, Y)` is an isofibration: a natural equivalence on the image extends
by degenerate components at the other vertices (Lurie, *Higher topos theory*, Corollary 2.4.6.5
with Proposition 1.2.7.3).

## Main results

* `InfinityCat.isIsofibration_pre`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

open LocalizationExistence (isInvertibleEdge_app)

variable {P Q Y : SSet.{u}}

/-- An edge of a functor complex as a homotopy, and its components. -/
theorem component_uncurry (h : ((ihom Q).obj Y) _⦋1⦌) (b : Q _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm h)) = (SSet.evalAt Y b).app _ h := by
  rw [← comp_evalAt, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Restriction along a monomorphism is an isofibration of functor quasicategories. -/
theorem isIsofibration_pre (i : P ⟶ Q) [Mono i] [Quasicategory Y] :
    IsIsofibration ((pre i).app Y) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun x y f ⟨I⟩ => ?_⟩
  have := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from Y)
    stdSimplex.isTerminalObj₀).1 inferInstance
  let q := stdSimplex.isTerminalObj₀.from Y
  let R := Subcomplex.range i
  let e := inv (Subcomplex.toRange i)
  let g : (R : SSet.{u}) ⊗ Δ[1] ⟶ Y :=
    e ▷ _ ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f.edge)
  let a : Q ⟶ Y := SSet.homOfVertex x
  have he : e ≫ i = R.ι := by
    simp [e, R]
  have hg₀ : ι₀ ≫ g = R.ι ≫ a := by
    have h := congrArg SSet.homOfVertex f.src_eq
    rw [SSet.homOfVertex_pre_app_vertex] at h
    rw [ι₀_comp_assoc, ← he, Category.assoc]
    refine congrArg (e ≫ ·) (Eq.trans ?_ h)
    rw [SSet.homOfVertex, ← yonedaEquiv_symm_δ (1 : Fin 2), uncurry_natural_left,
      ← Category.assoc]
    congr 1
  have hedge : ∀ k : (R : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)) := fun k => by
    rw [lift_whiskerRight_assoc, SSet.const_comp, component_uncurry]
    exact isCoCartesianEdge_of_invertible (isInvertibleEdge_app _ ⟨I.ofEq rfl⟩)
  obtain ⟨G, hG, hG₀, -, hGc⟩ := exists_coCartesian_homotopy_extension (p := q) R g a
    (stdSimplex.isTerminalObj₀.from _) hg₀ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) hedge fun b _ =>
      ⟨Y.σ 0 (a.app _ b), δ_comp_σ_succ_apply (0 : Fin 1) _,
        SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _),
        HomInitial.isCoCartesianEdge_degenerate rfl⟩
  let s := SSet.yonedaEquiv (MonoidalClosed.curry G)
  have hs : ((ihom Q).obj Y).δ 1 s = x := by
    refine SSet.yonedaEquiv.symm.injective (uncurry_injective ?_)
    rw [← yonedaEquiv_symm_δ, Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry]
    have h := congrArg (fst Q Δ[0] ≫ ·) hG₀
    simp only [a, SSet.homOfVertex] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rw [← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      ext d z
      refine SSet.stdSimplex.ext _ _ fun j => ?_
      change (1 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom z.2 j) = 0
      rw [Subsingleton.elim (α := Fin 1) (SSet.stdSimplex.asOrderHom z.2 j) 0]
      rfl
    · rw [← Category.assoc]
      exact (congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ (𝟙 (Q ⊗ (Δ[0] : SSet.{u})))
        (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _))).trans (Category.id_comp _)
  have hinv : ((ihom Q).obj Y).IsInvertibleEdge s := by
    refine isInvertibleEdge_curry_of_components G fun b => ?_
    have hc := hGc b
    have := HomInitial.quasicategory_point.{u}
    have : InnerFibration q := inferInstance
    obtain ⟨J⟩ := IsCoCartesianEdge.invStruct_of_degenerate hc
      (s := stdSimplex.obj₀Equiv.symm 0)
      (SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))
    exact ⟨J.ofEq rfl⟩
  obtain ⟨J⟩ := hinv
  refine ⟨((ihom Q).obj Y).δ 0 s, Edge.mk s hs rfl, ⟨J.ofEq rfl⟩, ?_⟩
  refine SSet.yonedaEquiv.symm.injective (uncurry_injective ?_)
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (((pre i).app Y).app _ s)) = _
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app, Equiv.symm_apply_apply, uncurry_curry]
  rw [show i ▷ (Δ[1] : SSet.{u}) = Subcomplex.toRange i ▷ _ ≫ R.ι ▷ _ from
    (congrArg (· ▷ _) (Subcomplex.toRange_ι i).symm).trans (comp_whiskerRight _ _ _), Category.assoc,
    hG, ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]

end InfinityCat
