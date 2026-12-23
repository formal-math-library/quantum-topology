import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableDescent
import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.DerivedGeometry.IndProper.PullbackConservative
import Mathlib.CategoryTheory.Yoneda

/-!
# Universal left adjointability for de Rham prestacks of functors of sets

A map out of the de Rham prestack of a functor of sets is universally left adjointable as soon as
it is so on finitely or infinitely many pieces that are so over the functor and jointly reach all
its points over reduced algebras.  A map of functors is so as soon as each point of the target
over a reduced algebra comes from a point whose base change is so.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main results

* `LanglandsSpectral.isUniversallyLeftAdjointable_of_pieces`
* `LanglandsSpectral.isUniversallyLeftAdjointable_functorDeRham_of_baseChange`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- **Descent along pieces**: a map out of `G_dR` is universally left adjointable when it is so on
pieces over `G`, themselves universally left adjointable, that jointly reach all points of `G`
over reduced algebras. -/
theorem isUniversallyLeftAdjointable_of_pieces {G : CommAlgCat.{u} k ⥤ Type u} {ι₀ : Type u}
    {H : ι₀ → CommAlgCat.{u} k ⥤ Type u} (g : ∀ a, H a ⟶ G) {V : Prestack k}
    (φ : (functorDeRham k).obj G ⟶ V)
    (hg : ∀ a, IsUniversallyLeftAdjointable ((functorDeRham k).map (g a)))
    (hφ : ∀ a, IsUniversallyLeftAdjointable ((functorDeRham k).map (g a) ≫ φ))
    (hsurj : ∀ (A : CommAlgCat.{u} k), IsReduced A → ∀ ξ : G.obj A,
      ∃ (a : ι₀) (y : (H a).obj A), (g a).app A y = ξ) :
    IsUniversallyLeftAdjointable φ := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := exists_triangulated_qcohHo (k := k)
  refine IsUniversallyLeftAdjointable.of_forall_comp
    (g := fun a => (functorDeRham k).map (g a))
    (fun a A t => (hg a).isLeftAdjointableAt_field _) (fun A t M hM => ?_) hφ
  suffices IsIso (0 : M ⟶ M) by
    rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : M ⟶ M), zero_comp]
  refine isIso_of_forall_pullback_spec hm 0 fun B x => ?_
  obtain ⟨R, ξ, hξ⟩ := exists_element_functorDeRham (x ≫ fibreProduct.fst φ t)
  obtain ⟨a, y, hy⟩ := hsurj R.obj R.property ξ
  obtain ⟨p, hp⟩ := hξ (g a) y hy
  have sq := fibreProduct.isPullback_fst_mapLeft ((functorDeRham k).map (g a)) φ t
  have w : p.hom.left ≫ ((functorDeRham k).map (g a)).hom.left =
      x.hom.left ≫ (fibreProduct.fst φ t).hom.left := fibreProduct.left_congr hp
  let L : Spec B ⟶ fibreProduct ((functorDeRham k).map (g a) ≫ φ) t :=
    ObjectProperty.homMk (Over.homMk (sq.lift _ _ w) (by
      rw [← Over.w (fibreProduct.fst ((functorDeRham k).map (g a) ≫ φ) t).hom,
        sq.lift_fst_assoc]
      exact Over.w p.hom))
  have hL : L ≫ fibreProduct.mapLeft ((functorDeRham k).map (g a)) rfl = x :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_snd _ _ w))
  have hz : IsZero ((sheafPullback x).obj M) := by
    rw [← hL, sheafPullback_comp]
    exact (sheafPullback L).map_isZero (hM a)
  exact isIso_of_source_target_iso_zero _ hz.isoZero hz.isoZero

/-- **Locality on the target**: a map of functors of sets is universally left adjointable on de
Rham prestacks when each point of the target over a reduced algebra comes from a point whose base
change is. -/
theorem isUniversallyLeftAdjointable_functorDeRham_of_baseChange
    {G K : CommAlgCat.{u} k ⥤ Type u} (f : G ⟶ K)
    (h : ∀ (A : CommAlgCat.{u} k), IsReduced A → ∀ ξ : K.obj A,
      ∃ (R : CommAlgCat.{u} k) (ξ₀ : K.obj R) (θ : R ⟶ A), K.map θ ξ₀ = ξ ∧
        ∃ (P : CommAlgCat.{u} k ⥤ Type u) (a : P ⟶ G) (b : P ⟶ coyoneda.obj (op R)),
          IsPullback a b f (coyonedaEquiv.symm ξ₀) ∧
            IsUniversallyLeftAdjointable ((functorDeRham k).map b)) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map f) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  rw [isUniversallyLeftAdjointable_iff_forall]
  intro A t
  obtain ⟨R', ξ, hξ⟩ := exists_element_functorDeRham t
  obtain ⟨R, ξ₀, θ, hθ, P, a, b, sq, hb⟩ := h R'.obj R'.property ξ
  obtain ⟨t₀, rfl⟩ := hξ (coyonedaEquiv.symm ξ₀) θ hθ
  exact hasKeptUniversalArrows_functorDeRham_of_isPullback sq hb t₀

end LanglandsSpectral

end
