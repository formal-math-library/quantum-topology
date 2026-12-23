import Canon.InfinityCat.Conservative
import Canon.InfinityCat.ModuleForget
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionCartesian
import Canon.Lemmas.InfinityCat.CommutativeModules.ProjInner
import Canon.Lemmas.InfinityCat.ForgetConservative

/-!
# Forgetting the action of a commutative algebra is conservative

An edge of modules over `A` with invertible underlying edge is Cartesian over the algebras and
lies over the identity of `A`, so it is invertible.

## Main results

* `FurtherTheory.isConservative_moduleForget`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.commutativeModules

namespace FurtherTheory

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The modules over `⟨1⟩` are a base change of all modules, with their projection to the
algebras. -/
theorem isPullback_fibre_toAlgebras (q : C ⟶ NFin.{u}) :
    IsPullback (InfinityCat.fibre (toFinPointed q) (NFin.pt 1)).ι (pointToAlgebras q)
      (commutativeModules.proj q) (lift (𝟙 _) (SSet.const (NFin.pt 1))) := by
  refine IsPullback.mk' ?_ (fun _ _ _ h _ => (cancel_mono
    (InfinityCat.fibre (toFinPointed q) (NFin.pt 1)).ι).1 h) fun K v w h => ?_
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, commutativeModules.proj, lift_fst, lift_fst,
        Category.comp_id]
    · rw [Category.assoc, Category.assoc, commutativeModules.proj, lift_snd, lift_snd,
        comp_const, fibre_ι_comp]
  · have h₁ : v ≫ toFinPointed q = SSet.const (NFin.pt 1) := by
      have := h =≫ snd _ _
      rwa [Category.assoc, Category.assoc, commutativeModules.proj, lift_snd, lift_snd,
        comp_const] at this
    have h₂ : v ≫ toAlgebras q = w := by
      have := h =≫ fst _ _
      rwa [Category.assoc, Category.assoc, commutativeModules.proj, lift_fst, lift_fst,
        Category.comp_id] at this
    refine ⟨Subcomplex.lift v (range_le_fibre _ _ _ h₁), Subcomplex.lift_ι _ _, ?_⟩
    rw [pointToAlgebras, ← Category.assoc, Subcomplex.lift_ι, h₂]

/-- The modules over `⟨1⟩` are an inner fibration over the algebras. -/
theorem innerFibration_fibre_toAlgebras [InnerFibration q] :
    InnerFibration (pointToAlgebras q) :=
  (innerFibration_iff _).2 (MorphismProperty.of_isPullback (isPullback_fibre_toAlgebras q)
    ((innerFibration_iff _).1 (innerFibration_proj q)))

/-- **Forgetting the action is conservative** in a symmetric monoidal infinity-category. -/
theorem isConservative_moduleForget [IsSymmetricMonoidal q]
    (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    IsConservative (moduleForget q A) := by
  intro x y e he
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have := innerFibration_fibre_toAlgebras (q := q)
  let ι : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
      InfinityCat.fibre (toFinPointed q) (NFin.pt 1) :=
    Subcomplex.lift ((underlying (commutativeModulesOver.proj q A)).ι ≫
      (commutativeModulesOver q A).ι) (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans
        (fibre_ι_comp (commutativeModulesOver.proj q A) _)))
  have : Mono ι := mono_of_mono_fac (Subcomplex.lift_ι _ _ : ι ≫ _ = _)
  have hι : ι ≫ pointToAlgebras q = SSet.const A := by
    simp only [ι, pointToAlgebras]
    rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, fibre_ι_comp, comp_const]
  have hs : (pointToAlgebras q).app _ (ι.app _ e.edge) =
      (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).σ 0 A := by
    rw [← NatTrans.comp_app_apply, hι]
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ =>
      (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).map r.op A) (Subsingleton.elim _ _)
  refine isInvertibleEdge_of_mono ι (pointToAlgebras q) e hs (fun {n} a ha _ => ?_)
    (IsCartesianEdge.isInvertibleEdge_of_degenerate ‹_› (e.map ι)
      (isCartesianEdge_of_isInvertibleEdge_forget q _ ?_) hs)
  · have hg : SSet.yonedaEquiv.symm a ≫ pointToAlgebras q = SSet.const A := by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ha]
      rfl
    let g₁ : (Δ[n] : SSet.{u}) ⟶ commutativeModulesOver q A :=
      Subcomplex.lift (SSet.yonedaEquiv.symm a ≫ (InfinityCat.fibre (toFinPointed q) (NFin.pt 1)).ι)
        (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans hg))
    have h : g₁ ≫ commutativeModulesOver.proj q A = SSet.const (NFin.pt 1) := by
      rw [commutativeModulesOver.proj, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
        fibre_ι_comp, comp_const]
    refine ⟨SSet.yonedaEquiv (Subcomplex.lift g₁ (range_le_fibre _ _ _ h)), ?_⟩
    rw [← SSet.yonedaEquiv_comp]
    have hcomp : Subcomplex.lift g₁ (range_le_fibre _ _ _ h) ≫ ι = SSet.yonedaEquiv.symm a := by
      rw [← cancel_mono (InfinityCat.fibre (toFinPointed q) (NFin.pt 1)).ι, Category.assoc,
        Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
    rw [hcomp, Equiv.apply_symm_apply]
  · exact isInvertibleEdge_of_edge_eq
      (f := (e.map (moduleForget q A)).map (underlying q).ι) rfl (he.map _)

end FurtherTheory
