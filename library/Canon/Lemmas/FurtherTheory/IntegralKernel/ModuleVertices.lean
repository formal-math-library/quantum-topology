import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.InfinityCat.LeftModuleConservative

/-!
# Every acting object has an object to act on

Every object of a monoidal infinity-category is the acting family of some object of the action on
itself: insert a unit as the marked entry.  So every object of `A` has a vertex of `B`, as tensored
over `A`, above it.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits

namespace FurtherTheory.IntegralKernel

open InfinityCat

variable {A B : SSet.{u}} {q : B ⟶ NDelta.{u} 1}

/-- Every object is an object of `q` with a marked entry left out. -/
theorem exists_selfTensored_toOperad (hq : IsCoCartesianFibration q) {n : ℕ} (a : B _⦋0⦌)
    (ha : q.app _ a = NDelta.pt fun _ => ⦋n⦌) :
    ∃ v : (selfTensored q : SSet.{u}) _⦋0⦌, (selfTensored.toOperad q).app _ v = a := by
  let o (n : ℕ) : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋n⦌)
  let d : o n ⟶ o (n + 1) := Quiver.Hom.op (X := DeltaN.of.{u} fun _ : Fin 1 => ⦋n + 1⦌)
    (Y := DeltaN.of fun _ : Fin 1 => ⦋n⦌) fun _ => SimplexCategory.σ (Fin.last n)
  let s : o (n + 1) ⟶ o n :=
    (NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _).app (o n)
  have hds : d ≫ s = 𝟙 _ := by
    refine congrArg Quiver.Hom.op (funext fun j => ?_)
    change SimplexCategory.δ (Fin.last (n + 1)) ≫ SimplexCategory.σ (Fin.last n) = 𝟙 _
    exact SimplexCategory.δ_comp_σ_succ
  obtain ⟨c, hc₁, hcq, hc⟩ := hq.2 a (ComposableArrows.mk₁ d)
    ((nerve.edgeMk d).src_eq.trans ha.symm)
  obtain ⟨t, ht₂, ht₁, htq⟩ := hc.exists_two_simplex (B.σ 0 a)
    ((δ_comp_σ_succ_apply (i := 0) a).trans hc₁.symm) (ComposableArrows.mk₂ d s)
    ((nerve.δ₂_mk₂_eq _ _).trans hcq.symm)
    ((nerve.δ₁_mk₂_eq _ _).trans (by
      rw [hds, σ_naturality_apply, ha]
      exact congrArg Edge.edge (nerve.edgeMk_id (o n))))
  let b := B.δ 0 t
  have hb : IsCoCartesianEdge q b := IsCoCartesianEdge.of_triangle (D := (DeltaN.{u} 1)ᵒᵖ) hq.1 t
    (ht₂ ▸ hc) (ht₁ ▸ isCoCartesianEdge_σ_zero (D := (DeltaN.{u} 1)ᵒᵖ) hq.1 a)
  have hbq : q.app _ b = ComposableArrows.mk₁ s :=
    (δ_naturality_apply q 0 t).trans ((congrArg ((NDelta.{u} 1).δ 0) htq).trans
      (nerve.δ₀_mk₂_eq _ _))
  have hb₀ : B.δ 0 b = a :=
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).symm.trans
      (congrArg (B.δ 0) ht₁)).trans (δ_comp_σ_self_apply (i := 0) a)
  obtain ⟨R, hR⟩ := exists_ihomEdge_eq b
  have hend : (arrowEnd B 1).app _ R = a :=
    (ihomEdge_δ_zero_eq R).symm.trans ((congrArg (B.δ 0) hR).trans hb₀)
  refine ⟨⟨R, (vertex_mem_fullSubcomplex_iff _).2 (show IsCoCartesianEdge q (ihomEdge R) by
    rw [hR]; exact hb), ihomEdge_injective ?_⟩, hend⟩
  rw [ihomEdge_ihomMap, hR, hbq, NatTrans.comp_app_apply, NatTrans.comp_app_apply, hend, ha]
  exact (InfinityCat.ihomEdge_markedArrow (o n)).symm

/-- Every object of `A` has a vertex of `B`, as tensored over `A`, above it. -/
theorem exists_module_vertex {p : A ⟶ NDelta.{u} 1} (hq : IsCoCartesianFibration q) {f : A ⟶ B}
    (hf : f ≫ q = p) {n : ℕ} (a : A _⦋0⦌) (ha : p.app _ a = NDelta.pt fun _ => ⦋n⦌) :
    ∃ m : (leftModuleOfFunctor q f) _⦋0⦌, (leftModuleOfFunctor.toAlgebra q f).app _ m = a := by
  obtain ⟨v, hv⟩ := exists_selfTensored_toOperad hq (f.app _ a)
    (by rw [← NatTrans.comp_app_apply, hf, ha])
  obtain ⟨m, hm, -⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback f
    (selfTensored.toOperad q)) (Δ := op ⦋0⦌) a v hv.symm
  exact ⟨m, hm⟩

end FurtherTheory.IntegralKernel
