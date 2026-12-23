/-
CoCartesian edges in a larger universe.
-/
import Canon.InfinityCat.LittleCubesAlgebras
import Canon.Lemmas.SSet.UliftUniverse

/-!
# CoCartesian edges in a larger universe

A coCartesian edge stays coCartesian when the simplicial sets are lifted to a larger universe, and
the nerve of pointed finite sets of a universe is the lift of that of the lowest one.

## Main definitions and results

* `InfinityCat.isCoCartesianEdge_uliftFunctor`
* `InfinityCat.NFin.liftIso`: the nerve of pointed finite sets in a larger universe.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- A coCartesian edge stays coCartesian in a larger universe. -/
theorem isCoCartesianEdge_uliftFunctor {X S : SSet.{0}} {p : X ⟶ S} {S' : SSet.{u}}
    (j : SSet.uliftFunctor.{u, 0}.obj S ≅ S') {e : X _⦋1⦌} (he : IsCoCartesianEdge p e) :
    IsCoCartesianEdge (SSet.uliftFunctor.{u, 0}.map p ≫ j.hom) (ULift.up e) := by
  intro m σ τ hστ hedge
  let I := SSet.Ulift.hornArrowIso.{u, 0} (0 : Fin (m + 3))
  let ff := SSet.Ulift.fullyFaithful.{u, 0}
  let σ₀ : (Λ[m + 2, 0] : SSet.{0}) ⟶ X := ff.preimage (I.hom.left ≫ σ)
  let τ₀ : (Δ[m + 2] : SSet.{0}) ⟶ S := ff.preimage (I.hom.right ≫ τ ≫ j.inv)
  have w : I.hom.left ≫ Λ[m + 2, 0].ι =
      SSet.uliftFunctor.{u, 0}.map Λ[m + 2, 0].ι ≫ I.hom.right := Arrow.w I.hom
  have w' : I.inv.left ≫ SSet.uliftFunctor.{u, 0}.map Λ[m + 2, 0].ι =
      Λ[m + 2, 0].ι ≫ I.inv.right := Arrow.w I.inv
  have h₀ : σ₀ ≫ p = Λ[m + 2, 0].ι ≫ τ₀ := by
    refine ff.map_injective ?_
    simp only [σ₀, τ₀, Functor.map_comp, ff.map_preimage]
    rw [Category.assoc, ← reassoc_of% w, ← reassoc_of% hστ]
    simp
  have hedge₀ : σ₀.app _ (hornInitialEdge m) = e := congrArg ULift.down hedge
  obtain ⟨l, hl, hl'⟩ := he m σ₀ τ₀ h₀ hedge₀
  refine ⟨I.inv.right ≫ SSet.uliftFunctor.{u, 0}.map l, ?_, ?_⟩
  · rw [← reassoc_of% w', ← Functor.map_comp, hl, ff.map_preimage]
    simp
  · have h := congrArg (SSet.uliftFunctor.{u, 0}.map ·) hl'
    simp only [τ₀, Functor.map_comp, ff.map_preimage] at h
    rw [Category.assoc, reassoc_of% h]
    simp

namespace NFin

/-- The inverse of the change of universe of pointed finite sets. -/
def downFinPtd : FinPtd.{u} ⥤ FinPtd.{0} where
  obj m := FinPtd.of m.card
  map f := f

/-- The nerve of pointed finite sets in a larger universe is the lift of that in the universe
`0`. -/
def liftIso : SSet.uliftFunctor.{u, 0}.obj NFin.{0} ≅ NFin.{u} :=
  NatIso.ofComponents fun _ ↦ Equiv.toIso
    { toFun x := (x.down ⋙ LittleCubesOperad.liftFinPtd.{u} : ComposableArrows FinPtd.{u} _)
      invFun y := ULift.up ((y : ComposableArrows FinPtd.{u} _) ⋙ downFinPtd)
      left_inv _ := rfl
      right_inv _ := rfl }

end NFin

end InfinityCat

end
