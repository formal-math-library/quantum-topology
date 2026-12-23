/-
Closed systems of tetrahedra with bigger colours.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Retracts

/-!
# Closed systems with bigger colours

In a system of tetrahedra without free faces the colours of the faces may be replaced by bigger
ones, when the coupons are extended by the projections and the inclusions.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.isGraphMap_of_retract`: the map of the system.
-/

open CategoryTheory DefectTQFT DefectTQFT.TetraSystem DGGPR MonoidalCategory
open scoped Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds.RetractPair

variable {V : BordismB (BordismB.ClosedOrientedManifold.empty 2)
    (BordismB.ClosedOrientedManifold.empty 2)}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- Without free faces there are no marked points to match. -/
theorem marksMatch_of_closed {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (hfree : ∀ a, T.mate a ≠ none) (d : T.DualData C) :
    d.MarksMatch (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (W := V) :=
  ⟨fun a ha => (hfree a ha).elim, fun p => isEmptyElim p.pt, fun p => isEmptyElim p.pt⟩

/-- **The colours of a closed system may be replaced by bigger ones.** -/
theorem isGraphMap_of_retract {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} {r : k} (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) (hfree : ∀ a, T.mate a ≠ none)
    {d d' : T.DualData C} (ρ : ∀ a, Retract (d.obj a) (d'.obj a))
    (hρ : ∀ a b, T.mate a = some b → (⟨_, _, ρ a⟩ : RetractPair C) = ⟨_, _, ρ b⟩)
    (hc : ∀ t, d'.coupon t =
      ((ρ _).r ⊗ₘ (ρ _).r) ≫ d.coupon t ≫ ((ρ _).i ⊗ₘ (ρ _).i)) {n : ℤ}
    {f : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty}
    (h : d.IsGraphMap (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (V := V)
      Z.map n f) :
    d'.IsGraphMap (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (V := V)
      Z.map n f := by
  let P : T.DualData (RetractPair C) :=
    ⟨fun a => ⟨_, _, ρ a⟩, hρ, fun t => (d.coupon t, d'.coupon t)⟩
  have hP (t) : IsExtended (P.coupon t) := hc t
  have key := isGraphMap_smallData_iff (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty)
    (V := V) (D := P) (n := n) (m := f) hθ hr Z (fun t => (hP t).isCut)
    (fun a ha => (hfree a ha).elim) fun a _ _ _ => Or.inl (hP a.1)
  exact key.1 h

end FurtherTheorems.GeneralisedOrbifolds.RetractPair

end
