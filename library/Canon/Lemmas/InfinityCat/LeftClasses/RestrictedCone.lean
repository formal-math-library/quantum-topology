import Canon.Lemmas.InfinityCat.ColimitSkeleta.Shapes

/-!
# Cocones as vertices of the slice

## Main results

* `InfinityCat.LeftClass.forget_coconeVertexOf`, `InfinityCat.LeftClass.restrictTo_coconeVertexOf`:
  the point and the restrictions of the vertex of a cocone.
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.LeftClass

open altSlice

variable {C : SSet.{u}}

/-- The projection of the vertex of a cocone is its apex. -/
theorem forget_coconeVertexOf {A : SSet.{u}} {q : A ⟶ C} (d : A ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌)
    (hd : ι₀ ≫ d = q) (hd' : ι₁ ≫ d = const x) :
    (forget q).app _ (coconeVertexOf d x hd hd') = x :=
  yonedaEquiv_const x

/-- Restricting the vertex of a cocone restricts the cocone. -/
theorem restrictTo_coconeVertexOf {A K : SSet.{u}} (k : A ⟶ K) {p : K ⟶ C} {pA : A ⟶ C}
    (hk : k ≫ p = pA) (h : K ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌) (hp : ι₀ ≫ h = p)
    (hy : ι₁ ≫ h = const y) :
    (restrictTo k hk).app _ (coconeVertexOf h y hp hy) = coconeVertexOf (k ▷ Δ[1] ≫ h) y
      (by rw [ι₀_comp_assoc, hp, hk]) (by rw [ι₁_comp_assoc, hy, comp_const]) := by
  subst hk
  refine altSlice.obj_ext ?_ rfl
  change (k ▷ Δ[0]) ▷ Δ[1] ≫ (fst K Δ[0] ▷ Δ[1]) ≫ h = (fst A Δ[0] ▷ Δ[1]) ≫ k ▷ Δ[1] ≫ h
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerRight_fst]

end InfinityCat.LeftClass
