/-
A transformation from a constant map to the identity makes the constant initial.
-/
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension

/-!
# A transformation from a constant map to the identity makes the constant initial

Let `H` be a transformation from the constant map at a vertex `z` of a quasicategory to the
identity.  If its component at `z` is invertible, then `z` is initial: a boundary whose first vertex
is `z` is the end of a homotopy from the constant boundary, and this homotopy extends over the
simplex.

## Main result

* `InfinityCat.isStronglyInitial_of_transformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}} [Quasicategory X] {z : X _⦋0⦌}

/-- If the component at `z` of a transformation from the constant map at `z` to the identity is
invertible, `z` is strongly initial. -/
theorem isStronglyInitial_of_transformation (H : X ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = SSet.const z)
    (h₁ : ι₁ ≫ H = 𝟙 X) (hz : X.IsInvertibleEdge (MapEdge.component H h₀ h₁ z).edge) :
    IsStronglyInitial z := by
  intro n σ hσ
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hA : ∀ x : (Δ[n + 1] : SSet.{u}) _⦋0⦌, x ∈ A.obj (op ⦋0⦌) := fun x => by
    simp [A, boundary_obj_eq_univ]
  obtain ⟨φ, hφ, -⟩ := exists_cylinder_extension_zero A hA ((σ ▷ Δ[1]) ≫ H) (SSet.const z)
    (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const]) fun m c _ hc => by
      obtain ⟨I⟩ := hz
      refine ⟨I.ofEq ?_⟩
      have hs : Function.Surjective (stdSimplex.asOrderHom c) := by
        by_contra h
        exact hc h
      obtain ⟨i, hi⟩ := hs 0
      have hfirst : σ.app _ (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op c,
          hA _⟩ : (A : SSet.{u}) _⦋0⦌) = z := by
        refine Eq.trans (congrArg (σ.app _) (Subtype.ext (stdSimplex.ext _ _ fun _ => ?_))) hσ
        exact le_antisymm (((stdSimplex.asOrderHom c).monotone (Fin.zero_le i)).trans hi.le)
          (Fin.zero_le _)
      refine congrArg SSet.yonedaEquiv ?_
      refine Eq.trans ?_ (Category.assoc _ _ H)
      refine congrArg (· ≫ H) (Eq.trans ?_ (lift_whiskerRight _ _ σ).symm)
      exact congrArg (fun k => lift k (𝟙 Δ[1])) ((congrArg SSet.const hfirst).symm.trans
        (SSet.const_comp _ σ).symm)
  refine ⟨ι₁ ≫ φ, ?_⟩
  rw [← Category.assoc, ← ι₁_comp, Category.assoc, hφ, ι₁_comp_assoc, h₁, Category.comp_id]

end InfinityCat
