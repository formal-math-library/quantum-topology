import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# A transformation from the identity to a constant map makes the constant final

Let `H` be a transformation from the identity of a quasicategory `X` to the constant map at a
vertex `z`.  If its component at `z` is invertible, then `z` is final: a boundary whose last vertex
is `z` is the start of a homotopy to the constant boundary, and this homotopy extends backwards
over the simplex.  The component is invertible without further hypothesis when `z` is initial, so
an initial object is a zero object as soon as the identity maps to its constant map.

This is how pointedness passes along functors of functors, for instance to tensor products.

## Main results

* `InfinityCat.isStronglyFinal_of_transformation`
* `InfinityCat.isHomTerminal_of_transformation`
* `InfinityCat.isHomTerminal_of_isHomInitial_of_transformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}} [Quasicategory X] {z : X _⦋0⦌}

/-- If the component at `z` of a transformation from the identity to the constant map at `z` is
invertible, `z` is strongly final. -/
theorem isStronglyFinal_of_transformation (H : X ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = 𝟙 X)
    (h₁ : ι₁ ≫ H = SSet.const z)
    (hz : X.IsInvertibleEdge (MapEdge.component H h₀ h₁ z).edge) :
    IsStronglyFinal z := by
  intro n σ hσ
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hA : ∀ x : (Δ[n + 1] : SSet.{u}) _⦋0⦌, x ∈ A.obj (op ⦋0⦌) := fun x => by
    change x ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨φ, hφ, -⟩ := exists_cylinder_extension A hA ((σ ▷ Δ[1]) ≫ H) (SSet.const z)
    (by rw [ι₁_comp_assoc, h₁, comp_const, comp_const]) fun m c _ hc => by
      obtain ⟨I⟩ := hz
      refine ⟨I.ofEq ?_⟩
      have hs : Function.Surjective (stdSimplex.asOrderHom c) := by
        by_contra h
        exact hc h
      obtain ⟨i, hi⟩ := hs (Fin.last (n + 1))
      have hlast : σ.app _ (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌
          (Fin.last (m + 1))).op c, hA _⟩ : (A : SSet.{u}) _⦋0⦌) = z := by
        refine Eq.trans (congrArg (σ.app _) (Subtype.ext (stdSimplex.ext _ _ fun _ => ?_))) hσ
        exact le_antisymm (Fin.le_last _)
          (hi.symm.le.trans ((stdSimplex.asOrderHom c).monotone (Fin.le_last i)))
      refine congrArg SSet.yonedaEquiv ?_
      refine Eq.trans ?_ (Category.assoc _ _ H)
      refine congrArg (· ≫ H) (Eq.trans ?_ (lift_whiskerRight _ _ σ).symm)
      exact congrArg (fun k => lift k (𝟙 Δ[1])) ((congrArg SSet.const hlast).symm.trans
        (SSet.const_comp _ σ).symm)
  refine ⟨ι₀ ≫ φ, ?_⟩
  rw [← Category.assoc, ← ι₀_comp, Category.assoc, hφ, ι₀_comp_assoc, h₀, Category.comp_id]

/-- If the component at `z` of a transformation from the identity to the constant map at `z` is
invertible, `z` is terminal. -/
theorem isHomTerminal_of_transformation (H : X ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = 𝟙 X)
    (h₁ : ι₁ ≫ H = SSet.const z)
    (hz : X.IsInvertibleEdge (MapEdge.component H h₀ h₁ z).edge) :
    IsHomTerminal X z :=
  (isStronglyFinal_iff_isHomTerminal z).1 (isStronglyFinal_of_transformation H h₀ h₁ hz)

/-- An initial object to whose constant map the identity maps is terminal, hence a zero
object. -/
theorem isHomTerminal_of_isHomInitial_of_transformation (hz : IsHomInitial X z)
    (H : X ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = 𝟙 X) (h₁ : ι₁ ≫ H = SSet.const z) :
    IsHomTerminal X z :=
  isHomTerminal_of_transformation H h₀ h₁ (by
    obtain ⟨I⟩ := ((isStronglyInitial_of_isHomInitial hz).isInvertibleEdge
      (isStronglyInitial_of_isHomInitial hz)
      ((MapEdge.component H h₀ h₁ z).ofEq rfl
        (InitialVertex.const_app_zero z z))).nonempty_invStruct
    exact ⟨I.ofEq rfl⟩)

end InfinityCat
