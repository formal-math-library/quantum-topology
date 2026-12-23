import Canon.InfinityCat.NerveHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Component edges of maps out of a cylinder

A map `h : K ⊗ Δ[1] ⟶ X` restricts, for each vertex `k` of `K`, to an edge of `X` on
`{k} × Δ[1]`.  We compute its source and target, its behaviour under composition, and its
value for a constant homotopy and for the map of a natural transformation between functors.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K X Y : SSet.{u}}

/-- The first vertex of the tautological edge of `Δ[1]` is the vertex `0`. -/
theorem stdSimplex_δ_one_id :
    (Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = stdSimplex.obj₀Equiv.symm 0 := by
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i
  rfl

/-- The last vertex of the tautological edge of `Δ[1]` is the vertex `1`. -/
theorem stdSimplex_δ_zero_id :
    (Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = stdSimplex.obj₀Equiv.symm 1 := by
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i
  rfl

/-- A constant map sends every vertex to the chosen vertex. -/
theorem const_app_vertex (k : K _⦋0⦌) (x : X _⦋0⦌) : (const k : X ⟶ K).app _ x = k := by
  change K.map _ k = k
  have : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ := Subsingleton.elim _ _
  simp [this]

/-- The edge obtained by restricting `h : K ⊗ Δ[1] ⟶ X` to `{k} × Δ[1]` is the image under `h`
of the edge `{k} × Δ[1]` of the cylinder. -/
theorem component_eq (h : K ⊗ Δ[1] ⟶ X) (k : K _⦋0⦌) :
    yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h) =
      h.app _ ((lift (const k) (𝟙 Δ[1])).app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) :=
  rfl

/-- The source of the edge obtained by restricting `h : K ⊗ Δ[1] ⟶ X` to `{k} × Δ[1]` is the
value at `k` of the restriction of `h` over the vertex `0`. -/
theorem δ_one_component (h : K ⊗ Δ[1] ⟶ X) (k : K _⦋0⦌) :
    X.δ 1 (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h)) = (ι₀ ≫ h).app _ k := by
  have e : (lift (const k) (𝟙 Δ[1])).app _ ((Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1]))) =
      ι₀.app _ k := by
    refine Prod.ext ?_ ?_
    · exact const_app_vertex (X := Δ[1]) k _
    · exact stdSimplex_δ_one_id.trans (const_app_vertex (X := K) _ k).symm
  rw [component_eq, ← δ_naturality_apply, ← δ_naturality_apply, e]
  rfl

/-- The target of the edge obtained by restricting `h : K ⊗ Δ[1] ⟶ X` to `{k} × Δ[1]` is the
value at `k` of the restriction of `h` over the vertex `1`. -/
theorem δ_zero_component (h : K ⊗ Δ[1] ⟶ X) (k : K _⦋0⦌) :
    X.δ 0 (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h)) = (ι₁ ≫ h).app _ k := by
  have e : (lift (const k) (𝟙 Δ[1])).app _ ((Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 Δ[1]))) =
      ι₁.app _ k := by
    refine Prod.ext ?_ ?_
    · exact const_app_vertex (X := Δ[1]) k _
    · exact stdSimplex_δ_zero_id.trans (const_app_vertex (X := K) _ k).symm
  rw [component_eq, ← δ_naturality_apply, ← δ_naturality_apply, e]
  rfl

/-- Restricting a composite `h ≫ g` to `{k} × Δ[1]` gives the image under `g` of the
restriction of `h`. -/
theorem component_comp (h : K ⊗ Δ[1] ⟶ X) (g : X ⟶ Y) (k : K _⦋0⦌) :
    yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h ≫ g) =
      g.app _ (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h)) :=
  rfl

/-- Restricting the constant homotopy of `f : K ⟶ X` to `{k} × Δ[1]` gives the degenerate edge
at the image of `k`. -/
theorem component_fst_comp (f : K ⟶ X) (k : K _⦋0⦌) :
    yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ fst K Δ[1] ≫ f) = X.σ 0 (f.app _ k) := by
  rw [← Category.assoc, lift_fst, yonedaEquiv_comp, ← σ_naturality_apply]
  congr 1
  change K.map _ k = K.map _ k
  have : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = SimplexCategory.σ 0 := Subsingleton.elim _ _
  rw [this]

variable {J D : Type u} [Category.{v} J] [Category.{v} D]

/-- Restricting the map of a natural transformation `α` to `{j} × Δ[1]` gives the edge of the
nerve given by the component of `α` at `j`. -/
theorem component_nerveHomotopy {F F' : J ⥤ D} (α : F ⟶ F') (j : J) :
    yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ nerveHomotopy α) =
      ComposableArrows.mk₁ (α.app j) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (transformationFunctor α).map (X := ((0 : Fin 2), j)) (Y := ((1 : Fin 2), j))
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 j) = 𝟙 _ ≫ α.app j ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  simp [transformationFunctor]

end InfinityCat
