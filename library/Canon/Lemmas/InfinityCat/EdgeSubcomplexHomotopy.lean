import Canon.InfinityCat.EdgeSubcomplex
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout

/-!
# Homotopies into a simplicial subset cut out by edges

A map lands in the simplicial subset cut out by a set of edges when its edges do.  For a
homotopy it is enough, when the set is closed under composition, that its two ends and its
components do.  The components of a homotopy are natural in the homotopy category.

## Main results

* `InfinityCat.range_le_edgeSubcomplex`: maps into the subset.
* `InfinityCat.app_mem_of_homotopy`: the edges of a homotopy.
* `InfinityCat.MapEdge.edgeClass_component_natural`: naturality of components.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace InfinityCat

variable {K X : SSet.{u}}

/-- An edge of a simplicial subset cut out by edges is one of them. -/
theorem edge_mem_of_mem_edgeSubcomplex {P : Set (X _⦋1⦌)} {e : X _⦋1⦌}
    (he : e ∈ (edgeSubcomplex X P).obj (op ⦋1⦌)) : e ∈ P := by
  have h := he (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at h

/-- A map lands in the subset cut out by a set of edges when its edges lie in the set. -/
theorem range_le_edgeSubcomplex (h : K ⟶ X) (P : Set (X _⦋1⦌))
    (hP : ∀ w : K _⦋1⦌, h.app _ w ∈ P) : Subcomplex.range h ≤ edgeSubcomplex X P := by
  rintro d _ ⟨z, rfl⟩ e
  rw [← NatTrans.naturality_apply]
  exact hP _

namespace MapEdge

/-- The component of a homotopy is its value on the vertical edge. -/
theorem component_edge {f g : K ⟶ X} (H : K ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g)
    (x : K _⦋0⦌) : (component H h₀ h₁ x).edge =
      H.app _ ((K.σ 0 x, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) :=
  component_eq_app_σ H x

/-- The components of equal homotopies are equal. -/
theorem component_congr {f g f' g' : K ⟶ X} {H H' : K ⊗ Δ[1] ⟶ X}
    (h : H = H') (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) (h₀' : ι₀ ≫ H' = f') (h₁' : ι₁ ≫ H' = g')
    (x : K _⦋0⦌) : (component H h₀ h₁ x).edge = (component H' h₀' h₁' x).edge := by
  subst h
  rfl

/-- The components of a homotopy are natural in the homotopy category. -/
theorem edgeClass_component_natural [Quasicategory X] {f g : K ⟶ X} (H : K ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) {x x' : K _⦋0⦌} (e : Edge x x') :
    edgeClass (e.map f) ≫ edgeClass (component H h₀ h₁ x') =
      edgeClass (component H h₀ h₁ x) ≫ edgeClass (e.map g) := by
  subst h₀ h₁
  have hc : ∀ y : K _⦋0⦌, component H rfl rfl y = homotopyEdge H y := fun y =>
    Edge.ext (component_edge H rfl rfl y)
  rw [hc, hc]
  exact ((Truncated.HomotopyCategory.homMk_comp_homMk (homotopyUpper H e).toTruncated).trans
    (Truncated.HomotopyCategory.homMk_comp_homMk (homotopyLower H e).toTruncated).symm :)

end MapEdge

/-- An edge of a homotopy lies in a set closed under composition when the ends and the component
at its target do. -/
theorem app_mem_of_homotopy {f g : K ⟶ X} (H : K ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = f)
    (h₁ : ι₁ ≫ H = g) {P : Set (X _⦋1⦌)}
    (hP : ∀ t : X _⦋2⦌, X.δ 2 t ∈ P → X.δ 0 t ∈ P → X.δ 1 t ∈ P) (w : (K ⊗ Δ[1]) _⦋1⦌)
    (hf : f.app _ w.1 ∈ P) (hg : g.app _ w.1 ∈ P)
    (hc : (MapEdge.component H h₀ h₁ (K.δ 0 w.1)).edge ∈ P) : H.app _ w ∈ P := by
  subst h₀ h₁
  rw [MapEdge.component_edge] at hc
  rcases cylinder_edge_cases w with hw | hw | hw
  · rw [hw]
    exact hf
  · rw [hw]
    exact hg
  · rw [hw, ← δ_one_cylinderUpper, δ_naturality_apply]
    refine hP _ ?_ ?_
    · rw [← δ_naturality_apply, δ_two_cylinderUpper]
      exact hf
    · rw [← δ_naturality_apply, δ_zero_cylinderUpper]
      exact hc

end InfinityCat

end
