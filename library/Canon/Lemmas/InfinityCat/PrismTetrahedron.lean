import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianThree
import Canon.Lemmas.InfinityCat.InnerFibrationInverse

/-!
# Tetrahedra of prisms over a base

Let `q : X ⟶ S` be an inner fibration.  Three prisms over three faces of a prism on a
tetrahedron of the base, with matching sides, determine a prism over the remaining face, if
this face is opposite to an inner vertex; if it is opposite to the first vertex, they do so as
soon as the homotopy over the first edge has coCartesian components.

## Main results

* `InfinityCat.exists_face_one_over`, `InfinityCat.exists_face_two_over`: inner faces.
* `InfinityCat.exists_face_zero_over`: the face opposite to the first vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S K : SSet.{u}} {q : X ⟶ S}

/-- A simplex of maps is given by a map out of a prism. -/
theorem exists_eq_yonedaEquiv_curry {n : ℕ} (x : ((ihom K).obj X) _⦋n⦌) :
    ∃ f : K ⊗ Δ[n] ⟶ X, SSet.yonedaEquiv (MonoidalClosed.curry f) = x :=
  ⟨MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x), by
    rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]⟩

/-- Maps out of a prism with the same simplex of maps are equal. -/
theorem yonedaEquiv_curry_injective {n : ℕ} {f g : K ⊗ Δ[n] ⟶ X}
    (h : SSet.yonedaEquiv (MonoidalClosed.curry f) = SSet.yonedaEquiv (MonoidalClosed.curry g)) :
    f = g :=
  MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective h)

variable (t₀ t₁ t₂ t₃ : K ⊗ Δ[2] ⟶ X) (π : K ⊗ Δ[3] ⟶ S)

/-- Prisms over the faces `0`, `2` and `3` have one over the face `1`. -/
theorem exists_face_one_over [InnerFibration q]
    (h₁₂ : K ◁ stdSimplex.δ 2 ≫ t₀ = K ◁ stdSimplex.δ 0 ≫ t₃)
    (h₁₃ : K ◁ stdSimplex.δ 1 ≫ t₀ = K ◁ stdSimplex.δ 0 ≫ t₂)
    (h₂₃ : K ◁ stdSimplex.δ 2 ≫ t₂ = K ◁ stdSimplex.δ 2 ≫ t₃)
    (e₀ : K ◁ stdSimplex.δ 0 ≫ π = t₀ ≫ q) (e₂ : K ◁ stdSimplex.δ 2 ≫ π = t₂ ≫ q)
    (e₃ : K ◁ stdSimplex.δ 3 ≫ π = t₃ ≫ q) :
    ∃ t : K ⊗ Δ[2] ⟶ X, K ◁ stdSimplex.δ 0 ≫ t = K ◁ stdSimplex.δ 0 ≫ t₀ ∧
      K ◁ stdSimplex.δ 1 ≫ t = K ◁ stdSimplex.δ 1 ≫ t₂ ∧
      K ◁ stdSimplex.δ 2 ≫ t = K ◁ stdSimplex.δ 1 ≫ t₃ ∧
      t ≫ q = K ◁ stdSimplex.δ 1 ≫ π := by
  obtain ⟨Z, z₀, z₂, z₃, zq⟩ := exists_tetrahedron_over₁ ((ihom K).map q)
    (SSet.yonedaEquiv (MonoidalClosed.curry t₀)) (SSet.yonedaEquiv (MonoidalClosed.curry t₂))
    (SSet.yonedaEquiv (MonoidalClosed.curry t₃))
    (by rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, h₁₂])
    (by rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, h₁₃])
    (by rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, h₂₃])
    (SSet.yonedaEquiv (MonoidalClosed.curry π))
    (by rw [δ_yonedaEquiv_curry, e₀, ihom_map_yonedaEquiv_curry])
    (by rw [δ_yonedaEquiv_curry, e₂, ihom_map_yonedaEquiv_curry])
    (by rw [δ_yonedaEquiv_curry, e₃, ihom_map_yonedaEquiv_curry])
  obtain ⟨ρ, rfl⟩ := exists_eq_yonedaEquiv_curry Z
  rw [ihom_map_yonedaEquiv_curry] at zq
  refine ⟨K ◁ stdSimplex.δ 1 ≫ ρ, yonedaEquiv_curry_injective ?_,
    yonedaEquiv_curry_injective ?_, yonedaEquiv_curry_injective ?_, ?_⟩
  · simp only [← δ_yonedaEquiv_curry, ← z₀]
    exact (δ_comp_δ_self_apply (i := (0 : Fin 3)) _).symm
  · simp only [← δ_yonedaEquiv_curry, ← z₂]
    exact δ_comp_δ_self_apply (i := (1 : Fin 3)) _
  · simp only [← δ_yonedaEquiv_curry, ← z₃]
    exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) _).symm
  · rw [Category.assoc, yonedaEquiv_curry_injective zq]

/-- Prisms over the faces `0`, `1` and `3` have one over the face `2`. -/
theorem exists_face_two_over [InnerFibration q]
    (h₀₂ : K ◁ stdSimplex.δ 2 ≫ t₁ = K ◁ stdSimplex.δ 1 ≫ t₃)
    (h₁₂ : K ◁ stdSimplex.δ 2 ≫ t₀ = K ◁ stdSimplex.δ 0 ≫ t₃)
    (h₂₃ : K ◁ stdSimplex.δ 0 ≫ t₀ = K ◁ stdSimplex.δ 0 ≫ t₁)
    (e₀ : K ◁ stdSimplex.δ 0 ≫ π = t₀ ≫ q) (e₁ : K ◁ stdSimplex.δ 1 ≫ π = t₁ ≫ q)
    (e₃ : K ◁ stdSimplex.δ 3 ≫ π = t₃ ≫ q) :
    ∃ t : K ⊗ Δ[2] ⟶ X, K ◁ stdSimplex.δ 0 ≫ t = K ◁ stdSimplex.δ 1 ≫ t₀ ∧
      K ◁ stdSimplex.δ 1 ≫ t = K ◁ stdSimplex.δ 1 ≫ t₁ ∧
      K ◁ stdSimplex.δ 2 ≫ t = K ◁ stdSimplex.δ 2 ≫ t₃ ∧
      t ≫ q = K ◁ stdSimplex.δ 2 ≫ π := by
  obtain ⟨Z, z₀, z₁, z₃, zq⟩ := exists_tetrahedron_over₂ ((ihom K).map q)
    (SSet.yonedaEquiv (MonoidalClosed.curry t₀)) (SSet.yonedaEquiv (MonoidalClosed.curry t₁))
    (SSet.yonedaEquiv (MonoidalClosed.curry t₃))
    (by rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, h₀₂])
    (by rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, h₁₂])
    (by rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, h₂₃])
    (SSet.yonedaEquiv (MonoidalClosed.curry π))
    (by rw [δ_yonedaEquiv_curry, e₀, ihom_map_yonedaEquiv_curry])
    (by rw [δ_yonedaEquiv_curry, e₁, ihom_map_yonedaEquiv_curry])
    (by rw [δ_yonedaEquiv_curry, e₃, ihom_map_yonedaEquiv_curry])
  obtain ⟨ρ, rfl⟩ := exists_eq_yonedaEquiv_curry Z
  rw [ihom_map_yonedaEquiv_curry] at zq
  refine ⟨K ◁ stdSimplex.δ 2 ≫ ρ, yonedaEquiv_curry_injective ?_,
    yonedaEquiv_curry_injective ?_, yonedaEquiv_curry_injective ?_, ?_⟩
  · simp only [← δ_yonedaEquiv_curry, ← z₀]
    exact δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) _
  · simp only [← δ_yonedaEquiv_curry, ← z₁]
    exact (δ_comp_δ_self_apply (i := (1 : Fin 3)) _).symm
  · simp only [← δ_yonedaEquiv_curry, ← z₃]
    exact δ_comp_δ_self_apply (i := (2 : Fin 3)) _
  · rw [Category.assoc, yonedaEquiv_curry_injective zq]

/-- Prisms over the faces `1`, `2` and `3` have one over the face `0` if the homotopy over the
first edge has coCartesian components. -/
theorem exists_face_zero_over [Quasicategory S] (hq : InnerFibration q)
    (hc : ∀ k : K _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ 2 ≫ t₃)))
    (h₂₃ : K ◁ stdSimplex.δ 2 ≫ t₂ = K ◁ stdSimplex.δ 2 ≫ t₃)
    (h₁₃ : K ◁ stdSimplex.δ 2 ≫ t₁ = K ◁ stdSimplex.δ 1 ≫ t₃)
    (h₁₂ : K ◁ stdSimplex.δ 1 ≫ t₁ = K ◁ stdSimplex.δ 1 ≫ t₂)
    (e₁ : K ◁ stdSimplex.δ 1 ≫ π = t₁ ≫ q) (e₂ : K ◁ stdSimplex.δ 2 ≫ π = t₂ ≫ q)
    (e₃ : K ◁ stdSimplex.δ 3 ≫ π = t₃ ≫ q) :
    ∃ t : K ⊗ Δ[2] ⟶ X, K ◁ stdSimplex.δ 0 ≫ t = K ◁ stdSimplex.δ 0 ≫ t₁ ∧
      K ◁ stdSimplex.δ 1 ≫ t = K ◁ stdSimplex.δ 0 ≫ t₂ ∧
      K ◁ stdSimplex.δ 2 ≫ t = K ◁ stdSimplex.δ 0 ≫ t₃ ∧
      t ≫ q = K ◁ stdSimplex.δ 0 ≫ π := by
  obtain ⟨Z, z₁, z₂, z₃, zq⟩ := (isCoCartesianEdge_ihom_map hq
      (SSet.yonedaEquiv (MonoidalClosed.curry (K ◁ stdSimplex.δ 2 ≫ t₃)))
      fun k => by rw [ev_app_yonedaEquiv_curry]; exact hc k).exists_three_simplex
    (SSet.yonedaEquiv (MonoidalClosed.curry t₁)) (SSet.yonedaEquiv (MonoidalClosed.curry t₂))
    (SSet.yonedaEquiv (MonoidalClosed.curry t₃))
    (by rw [δ_yonedaEquiv_curry])
    (by rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, h₂₃])
    (by rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, h₁₃])
    (by rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, h₁₂])
    (SSet.yonedaEquiv (MonoidalClosed.curry π))
    (by rw [δ_yonedaEquiv_curry, e₁, ihom_map_yonedaEquiv_curry])
    (by rw [δ_yonedaEquiv_curry, e₂, ihom_map_yonedaEquiv_curry])
    (by rw [δ_yonedaEquiv_curry, e₃, ihom_map_yonedaEquiv_curry])
  obtain ⟨ρ, rfl⟩ := exists_eq_yonedaEquiv_curry Z
  rw [ihom_map_yonedaEquiv_curry] at zq
  refine ⟨K ◁ stdSimplex.δ 0 ≫ ρ, yonedaEquiv_curry_injective ?_,
    yonedaEquiv_curry_injective ?_, yonedaEquiv_curry_injective ?_, ?_⟩
  · simp only [← δ_yonedaEquiv_curry, ← z₁]
    exact δ_comp_δ_self_apply (i := (0 : Fin 3)) _
  · simp only [← δ_yonedaEquiv_curry, ← z₂]
    exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) _).symm
  · simp only [← δ_yonedaEquiv_curry, ← z₃]
    exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 2) (by decide) _).symm
  · rw [Category.assoc, yonedaEquiv_curry_injective zq]

end InfinityCat
