/-
The Hurewicz theorem in degree four.
-/
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.FurtherProofs.Hurewicz.Surjectivity

/-!
# The Hurewicz theorem in degree four, injectivity

Let `K` be a Kan complex in which the boundaries of simplices of dimension at most four can be
filled.  A map from the boundary of the five-dimensional simplex to `K` extends to the simplex if
the alternating sum of the classes of its faces is zero.
-/

open CategoryTheory Simplicial Hurewicz MonoidalCategory

namespace CoherentPoint

variable {K : SSet.{0}}

/-- Maps to a Kan complex that are homotopic extend to a simplex together. -/
theorem exists_extension_of_homotopy [SSet.KanComplex K] {r : K ⟶ K}
    (H : SSet.Homotopy (𝟙 K) r) {n : ℕ} (f : (∂Δ[n] : SSet.{0}) ⟶ K)
    (hf : ∃ g : Δ[n] ⟶ K, ∂Δ[n].ι ≫ g = f ≫ r) : ∃ g : Δ[n] ⟶ K, ∂Δ[n].ι ≫ g = f := by
  obtain ⟨g, hg⟩ := hf
  obtain ⟨F, -, hF⟩ := exists_homotopy_extension 1 ∂Δ[n] g (f ▷ Δ[1] ≫ H.h) fun m a => by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app hg m) a).symm
    exact ConcreteCategory.congr_hom (congr_app H.h₁ m) (f.app m a)
  refine ⟨SSet.ι₀ ≫ F, ?_⟩
  have h : ∂Δ[n].ι ≫ SSet.ι₀ ≫ F = SSet.ι₀ ≫ ∂Δ[n].ι ▷ Δ[1] ≫ F := rfl
  rw [h, hF, SSet.ι₀_comp_assoc, H.h₀, Category.comp_id]

/-- An alternating sum of six terms. -/
theorem sum_alternating {G : Type*} [AddCommGroup G] (a : Fin 6 → G) :
    ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) • a i = a 0 - a 1 + a 2 - a 3 + a 4 - a 5 := by
  rw [Fin.sum_univ_six]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]
  abel

section

variable [SSet.KanComplex K]
  (hK : ∀ n ≤ 4, ∀ f : (∂Δ[n] : SSet.{0}) ⟶ K, ∃ g : Δ[n] ⟶ K, ∂Δ[n].ι ≫ g = f)
include hK

/-- **The Hurewicz theorem, injectivity**: a map from the boundary of the five-dimensional simplex
extends to the simplex if the alternating sum of the classes of its faces is zero. -/
theorem exists_boundary_extension (f : (∂Δ[5] : SSet.{0}) ⟶ K)
    (hf : ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) •
      simplexClass (SSet.yonedaEquiv (SSet.boundary.ι i ≫ f)) = 0) :
    ∃ g : Δ[5] ⟶ K, ∂Δ[5].ι ≫ g = f := by
  obtain ⟨r, ⟨H⟩, hr⟩ := exists_spherical hK
    (K.map (SimplexCategory.const ⦋0⦌ ⦋4⦌ 0).op (SSet.yonedaEquiv (SSet.boundary.ι 0 ≫ f)))
  refine exists_extension_of_homotopy H f ?_
  obtain ⟨G, _, θ, -, -, hθ⟩ := (sphereRelation (K.map (SimplexCategory.const ⦋0⦌ ⦋4⦌ 0).op
    (SSet.yonedaEquiv (SSet.boundary.ι 0 ≫ f)))).exists_addCommGroup
  obtain ⟨Θ, hΘ⟩ := exists_opcycles_hom (K := K) (n := 4) (fun y => θ ⟨r.app _ y, hr y⟩)
    fun z => by
      rw [sum_alternating]
      refine (hθ fun i => ⟨r.app _ (K.δ i z), hr _⟩).1 ⟨r.app _ z, fun i => ?_⟩
      exact (SSet.δ_naturality_apply r i z).symm
  have h0 := congrArg Θ hf
  rw [map_sum, map_zero] at h0
  simp only [map_zsmul, hΘ] at h0
  rw [sum_alternating] at h0
  obtain ⟨z, hz⟩ := (hθ fun i => ⟨r.app _ (SSet.yonedaEquiv (SSet.boundary.ι i ≫ f)), hr _⟩).2 h0
  refine ⟨SSet.yonedaEquiv.symm z, (InfinityCat.boundary_ι_comp_eq_iff _ _).2 fun i => ?_⟩
  rw [Equiv.apply_symm_apply, hz i]
  rfl

end

end CoherentPoint
