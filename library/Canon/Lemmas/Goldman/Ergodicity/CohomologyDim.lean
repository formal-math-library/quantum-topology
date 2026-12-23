/-
The first cohomology at a representation with minimal infinitesimal centraliser.
-/
import Canon.Lemmas.Goldman.Symplectic.QuotientForm
import Canon.Lemmas.Goldman.Symplectic.QuotientManifold
import Mathlib.Algebra.Lie.Abelian

/-!
# The dimension of the first cohomology

At a representation of a surface group with minimal infinitesimal centraliser the cocycles are
the tangent vectors of a parametrisation and the coboundaries are the Lie algebra modulo its
centre, so the first cohomology has the dimension of the space of conjugation classes.

## Main results

* `Goldman.finrank_H1_eq_orbitSpaceDim`: `dim H¹ = orbitSpaceDim`.
* `Goldman.orbitSpaceDim_eq`: this is `(2g - 2) dim G + 2 dim Z(G)`.
-/

open Module LieGroup.ChartCalculus groupCohomology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {g : ℕ}

section Cohomology

variable (e : π ≃* SurfaceGroup g) (B : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
  {φ : π →* G} (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)

include e B hB hsym hnd hφ in
/-- **The dimension of the first cohomology** at a representation with minimal infinitesimal
centraliser. -/
theorem finrank_H1_eq_orbitSpaceDim [PreconnectedSpace G] :
    finrank ℝ (H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) =
      orbitSpaceDim ℝ E G g := by
  obtain ⟨n, V, ρ, x, hψ, hx, -⟩ := exists_localParametrization e B hB hsym hnd φ hφ
  have hx' : (fun y : V => ρ y) x = φ := hx
  have hn := finrank_param_add e hφ B hB hsym hnd hψ x hx'
  have hvar : ∀ (w : EuclideanSpace ℝ (Fin n)) a b,
      paramVariation (E := E) (fun y : V => ρ y) x w (a * b) =
        paramVariation (E := E) (fun y : V => ρ y) x w a +
          chartAd 𝓘(ℝ, E) (φ a) (paramVariation (E := E) (fun y : V => ρ y) x w b) :=
    fun w a b => hx ▸ hψ.paramVariation_mul x w a b
  choose L hL using fun w => exists_cocycleValues_eq (hvar w)
  have hinj : ∀ u v : cocycles₁ (adRep ℝ E φ), cocycleValues φ u = cocycleValues φ v → u = v :=
    fun u v h => Subtype.ext (funext fun γ => congrFun h γ)
  let Lₗ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] cocycles₁ (adRep ℝ E φ) :=
    { toFun := L
      map_add' := fun v w => hinj _ _ (funext fun γ => by
        rw [map_add, Pi.add_apply, hL, hL, hL]
        exact map_add _ v w)
      map_smul' := fun r w => hinj _ _ (funext fun γ => by
        rw [RingHom.id_apply, map_smul, Pi.smul_apply, hL, hL]
        exact map_smul _ r w) }
  let eZ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] cocycles₁ (adRep ℝ E φ) := LinearEquiv.ofBijective Lₗ
    ⟨(injective_iff_map_eq_zero Lₗ).2 fun w hw => hψ.eq_zero_of_paramVariation x w fun γ => by
        rw [← hL w]
        exact congrArg (fun u => cocycleValues φ u γ) hw,
      fun u => by
        obtain ⟨w, hw⟩ := hψ.exists_paramVariation_eq e B hB hsym hnd x
          (show ρ x ∈ _ by rw [hx]; exact hφ) (u := cocycleValues φ u)
          (show ∀ a b, _ = _ + chartAd 𝓘(ℝ, E) (ρ x a) _ by rw [hx]; exact cocycleValues_mul u)
        exact ⟨w, hinj _ _ ((hL w).trans (funext hw))⟩⟩
  have : FiniteDimensional ℝ (cocycles₁ (adRep ℝ E φ)) := Module.Finite.equiv eZ
  -- the coboundary map
  have hcob : ∀ (X : E) a b, chartAd 𝓘(ℝ, E) (φ (a * b)) X - X = chartAd 𝓘(ℝ, E) (φ a) X - X +
      chartAd 𝓘(ℝ, E) (φ a) (chartAd 𝓘(ℝ, E) (φ b) X - X) := fun X a b => by
    simp only [map_mul, chartAd_mul, ContinuousLinearMap.comp_apply, map_sub]
    abel
  choose δ hδ using fun X : E => exists_cocycleValues_eq (φ := φ)
    (v := fun γ => chartAd 𝓘(ℝ, E) (φ γ) X - X) (hcob X)
  let δₗ : E →ₗ[ℝ] cocycles₁ (adRep ℝ E φ) :=
    { toFun := δ
      map_add' := fun X Y => hinj _ _ (funext fun γ => by
        rw [map_add, Pi.add_apply, hδ, hδ, hδ]
        simp only [map_add]
        abel)
      map_smul' := fun r X => hinj _ _ (funext fun γ => by
        rw [RingHom.id_apply, map_smul, Pi.smul_apply, hδ, hδ]
        simp only [map_smul, smul_sub]) }
  have hker : LinearMap.ker δₗ = centerSubmodule 𝓘(ℝ, E) G := by
    ext X
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      refine mem_center_of_forall_fixed hφ fun γ => sub_eq_zero.1 ?_
      refine ((congrFun (hδ X) γ).symm.trans ?_)
      exact congrArg (fun u => cocycleValues φ u γ) h
    · intro h
      refine hinj _ _ (funext fun γ => ?_)
      show cocycleValues φ (δ X) γ = 0
      rw [hδ]
      exact sub_eq_zero.2 (chartAd_eq_of_mem_center h γ)
  have hH : LinearMap.ker (H1π (adRep ℝ E φ)).hom = LinearMap.range δₗ := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    refine (H1π_eq_zero_iff_cocycleValues u).trans (exists_congr fun X => ?_)
    refine ⟨fun h => hinj _ _ ((hδ X).trans (funext fun γ => (h γ).symm)), ?_⟩
    rintro rfl γ
    exact congrFun (hδ X) γ
  have hπ : Function.Surjective (H1π (adRep ℝ E φ)).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have h1 := (H1π (adRep ℝ E φ)).hom.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hπ, finrank_top, hH, ← eZ.finrank_eq,
    finrank_euclideanSpace_fin] at h1
  have h2 := δₗ.finrank_range_add_finrank_ker
  rw [hker] at h2
  have h1' : finrank ℝ (H1 (adRep ℝ E φ)) + finrank ℝ (LinearMap.range δₗ) = n := h1
  show finrank ℝ (H1 (adRep ℝ E φ)) = _
  rw [orbitSpaceDim]
  omega

end Cohomology

omit [FiniteDimensional ℝ E] in
/-- The dimension in terms of the centre of the Lie algebra. -/
theorem orbitSpaceDim_eq [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] [CompleteSpace E] (hg : 1 ≤ g) :
    orbitSpaceDim ℝ E G g = (2 * g - 2) * finrank ℝ E +
      2 * finrank ℝ (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) := by
  have h : finrank ℝ (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) =
      finrank ℝ (centerSubmodule 𝓘(ℝ, E) G) :=
    LinearEquiv.finrank_eq
      { toFun := fun z => ⟨z.1, (mem_centerSubmodule_iff_bracket (G := G) z.1).2 fun Y => by
          rw [← lie_skew]; exact neg_eq_zero.2 (z.2 Y)⟩
        invFun := fun z => ⟨z.1, fun Y =>
          (lie_skew Y (show GroupLieAlgebra 𝓘(ℝ, E) G from z.1)).symm.trans
            (neg_eq_zero.2 ((mem_centerSubmodule_iff_bracket (G := G) z.1).1 z.2 Y))⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [orbitSpaceDim, h, Nat.sub_mul]
  have : 2 * finrank ℝ E ≤ 2 * g * finrank ℝ E := Nat.mul_le_mul_right _ (by omega)
  omega

end Goldman
