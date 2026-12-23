/-
The moment map of a surface and the holonomies of flat connections.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Moduli
import Canon.Lemmas.Gauge.FlatHolonomy.ProductBundle
import Canon.Lemmas.Surface.StandardGenerators.Basic

/-!
# The moment map of a surface and holonomies

Let `aᵢ`, `bᵢ`, `ℓⱼ` be standard generators of the fundamental group of a compact oriented surface
of genus `k` with `r + 1` boundary circles, with a frame at the base point and on every circle.

## Main results

* `LieGroup.existsUnique_hom_surfaceMomentMap`: every point of `G^{2(r+k)}` consists of the
  holonomies of one homomorphism, and `LieGroup.surfaceMomentMap` of the inverse holonomies round
  the boundary circles.
* `LieGroup.exists_flatConnection_surfaceMomentMap`: it is the holonomy of a flat connection.
-/

open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x : S} {k r : ℕ}
  {a b : Fin k → FundamentalGroup.Concat S x} {ℓ : Fin (r + 1) → FundamentalGroup.Concat S x}

/-- **The moment map of a surface.** The coordinates `aᵢ`, `bᵢ`, `uⱼ`, `vⱼ` of a point of
`G^{2(r+k)}` belong to exactly one homomorphism `φ` of the fundamental group. It has the values
`aᵢ`, `bᵢ` on the handles, and round the `j`-th boundary circle, seen in the frame that `uⱼ` carries
there, it is the inverse of the `j`-th component of the moment map. The frame on the circle with
number zero is the one at the base point. -/
theorem existsUnique_hom_surfaceMomentMap {G : Type*} [Group G]
    (h : Surface.IsStandardGeneratorSystem o x a b ℓ) (p : (Fin k → G × G) × (Fin r → G × G)) :
    ∃! φ : FundamentalGroup.Concat S x →* G, (∀ i, (φ (a i), φ (b i)) = p.1 i) ∧
      φ (ℓ 0) = (surfaceMomentMap p 0)⁻¹ ∧
        ∀ j, (p.2 j).1⁻¹ * φ (ℓ j.succ) * (p.2 j).1 = (surfaceMomentMap p j.succ)⁻¹ := by
  let u : Fin (r + 1) → G := Fin.cons 1 fun j => (p.2 j).1
  have hp := h.isPresentedBySurfaceRelation
  obtain ⟨φ, hφ⟩ := hp.exists_hom (A := fun i => (p.1 i).1) (B := fun i => (p.1 i).2)
    (C := fun j => u j * (surfaceMomentMap p j)⁻¹ * (u j)⁻¹)
    (by simp [List.ofFn_succ, surfaceMomentMap, u, mul_assoc])
  have hℓ : ∀ j, φ (ℓ j) = u j * (surfaceMomentMap p j)⁻¹ * (u j)⁻¹ := fun j => hφ (.inr j)
  refine ⟨φ, ⟨fun i => Prod.ext (hφ (.inl (.inl i))) (hφ (.inl (.inr i))),
    by simpa [u] using hℓ 0, fun j => ?_⟩, fun ψ hψ => MonoidHom.ext fun γ => ?_⟩
  · rw [hℓ]
    simp [u, mul_assoc]
  · obtain ⟨w, rfl⟩ := hp.1 γ
    refine DFunLike.congr_fun (f := ψ.comp (FreeGroup.lift _)) (g := φ.comp (FreeGroup.lift _))
      (FreeGroup.ext_hom _ _ ?_) w
    rintro ((i | i) | j)
    · simpa using (congrArg Prod.fst (hψ.1 i)).trans (hφ (.inl (.inl i))).symm
    · simpa using (congrArg Prod.snd (hψ.1 i)).trans (hφ (.inl (.inr i))).symm
    · have : ψ (ℓ j) = φ (ℓ j) := by
        rw [hℓ]
        cases j using Fin.cases with
        | zero => simpa [u] using hψ.2.1
        | succ j => simp [u, ← hψ.2.2 j, mul_assoc]
      simpa using this

section FlatConnection

open FlatConnection PrincipalBundle

attribute [local instance] PrincipalBundle.trivialChartedSpace PrincipalBundle.isManifold_trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G] [ContinuousMul G]

/-- **The moment map of the framed flat connections.** Every point of `G^{2(r+k)}` consists of the
holonomies of a flat connection on the product bundle of a compact connected Lie group `G`, and the
components of the moment map are its inverse holonomies round the boundary circles, seen in the
frames there. -/
theorem exists_flatConnection_surfaceMomentMap [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (h : Surface.IsStandardGeneratorSystem o x a b ℓ) (p : (Fin k → G × G) × (Fin r → G × G)) :
    ∃ (Θ : (trivial S G).flatConnections I ((𝓡∂ 2).prod I) (isSmooth_trivial (𝓡∂ 2) I S G))
      (φ : FundamentalGroup.Concat S x →* G),
      FlatBundle.HasHolonomy ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, Θ.1, Θ.2⟩ x φ ∧
      (∀ i, (φ (a i), φ (b i)) = p.1 i) ∧ φ (ℓ 0) = (surfaceMomentMap p 0)⁻¹ ∧
        ∀ j, (p.2 j).1⁻¹ * φ (ℓ j.succ) * (p.2 j).1 = (surfaceMomentMap p j.succ)⁻¹ := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom_surfaceMomentMap h p
  obtain ⟨Θ, hΘ⟩ := FlatBundle.exists_trivial_hasHolonomy (I := I) h.isPresentedBySurfaceRelation φ
  exact ⟨Θ, φ, hΘ, hφ⟩

end FlatConnection

end LieGroup
