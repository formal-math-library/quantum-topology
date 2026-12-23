import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Steps
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.ClusterFrame
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.End

/-!
# Sphere bundles over three close points as a marked pair

The bundles of spheres over two segments with one common end have the pair of submanifolds beneath
them as core, with a normal frame.  So the two marked pairs are connected by a step.

## Main results

* `SeidelSmith.exists_isSame_cluster`
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov Function HeegaardFloer Set Topology
open SymplecticKhovanov FurtherProofs.SeidelSmith SeidelSmith.Transport
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {S : Set T} {n : ℕ}
  {A B : Set (Slice n)} {a b : Slice n → ℝ} {Z : Type} [TopologicalSpace Z]
  [ChartedSpace (Fin (2 * n) → ℂ) Z] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z]
  [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω Z]

/-- **The end of the way**, with marks: over the points `-η`, `0`, `η` a step leads from the two
sphere bundles to the pair beneath them. -/
theorem exists_isSame_cluster (i : Fin n) (hi : i.val + 1 = n)
    (hA : IsExactPath (2 * n) (fun _ => fibre n (withPoint i 0)) A fun _ => id)
    (ha : IsGrading (fibreVolume n) A a) (hsA : IsSpherePower n A)
    (hB : IsExactPath (2 * n) (fun _ => fibre n (withPoint i 0)) B fun _ => id)
    (hb : IsGrading (fibreVolume n) B b) (hsB : IsSpherePower n B)
    (ht : ∀ y ∈ A ∩ B, tangent A y ⊓ tangent B y = ⊥) {j : Z → Slice n}
    (hj : IsKahlerEmbedding (d := 2 * n) j) (hjr : range j = fibre n (withPoint i 0)) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ Ψ : Slice (n + 1) → ℝ, ∀ (X : Type) [TopologicalSpace X]
      [ChartedSpace (Fin (2 * (n + 1)) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) ∞ X]
      [IsManifold 𝓘(ℂ, Fin (2 * (n + 1)) → ℂ) ω X] (ι : X → Slice (n + 1))
      (b₀ b₁ : Slice (n + 1) → ℝ) (α₀ α₁ : ℝ) (c : ℤ), IsKahlerEmbedding (d := 2 * (n + 1)) ι →
        range ι = fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) →
        IsGrading (fibreVolume (n + 1)) (clusterSphere i 1 η A) b₀ →
        IsGrading (fibreVolume (n + 1)) (clusterSphere i (-1) η B) b₁ →
        IsSpherePower (n + 1) (clusterSphere i 1 η A) →
        IsSpherePower (n + 1) (clusterSphere i (-1) η B) →
        (∀ Q ∈ A, |b₀ (clusterCore i η Q) - (a Q + α₀)| < 1 / 4) →
        (∀ Q ∈ B, |b₁ (clusterCore i η Q) - (b Q + α₁)| < 1 / 4) → (c : ℝ) = α₁ - α₀ + 1 →
        ∃ (J' : EndomorphismPath 𝓘(ℝ, Fin (2 * n) → ℂ) Z) (deg' : Z → ℤ)
          (J : EndomorphismPath 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) X) (deg : X → ℤ),
          IsSpherePair n (fibreVolume n) A a B b j J' deg' ∧
          IsPotentialPair (n + 1) (fibreVolume (n + 1)) Ψ (clusterSphere i 1 η A) b₀
            (clusterSphere i (-1) η B) b₁ ι J deg ∧
          ∀ v : Slice (n + 1) → T, ContDiff ℝ ∞ v → MapsTo v (range ι) S → MarkedPair.IsSame S
            ⟨2 * (n + 1), X, J, ι ⁻¹' clusterSphere i 1 η A, ι ⁻¹' clusterSphere i (-1) η B, deg,
              v ∘ ι⟩
            ⟨2 * n, Z, J', j ⁻¹' A, j ⁻¹' B, deg', fun ζ => v (clusterCore i η (j ζ))⟩ c := by
  have hinj : Injective (withPoint i 0) := injective_withPoint hi (by simp)
  have hA0 : A ⊆ fibre n (withPoint i 0) := hA.mapsTo 0 ⟨le_rfl, zero_le_one⟩
  have hB0 : B ⊆ fibre n (withPoint i 0) := hB.mapsTo 0 ⟨le_rfl, zero_le_one⟩
  have hjA : ∀ ζ, j ζ ∈ fibre n (withPoint i 0) := fun ζ => hjr ▸ mem_range_self ζ
  obtain ⟨O, G, hG, h⟩ := exists_isRegularCore_cluster i hi hA ha hB hb ht hj hjr
  filter_upwards [h] with η ⟨hLA, hLB, ⟨hη, hη', hinj'⟩, ⟨hK₀, hr₀⟩, ⟨hK₁, hr₁⟩, Ψ, hΨ, he₀, he₁, h⟩
  refine ⟨Ψ, fun X _ _ _ _ ι b₀ b₁ α₀ α₁ c hι hr hg₀ hg₁ hs₀ hs₁ hb₀ hb₁ hc => ?_⟩
  obtain ⟨j', π, J', deg', J, deg, hj', hπ, hcore, hJ, -⟩ :=
    h X ι b₀ b₁ α₀ α₁ c hι hr hg₀ hg₁ hb₀ hb₁ hc
  obtain ⟨ν, hν⟩ := hG.exists_isCoreFrame hinj hη hη' hA0 hB0 hLA hLB hj hjr hι hr hj' hπ
  obtain ⟨R, hR⟩ := hΨ.flat
  have hP : IsSpherePair n (fibreVolume n) A a B b j J' deg' :=
    { isKahlerEmbedding := hj
      range_eq := rfl
      isTamedStructure := hJ.isTamedStructure
      inf_eq_bot := ht
      isRegularFor := hJ.isRegularFor_core
      hasMaslovDegree := fun x h₀ h₁ => hJ.hasMaslovDegree x ⟨h₀, h₁⟩
      dim_eq := rfl
      isVolumeFormOn := hjr ▸ isVolumeFormOn_fibre (by omega) hinj
      isGradedLagrangian_fst := hjr ▸ isGradedLagrangian_of_isExactPath hA ha
      isGradedLagrangian_snd := hjr ▸ isGradedLagrangian_of_isExactPath hB hb
      isSpherePower_fst := hsA
      isSpherePower_snd := hsB }
  have hQ : IsPotentialPair (n + 1) (fibreVolume (n + 1)) Ψ (clusterSphere i 1 η A) b₀
      (clusterSphere i (-1) η B) b₁ ι J deg :=
    { dim_eq := rfl
      isKahlerEmbedding := hι
      isVolumeFormOn := hr ▸ isVolumeFormOn_fibre (by omega) hinj'
      contDiff := hΨ.contDiff.comp (contDiff_prodMk_right 0)
      levi_pos := by
        rw [hr, ← level_fibreEquation (by omega)]
        exact fun y hy v hv => hΨ.levi_pos 0 trivial y hy v
          (((isTameFamily_fibreEquation (by omega)).mem_tangent_iff hinj' hy v).1 hv)
      flat := by
        rw [hr, ← level_fibreEquation (by omega)]
        exact ⟨R, fun y hy h => (hR 0 trivial y hy h).trans (by rw [one_mul])⟩
      subset_fst := hr ▸ hr₀
      subset_snd := hr ▸ hr₁
      isSubmanifold_fst := hK₀
      isSubmanifold_snd := hK₁
      isExactFor_fst := he₀
      isExactFor_snd := he₁
      isGrading_fst := hg₀
      isGrading_snd := hg₁
      isSpherePower_fst := hs₀
      isSpherePower_snd := hs₁
      inf_eq_bot := hG.tangent_inf_tangent hinj hη hη' hA0 hB0 hLA hLB ht
      isTamedFor := hJ.isTamedFor
      isRegularFor := hJ.isRegularFor
      hasAngleDegree := hJ.hasAngleDegree }
  refine ⟨J', deg', J, deg, hP, hQ, fun v hv hS => ?_⟩
  have hvj : (fun ζ => v (clusterCore i η (j ζ))) = (v ∘ ι) ∘ j' :=
    funext fun ζ => congrArg v (hj' ζ).symm
  rw [hvj]
  exact .core hQ hP hcore hJ.toIsCoreFor hν (fun s _ => hJ.apply_normal s) hJ.disc_mem
    (fun ζ => by rw [hj', clusterCore_mem_clusterSphere_iff hinj hη hη' hA0 (hjA ζ)])
    (fun ζ => by rw [hj', clusterCore_mem_clusterSphere_iff hinj hη hη' hB0 (hjA ζ)])
    (fun ζ hζ => hJ.degree_eq ζ (hcore.subset_fst (by
      rw [mem_preimage, hj', clusterCore_mem_clusterSphere_iff hinj hη hη' hA0 (hjA ζ)]
      exact hζ.1)))
    (hv.contMDiff.comp hι.1.contMDiff) fun x => hS (mem_range_self x)

end SeidelSmith
