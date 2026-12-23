/-
A non-zero density of the pairing and representations with larger stabiliser.
-/
import Canon.Lemmas.Goldman.Ergodicity.FixedNull
import Canon.Lemmas.Goldman.Ergodicity.PairingDensity
import Canon.Lemmas.Goldman.Symplectic.QuotientForm

/-!
# Where the density is not zero, the stabiliser is almost everywhere the centre

Coboundaries are in the radical of the pairing on a cycle, so where the density of the pairing of
a family with as many parameters as the dimension of first cohomology is not zero the velocities
span first cohomology, and the parameters with a larger stabiliser form a null set.

## Main results

* `Goldman.exists_velocity_add_coboundary_of_pairingDensity_ne_zero`
* `Goldman.volume_setOf_pairingDensity_ne_zero_fixed_eq_zero`
-/

open Set Filter Function Module MeasureTheory LieGroup.ChartCalculus groupCohomology
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  (Bc : E →L[ℝ] E →L[ℝ] ℝ) (hBc : ∀ X Y, Bc X Y = B X Y) (c : π × π →₀ ℤ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → (π →* G)}

include e hBc hB hcyc in
/-- **A non-zero density means the velocities span first cohomology.** -/
theorem exists_velocity_add_coboundary_of_pairingDensity_ne_zero {y : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) y)
    (hn : finrank ℝ (H1 (adRep ℝ E (ρ y))) = n)
    (hd : pairingDensity 𝓘(ℝ, E) B c ρ y ≠ 0) {u : π → E}
    (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ y a) (u b)) :
    ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) y v +
      (z - chartAd 𝓘(ℝ, E) (ρ y γ) z) := by
  set φ := ρ y
  have hinj : ∀ u v : cocycles₁ (adRep ℝ E φ), cocycleValues φ u = cocycleValues φ v → u = v :=
    fun u v h => Subtype.ext (funext fun γ => congrFun h γ)
  have : FiniteDimensional ℝ (cocycles₁ (adRep ℝ E φ)) :=
    FiniteDimensional.of_injective
      ((LinearMap.funLeft ℝ E fun i => e.symm (PresentedGroup.of i)).comp (cocycleValues φ))
      fun u v h => hinj u v (cocycle_eq_of_eq_generators e (cocycleValues_mul u)
        (cocycleValues_mul v) (congrFun h))
  have hπ : Surjective (H1π (adRep ℝ E φ)).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have : FiniteDimensional ℝ (H1 (adRep ℝ E φ)) := Module.Finite.of_surjective _ hπ
  let vel : EuclideanSpace ℝ (Fin n) → π → E := fun v γ =>
    rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) y v
  have hvel : ∀ v a b, vel v (a * b) = vel v a + chartAd 𝓘(ℝ, E) (φ a) (vel v b) := fun v a b =>
    DFunLike.congr_fun (rightLogDeriv_map_mul 𝓘(ℝ, E) hρ a b) v
  choose L hL using fun v => exists_cocycleValues_eq (hvel v)
  let Lₗ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] H1 (adRep ℝ E φ) := (H1π (adRep ℝ E φ)).hom.comp
    { toFun := L
      map_add' := fun v w => hinj _ _ (funext fun γ => by
        rw [map_add, Pi.add_apply, hL, hL, hL]
        exact map_add _ v w)
      map_smul' := fun r v => hinj _ _ (funext fun γ => by
        rw [RingHom.id_apply, map_smul, Pi.smul_apply, hL, hL]
        exact map_smul _ r v) }
  have hLinj : Injective Lₗ := by
    refine (injective_iff_map_eq_zero Lₗ).2 fun v hv => ?_
    obtain ⟨X, hX⟩ := (H1π_eq_zero_iff_cocycleValues (L v)).1 hv
    rw [hL v] at hX
    -- the row of `v` of the matrix of the pairing vanishes
    let b : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun v w => cupSum Bc φ c (vel v) (vel w))
        (fun v v' w => by
          rw [show vel (v + v') = vel v + vel v' from funext fun γ => map_add _ v v',
            cupSum_add_left])
        (fun t v w => by
          rw [show vel (t • v) = t • vel v from funext fun γ => map_smul _ t v,
            cupSum_smul_left, smul_eq_mul])
        (fun v w w' => by
          rw [show vel (w + w') = vel w + vel w' from funext fun γ => map_add _ w w',
            cupSum_add_right])
        (fun t v w => by
          rw [show vel (t • w) = t • vel w from funext fun γ => map_smul _ t w,
            cupSum_smul_right, smul_eq_mul])
    let bs := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    have hM : LinearMap.toMatrix₂ bs bs b = Matrix.of fun i j : Fin n => cupSum Bc φ c
        (vel (EuclideanSpace.single i 1)) (vel (EuclideanSpace.single j 1)) := by
      ext i j
      simp [bs, b, LinearMap.toMatrix₂_apply]
    refine ((LinearMap.nondegenerate_iff_det_ne_zero (B := b) bs).2 ?_).1 v fun w => ?_
    · rw [hM]
      intro h0
      exact hd (by
        rw [pairingDensity_eq_sqrt_cupSum B Bc hBc c hρ]
        exact (congrArg (fun d : ℝ => Real.sqrt |d|) h0).trans (by simp))
    · show cupSum Bc φ c (vel v) (vel w) = 0
      rw [show vel v = fun γ => chartAd 𝓘(ℝ, E) (φ γ) X - X from funext hX]
      exact cupSum_coboundary_left hB (hvel w) hcyc X
  have hsurj : Surjective Lₗ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_euclideanSpace_fin, hn])).1 hLinj
  obtain ⟨U, hU⟩ := exists_cocycleValues_eq hu
  obtain ⟨v, hv⟩ := hsurj (H1π (adRep ℝ E φ) U)
  obtain ⟨X, hX⟩ := (H1π_eq_zero_iff_cocycleValues (U - L v)).1 (by
    rw [map_sub, sub_eq_zero]
    exact hv.symm)
  refine ⟨v, -X, fun γ => ?_⟩
  have h := hX γ
  rw [map_sub, hU, hL, Pi.sub_apply, sub_eq_iff_eq_add] at h
  rw [h, map_neg]
  abel

variable [CompactSpace G] [T2Space G] [ConnectedSpace G]
  (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)

include e hBc hB hcyc hpos in
/-- **Where the density is not zero, a larger stabiliser is a null condition.** -/
theorem volume_setOf_pairingDensity_ne_zero_fixed_eq_zero (hg : 2 ≤ g)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (hρ : ∀ γ, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) V)
    (hW : ∀ y ∈ V, ρ y ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
    (hn : ∀ y ∈ V, finrank ℝ (H1 (adRep ℝ E (ρ y))) = n) :
    volume {y ∈ V | pairingDensity 𝓘(ℝ, E) B c ρ y ≠ 0 ∧
      ∃ k ∉ Subgroup.center G, conjHom k (ρ y) = ρ y} = 0 := by
  refine measure_mono_null ?_ (measure_setOf_spanning_fixed_eq_zero e hg Bc.toBilinForm
    (fun k a b => hB k a b) hpos volume hV hρ hW)
  rintro y ⟨hy, hd, hk⟩
  exact ⟨hy, fun u hu => exists_velocity_add_coboundary_of_pairingDensity_ne_zero e B Bc hBc c hB
    hcyc (fun γ => (hρ γ).contMDiffAt (hV.mem_nhds hy)) (hn y hy) hd hu, hk⟩

end Goldman
