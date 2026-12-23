/-
Local parametrisations of a space of representations by coordinates, and countably many of them.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.FurtherTheorems.PickrellXia.Transition

/-!
# Coordinates on a space of representations

## Main results

* `FurtherTheorems.PickrellXia.isLocalParametrization_of_coordinates`: a family of representations is a
  local parametrisation if each parameter is a differentiable function of one value.
* `FurtherTheorems.PickrellXia.volume_preimage_eq_zero_of_forall`: null sets of parameters may be
  read in countably many parametrisations.
-/

open Set Filter TopologicalSpace MeasureTheory Goldman
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.PickrellXia

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {π : Type*} [Group π] {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))} {ψ : V → (π →* G)}

/-- **Parametrisations from coordinates**: a family of representations with smooth values and open
range is a local parametrisation if every parameter is a differentiable function of one value. -/
theorem isLocalParametrization_of_coordinates
    (hψ : ∀ γ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ fun x => ψ x γ)
    (ho : IsOpen[homTopology π G] (range ψ)) (γ : Fin n → π) (F : Fin n → G → ℝ)
    (hF : ∀ x j, MDifferentiableAt I 𝓘(ℝ, ℝ) (F j) (ψ x (γ j)))
    (h : ∀ x j, F j (ψ x (γ j)) = x.1 j) : IsLocalParametrization I ψ := by
  let _ := homTopology π G
  have hc : Continuous ψ := continuous_induced_rng.2 (continuous_pi fun γ => (hψ γ).continuous)
  let σ : (π →* G) → EuclideanSpace ℝ (Fin n) := fun φ => WithLp.toLp 2 fun j => F j (φ (γ j))
  have hσ : σ ∘ ψ = Subtype.val := funext fun x => PiLp.ext fun j => h x j
  refine ⟨⟨Topology.isInducing_iff_nhds.2 fun x => le_antisymm (hc.tendsto x).le_comap ?_,
    fun x y hxy => Subtype.ext ?_⟩, ho, hψ, fun x v hv => PiLp.ext fun j => ?_⟩
  · have hx : ContinuousAt σ (ψ x) := (PiLp.continuous_toLp 2 _).continuousAt.comp <|
      continuousAt_pi.2 fun j => ContinuousAt.comp (g := F j) (hF x j).continuousAt
        ((continuous_apply (A := fun _ : π => G) (γ j)).comp continuous_induced_dom).continuousAt
    rw [nhds_subtype_eq_comap, ← hσ, ← comap_comap]
    exact comap_mono hx.tendsto.le_comap
  · rw [← congrFun hσ x, ← congrFun hσ y]
    exact congrArg σ hxy
  · have h1 := mfderiv_comp_apply x (hF x j) ((hψ (γ j)).mdifferentiable (by simp) x) v
    rw [hv, map_zero, show F j ∘ (fun y => ψ y (γ j)) = (fun z : EuclideanSpace ℝ (Fin n) => z j) ∘
      Subtype.val from funext fun y => h y j] at h1
    have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I'' := 𝓘(ℝ, ℝ)) x
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
    rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv (EuclideanSpace.proj (𝕜 := ℝ) j)] at h2
    exact h2.symm.trans h1

end Coordinates

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π] {ι : Type*} [Countable ι] {n : ι → ℕ}
  {V : ∀ i, Opens (EuclideanSpace ℝ (Fin (n i)))} {ψ : ∀ i, V i → (π →* G)}
  {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin m))} {χ : W → (π →* G)}

/-- **Countably many parametrisations suffice**: if the representations of `A` with parameters in
`χ` lie in the ranges of countably many parametrisations, in each of which `A` has a null set of
parameters, then `A` has a null set of parameters in `χ`. -/
theorem volume_preimage_eq_zero_of_forall (hψ : ∀ i, IsLocalParametrization 𝓘(ℝ, E) (ψ i))
    (hχ : IsLocalParametrization 𝓘(ℝ, E) χ) {A : Set (π →* G)}
    (hA : ∀ y, χ y ∈ A → ∃ i, χ y ∈ range (ψ i))
    (h : ∀ i, volume (Subtype.val '' (ψ i ⁻¹' A)) = 0) :
    volume (Subtype.val '' (χ ⁻¹' A)) = 0 := by
  refine measure_mono_null ?_ (measure_iUnion_null fun i => volume_preimage_eq_zero (hψ i) hχ
    (A := A ∩ range (ψ i)) inter_subset_right
    (measure_mono_null (image_mono (preimage_mono inter_subset_left)) (h i)))
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, hi⟩ := hA y hy
  exact mem_iUnion.2 ⟨i, y, ⟨hy, hi⟩, rfl⟩

end Atlas

end FurtherTheorems.PickrellXia
