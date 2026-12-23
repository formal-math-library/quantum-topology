/-
Flat bundles along smooth families of representations.
-/
import Canon.Lemmas.LowDimensionalTopology.Complexification.Functions
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.Lie.RepresentationDifferential
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Families
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Unique

/-!
# Flat bundles along smooth families of representations

Representative functions of a compact Lie group are polynomials in the entries of a representation,
so they are smooth.  Hence the points of the parameter space that belong to the members of a smooth
family of representations depend smoothly on the member.

## Main results

* `IsRepresentativeFunction.contMDiff`: representative functions are smooth.
* `UnitaryBundles.Cover.IsFlatNear.contDiffAt`: the points of flat bundles are smooth.
* `UnitaryBundles.Cover.IsFlatNear.eventually_isFlatAt`: the members near a representation are flat.
-/

noncomputable section

open Filter TensorProduct Topology UpperHalfPlane
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open LowDimensionalTopology.Complexification (toPoints_coord closureRing_induction exists_toPoints_eq)
open HopfAlgebra (IsComplexification)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

variable (E) in
/-- **Representative functions of a compact Lie group are smooth.** -/
theorem IsRepresentativeFunction.contMDiff {u : G → ℂ} (hu : IsRepresentativeFunction u) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ u := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ρ, hρ, hinj, hmem⟩ := LieGroup.exists_injective_unitary_representation E G
  obtain ⟨f, rfl⟩ := exists_toPoints_eq hρ hinj hmem hu
  have hc (i j : Fin n) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ fun g => ρ g i j :=
    (LinearMap.toContinuousLinearMap
      (Matrix.entryLinearMap ℝ ℂ i j)).contMDiff.comp (LieGroup.contMDiff_rep hρ)
  clear hu
  induction f using closureRing_induction ρ with
  | const a => simpa using contMDiff_const
  | coord c i j =>
    simp only [toPoints_coord]
    cases c
    · exact hc i j
    · exact (hc i j).comp (contMDiff_inv 𝓘(ℝ, E) ∞)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | mul x y hx hy =>
    simp only [map_mul]
    exact contDiff_mul.contMDiff.comp (hx.prodMk_space hy)

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : P → Γ →* G} {p : P}
  (hs : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => s q γ) p)

include hι hs

/-- The coefficients of a smooth family of representations are smooth. -/
theorem contDiffAt_coefficients (S : Finset (Γ × A)) :
    ContDiffAt ℝ ∞ (fun q => coefficients ι S (s q)) p :=
  contDiffAt_pi.2 fun x => contMDiffAt_iff_contDiffAt.1 <|
    ((hι.range_eq.subset ⟨x.1.2, rfl⟩).contMDiff E).contMDiffAt.comp p (hs x.1.1)

/-- Smooth functions of a representation are smooth along smooth families. -/
theorem contDiffAt_of_mem_smoothFamilies {D : Set ℍ} (F : smoothFamilies ι (s p) D)
    (z : {z // z ∉ D}) : ContDiffAt ℝ ∞ (fun q => F.1 (s q, z)) p := by
  obtain ⟨S, F', hF, h⟩ := F.2.1 z
  have hc := (contDiffAt_coefficients hι hs S).prodMk (contDiffAt_const (c := (z.1 : ℂ)))
  refine (ContDiffAt.comp p hF hc).congr_of_eventuallyEq ?_
  have h1 : Tendsto (fun q => (s q, z)) (𝓝 p)
      (comap (pointCoefficients ι D S) (𝓝 (pointCoefficients ι D S (s p, z)))) :=
    tendsto_comap_iff.2 hc.continuousAt
  exact h1.eventually h

/-- A smooth function of a representation that does not vanish at one does not vanish near it. -/
theorem eventually_ne_zero {t : smoothAt ι (s p)} (ht : t.1 (s p) ≠ 0) :
    ∀ᶠ q in 𝓝 p, t.1 (s q) ≠ 0 := by
  obtain ⟨S, F, hF, e⟩ := t.2
  have hc := contDiffAt_coefficients hι hs S
  have h1 : Tendsto s (𝓝 p) (comap (coefficients ι S) (𝓝 (coefficients ι S (s p)))) :=
    tendsto_comap_iff.2 hc.continuousAt
  have h2 := h1.eventually e
  filter_upwards [h2, (ContDiffAt.comp p hF hc).continuousAt.eventually_ne
    (h2.self_of_nhds.symm.trans_ne ht)] with q hq hq'
  exact hq.trans_ne hq'

/-- The members of a smooth family near a representation are flat. -/
theorem Cover.IsFlatNear.eventually_isFlatAt {j : Γ →* SL(2, ℝ)} {C : TwoChartCurve ℂ}
    {U : Cover j C} {R : Type} [CommRing R] [Algebra ℂ R] {T : TwoChartTorsor A C R}
    {χ : (Γ →* G) → R →ₐ[ℂ] ℂ} (h : U.IsFlatNear ι (s p) T χ) :
    ∀ᶠ q in 𝓝 p, U.IsFlatAt ι (s q) T (χ (s q)) := by
  obtain ⟨t, ht, h⟩ := h.exists_isFlatAt
  filter_upwards [eventually_ne_zero hι hs ht] with q hq
  exact h _ hq

/-- **The points of a smooth family of flat bundles are smooth** along smooth families of
representations. -/
theorem Cover.IsFlatNear.contDiffAt {j : Γ →* SL(2, ℝ)} {C : TwoChartCurve ℂ} {U : Cover j C}
    {R : Type} [CommRing R] [Algebra ℂ R] {T : TwoChartTorsor A C R} {χ : (Γ →* G) → R →ₐ[ℂ] ℂ}
    (h : U.IsFlatNear ι (s p) T χ) (f : R) : ContDiffAt ℝ ∞ (fun q => χ (s q) f) p := by
  obtain ⟨σ₀, σ₁, σ, t, ht, h⟩ := h
  obtain ⟨z⟩ : Nonempty {z // z ∉ U.D₀} := by
    by_contra hz
    exact zero_ne_one (U.isChart₀.eq_of_forall fun z => (hz ⟨z⟩).elim)
  refine (contDiffAt_of_mem_smoothFamilies hι hs (σ₀ (algebraMap (R ⊗[ℂ] C.A₀) _ (f ⊗ₜ 1)))
    z).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_zero hι hs ht] with q hq
  have h2 := (h (s q) hq).1.apply_algebraMap z (f ⊗ₜ 1)
  exact (h2.trans (by simp)).symm

end UnitaryBundles
