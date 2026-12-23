/-
The pullback of families over the triangle by a diffeomorphism is continuous.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.FollowPaths
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients

/-!
# Pullback of families is continuous

Smooth families over the triangle that converge still do so after they are carried by a fixed
diffeomorphism.

## Main results

* `IsSmoothLimit.of_local`: smooth limits are local.
* `tendsto_family_of_intertwines`: pullback of families is continuous.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
open FloerAnalysis
open FloerAnalysis.FamilySpace (Family familyCoefficients familyDomain)

namespace FurtherTheory.FloerNaturality

/-- **Smooth limits are local**: it is enough to have them near every point of the set. -/
theorem IsSmoothLimit.of_local {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {s : Set E} {f : ι → E → F} {f₀ : E → F}
    (h : ∀ x ∈ s, ∃ u, IsOpen u ∧ x ∈ u ∧ IsSmoothLimit l (s ∩ u) f f₀) :
    IsSmoothLimit l s f f₀ := by
  refine ⟨fun i => contDiffOn_of_locally_contDiffOn fun x hx => ?_,
    contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun x hx j => ?_⟩
  · obtain ⟨u, hu, hxu, hl⟩ := h x hx
    exact ⟨u, hu, hxu, hl.contDiffOn i⟩
  · obtain ⟨u, hu, hxu, hl⟩ := h x hx
    exact ⟨u, hu, hxu, hl.contDiffOn_limit⟩
  · obtain ⟨u, hu, hxu, hl⟩ := h x hx
    have h1 := hl.tendsto_deriv x ⟨hx, hxu⟩ j
    rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hxu)),
      iteratedFDerivWithin_inter_open hu hxu] at h1
    refine h1.congr' ?_
    filter_upwards [tendsto_snd.eventually
      (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hxu) : ∀ᶠ y in 𝓝[s] x, y ∈ u)] with p hp
    exact iteratedFDerivWithin_inter_open hu hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X X' : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [TopologicalSpace X'] [ChartedSpace E X'] [IsManifold 𝓘(ℝ, E) ∞ X']

/-- **Pullback of families is continuous.**  If smooth families over the triangle converge, so do
the families that a diffeomorphism carries to them. -/
theorem tendsto_family_of_intertwines {ι : Type*} {l : Filter ι}
    {φ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X'} {F : ι → Family E X} {F₀ : Family E X}
    {F' : ι → Family E X'} {F'₀ : Family E X'}
    (hF' : ∀ i x₁, ContDiffOn ℝ ∞ (familyCoefficients (F' i) x₁) (familyDomain E x₁))
    (hF'₀ : ∀ x₁, ContDiffOn ℝ ∞ (familyCoefficients F'₀ x₁) (familyDomain E x₁))
    (h : ∀ i z, Intertwines φ (fun _ => F i z) fun _ => F' i z)
    (h₀ : ∀ z, Intertwines φ (fun _ => F₀ z) fun _ => F'₀ z) (hlim : Tendsto F' l (𝓝 F'₀)) :
    Tendsto F l (𝓝 F₀) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) 1 X' := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  refine tendsto_of_isSmoothLimit fun x₀ => .of_local fun q₀ hq₀ => ?_
  set x₁ : X' := φ ((extChartAt 𝓘(ℝ, E) x₀).symm q₀.2)
  set T : Set E := chartMapDomain (E := E) φ x₀ x₁
  have hT : IsOpen T := isOpen_chartMapDomain φ.continuous x₀ x₁
  have hT' : IsOpen (chartMapDomain (E := E) φ.symm x₁ x₀) :=
    isOpen_chartMapDomain φ.symm.continuous x₁ x₀
  refine ⟨univ ×ˢ T, isOpen_univ.prod hT, ⟨mem_univ _, hq₀.2, mem_chart_source E x₁⟩, ?_⟩
  have hs : UniqueDiffOn ℝ (familyDomain E x₀ ∩ univ ×ˢ T) :=
    (uniqueDiffOn_familyDomain x₀).inter (isOpen_univ.prod hT)
  have hmem : MapsTo (chartMap φ x₀ x₁) T (chartMapDomain (E := E) φ.symm x₁ x₀) := by
    intro y hy
    refine ⟨(extChartAt 𝓘(ℝ, E) x₁).map_source (by rw [extChartAt_source]; exact hy.2), ?_⟩
    simp only [mem_preimage, Function.comp_apply, chartMap]
    rw [(extChartAt 𝓘(ℝ, E) x₁).left_inv (by rw [extChartAt_source]; exact hy.2),
      φ.symm_apply_apply, ← extChartAt_source 𝓘(ℝ, E) x₀]
    exact (extChartAt 𝓘(ℝ, E) x₀).map_target hy.1
  have hc : ContDiffOn ℝ ∞ (chartMap φ x₀ x₁) T := contDiffOn_chartMap φ.contMDiff x₀ x₁
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : ℂ × E → E) (familyDomain E x₀ ∩ univ ×ˢ T) :=
    contDiff_snd.contDiffOn
  have hsndT : MapsTo (Prod.snd : ℂ × E → E) (familyDomain E x₀ ∩ univ ×ˢ T) T :=
    fun q hq => hq.2.2
  have hA : ContDiffOn ℝ ∞
      (fun q : ℂ × E => fderiv ℝ (chartMap φ.symm x₁ x₀) (chartMap φ x₀ x₁ q.2))
      (familyDomain E x₀ ∩ univ ×ˢ T) :=
    ((contDiffOn_chartMap φ.symm.contMDiff x₁ x₀).fderiv_of_isOpen hT' (m := ∞) le_rfl).comp
      (hc.comp hsnd hsndT) fun q hq => hmem hq.2.2
  have hB : ContDiffOn ℝ ∞ (fun q : ℂ × E => fderiv ℝ (chartMap φ x₀ x₁) q.2)
      (familyDomain E x₀ ∩ univ ×ˢ T) := (hc.fderiv_of_isOpen hT (m := ∞) le_rfl).comp hsnd hsndT
  have hH : ContDiffOn ℝ ∞ (fun q : ℂ × E => (q.1, chartMap φ x₀ x₁ q.2))
      (familyDomain E x₀ ∩ univ ×ˢ T) := contDiff_fst.contDiffOn.prodMk (hc.comp hsnd hsndT)
  have hHm : MapsTo (fun q : ℂ × E => (q.1, chartMap φ x₀ x₁ q.2))
      (familyDomain E x₀ ∩ univ ×ˢ T) (familyDomain E x₁) := fun q hq =>
    ⟨hq.1.1, (hmem hq.2.2).1⟩
  have hmain := ((IsSmoothLimit.const hs hA).prodMk hs
    ((((isSmoothLimit_family hF' hF'₀ hlim x₁).comp hs (uniqueDiffOn_familyDomain x₁)
      (.const hs hH) (fun _ => hHm) hHm)).prodMk hs (.const hs hB))).comp_left hs isOpen_univ
    (g := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp (p.2.1.comp p.2.2))
    (contDiff_fst.clm_comp (contDiff_snd.fst.clm_comp contDiff_snd.snd)).contDiffOn
    (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
  exact hmain.congr (fun i q hq => coefficients_of_intertwines (h i q.1) hq.2.2 0)
    fun q hq => coefficients_of_intertwines (h₀ q.1) hq.2.2 0

end FurtherTheory.FloerNaturality
