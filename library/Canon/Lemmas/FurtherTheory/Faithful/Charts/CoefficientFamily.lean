/-
The connection forms of smooth families of maps and frames, as maps into continuous functions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.AdjointGauge
import Canon.Lemmas.FurtherTheory.Faithful.Charts.RestrictFamily

/-!
# Families of connection forms

Smooth families of maps `w` of the half-plane over a normed space and of frames `u` over a manifold
give smooth families of coefficients of equivariant operators, restricted to a compact set.

## Main results

* `FurtherTheory.Faithful.exists_coefficientFamily`: the smooth family of coefficients.
-/

open Complex Matrix Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {P E M : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ}
  {K : Set ℂ} [CompactSpace K]

/-- A smooth family over a chart, restricted to a compact set, as a map of the manifold. -/
theorem contMDiffAt_restrictFamily {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hK : K ⊆ upperHalfPlaneSet) {U : Set (P × E)} (hU : IsOpen U) {G : P × E → ℂ → F}
    (hG : ContDiffOn ℝ ∞ (fun x : (P × E) × ℂ => G x.1 x.2) (U ×ˢ upperHalfPlaneSet)) {m₀ : M}
    {x : P × M} (hx : x.2 ∈ (extChartAt 𝓘(ℝ, E) m₀).source)
    (hxU : (x.1, extChartAt 𝓘(ℝ, E) m₀ x.2) ∈ U) :
    ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, C(K, F)) ∞
      (fun x => restrictFamily K G (x.1, extChartAt 𝓘(ℝ, E) m₀ x.2)) x := by
  have h1 : ContDiffOn ℝ ∞ (restrictFamily K G) U :=
    contDiffOn_restrictFamily hG hU isOpen_upperHalfPlaneSet hK
  have h2 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, P × E) ∞
      (fun x : P × M => (x.1, extChartAt 𝓘(ℝ, E) m₀ x.2)) x :=
    contMDiffAt_fst.prodMk_space (ContMDiffAt.comp x (contMDiffAt_extChartAt' (by simpa using hx))
      contMDiffAt_snd)
  exact ContMDiffAt.comp x (h1.contDiffAt (hU.mem_nhds hxU)).contMDiffAt h2

/-- **The coefficients of a family**: near a point they are a smooth map into the continuous
functions on a compact set. -/
theorem exists_coefficientFamily (hK : K ⊆ upperHalfPlaneSet) {w : P → ℂ → ℂ}
    {u : M → ℂ → Matrix (Fin n) (Fin n) ℂ} {q₀ : P} {m₀ : M}
    (hw : ∀ᶠ q in 𝓝 q₀, ∀ z ∈ upperHalfPlaneSet,
      ContDiffAt ℝ ∞ (fun x : P × ℂ => w x.1 x.2) (q, z) ∧ dz (w q) z ≠ 0)
    (hu : ∀ᶠ m in 𝓝 m₀, ∀ z ∈ upperHalfPlaneSet,
      ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
        (fun x : M × ℂ => u x.1 x.2) (m, z) ∧ IsUnit (u m z)) :
    ∃ C : P × M → C(K, ℂ) × C(K, EuclideanSpace ℂ (Fin n × Fin n)), ∀ᶠ x in 𝓝 (q₀, m₀),
      ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E))
        𝓘(ℝ, C(K, ℂ) × C(K, EuclideanSpace ℂ (Fin n × Fin n))) ∞ C x ∧
      ∀ z : K, (C x).1 z = conj (dzbar (w x.1) z / dz (w x.1) z) ∧
        (C x).2 z = toVec ((u x.2 z)⁻¹ * dzAlong (w x.1) (u x.2) z) := by
  obtain ⟨U₁, hU₁, hU₁o, hq₀⟩ := mem_nhds_iff.1 hw
  obtain ⟨U₂, hU₂, hU₂o, hm₀⟩ := mem_nhds_iff.1 hu
  set φ := extChartAt 𝓘(ℝ, E) m₀ with hφ
  have hT : IsOpen (φ.target ∩ φ.symm ⁻¹' U₂) :=
    (continuousOn_extChartAt_symm m₀).isOpen_inter_preimage (isOpen_extChartAt_target m₀) hU₂o
  set U : Set (P × E) := U₁ ×ˢ (φ.target ∩ φ.symm ⁻¹' U₂) with hU
  have hUo : IsOpen U := hU₁o.prod hT
  have hws : ContDiffOn ℝ ∞ (fun x : (P × E) × ℂ => w x.1.1 x.2) (U ×ˢ upperHalfPlaneSet) :=
    fun x hx => (((hU₁ hx.1.1 _ hx.2).1).comp (f := fun x : (P × E) × ℂ => (x.1.1, x.2)) x
      (by fun_prop)).contDiffWithinAt
  have hus : ContDiffOn ℝ ∞ (fun x : (P × E) × ℂ => u (φ.symm x.1.2) x.2)
      (U ×ˢ upperHalfPlaneSet) := fun x hx => by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm x.1.2 :=
      (contMDiffOn_extChartAt_symm m₀).contMDiffAt
        ((isOpen_extChartAt_target m₀).mem_nhds hx.1.2.1)
    have h2 : ContMDiffAt 𝓘(ℝ, (P × E) × ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) ∞
        (fun x : (P × E) × ℂ => (φ.symm x.1.2, x.2)) x :=
      (ContMDiffAt.comp x h1 (contDiff_snd.comp contDiff_fst).contMDiff.contMDiffAt).prodMk
        contDiff_snd.contMDiff.contMDiffAt
    exact (ContMDiffAt.comp x (hU₂ hx.1.2.2 _ hx.2).1 h2).contDiffAt.contDiffWithinAt
  have hs := contDiffOn_connectionForm hUo (w := fun p => w p.1) (u := fun p => u (φ.symm p.2)) hws
    (fun p hp z hz => (hU₁ hp.1 z hz).2) hus (fun p hp z hz => (hU₂ hp.2.2 z hz).2)
  refine ⟨fun x => (restrictFamily K (fun p z => conj (dzbar (w p.1) z / dz (w p.1) z))
    (x.1, φ x.2), restrictFamily K (fun p z => toVec ((u (φ.symm p.2) z)⁻¹ *
      dzAlong (w p.1) (u (φ.symm p.2)) z)) (x.1, φ x.2)), ?_⟩
  filter_upwards [prod_mem_nhds (hU₁o.mem_nhds hq₀) (inter_mem (hU₂o.mem_nhds hm₀)
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) m₀))] with x hx
  have hxs : φ.symm (φ x.2) = x.2 := φ.left_inv hx.2.2
  have hxU : (x.1, φ x.2) ∈ U := ⟨hx.1, φ.map_source hx.2.2, by
    rw [mem_preimage, hxs]
    exact hx.2.1⟩
  refine ⟨(contMDiffAt_restrictFamily hK hUo hs.1 hx.2.2 hxU).prodMk_space
    (contMDiffAt_restrictFamily hK hUo hs.2 hx.2.2 hxU), fun z => ⟨?_, ?_⟩⟩
  · exact restrictFamily_apply (continuousOn_member hs.1.continuousOn hK hxU) z
  · refine (restrictFamily_apply (continuousOn_member hs.2.continuousOn hK hxU) z).trans ?_
    simp only [hxs]

end FurtherTheory.Faithful
