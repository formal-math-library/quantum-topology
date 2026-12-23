/-
Auxiliary data of singular instanton homology exist.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.RegularSeries
import Canon.Lemmas.FurtherProofs.SingularForms.FlatSections
import Canon.Lemmas.FurtherProofs.SingularForms.Part
import Canon.Lemmas.FurtherProofs.SingularForms.SeriesPerturbation
import Canon.Lemmas.FurtherProofs.SingularModel.Meridian

/-!
# Auxiliary data exist

For every link in the three-sphere with an arc, every orbifold metric and every singular model
connection there is a tame holonomy perturbation for which all critical connections are
non-degenerate and all trajectories are regular.

## Main results

* `SingularInstanton.IsOrbifoldMetric.exists_isTame`: tame auxiliary data.
* `SingularInstanton.exists_auxData`: the same for meridian disks.
-/

open scoped Manifold Quaternion NNReal
open Set

noncomputable section

namespace SingularInstanton

open FurtherProofs.Orbifold OrbifoldSpace

/-- **Tame auxiliary data exist** for every link with an arc, every orbifold metric and every model
connection. -/
theorem IsOrbifoldMetric.exists_isTame {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram} {A₀ : Form}
    (hG : IsOrbifoldMetric Γ G)
    (hA : IsSingularModel Γ A₀) : ∃ f, IsTame Γ.complement G A₀ f ∧ IsAdmissible Γ G A₀ f A₀ := by
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hA
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have _ : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  have _ : SecondCountableTopology (ConeSphere ζ) :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℍ[ℝ]) 1))
  obtain ⟨U, o, e, hU, he⟩ := h.exists_isPart fun y => mem_regular_coneSphere hζ
  obtain ⟨D, hD⟩ := he.exists_regular_series (S := 0) (SliceTerm.isSmoothTerm_ofField .zero)
    fun a ha f hf h0 hp => h.eq_zero_of_covForm hG hA ha.1 hf h0 hp
  obtain ⟨B, hB⟩ := h.exists_forall_isTame hG hA hU he D
  obtain ⟨c, Q, hc, -, hQr, hQf, hQo⟩ := hD B
  obtain ⟨f, h1, h2, -⟩ := hB c Q hc (fun a ha => (sub_zero (Q.function a)) ▸ hQf a ha) hQr hQo
  exact ⟨f, h1, h2⟩

/-- **Tame auxiliary data exist** for the link with an arc of every meridian disk. -/
theorem exists_auxData {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n} {t : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v) :
    ∃ (A₀ : Form) (a : AuxData D.arcLink A₀),
      IsTame D.arcLink.complement a.metric A₀ a.perturbation := by
  obtain ⟨A₀, hA⟩ := FurtherProofs.SingularModel.exists_isSingularModel D
  obtain ⟨G, hG⟩ := GaugeAnalysis.exists_isOrbifoldMetric D.arcLink
  obtain ⟨f, hf, h⟩ := hG.exists_isTame hA
  exact ⟨A₀, ⟨G, f, A₀, h⟩, hf⟩

end SingularInstanton
