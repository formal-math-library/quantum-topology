/-
A placed stabilisation keeps the handlebodies at the basepoint.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices

/-!
# Ends of paths that no stabilisation joins

Outside the ball in which a stabilisation is placed the two diagrams agree, and the basepoint is
outside.  So the lower bodies have the same germ at the basepoint.  The half turn of the sphere
fixes the basepoint and exchanges the two hemispheres, so what is placed from the diagram of genus
zero is placed by no datum of the turned diagram: a path from the turned diagram through the
diagram of genus zero to its stabilisation is no single stabilisation.

## Main results

* `FloerTheory.NaturalitySystem.eventually_mem_lowerBody_iff_of_isPlacedBy`: the equal germs.
* `FloerTheory.NaturalitySystem.not_isPlacedBy_turned`: no datum of the turned diagram gives the
  same stabilisation.
-/

open scoped Manifold ContDiff
open HeegaardFloer Set Metric Filter FloerAnalysis
open scoped Topology

noncomputable section

namespace FloerTheory.NaturalitySystem

/-- Near the basepoint the lower body of a placed stabilisation is that of the diagram. -/
theorem eventually_mem_lowerBody_iff_of_isPlacedBy {X : BasedThreeManifold}
    {D D' : AnalyticDiagram X.orientation}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
    (K : StabilisationDatum D J) {ε : Set.Ioo (0 : ℝ) (1 / 4)}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}
    {h : K.ConnectedSum ε ≃ₜ D'.Surface} (hh : K.IsPlacedBy ε D' J' h) :
    ∀ᶠ q in 𝓝 (D.inclusion D.basepoint), q ∈ D'.lowerBody ↔ q ∈ D.lowerBody := by
  obtain ⟨c, -, hc, hinter, -, -, hlow, -⟩ := hh.2.2.2.2.2.2
  have hclosed : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hc)).isClosed
  have hnot : D.inclusion D.basepoint ∉ c.symm '' closedBall 0 1 := fun hmem => by
    obtain ⟨x, hx, he⟩ := hinter.le ⟨hmem, mem_range_self _⟩
    rw [D.isDiagram.complexStructure.isEmbedding.injective he] at hx
    exact disjoint_left.1 K.disjoint_disc hx (Or.inr rfl)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with q hq
  exact ⟨fun hm => (hlow.le ⟨hm, hq⟩).1, fun hm => (hlow.ge ⟨hm, hq⟩).1⟩

open StabilisationExample in
/-- **A path that is no edge.** What is placed from the diagram of genus zero of the sphere is
placed by no stabilisation datum of its image under the half turn. -/
theorem not_isPlacedBy_turned
    {J : ℝ → ∀ x : SymmetricProductSpace base.Surface (base.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (base.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (base.genus + 1 - 1) → ℂ) x}
    (K : StabilisationDatum base J) {ε : Set.Ioo (0 : ℝ) (1 / 4)}
    {D' : AnalyticDiagram baseSphere.orientation}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}
    {h : K.ConnectedSum ε ≃ₜ D'.Surface} (hh : K.IsPlacedBy ε D' J' h)
    {D : AnalyticDiagram baseSphere.orientation}
    (hlow : D.lowerBody = SphereVertices.turn '' base.lowerBody)
    (hbase : D.inclusion D.basepoint = baseSphere.basepoint)
    {J₁ : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
    (K₁ : StabilisationDatum D J₁) (ε₁ : Set.Ioo (0 : ℝ) (1 / 4))
    (J₁' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x)
    (h₁ : K₁.ConnectedSum ε₁ ≃ₜ D'.Surface) : ¬ K₁.IsPlacedBy ε₁ D' J₁' h₁ := by
  intro hh₁
  have h0 := eventually_mem_lowerBody_iff_of_isPlacedBy K hh
  have h2 := eventually_mem_lowerBody_iff_of_isPlacedBy K₁ hh₁
  rw [hbase, hlow] at h2
  let q : ℝ → baseSphere.carrier := fun t =>
    ⟨!₂[-Real.cos t, Real.sin t, 0, 0], mem_sphere_zero_iff_norm.2 (by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.cos_sq_add_sin_sq])⟩
  have hq : Continuous q := Continuous.subtype_mk (by fun_prop) _
  have hq0 : q 0 = baseSphere.basepoint := Subtype.ext (by
    show _ = (SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ)).1
    rw [SphereDiagram.embed_zero, SphereDiagram.coe_wPt]
    ext i
    fin_cases i <;> simp [q])
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), (q t ∈ SphereVertices.turn '' base.lowerBody ↔
      q t ∈ base.lowerBody) := by
    have h' : ∀ᶠ p in 𝓝 baseSphere.basepoint,
        (p ∈ SphereVertices.turn '' base.lowerBody ↔ p ∈ base.lowerBody) :=
      (h2.and h0).mono fun p hp => hp.1.symm.trans hp.2
    exact (hq0 ▸ hq.continuousAt : Tendsto q (𝓝 0) (𝓝 baseSphere.basepoint)).eventually h'
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 ev
  set t : ℝ := min (δ / 2) 1
  have ht : 0 < t := lt_min (half_pos hδ) one_pos
  have hsin : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht ((min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]))
  have hmem : q t ∈ base.lowerBody :=
    (Manifold3.UnknotDiagram.mem_lower_iff _).2 (by simpa [q] using hsin.le)
  have hlt : dist t 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨p, hp, he⟩ := (hb hlt).2 hmem
  have h1 := congrArg (fun z : baseSphere.carrier => z.1 1) he
  change (SphereVertices.halfTurn p.1) 1 = _ at h1
  rw [SphereVertices.halfTurn_apply] at h1
  have hp1 := (Manifold3.UnknotDiagram.mem_lower_iff _).1 hp
  simp [q] at h1
  linarith

end FloerTheory.NaturalitySystem
