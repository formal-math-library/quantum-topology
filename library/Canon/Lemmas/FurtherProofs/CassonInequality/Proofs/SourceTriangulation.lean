import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Nondegenerate
import Canon.Lemmas.FurtherProofs.CassonInequality.IdealInvariant
import Canon.QuantumTeichmuller.SemiclassicalLimit.Proofs

/-!
# The triangulation of Andersen and Kashaev for the complement of `5₂`

With either orientation of the 3-sphere a copy of the ideal triangulation of Andersen and Kashaev is
one of the complement of the knot `5₂`.  Its partition functions are Laplace transforms of even
functions whose values at the origin decay at the rate of the volume.

## Main results

* `FurtherProofs.CassonInequality.exists_isIdealTriangulation`
* `FurtherProofs.CassonInequality.tendsto_log_norm_signedProfile`
-/

noncomputable section

open Complex Filter MeasureTheory QuantumTeichmuller QuantisationTheory.FiveTwo TuraevViro
open scoped Manifold Real Topology

namespace FurtherProofs.CassonInequality

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {X : OrderedTriangulation} {τ : Fin 3 ≃ X.Tet} {s : ℤˣ}

/-- The reverse of an ordered triangulation triangulates with the opposite orientation. -/
theorem isTriangulationOf_reverse
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {T : GluedTetrahedra ↥S}
    {φ : X.Tet ≃ T.Tet} (h : X.IsTriangulationOf (-o) T φ) : X.reverse.IsTriangulationOf o T φ := by
  refine ⟨h.1, fun t => ?_⟩
  obtain ⟨g, hg, hs⟩ := h.2 t
  refine ⟨g, hg, ?_⟩
  have h' := FurtherTheory.TriangulationSigns.hasLocalSign_neg hs
  rw [Manifold.Orientation.neg_neg] at h'
  convert h' using 1
  exact Units.val_neg _

/-- With either orientation of the sphere a copy of the ideal triangulation of Andersen and Kashaev
is one of the complement of the knot. -/
theorem exists_isIdealTriangulation (hK : Knot.IsFiveTwo K)
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (X : OrderedTriangulation) (τ : Fin 3 ≃ X.Tet) (s : ℤˣ)
      (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (T : GluedTetrahedra ↥S)
      (φ : X.Tet ≃ T.Tet), IsIdealTriangulation X τ s ∧ K.IsCompactComplement S ∧ T.IsIdeal ∧
        X.IsTriangulationOf o T φ := by
  rcases FurtherTheory.TriangulationSigns.isOneVertexHTriangulation_or_reverse
    FurtherTheory.FiveTwo.isLinked_fiveTwoHTriangulation
    (FurtherTheory.TriangulationSigns.isGluedPair_fiveTwo hK) o with h | ⟨T, φ, hT, hv⟩
  · obtain ⟨S, T, φ, h1, h2, h3⟩ := FurtherTheory.exists_ideal_fiveTwo h
    exact ⟨FurtherTheory.fiveTwoTriangulation, Equiv.refl (Fin 3), 1, S, T, φ,
      ⟨fun _ => rfl, fun _ _ => rfl⟩, h1, h2, h3⟩
  · obtain ⟨S, T', φ', h1, h2, h3⟩ := FurtherTheory.exists_ideal_fiveTwo
      ⟨T, φ, FurtherTheory.TriangulationSigns.isTriangulationOf_neg hT, hv⟩
    exact ⟨FurtherTheory.fiveTwoTriangulation.reverse, Equiv.refl (Fin 3), -1, S, T', φ',
      ⟨fun _ => rfl, fun _ _ => rfl⟩, h1, h2, isTriangulationOf_reverse h3⟩

/-- The ideal triangulation is rigid. -/
theorem isRigid_of_isIdealTriangulation (h : IsIdealTriangulation X τ s) : X.IsRigid := by
  obtain ⟨E, hE⟩ := h.exists_edges
  intro g _ hg
  have e : ∀ (i j : Fin 4) (hij : i ≠ j) (q : Fin 6), (tetEdge q).1 = {i, j} → ∀ k,
      g (X.edge (τ k) ⟨{i, j}, Finset.card_pair hij⟩) = g (E (idealEdges k q)) :=
    fun i j hij q hq k => by rw [← hE k q]; congr 2; exact Subtype.ext hq.symm
  have h1 := hg (τ 0) 0 1 2 (by decide) (by decide)
  have h2 := hg (τ 0) 0 1 3 (by decide) (by decide)
  have h3 := hg (τ 1) 0 1 3 (by decide) (by decide)
  rw [e 0 1 (by decide) 0 (by decide), e 1 2 (by decide) 3 (by decide),
    e 0 2 (by decide) 1 (by decide)] at h1
  rw [e 0 1 (by decide) 0 (by decide), e 1 3 (by decide) 4 (by decide),
    e 0 3 (by decide) 2 (by decide)] at h2 h3
  simp [idealEdges] at h1 h2 h3
  funext d
  obtain ⟨c, rfl⟩ := E.surjective d
  fin_cases c <;> simp <;> omega

/-- The function of the source is even. -/
theorem signedProfile_neg (s : ℤˣ) (b : ℂ) (x : ℝ) :
    signedProfile s b (-x) = signedProfile s b x := by
  have h : waveProfile b (-x) = waveProfile b x := by
    simp only [waveProfile, lineIntegral, lineKernel, ofReal_neg, neg_neg, neg_sq]
    congr 2
    funext t
    congr 1
    ring
  rw [signedProfile, signedProfile, h]

/-- The function of the source is continuous. -/
theorem continuous_signedProfile (s : ℤˣ) {b : ℂ} (hb : IsParameter b) :
    Continuous (signedProfile s b) := by
  have h : signedProfile s b = fun x => signedWaveFunction s (((b + b⁻¹).re ^ 2)⁻¹) x :=
    funext fun x => (signedWaveFunction_eq hb s x).symm
  have hpos : 0 < (b + b⁻¹).re := by
    rw [hb.add_inv_eq, ofReal_re]
    linarith [hb.halfWidth_pos]
  rw [h]
  exact (contDiffOn_signedWaveFunction s).continuousOn.comp_continuous (f := fun x : ℝ => (_, x))
    (by fun_prop) fun x => ⟨inv_pos.2 (pow_pos hpos 2), Set.mem_univ _⟩

/-- The value at the origin decays at the rate of the volume. -/
theorem tendsto_log_norm_signedProfile (hK : Knot.IsFiveTwo K) (s : ℤˣ) :
    (∀ᶠ b : ℝ in 𝓝[>] 0, signedProfile s b 0 ≠ 0) ∧
      Tendsto (fun b : ℝ => 2 * π * b ^ 2 * Real.log ‖signedProfile s b 0‖) (𝓝[>] 0)
        (𝓝 (-(Hyperbolic.volume ↥K.complement).toReal)) := by
  have hn : ∀ᶠ b : ℝ in 𝓝[>] 0, ‖StateIntegral.value 1 3 b (StateIntegral.phiHalfWidth b / 2)‖ =
      ‖signedProfile s b 0‖ := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [← norm_waveProfile_zero hb, signedProfile]
    split_ifs <;> simp
  obtain ⟨h1, h2⟩ := tendsto_log_norm_value_fiveTwo hK
    (ε := fun b => StateIntegral.phiHalfWidth b / 2) (by
      filter_upwards [self_mem_nhdsWithin] with b hb
      have := StateIntegral.phiHalfWidth_pos hb
      exact ⟨by positivity, by simp only [StateIntegral.phiHalfWidth] at this ⊢; linarith⟩)
  refine ⟨?_, h2.congr' (hn.mono fun b h => by rw [h])⟩
  filter_upwards [h1, hn] with b h h' h0
  rw [h0, norm_zero, norm_eq_zero] at h'
  exact h h'

end FurtherProofs.CassonInequality

end
