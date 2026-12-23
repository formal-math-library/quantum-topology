/-
No solutions near the vertices of the projective plane, with long necks, over a quotient.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.NeckSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Lowest

/-!
# Long necks near a vertex, over a quotient

Let the double cover of a four-orbifold be a cylinder and the projective plane, joined along a
circle of latitude near a vertex of the plane.  Then the orbifold has no solutions with little
energy, also if the metric and the term are changed on a compact set `K` off the line opposite to
the vertex.  On a part `B` of `K` the metric may be that of a neck of any length, if the solution
has nearly no negative charge there.

## Main result

* `FurtherProofs.Orbifold.OrbifoldSpace.IsInvolution.exists_eventually_not_energy_le`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {s : Finset (Move I M)} {m : Move I M} {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)]
  {W₁ : F.onCover.Cobordism (fun _ : Fin 1 => N.onCover) fun _ : Fin 1 => N.onCover}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
/-- The set over a compact set is compact. -/
theorem OrbifoldSpace.IsInvolution.isCompact_preimage (hs : IsInvolution s m) {K : Set M}
    (hK : IsCompact K) : IsCompact (proj ⁻¹' K : Set (Cover I M)) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace (Cover I M) := ChartedSpace.locallyCompactSpace H _
  have hc : Continuous (move m : Cover I M → Cover I M) :=
    continuousOn_univ.1 (hs.source_eq ▸ (move m).continuousOn)
  choose C hC hC' using fun y : Cover I M => exists_compact_mem_nhds y
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => proj '' C (lift x)) fun x _ => by
    have h1 := (isOpenQuotientMap_proj I M).isOpenMap.image_mem_nhds (hC' (lift x))
    rwa [proj_lift] at h1
  refine (t.isCompact_biUnion fun x _ => (hC (lift x)).union
    ((hC (lift x)).image hc)).of_isClosed_subset (hK.isClosed.preimage continuous_proj)
      fun y hy => ?_
  obtain ⟨x, hx, z, hz, hzy⟩ := mem_iUnion₂.1 (ht hy)
  refine mem_iUnion₂.2 ⟨x, hx, ?_⟩
  rcases hs.eq_or_eq_move hzy with rfl | rfl
  · exact .inl hz
  · exact .inr (mem_image_of_mem _ hz)

/-- **Near a vertex there are no solutions with little energy** over a quotient by an involution,
also for metrics with long necks. -/
theorem OrbifoldSpace.IsInvolution.exists_eventually_not_energy_le
    [ConnectedSpace (Cover (𝓡 3) N.Slice)] (hs : IsInvolution s m)
    (D : InstantonKnot.LatitudeSum W₁) (hE : finrank ℝ E = 4) (hN : N.onCover.term.IsRegular)
    (hM : ∀ U : Set (Cover I M), IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W₁.time x)
    (hT : ∀ B, N.onCover.term.IsCritical B →
      N.onCover.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B) {j : Fin 3}
    (hj : j ≠ 2) {K L : Set M} (hK : IsCompact K) (hKj : Disjoint (proj ⁻¹' K) (D.line j))
    (hL : D.HasDiscsOff (D.line j ∪ proj ⁻¹' L)) (b : ℝ) :
    ∃ δ > 0, ∀ᶠ σ in comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)), ∀ r > 0, ∀ c ∈ Icc (0 : ℝ) 1,
      ∀ (G : T.Stretch) (B : Set M), MeasurableSet B → B ⊆ K ∩ L →
        (∀ y, proj y ∉ K → G.toFun (proj y) = (D.metric σ).toFun y) →
        (∀ x, proj x ∈ K \ B → G.cover.distortion x ≤ b) →
        ∀ A, F.IsConnection A → ∀ q : M → FormSpace,
          (∀ y, proj y ∉ K → q (proj y) = D.partialTerm r σ c (A ∘ proj) y) →
          (∀ x (m : Fin 3), (F.stretch G).selfDualCurvature (G.components A) m x +
            q x m.succ = 0) →
          -δ ≤ ∫ x in B, F.chargeDensity A x ∂T.volume →
          ∫ x in K \ B, ∑ m : Fin 3, ‖q x m.succ‖ ^ 2 ∂(T.stretch G).volume ≤ δ →
            ¬∀ᶠ R in atTop, W₁.energy (A ∘ proj) R ≤ Real.pi ^ 2 / 2 := by
  have : ConnectedSpace N.onCover.Slice := ‹ConnectedSpace (Cover (𝓡 3) N.Slice)›
  have : Nonempty M :=
    ⟨proj ((W₁.endAt (.inl 0)).map (0, (Classical.arbitrary N.onCover.Slice : N.onCover.Slice)))⟩
  -- integrals over the manifold
  have key {T₁ : MetricFrame I M 4} {g : M → ℝ} (hg : Continuous g) {S : Set M}
      (hS : MeasurableSet S) :
      ∫ y in proj ⁻¹' S, g (proj y) ∂T₁.cover.volume = 2 * ∫ x in S, g x ∂T₁.volume := by
    have h1 := T₁.setIntegral_comp_proj hs.isUniformized (g := S.indicator g)
      (hg.aestronglyMeasurable.indicator hS)
    rw [setIntegral_univ, image_univ, (isOpenQuotientMap_proj I M).surjective.range_eq,
      setIntegral_univ, smul_eq_mul, hs.card_eq_two, Nat.cast_ofNat, integral_indicator hS] at h1
    rw [← h1, ← integral_indicator (continuous_proj.measurable hS)]
    rfl
  obtain ⟨δ, hδ, h⟩ := D.exists_eventually_not_energy_le hE hN rfl hM hT hj
    (hs.isCompact_preimage hK) hKj hL b
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [h] with σ h1 r hr c hc G B hB hBK hG hGb A hA q hq hsol hB1 hQ
  refine h1 r hr c hc G.cover (proj ⁻¹' B) (continuous_proj.measurable hB) (preimage_mono hBK)
    (fun y hy => hG y hy) (fun y hy => hGb y hy) (A ∘ proj)
    (QuaternionBundle.isConnection_comp_proj_iff.2 hA) (q ∘ proj) (fun y hy => hq y hy)
    (fun y i => ?_) ?_ ?_
  · exact (congrArg (· + _) (QuaternionBundle.selfDualCurvature_proj (F := F.stretch G)
      (((F.isSmooth_components G).2 hA.1).isDiffAt (proj y)) i)).trans (hsol (proj y) i)
  · have h2 := key (T₁ := T) (QuaternionBundle.continuous_chargeDensity hA) hB
    simp only [← QuaternionBundle.chargeDensity_proj (hA.1.isDiffAt _)] at h2
    linarith
  · have h2 (x : M) : ∑ i : Fin 3, ‖q x i.succ‖ ^ 2 =
        ∑ i, ‖(F.stretch G).selfDualCurvature (G.components A) i x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_neg_of_add_eq_zero_right (hsol x i), norm_neg]
    simp only [h2] at hQ
    have h3 := key (T₁ := T.stretch G) (g := fun x =>
      ∑ i, ‖(F.stretch G).selfDualCurvature (G.components A) i x‖ ^ 2) ?_
        ((hK.measurableSet).diff hB)
    · refine le_trans (le_of_eq ?_) (h3.trans_le (show _ ≤ δ by linarith))
      exact integral_congr_ae (.of_forall fun y => h2 (proj y))
    · have h4 := (F.isConnection_components G).2 hA
      refine ((QuaternionBundle.continuous_energyDensity h4).sub
        ((QuaternionBundle.continuous_chargeDensity h4).const_mul 2)).congr fun x => ?_
      exact sub_eq_iff_eq_add.2 (QuaternionBundle.energyDensity_eq ..)

end FurtherProofs.Orbifold
