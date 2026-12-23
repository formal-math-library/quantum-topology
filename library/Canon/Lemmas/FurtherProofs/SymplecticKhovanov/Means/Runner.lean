/-
A disc that runs along the strip, with a condition that tells its time.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Append
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Blocks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Clock
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.FreeSign

/-!
# A disc with a clock

A disc that is cut out up to translation by conditions has a further condition that tells its time.

## Main results

* `SeidelSmith.MeanCondition.exists_forall_isDefinedAt`: conditions at maps close to a disc on a
  part of the strip.
* `SeidelSmith.HasFreeSign.exists_isClock`: the further condition.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.GLUB (stripCurve apply_stripPointIn)

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {E : Type*} [MetricSpace E] {e : X → E} {v : C(closedBall (0 : ℂ) 1, X)}

/-- Conditions that are defined at a disc are defined at the maps that are close to it on a part of
the strip. -/
theorem MeanCondition.exists_forall_isDefinedAt (he : Topology.IsEmbedding e)
    {h : MeanCondition d X k} (hv : h.IsDefinedAt (stripForm v)) :
    ∃ ε > 0, ∃ R : ℝ, ∀ w : C(closedBall (0 : ℂ) 1, X),
      (∀ s t, |t| ≤ R → dist (stripCurve e w s t) (stripCurve e v s t) ≤ ε) →
        h.IsDefinedAt (stripForm w) := by
  let : MetricSpace X := he.comapMetricSpace e
  have hK : IsCompact ((fun q => (q, stripForm v q)) '' h.support) :=
    h.isCompact_support.image_of_continuousOn
      (continuousOn_id.prodMk ((StripDisc.continuousOn_stripForm v).mono h.support_subset_strip))
  obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open h.isOpen_source (by
    rintro _ ⟨q, hq, rfl⟩
    exact hv q hq)
  obtain ⟨R, hR⟩ := h.isCompact_support.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨ε, hε, R, fun w hw q hq => hsub (mem_cthickening_of_dist_le _ _ _ _ ⟨q, hq, rfl⟩ ?_)⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  have h1 := hw ⟨q.1, (h.support_subset_strip hq).1⟩ q.2
    ((Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans (mem_closedBall_zero_iff.1 (hR hq)))
  rw [stripCurve, stripCurve, apply_stripPointIn, apply_stripPointIn] at h1
  exact h1

/-- The number of coordinates of conditions whose derivative is not zero. -/
theorem MeanCondition.card_le_of_slope_ne_zero {h : MeanCondition d X k} {u : ℝ × ℝ → X}
    (hu : h.IsDefinedAt u) {w : ℝ × ℝ → Fin d → ℂ} (hw : h.slope u w ≠ 0) :
    0 < h.card ∧ h.card ≤ 2 * d := by
  obtain ⟨q, hq, hne⟩ : ∃ q ∈ h.support, h.form q (u q) (w q) ≠ 0 := by
    by_contra! h0
    exact hw (integral_eq_zero_of_ae (h.ae_mem_support.mono fun q hq => by simp [h0 q hq]))
  refine ⟨Nat.pos_of_ne_zero fun h0 => hne (funext fun i => (h0 ▸ i).elim0), ?_⟩
  have h1 := LinearMap.finrank_le_finrank_of_surjective (f := (h.form q (u q)).toLinearMap)
    (h.surjective_mfderiv _ (hu q hq))
  rwa [Module.finrank_fin_fun, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Complex.finrank_real_complex, smul_eq_mul, mul_comm] at h1

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The clock.**  A disc that is not constant is cut out up to translation by conditions that do
not change along its translates.  Some further condition tells its time, and together with it the
conditions keep their sign. -/
theorem HasFreeSign.exists_isClock (he : Topology.IsEmbedding e) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) {n : ℕ}
    (hreg : IsRegularOfIndex p Tα Tβ J (x : X) y v n) (hne : ∃ z z', v z ≠ v z')
    {h : MeanCondition d X k} {ε : ℤ} (hε : ε ≠ 0) (hs : HasFreeSign o J φ v h ε) :
    ∃ (g : MeanCondition d X 1) (A : MeanCondition d X (k + 1)),
      IsClock e v (fun w => g.value (stripForm w) 0) ∧ g.IsDefinedAt (stripForm v) ∧
      A.IsDefinedAt (stripForm v) ∧
      (∀ w : C(closedBall (0 : ℂ) 1, X), h.IsDefinedAt (stripForm w) →
        g.IsDefinedAt (stripForm w) →
          A.value (stripForm w) = Fin.append (h.value (stripForm w)) (g.value (stripForm w))) ∧
      HasFieldSign o J φ v (A.slope (stripForm v)) ε := by
  have : T2Space X := he.t2Space
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 y.2 φ
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p x.2 y.2 hv.2.1 hv.2.2.2
  obtain ⟨hh, -, g', hg', -, hs'⟩ := id hs
  obtain ⟨N, hN, hNd, hNk⟩ : ∃ N, 0 < N ∧ (0 < d → N ≤ 2 * d) ∧ (0 < k → h.card = N) := by
    obtain rfl | hk := k.eq_zero_or_pos
    · exact ⟨1, one_pos, fun hd => by omega, fun h => absurd h (lt_irrefl 0)⟩
    · obtain ⟨ζ, hζ⟩ := (hs'.bijective hT hJ hS hc hv hξ hε).2 (Pi.single (Fin.castAdd 1 ⟨0, hk⟩) 1)
      have h1 := MeanCondition.card_le_of_slope_ne_zero hh
        (w := fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep ζ.1 q)) fun h0 => by
          have h2 := (congrFun hζ (Fin.castAdd 1 ⟨0, hk⟩)).trans (Pi.single_eq_same _ _)
          exact one_ne_zero (h2.symm.trans ((Fin.append_left _ _ _).trans (congrFun h0 _)))
      exact ⟨h.card, h1.1, fun _ => h1.2, fun _ => rfl⟩
  obtain ⟨g, hgN, hd, hg, hclock, c, hc0, hgc⟩ := MeanCondition.exists_isClock he
    (.of_isHolomorphicDisk hJ.1 hv.2.1 hv.2.2.2) (IsOpenStripSolution.exists_ne_of_nonconstant (by
      by_contra! h0
      obtain ⟨z, z', hz⟩ := hne
      exact hz ((h0 z).trans (h0 z').symm))) h.isCompact_support hN hNd
  obtain ⟨A, hA⟩ : ∃ A : MeanCondition d X (k + 1), ∀ w : C(closedBall (0 : ℂ) 1, X),
      h.IsDefinedAt (stripForm w) → g.IsDefinedAt (stripForm w) → A.IsDefinedAt (stripForm w) ∧
        A.value (stripForm w) = Fin.append (h.value (stripForm w)) (g.value (stripForm w)) := by
    obtain rfl | hk := k.eq_zero_or_pos
    · refine ⟨g, fun w _ hw => ⟨hw, funext fun i => ?_⟩⟩
      refine Fin.addCases (fun i => i.elim0) (fun i => ?_) i
      rw [Fin.append_right]
      exact congrArg _ (Subsingleton.elim (α := Fin 1) _ _)
    · obtain ⟨A, -, -, hA⟩ := MeanCondition.exists_append ((hNk hk).trans hgN.symm) hd
      exact ⟨A, hA⟩
  refine ⟨g, A, hclock, hg, (hA v hh hg).1, fun w h1 h2 => (hA w h1 h2).2, ?_⟩
  refine (hs.hasFieldSign hp hp' hα hβ hT hJ hF hv hε hg hc0 hgc).congr hT hJ hS hc hv hξ
    fun ζ hζ => MeanCondition.IsGermAt.slope_append hT hJ hS hc hv hξ hreg
      (G := fun w => A.value (stripForm w)) ⟨(hA v hh hg).1, .of_forall fun _ => rfl⟩ hh hg ?_ hζ
  filter_upwards [mem_nhdsWithin_of_mem_nhds (MeanCondition.eventually_isDefinedAt hh),
    mem_nhdsWithin_of_mem_nhds (MeanCondition.eventually_isDefinedAt hg)] with w h1 h2
  exact (hA w h1 h2).2

end SeidelSmith
