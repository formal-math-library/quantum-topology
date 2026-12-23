/-
Regularity and index of a triple on the product cylinder by the path in a temporal frame.
-/
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Conjugation

/-!
# Triples on the product cylinder and paths of connections

Without perturbation a temporal frame that tends to limits at both ends turns the linearised
equation of a triple on the product cylinder into that along the path of the connection in the
frame.  So the triple is regular exactly when the path is, and has the same index.

## Main results

* `GaugeAnalysis.WebTemporalGauge.isRegular_iff_gaugePath`: regularity.
* `GaugeAnalysis.WebTemporalGauge.hasIndex_iff_gaugePath`: the index.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)

noncomputable section

namespace GaugeAnalysis.WebTemporalGauge

open WebProductCylinder SmoothDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {P : BifoldBundle A}
  {K : FrameZeroForm (atlas A)} {ε : Bool → FrameZeroForm A}

/-- A frame with smooth limits is bounded at both ends. -/
theorem isBoundedAtEnds_of_hasEndLimit
    (hK : ∀ q, ContDiffOn ℝ ∞ (K q) ((atlas A).domain q)) (hε : ∀ e, HasEndLimit e K (ε e))
    (hεs : ∀ e i, ContDiffOn ℝ ∞ (ε e i) (A.domain i)) : IsBoundedAtEnds K := fun e i => by
  obtain ⟨δ, hδ, h⟩ := hε e
  have hO := isOpen_window (some e)
  have hT := farTimes_subset e
  have hR := A.isOpen_domain i
  have hs : SmoothDecays (window (some e)) (farTimes e) (A.domain i) 0 fun p => ε e i p.2 :=
    ⟨hO, hT, hR, (hεs e i).comp contDiff_snd.contDiffOn fun p hp => hp.2,
      DecaysOver.of_space hR (hεs e i)⟩
  have := SmoothDecays.add ⟨hO, hT, hR, (contDiffOn_end (hK (some e, i))).sub hs.2.2.2.1,
    (h i).mono hδ.le subset_rfl⟩ hs
  simpa only [sub_add_cancel] using this

/-- Forms on the product and paths, in a temporal frame with limits. -/
def gaugeIso (hA : A.IsOriented) {Q : BifoldBundle (atlas A)} {C : FrameOneForm (atlas A)}
    (hC : Q.IsConnection C) (hK : IsTemporalFrame P Q C K) (hb : IsBoundedAtEnds K)
    (L : SpinLift P (U \ (S ∪ w))) :
    RelationIso (variations g Q) (obstructions g Q) (SolvesUnperturbed g C) (cylinderSections P)
      (cylinderSections P) fun u y => AgreeOnCharts
        (linearizedOperator g (noPerturbation A U w) L (gaugePath K C) u) y :=
  (conjIso (isBundleIso_star hK.isBundleIso)
    (Marking.carries_carriedForm (isBundleIso_star hK.isBundleIso)) hb.star).trans
      (pathIso hA (C := gaugeForm K C) (fun q z hz => ⟨hK.gaugeForm_zero hC q z,
        connection_window (hK.isConnection_gaugeForm hC) hz⟩) L)

section Frame

variable (hA : A.IsOriented) {hD : ∀ i, Convex ℝ (A.domain i)}
  {T : (cobordism hA hD g (noPerturbation A U w)).Triple}
  (hK : IsTemporalFrame P T.1.bundle T.1.form K) (hε : ∀ e, HasEndLimit e K (ε e))
  (hεs : ∀ e i, ContDiffOn ℝ ∞ (ε e i) (A.domain i)) (L : SpinLift P (U \ (S ∪ w)))
include hK hε hεs

/-- **Regularity:** a triple is regular exactly when its path in a temporal frame is. -/
theorem isRegular_iff_gaugePath :
    (cobordism hA hD g (noPerturbation A U w)).IsRegular T ↔
      IsRegular g (noPerturbation A U w) L (gaugePath K T.1.form) :=
  (isRegular_nil_iff hA).trans (gaugeIso hA T.1.isConnection hK
    (isBoundedAtEnds_of_hasEndLimit hK.isBundleIso.1 hε hεs) L).onto_iff

/-- **The index:** a triple with limits has the index of its path in a temporal frame. -/
theorem hasIndex_iff_gaugePath {d : ℤ} :
    (cobordism hA hD g (noPerturbation A U w)).HasIndex T d ↔
      (cobordism hA hD g (noPerturbation A U w)).HasLimits T ∧
        HasIndex g (noPerturbation A U w) L (gaugePath K T.1.form) d :=
  (hasIndex_nil_iff hA).trans (and_congr_right fun _ => (gaugeIso hA T.1.isConnection hK
    (isBoundedAtEnds_of_hasEndLimit hK.isBundleIso.1 hε hεs) L).hasRelationIndex_iff.trans
      hasIndex_path_iff.symm)

end Frame

end GaugeAnalysis.WebTemporalGauge

end
