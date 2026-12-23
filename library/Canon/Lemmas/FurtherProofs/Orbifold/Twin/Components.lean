/-
Perturbations by twin traces over orbifolds with several components.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Functions
import Canon.Lemmas.FurtherProofs.Orbifold.Components.SmallIndex
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.IrreducibleParts
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.OpenPart
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Small

/-!
# Good perturbations over several components

Over a closed three-orbifold with several components a perturbation by twin traces is good if it is
good over each component.  So small good perturbations exist if the flat connections are irreducible
over a region in each component.

## Main result

* `FurtherProofs.Orbifold.TwinBundle.exists_isGood_of_components`
-/

open scoped Manifold NNReal
open TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.Orbifold.TwinBundle

open OrbifoldSpace RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [IsNearlyDouble (𝓡 3) X]
  [T2Space X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {R : Set X}

/-- Good perturbations over finitely many connected parts. -/
private theorem exists_isGood_of_parts (hU : IsFull U) (hR : IsOpen R) {κ : Type*} [Fintype κ]
    {P : κ → Opens X} (hP : ∀ k, IsClosed (P k : Set X)) (hPc : ∀ k, IsConnected (P k : Set X))
    (hu : ∀ x, ∃! k, x ∈ P k) (hR' : ∀ k, IsPreconnected (R ∩ P k))
    (hR0 : ∀ k, (R ∩ P k).Nonempty) {ι : Type*} [Finite ι] {Y : ι → TwinBundle T e R}
    (hirr : ∀ i a, (0 : SliceTerm (Y i).bundle).IsCritical a → (Y i).bundle.IsIrreducibleOver R a)
    {ε : ℝ} (hε : 0 < ε) (N : TwinData {y : U | y.1.1 ∈ R} → ℝ) {C : ℝ≥0}
    (hC : ∀ F : QuaternionBundle T, F.cylinder.imaginaryForms.IsEmbedded C) (m : ℤ) :
    ∃ π : List (ℝ × TwinData {y : U | y.1.1 ∈ R}), (π.map fun t => |t.1| * N t.2).sum ≤ ε ∧
      ∀ i (S : SliceTerm (Y i).bundle), (Y i).IsTerm π S → S.IsRegular ∧
        (∀ a, S.IsCritical a → (Y i).bundle.IsIrreducibleOver R a) ∧
          ∀ A ∈ S.smallInstantons (hC _) m, S.IsRegularWith ∅ A := by
  classical
  have (k : κ) : Nonempty (P k) := (hPc k).nonempty.to_subtype
  have (k : κ) : CompactSpace (P k) := isCompact_iff_compactSpace.1 (hP k).isCompact
  have (k : κ) : ConnectedSpace (P k) := isConnected_iff_connectedSpace.1 (hPc k)
  have (k : κ) : IsNearlyDouble (𝓡 3) (P k) := .onPart (P k)
  have hO (k : κ) : Nonempty (partOver U (P k)) :=
    let ⟨_, y, _⟩ := (hU.partOver (O := P k)).dense.nonempty; ⟨y⟩
  have hv (k : κ) : IsPreconnected (Subtype.val ⁻¹' R : Set (P k)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    exact ((Subtype.image_preimage_coe _ R).trans (Set.inter_comm _ _)).symm ▸ hR' k
  choose D hD using fun k => (T.onPart (P k)).exists_isSobolevPiece_cylinder
  choose π hπ h1 using fun k => exists_isGood_of_irreducible (hU.partOver (O := P k))
    (hR.preimage continuous_subtype_val) (hv k) ((hR0 k).elim fun y hy => ⟨⟨y, hy.2⟩, hy.1⟩)
    (fun i => (Y i).onPart (P k) (hO k)) (ε := ε / (Fintype.card κ + 1)) (by positivity)
    (fun t => N t.ofPart) (fun F => MetricBundle.isEmbedded _ (hD k)) (max m 0)
  set L := (Finset.univ.toList.map fun k => (π k).map fun t => (t.1, t.2.ofPart)).flatten
  have h2 (f : ℝ × TwinData {y : U | y.1.1 ∈ R} → ℝ) :
      (L.map f).sum = ∑ k, (((π k).map fun t => (t.1, t.2.ofPart)).map f).sum := by
    simp [L, List.map_flatten, List.sum_flatten, Function.comp_def]
  refine ⟨L, ?_, fun i S hS => ?_⟩
  · rw [h2]
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => (congrArg List.sum List.map_map).trans_le
      (hπ k)).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  -- the restrictions to the parts
  let j (k : κ) := (P k).openPartialHomeomorphSubtypeCoe inferInstance
  have hj (k : κ) : (Y i).bundle.toMetricBundle.IsClopenPart
      ((Y i).onPart (P k) (hO k)).bundle.toMetricBundle (j k) :=
    (Y i).bundle.toMetricBundle.isClopenPart_onPart (hP k) inferInstance
  have hT : MetricFrame.AreParts (fun k => T.onPart (P k)) T j :=
    ⟨fun k => (hj k).isIdentification.toIsIdentification, fun k => (hj k).source_eq, fun x => by
      simpa [j] using hu x⟩
  choose S' hS' using fun k => ((Y i).onPart (P k) (hO k)).exists_isTerm (π k)
  have hr : SliceTerm.AreRestrictions S' S j :=
    SliceTerm.areRestrictions_of_function hT (fun k => (hj k).isIdentification) fun a ha => by
      rw [hS.function_eq ha, eval, h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hS' k).function_eq ((hj k).isConnection_comp ha)]
      exact ((Y i).eval_onPart (hO k) (π k) a).symm
  by_cases hb : ∀ k, ∃ b, (0 : SliceTerm ((Y i).onPart (P k) (hO k)).bundle).IsCritical b
  · choose b hb using hb
    have hr0 : SliceTerm.AreRestrictions (fun k => (0 : SliceTerm ((Y i).onPart (P k)
        (hO k)).bundle)) (0 : SliceTerm (Y i).bundle) j :=
      ⟨hT, fun k => (hj k).isIdentification, fun _ _ _ => rfl⟩
    have h3 (k : κ) := (h1 k i (S' k) (hS' k)).2 fun c hc => by
      obtain ⟨a, ha, hac⟩ := hr0.exists_isCritical (b := Function.update b k c) fun l => by
        rcases eq_or_ne l k with rfl | hl
        · simpa using hc
        · simpa [hl] using hb l
      have h3 := (hirr i a ha).comp (hj k)
      rwa [hac, Function.update_self] at h3
    exact ⟨hr.isRegular fun k => (h3 k).1, fun a ha =>
      QuaternionBundle.isIrreducibleOver_of_parts hj (fun x => (hu x).exists.imp fun k hk =>
        ⟨⟨x, hk⟩, rfl⟩) fun k => (h3 k).2.1 _ (hr.isCritical_comp ha),
      fun A hA => hr.isRegularWith_empty_of_smallInstantons (fun k => (h3 k).1)
        (fun k => (h3 k).2.2) hA⟩
  · -- over some part there are no flat connections, so there are no critical ones
    obtain ⟨k, hk⟩ := not_forall.1 hb
    have h3 (a) : ¬(S' k).IsCritical a := fun ha => hk ((h1 k i (S' k) (hS' k)).1 a ha)
    refine ⟨fun a ha => (h3 _ (hr.isCritical_comp ha)).elim,
      fun a ha => (h3 _ (hr.isCritical_comp ha)).elim, fun A hA => ?_⟩
    obtain ⟨a, _, _, ha, -⟩ := (hr.isInstanton_comp (k := k) hA.1).exists_isTrajectory
      finrank_euclideanSpace_fin fun a ha => (h3 a ha).elim
    exact (h3 a (ha.exists_orderSize_left_le finrank_euclideanSpace_fin).1).elim

/-- **Good perturbations over several components**: on finitely many bundles at once the critical
connections are non-degenerate and the instantons of small index are regular.  The weights are
small, by any measure `N` of the data. -/
theorem exists_isGood_of_components (hU : IsFull U) (hR : IsOpen R)
    (hR' : ∀ x, IsPreconnected (R ∩ connectedComponent x))
    (hR0 : ∀ x, (R ∩ connectedComponent x).Nonempty) {ι : Type*} [Finite ι]
    {Y : ι → TwinBundle T e R}
    (hirr : ∀ i a, (0 : SliceTerm (Y i).bundle).IsCritical a → (Y i).bundle.IsIrreducibleOver R a)
    {ε : ℝ} (hε : 0 < ε) (N : TwinData {y : U | y.1.1 ∈ R} → ℝ) {C : ℝ≥0}
    (hC : ∀ F : QuaternionBundle T, F.cylinder.imaginaryForms.IsEmbedded C) (k : ℤ) :
    ∃ π : List (ℝ × TwinData {y : U | y.1.1 ∈ R}), (π.map fun t => |t.1| * N t.2).sum ≤ ε ∧
      ∀ i (S : SliceTerm (Y i).bundle), (Y i).IsTerm π S → S.IsRegular ∧
        (∀ a, S.IsCritical a → (Y i).bundle.IsIrreducibleOver R a) ∧
          ∀ A ∈ S.smallInstantons (hC _) k, S.IsRegularWith ∅ A := by
  have := locallyConnectedSpace_quotient (𝓡 3) X
  have : DiscreteTopology (ConnectedComponents X) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have := finite_of_compact_of_discrete (X := ConnectedComponents X)
  have := Fintype.ofFinite (ConnectedComponents X)
  let P (c : ConnectedComponents X) : Opens X :=
    ⟨connectedComponent c.out, isOpen_connectedComponent⟩
  refine exists_isGood_of_parts hU hR (P := P) (fun _ => isClosed_connectedComponent)
    (fun _ => isConnected_connectedComponent) (fun x => ⟨x, ?_, fun c hc => ?_⟩) (fun _ => hR' _)
    (fun _ => hR0 _) hirr hε N hC k
  · exact ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _).symm
  · exact (Quotient.out_eq c).symm.trans (ConnectedComponents.coe_eq_coe'.2 hc).symm

end FurtherProofs.Orbifold.TwinBundle
