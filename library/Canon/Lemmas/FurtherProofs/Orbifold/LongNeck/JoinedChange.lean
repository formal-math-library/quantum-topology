/-
Changes of bundles over joined four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TurnedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.JoinedParts

/-!
# Changes of joined bundles

Let a four-orbifold with a bundle consist of two parts.  If the bundle is changed off a closed set
which contains the necks, then the new bundle consists of two bundles over the parts, which are the
old ones near the closed set.

## Main result

* `FurtherProofs.Orbifold.IsJoin.exists_isRelative`
-/

open scoped Manifold Quaternion Topology
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M L R : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [TopologicalSpace L] [OrbifoldSpace I L]
  [T2Space L] [TopologicalSpace R] [OrbifoldSpace I R] [T2Space R] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {η κ κ' : Type*} {B : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {T T' : MetricFrame I M 4} {T₁ : MetricFrame I L 4}
  {T₂ : MetricFrame I R 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {W₁ : F₁.Ends (Sum.elim B N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim B N') (Sum.elim (fun _ => -1) ε')} {a : OpenPartialHomeomorph L M}
  {a' : OpenPartialHomeomorph R M} {c : ∀ k, OpenPartialHomeomorph (ℝ × (B k).Slice) M}
  {D : Set M}

omit [T2Space M] in
/-- **Changes of a bundle** off a closed set are changes of the bundle over a part. -/
private theorem exists_isRelative_part (h : F₁.AgreesAlong F.toMetricBundle a)
    (ha : a.source = univ) (hD : IsClosed D) (hF : F'.IsRelative F D)
    (hc : ∀ K, IsCompact K → Disjoint K D → IsCompact (a ⁻¹' K)) :
    ∃ (T₁' : MetricFrame I L 4) (F₁' : QuaternionBundle T₁'),
      F₁'.IsRelative F₁ (a ⁻¹' D) ∧ F₁'.AgreesAlong F'.toMetricBundle a := by
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  obtain ⟨K, hK, hKc, hKD, hFF⟩ := hF.exists_isIdentification
  have hac : Continuous a := continuousOn_univ.1 (ha ▸ a.continuousOn)
  have has (x : L) : x ∈ a.source := ha ▸ mem_univ x
  -- the bundle is carried to the part
  have hp : T'.IsPositive T₁ a.symm := by
    simpa using hF.isIdentification_frame.isPositive.trans h.isPositive.symm
  obtain ⟨T₃, F₃, hT₃, hF₃⟩ := F'.exists_carried hp ha
  obtain ⟨K', hK', hKK', hK'D⟩ := exists_compact_between hKc hD.isOpen_compl
    fun x hx => disjoint_left.1 hKD hx
  have hO : IsOpen (a ⁻¹' K)ᶜ := (hK.preimage hac).isOpen_compl
  have h1 : F₁.AgreesAlong F₃.toMetricBundle (.ofSet _ hO) :=
    (h.trans (hFF.symm.agreesAlong.trans hF₃)).of_eqOn
      (fun x hx => ⟨has x, hx, a.map_source (has x)⟩) fun x _ => (a.left_inv (has x)).symm
  have hT₁ : T₁.IsIdentification T₃ (.ofSet _ hO) :=
    (hT₃.symm.restrOpen hO).of_eqOnSource ⟨(univ_inter _).symm, fun _ _ => rfl⟩
  -- near the closed set it becomes the given one
  obtain ⟨T₂, F₂, s, hs, ⟨hT₂, hF₂⟩, hCs, h2⟩ :=
    QuaternionBundle.exists_isIdentification_of_isIsometry hT₁.isIsometry h1.isCovered
      (C := (a ⁻¹' interior K')ᶜ) (isOpen_interior.preimage hac).isClosed_compl
        (compl_subset_compl.2 (preimage_mono hKK'))
  have hA : IsOpen ((a ⁻¹' K)ᶜ ∩ s) := hO.inter hs
  replace hCs : (a ⁻¹' interior K')ᶜ ⊆ (a ⁻¹' K)ᶜ ∩ s := hCs
  replace h2 : F₁.toMetricBundle.IsIdentification F₂.toMetricBundle (.ofSet _ hA) :=
    h2.of_eqOnSource ⟨rfl, fun _ _ => rfl⟩
  -- the frames are kept
  have h3 : T₁.IsIsometry T₂ (.refl L) := by
    simpa using hT₃.symm.isIsometry.trans (MetricFrame.IsIsometry.symm hT₂)
  obtain ⟨S, hS, hm, hid, hS1⟩ := h3.exists_regauge_of_agreesAt hA
    fun x _ hx => h2.toIsIdentification.agreesAt hx
  have h4 := F₂.isBundleMap_regauge hS hm (R := fun _ => .refl ℝ ℍ[ℝ])
    F₂.cover.measurable_turn fun _ _ _ => rfl
  set F₁' := F₂.regauge hS hm (fun _ => .refl ℝ ℍ[ℝ]) F₂.cover.measurable_turn fun _ _ _ => rfl
  have h5 : F₁'.AgreesAlong F'.toMetricBundle a := by
    have h5 : F₁'.AgreesAlong F₂.toMetricBundle (.refl L) :=
      ⟨by simpa using hid.symm.isPositive.trans h3.isPositive, h4.isCovered⟩
    simpa using (h5.trans ⟨hT₂.isPositive, hF₂.symm⟩).trans hF₃.symm
  refine ⟨_, F₁', ⟨hid.symm, ⟨_, hA.isClosed_compl, ?_, ?_, ?_⟩, fun x => ?_⟩, h5⟩
  · refine (hc K' hK' (disjoint_left.2 fun x hx => hK'D hx)).of_isClosed_subset hA.isClosed_compl
      fun x hx => interior_subset (s := K') (not_not.1 fun h => hx (hCs h))
  · exact disjoint_left.2 fun x hx hxD => hx (hCs fun h => hK'D (interior_subset h) hxD)
  · exact (((h4.restrOpen hA).isIdentification fun x hx => ⟨rfl, hS1 x hx.2, rfl⟩).trans
      h2.symm).of_eqOnSource ⟨by simp, fun _ _ => rfl⟩
  · obtain ⟨O, hO, U, b, hx, hb⟩ := hF.exists_isBundleMap (a x)
    have hO' : IsOpen (a ⁻¹' O) := hO.preimage hac
    have h6 := h5.isCovered.trans (hb.isCovered.trans h.symm.isCovered)
    have h7 : F₁'.toMetricBundle.IsCovered F₁.toMetricBundle (.ofSet _ hO') fun x => U (a x) := by
      refine .of_forall fun y hy => ⟨_, .rfl, _, ?_, ?_, h6⟩
      · exact ⟨has y, hy, a.map_source (has y)⟩
      · exact .of_forall fun z => a.left_inv (has z)
    obtain ⟨V, b', h8, -⟩ := ((hid.symm.restrOpen hO').of_eqOnSource (i := .ofSet _ hO')
      ⟨(univ_inter _).symm, fun _ _ => rfl⟩).exists_isBundleMap (fun x => hb.map_mul (a x)) h7
    exact ⟨_, hO', V, b', hx, h8⟩

/-- **Changes of a joined bundle** off a closed set are changes of its parts. -/
theorem IsJoin.exists_isRelative (h : IsJoin F W₁ W₂ a a' c) (hD : IsClosed D)
    (hc : ∀ k, (c k).target ⊆ D) (hF : F'.IsRelative F D) (h₁ : ∀ x, 0 < W₁.time x → x ∈ a ⁻¹' D)
    (h₂ : ∀ x, 0 < W₂.time x → x ∈ a' ⁻¹' D) :
    ∃ (T₁' : MetricFrame I L 4) (F₁' : QuaternionBundle T₁') (hF₁ : F₁'.IsRelative F₁ (a ⁻¹' D))
      (T₂' : MetricFrame I R 4) (F₂' : QuaternionBundle T₂')
      (hF₂ : F₂'.IsRelative F₂ (a' ⁻¹' D)),
        IsJoin F' (hF₁.ends W₁ h₁) (hF₂.ends W₂ h₂) a a' c := by
  have hK {K : Set M} (hK : Disjoint K D) : K ⊆ a.target ∪ a'.target := fun x hx => by
    by_contra hx'
    obtain ⟨k, y, rfl⟩ := mem_iUnion.1 (h.compl_eq.le hx')
    exact disjoint_left.1 hK hx (hc k ((c k).map_source (h.mem_source_neck k y)))
  obtain ⟨T₁', F₁', hF₁, h3⟩ := exists_isRelative_part h.agreesAlong_left h.source_left hD hF
    fun K hKc hKD => isCompact_preimage_of_disjoint hKc a'.open_target (hK hKD) h.disjoint
      h.source_left
  obtain ⟨T₂', F₂', hF₂, h4⟩ := exists_isRelative_part h.agreesAlong_right h.source_right hD hF
    fun K hKc hKD => isCompact_preimage_of_disjoint hKc a.open_target (union_comm _ _ ▸ hK hKD)
      h.disjoint.symm h.source_right
  obtain ⟨K, hKc, -, hKD, h5⟩ := hF.exists_isIdentification
  exact ⟨T₁', F₁', hF₁, T₂', F₂', hF₂, { h with
    agreesAlong_left := h3
    agreesAlong_right := h4
    agreesAlong_neck := fun k => ((h.agreesAlong_neck k).trans h5.symm.agreesAlong).of_eqOn
      (fun x hx => ⟨hx, fun hxK => disjoint_left.1 hKD hxK (hc k ((c k).map_source hx))⟩)
        fun _ _ => rfl }⟩

end FurtherProofs.Orbifold
