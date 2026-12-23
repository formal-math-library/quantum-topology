/-
Spaces which are the union of two orbifolds whose bundles have the same sections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prescribed

/-!
# Unions of orbifolds without regard to metrics

Let a space be covered by two open parts which are orbifolds with bundles, such that the bundles
have the same smooth sections on the overlap.  Then the space is an orbifold with such a bundle.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_agreesAlong_union`,
  `FurtherProofs.Orbifold.QuaternionBundle.exists_agreesAlong_of_nonempty`: the union.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter Function TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {n : ℕ}
  {X X' Z : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [TopologicalSpace X']
  [OrbifoldSpace I X'] [TopologicalSpace Z] {T : MetricFrame I X n} {T' : MetricFrame I X' n}

section Agree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {j : OpenPartialHomeomorph X' X}

theorem MetricBundle.IsIdentification.agreesAlong [FiniteDimensional ℝ V]
    (h : F'.IsIdentification F j) : F'.AgreesAlong F j :=
  ⟨h.toIsIdentification.isPositive, h.isCovered⟩

end Agree

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {a : OpenPartialHomeomorph X Z}
  {a' : OpenPartialHomeomorph X' Z}

/-- **The union** of two orbifolds with bundles which have the same sections on the overlap. -/
theorem QuaternionBundle.exists_agreesAlong_union [T2Space X] [T4Space Z] [Nonempty Z]
    (ha : ∀ x, x ∈ a.source) (ha' : ∀ x, x ∈ a'.source) (hZ : a.target ∪ a'.target = univ)
    (h : F'.AgreesAlong F.toMetricBundle (a'.trans a.symm)) :
    ∃ (_ : OrbifoldSpace I Z) (T₀ : MetricFrame I Z n) (F₀ : QuaternionBundle T₀),
      F.AgreesAlong F₀.toMetricBundle a ∧ F'.AgreesAlong F₀.toMetricBundle a' := by
  -- a smaller part of the second orbifold
  obtain ⟨x₀⟩ : Nonempty X' := .map a'.symm ‹_›
  obtain ⟨V, hV, hV1, hV2⟩ := normal_exists_closure_subset
    (a.open_target.isClosed_compl.union (isClosed_singleton (x := a' x₀))) a'.open_target
      (union_subset (fun z hz => (hZ.ge (mem_univ z)).resolve_left hz)
        (singleton_subset_iff.2 (a'.map_source (ha' x₀))))
  have ca : Continuous a := continuousOn_univ.1 (a.continuousOn.mono fun x _ => ha x)
  have ca' : Continuous a' := continuousOn_univ.1 (a'.continuousOn.mono fun x _ => ha' x)
  let O : Opens X' := ⟨a' ⁻¹' V, hV.preimage ca'⟩
  let i := O.openPartialHomeomorphSubtypeCoe ⟨⟨x₀, hV1 (.inr rfl)⟩⟩
  have hi := F'.isIdentification_onPart (O := O) (j := i) fun _ _ => rfl
  -- the first bundle is changed so that both are identified there
  obtain ⟨T₁, F₁, s, hs, -, -, ⟨hT₁, hF₁⟩, hC, -, h1, -⟩ := exists_isIdentification h.isPositive
    h.isCovered (isClosed_closure.preimage ca) fun x hx => ⟨ha x, hV2 hx⟩
  have h2 : (F'.onPart O).IsIdentification F₁.toMetricBundle ((i.trans a').trans a.symm) := by
    refine (hi.trans h1).of_eqOnSource ⟨?_, fun _ _ => rfl⟩
    ext x
    refine ⟨fun hx => ⟨mem_univ _, ⟨ha' _, hx.2⟩, ?_⟩, fun hx => ⟨⟨mem_univ _, ha' _⟩, hx.2.1.2⟩⟩
    have h3 : a (a.symm (a' x.1)) = a' x.1 := a.right_inv hx.2
    have h4 := hC (show a.symm (a' x.1) ∈ a ⁻¹' closure V by
      rw [mem_preimage, h3]
      exact subset_closure x.2)
    have h5 : a'.symm (a (a.symm (a' x.1))) ∈ s := h4.2
    rwa [h3, a'.left_inv (ha' _)] at h5
  have h0 : a.target ∪ (i.trans a').target = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ a.target
    · exact .inl hz
    · have hz' := hV1 (.inl hz)
      refine .inr ⟨hV2 (subset_closure hz'), ⟨a'.symm z, ?_⟩, mem_univ _, rfl⟩
      show a' (a'.symm z) ∈ V
      rwa [a'.right_inv (hV2 (subset_closure hz'))]
  obtain ⟨O₀, T₀, F₀, h3, h4⟩ := exists_union (a' := i.trans a') ha
    (fun x => ⟨mem_univ _, ha' _⟩) h0 h2
  have h5 : F.AgreesAlong F₀.toMetricBundle a := by
    have h6 : F.AgreesAlong F₁.toMetricBundle (.refl X) := ⟨hT₁.symm, hF₁⟩
    simpa using h6.trans h3.agreesAlong
  refine ⟨O₀, T₀, F₀, h5, .of_forall fun x hx => ?_⟩
  by_cases hx' : a' x ∈ a.target
  · refine ⟨(a'.trans a.symm).trans a, ⟨⟨hx, hx'⟩, ha _⟩, ?_, h.trans h5⟩
    filter_upwards [a'.continuousAt hx |>.eventually_mem (a.open_target.mem_nhds hx')] with y hy
      using a.right_inv hy
  · refine ⟨i.symm.trans (i.trans a'), ?_, ?_, hi.agreesAlong.symm.trans h4.agreesAlong⟩
    · exact ⟨⟨⟨x, hV1 (.inl hx')⟩, mem_univ _, rfl⟩, mem_univ _, ha' _⟩
    · filter_upwards [i.open_target.mem_nhds ⟨⟨x, hV1 (.inl hx')⟩, mem_univ _, rfl⟩] with y hy
        using congrArg a' (i.right_inv hy)

/-- The union of open parts of two orbifolds with bundles. -/
theorem QuaternionBundle.exists_agreesAlong_of_nonempty [T2Space X] [T4Space Z]
    (ha : a.source.Nonempty) (ha' : a'.source.Nonempty) (hZ : a.target ∪ a'.target = univ)
    (h : F'.AgreesAlong F.toMetricBundle (a'.trans a.symm)) :
    ∃ (_ : OrbifoldSpace I Z) (T₀ : MetricFrame I Z n) (F₀ : QuaternionBundle T₀),
      F.AgreesAlong F₀.toMetricBundle a ∧ F'.AgreesAlong F₀.toMetricBundle a' := by
  let O : Opens X := ⟨a.source, a.open_source⟩
  let O' : Opens X' := ⟨a'.source, a'.open_source⟩
  have : Nonempty O := ha.to_subtype
  have : Nonempty Z := ⟨a ha.some⟩
  let i := O.openPartialHomeomorphSubtypeCoe ha.to_subtype
  let i' := O'.openPartialHomeomorphSubtypeCoe ha'.to_subtype
  have hi := (F.isIdentification_onPart (O := O) (j := i) fun _ _ => rfl).agreesAlong
  have hi' := (F'.isIdentification_onPart (O := O') (j := i') fun _ _ => rfl).agreesAlong
  have h1 : a.target ⊆ (i.trans a).target := fun z hz => ⟨hz, ⟨_, a.map_target hz⟩, mem_univ _, rfl⟩
  have h1' : a'.target ⊆ (i'.trans a').target := fun z hz =>
    ⟨hz, ⟨_, a'.map_target hz⟩, mem_univ _, rfl⟩
  have h2 : (F'.onPart O').AgreesAlong (F.onPart O).toMetricBundle
      ((i'.trans a').trans (i.trans a).symm) := by
    have h3 := (hi'.trans h).trans hi.symm
    rwa [OpenPartialHomeomorph.trans_assoc, OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      ← OpenPartialHomeomorph.trans_assoc] at h3
  obtain ⟨O₀, T₀, F₀, h3, h4⟩ := exists_agreesAlong_union (a := i.trans a) (a' := i'.trans a')
    (fun x => ⟨mem_univ _, x.2⟩) (fun x => ⟨mem_univ _, x.2⟩)
    (eq_univ_of_univ_subset (hZ.ge.trans (union_subset_union h1 h1'))) h2
  exact ⟨O₀, T₀, F₀,
    .of_forall fun x hx => (hi.agreesAt (x := ⟨x, hx⟩) (mem_univ _)).of_comp_eq
      (h3.agreesAt ⟨mem_univ _, hx⟩) (.of_forall fun _ => rfl),
    .of_forall fun x hx => (hi'.agreesAt (x := ⟨x, hx⟩) (mem_univ _)).of_comp_eq
      (h4.agreesAt ⟨mem_univ _, hx⟩) (.of_forall fun _ => rfl)⟩

end FurtherProofs.Orbifold
