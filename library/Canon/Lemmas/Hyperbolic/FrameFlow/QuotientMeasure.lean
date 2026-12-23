import Canon.Lemmas.Hyperbolic.FrameFlow.Haar
import Mathlib.MeasureTheory.Measure.Haar.Quotient

/-!
# The invariant measure on a compact quotient of `SL(2, ℂ)`

The image of Haar measure on a fundamental domain is invariant, finite and positive on open sets;
on compact sets Haar measure is dominated by a multiple of it.
-/

noncomputable section

open MeasureTheory Matrix Topology
open scoped Pointwise ENNReal

namespace Hyperbolic.FrameFlow

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {Γ : Subgroup G} [DiscreteTopology Γ] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] {F : Set G}

/-- The measure on `G ⧸ Γ` induced from a fundamental domain. -/
def quotientMeasure (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)] (F : Set G) : Measure (G ⧸ Γ) :=
  Measure.map QuotientGroup.mk (μ.restrict F)

omit [BorelSpace (G ⧸ Γ)] [μ.IsHaarMeasure] [DiscreteTopology Γ] in
lemma measurable_mk [BorelSpace (G ⧸ Γ)] : Measurable (QuotientGroup.mk : G → G ⧸ Γ) :=
  continuous_quotient_mk'.measurable

lemma quotientMeasure_apply {A : Set (G ⧸ Γ)} (hA : MeasurableSet A) :
    quotientMeasure μ Γ F A = μ (QuotientGroup.mk ⁻¹' A ∩ F) := by
  rw [quotientMeasure, Measure.map_apply measurable_mk hA,
    Measure.restrict_apply (measurable_mk hA)]

lemma preimage_mk_invariant (A : Set (G ⧸ Γ)) (γ : Γ.op) :
    (fun x : G => γ • x) ⁻¹' (QuotientGroup.mk ⁻¹' A) = QuotientGroup.mk ⁻¹' A := by
  ext x
  obtain ⟨γ, hγ⟩ := γ
  have h : (QuotientGroup.mk (x * γ.unop) : G ⧸ Γ) = QuotientGroup.mk x :=
    QuotientGroup.mk_mul_of_mem x (Subgroup.mem_op.1 hγ)
  show QuotientGroup.mk (x * γ.unop) ∈ A ↔ _
  rw [h]; rfl

lemma isFiniteMeasure_quotientMeasure (hfin : μ F < ⊤) :
    IsFiniteMeasure (quotientMeasure μ Γ F) :=
  ⟨by rw [quotientMeasure_apply μ MeasurableSet.univ]; simpa using hfin⟩

/-- The quotient measure is invariant. -/
lemma smulInvariantMeasure_quotientMeasure (hF : IsFundamentalDomain Γ.op F μ) :
    SMulInvariantMeasure G (G ⧸ Γ) (quotientMeasure μ Γ F) := by
  haveI := locallyCompactSpace_G
  haveI := secondCountableTopology_G
  haveI := countable_of_discrete Γ
  haveI := isMulRightInvariant_of_isHaarMeasure μ
  haveI : Countable Γ.op := Function.Injective.countable Γ.equivOp.symm.injective
  refine ⟨fun g A hA => ?_⟩
  have hgA : MeasurableSet ((fun q : G ⧸ Γ => g • q) ⁻¹' A) :=
    (continuous_const_smul g).measurable hA
  rw [quotientMeasure_apply μ hgA, quotientMeasure_apply μ hA]
  have hgF : IsFundamentalDomain Γ.op (g • F) μ := hF.smul_of_comm g
  rw [hF.measure_set_eq hgF (measurable_mk hA) (preimage_mk_invariant A)]
  have h : QuotientGroup.mk ⁻¹' ((fun q : G ⧸ Γ => g • q) ⁻¹' A) ∩ F =
      (g * ·) ⁻¹' (QuotientGroup.mk ⁻¹' A ∩ g • F) := by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [h, measure_preimage_mul]

/-- The quotient measure is positive on open sets. -/
lemma isOpenPosMeasure_quotientMeasure (hF : IsFundamentalDomain Γ.op F μ) :
    (quotientMeasure μ Γ F).IsOpenPosMeasure := by
  haveI := locallyCompactSpace_G
  haveI := secondCountableTopology_G
  haveI := countable_of_discrete Γ
  haveI := isMulRightInvariant_of_isHaarMeasure μ
  haveI : Countable Γ.op := Function.Injective.countable Γ.equivOp.symm.injective
  refine ⟨fun U hU hne h0 => ?_⟩
  rw [quotientMeasure_apply μ hU.measurableSet] at h0
  have hpre : IsOpen (QuotientGroup.mk ⁻¹' U : Set G) := hU.preimage continuous_quotient_mk'
  refine hpre.measure_ne_zero μ (hne.preimage QuotientGroup.mk_surjective)
    (hF.measure_zero_of_invariant _ (fun γ => ?_) h0)
  conv_lhs => rw [← preimage_mk_invariant U γ]
  exact Set.image_preimage_eq _ (MulAction.bijective γ).surjective

/-- On a compact set, the image of Haar measure is dominated by the quotient measure. -/
lemma exists_map_restrict_le (hF : IsFundamentalDomain Γ.op F μ) {C : Set G} (hC : IsCompact C) :
    ∃ N : ℕ, ∀ A : Set (G ⧸ Γ), MeasurableSet A →
      μ (QuotientGroup.mk ⁻¹' A ∩ C) ≤ N * quotientMeasure μ Γ F A := by
  haveI := locallyCompactSpace_G
  haveI := secondCountableTopology_G
  haveI := countable_of_discrete Γ
  haveI := isMulRightInvariant_of_isHaarMeasure μ
  haveI : Countable Γ.op := Function.Injective.countable Γ.equivOp.symm.injective
  obtain ⟨V, hVo, hV1, hV⟩ : ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      ∀ x : G, ∀ a ∈ V, ∀ b ∈ V, (x * a)⁻¹ * (x * b) ∈ Γ → a = b := by
    obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.1 (isOpen_discrete ({(1 : Γ)} : Set Γ))
    have h1 : (1 : G) ∈ W := by
      have h1 : (1 : Γ) ∈ Subtype.val ⁻¹' W := by rw [hW]; rfl
      simpa using h1
    have hc : ContinuousAt (fun p : G × G => p.1⁻¹ * p.2) (1, 1) := by fun_prop
    have := hc.preimage_mem_nhds (by simpa using hWo.mem_nhds h1)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at this
    obtain ⟨U₁, hU₁, U₂, hU₂, h⟩ := this
    obtain ⟨V, hVsub, hVo, hV1⟩ := mem_nhds_iff.1 (Filter.inter_mem hU₁ hU₂)
    refine ⟨V, hVo, hV1, fun x a ha b hb hab => ?_⟩
    have hp := Set.mem_preimage.1 (h (Set.mk_mem_prod (hVsub ha).1 (hVsub hb).2))
    simp only at hp
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hab
    have hm : (⟨a⁻¹ * b, hab⟩ : Γ) ∈ Subtype.val ⁻¹' W := hp
    rw [hW, Set.mem_singleton_iff] at hm
    exact inv_mul_eq_one.1 (congrArg Subtype.val hm)
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : G => x • V) (fun x => hVo.smul x)
    (fun x _ => Set.mem_iUnion.2 ⟨x, 1, hV1, mul_one x⟩)
  refine ⟨s.card, fun A hA => ?_⟩
  set P : Set G := QuotientGroup.mk ⁻¹' A
  have hpiece : ∀ x : G, μ (P ∩ x • V) ≤ quotientMeasure μ Γ F A := fun x => by
    rw [quotientMeasure_apply μ hA, hF.measure_eq_tsum]
    have hm : ∀ γ : Γ.op, MeasurableSet (γ • (P ∩ x • V)) := fun γ =>
      ((measurable_mk hA).inter (hVo.smul x).measurableSet).const_smul γ
    have hnull : ∀ γ : Γ.op, NullMeasurableSet (γ • (P ∩ x • V) ∩ F) μ := fun γ =>
      (hm γ).nullMeasurableSet.inter hF.nullMeasurableSet
    have hdisj : Pairwise (Function.onFun (AEDisjoint μ) fun γ : Γ.op => γ • (P ∩ x • V) ∩ F) := by
      intro γ γ' hne
      refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
      rintro y ⟨⟨a, ⟨-, va, hva, rfl⟩, rfl⟩, -⟩ ⟨⟨b, ⟨-, vb, hvb, rfl⟩, hb⟩, -⟩
      obtain ⟨g, hg⟩ := γ
      obtain ⟨g', hg'⟩ := γ'
      change (x * vb) * g'.unop = (x * va) * g.unop at hb
      have hmem : (x * va)⁻¹ * (x * vb) ∈ Γ := by
        have : (x * va)⁻¹ * (x * vb) = g.unop * g'.unop⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, mul_assoc, hb, inv_mul_cancel_left]
        rw [this]
        exact mul_mem (Subgroup.mem_op.1 hg) (inv_mem (Subgroup.mem_op.1 hg'))
      rw [hV x va hva vb hvb hmem, mul_right_inj] at hb
      exact hne (Subtype.ext (MulOpposite.unop_injective hb.symm))
    rw [← measure_iUnion₀ hdisj hnull]
    refine measure_mono (Set.iUnion_subset fun γ => Set.inter_subset_inter_left _ ?_)
    rintro y ⟨a, ⟨ha, -⟩, rfl⟩
    exact (Set.ext_iff.1 (preimage_mk_invariant A γ) a).2 ha
  calc μ (P ∩ C) ≤ μ (⋃ x ∈ s, P ∩ x • V) := measure_mono fun y hy => by
        obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hs hy.2)
        exact Set.mem_biUnion hx ⟨hy.1, hyx⟩
    _ ≤ ∑ x ∈ s, μ (P ∩ x • V) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ s, quotientMeasure μ Γ F A := Finset.sum_le_sum fun x _ => hpiece x
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Hyperbolic.FrameFlow
