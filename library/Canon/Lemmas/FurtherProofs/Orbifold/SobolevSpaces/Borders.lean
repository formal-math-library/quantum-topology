/-
Borders of smooth sections with compact support over the weighted Sobolev spaces on a bifold.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CommonBorders
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.Operators

/-!
# Borders of the weighted Sobolev spaces

The borders which frame the orientation operators consist of smooth sections with compact support
and of forms which integrate against such sections.  Over the cylinder on a closed bifold they have
the same signs on the weighted Sobolev spaces and on the smooth sections that decay faster than the
weight.

## Main results

* `FurtherProofs.Orbifold.Official.hasSign_classBorder_iff`: the signs.
* `FurtherProofs.Orbifold.Official.isFraming_classBorder_iff`: framings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory Module InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible
open SingularInstanton (Border TransportSign)
open SpectralFlow (SolvableOperator)
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.InstantonKnot (BorderFunction IsOperatorClass IsSlowSpace Orients fasterPart
  fasterPart_le)
open FurtherProofs.InstantonKnot.Official (isLinearMap_testForms sobolevSubmodule testSubmodule)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {B : FrameOneForm A} {hB : P.IsConnection B}
  {T : End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)}
  {hT : SolvableOperator T} (hΦ : IsSlowSpace hT (orientingPath g ho hA hB) 0) {δ : ℝ}
  (hδ : 0 < δ)

include hΦ hδ

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- **Smooth sections over the cylinder** as functions. -/
theorem coeFn_fasterSpaces_value (u : fasterPart hT (orientingPath g ho hA hB) δ) :
    (IsSlowSpace.fasterSpaces hΦ hδ).value u =ᵐ[(metricFrame g ho hA).cylinder.volume]
      weightedPair g hA δ u := by
  obtain ⟨φ, h1, h2⟩ := exists_tendsto_testSections hΦ hδ u
  obtain ⟨J, -, hJ, -⟩ := exists_weightedTestJet (P := P) g ho hA hB δ
  obtain ⟨k, hk, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  have h4 (n : ℕ) := (hJ (φ n)).fst_ae_eq
  filter_upwards [h3, ae_all_iff.2 h4] with q h5 h6
  refine tendsto_nhds_unique h5 (tendsto_const_nhds.congr' ?_)
  filter_upwards [hk.tendsto_atTop.eventually (h1 q.1)] with n hn
  rw [← jetValue_testSection hΦ hδ (hJ (φ (k n)))]
  refine Eq.trans ?_ (h6 (k n)).symm
  rw [weightedPair, weightedPair, hn]

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- **Smooth sections lie in the Sobolev spaces.** -/
theorem mk_mem_sobolevSubmodule (u : fasterPart hT (orientingPath g ho hA hB) δ) :
    Submodule.Quotient.mk u.1 ∈ sobolevSubmodule P δ 0 := by
  obtain ⟨φ, h1, h2⟩ := exists_tendsto_testSections hΦ hδ u
  obtain ⟨J, -, hJ, hJ', -⟩ := exists_weightedTestJet (P := P) g ho hA hB δ
  obtain ⟨y, hy, hy'⟩ : ∃ y : ℕ → PairValues g ho hA,
      Tendsto y atTop (𝓝 ((IsSlowSpace.fasterSpaces hΦ hδ).value u)) ∧
        ∀ n m, (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue (J (φ n - φ m)) =
          y n - y m :=
    ⟨_, h2.congr fun n => (jetValue_testSection hΦ hδ (hJ (φ n))).symm, fun n m =>
      (congrArg _ (map_sub J _ _)).trans (map_sub _ _ _)⟩
  have h3 : Tendsto (fun n : ℕ × ℕ => y n.1 - y n.2) (atTop ×ˢ atTop) (𝓝 0) :=
    ((hy.comp tendsto_fst).sub (hy.comp tendsto_snd)).trans_eq (congrArg 𝓝 (sub_self _))
  rw [prod_atTop_atTop_eq] at h3
  refine ⟨u, fun n => φ n, rfl, fun n => (φ n).2, tendsToIn_iff.2
    ⟨fun i => .of_forall fun p => ?_, fun i C hC hCi => ?_⟩⟩
  · exact tendsto_const_nhds.congr' ((h1 p.1).mono fun n hn =>
      congrArg (fun x : FramePair A => (x.1 i p.2, x.2 i p.2)) hn.symm)
  · obtain ⟨K, hK⟩ := hJ' i C hC hCi
    have h4 := ENNReal.Tendsto.const_mul (a := K) (ENNReal.Tendsto.pow (n := 2) h3.enorm)
      (.inr ENNReal.coe_ne_top)
    rw [enorm_zero, zero_pow two_ne_zero, mul_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun n => (hK (φ n.1 - φ n.2)).2.trans_eq ?_
    rw [hy']

/-- Smooth sections are the same elements of the Banach spaces. -/
private theorem tgt_mk (u : fasterPart hT (orientingPath g ho hA hB) δ) :
    (sobolevRealisation g ho hA hB δ).tgt ⟨_, mk_mem_sobolevSubmodule hΦ hδ u⟩ =
      (IsSlowSpace.fasterSpaces hΦ hδ).value u :=
  Lp.ext (((exists_realisation g ho hA hB δ).choose_spec.2.2.1 u.1 _).trans
    (coeFn_fasterSpaces_value hΦ hδ u).symm)

variable {b c : Border (ℝ → FramePair A) (ℝ → FramePair A)}

/-- The border of classes is the border of smooth sections in the Banach spaces. -/
theorem isBorderOf_classBorder (hb : IsTestBorder P b) :
    (IsSlowSpace.fasterSpaces hΦ hδ).IsBorderOf (sobolevRealisation g ho hA hB δ) b
      (classBorder b).ψ (classBorder b).Q where
  mem j := testSections_subset_fasterPart hΦ (hb.1 j)
  mem_target j := mk_mem_sobolevSubmodule hΦ hδ ⟨_, testSections_subset_fasterPart hΦ (hb.1 j)⟩
  tgt_eq j := tgt_mk hΦ hδ ⟨b.ψ j, testSections_subset_fasterPart hΦ (hb.1 j)⟩
  form_mem i := ⟨_, hb.2 i, rfl⟩
  apply_eq x u h := by
    have h1 := (exists_realisation (P := P) g ho hA hB δ).choose_spec
    obtain ⟨v, hv⟩ : ∃ v, (sobolevRealisation g ho hA hB δ).emb v = x := h1.1 x
    subst hv
    have h2 := (sobolevRealisation g ho hA hB δ).tgt_injective
      ((h1.2.2.2.1 v).symm.trans (h.trans (tgt_mk hΦ hδ u).symm))
    exact ⟨v, rfl, (congrArg (classBorder b).Q (congrArg Subtype.val h2)).trans
      (hb.classBorder_mk u)⟩

variable (g ho hA hB) {𝒟 : Set (PairJets g ho hA hB →L[ℝ] PairValues g ho hA)}
  {σ : BorderFunction (PairJets g ho hA hB) (PairValues g ho hA)}

/-- **The sign of a border** of smooth sections with compact support. -/
theorem hasSign_classBorder_iff {D : (ℝ → FramePair A) → ℝ → FramePair A}
    {L : PairJets g ho hA hB →L[ℝ] PairValues g ho hA}
    (hD : (IsSlowSpace.fasterSpaces hΦ hδ).Realises D L) (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟)
    (hb : IsTestBorder P b) {s : ℤ} :
    (sobolevRealisation g ho hA hB δ).HasSign L σ (classBorder b) s ↔
      (IsSlowSpace.fasterSpaces hΦ hδ).HasSign L σ b s :=
  (isBorderOf_classBorder hΦ hδ hb).hasSign_iff hD hσ hL

/-- **Framings of the Sobolev spaces** are framings of smooth sections. -/
theorem isFraming_classBorder_iff {D : (ℝ → FramePair A) → ℝ → FramePair A}
    {L : PairJets g ho hA hB →L[ℝ] PairValues g ho hA}
    (hD : (IsSlowSpace.fasterSpaces hΦ hδ).Realises D L) (hL : IsFredholm L)
    (hD' : ∀ φ ∈ testSections P, D φ ∈ testSections P) (hb : IsTestBorder P b) :
    (classBorder b).IsFraming (InstantonFloer.Admissible.extend P δ D) (sobolevSubmodule P δ 1)
        (sobolevSubmodule P δ 0) (classForms A) ↔
      b.IsFraming D (fasterPart hT (orientingPath g ho hA hB) δ)
        (fasterPart hT (orientingPath g ho hA hB) δ) (testForms A) :=
  (isBorderOf_classBorder hΦ hδ hb).isFraming_iff hD (realises_extend g ho hA hB hΦ hδ hD hD') hL
    hb.2 fun _ hq => ⟨fun u v => (isLinearMap_testForms hq).map_add ⟨u, fasterPart_le u.2⟩
      ⟨v, fasterPart_le v.2⟩, fun c u => (isLinearMap_testForms hq).map_smul c
        ⟨u, fasterPart_le u.2⟩⟩

/-- **Transport on the Sobolev spaces** is the product of the signs at the ends. -/
theorem transportSign_extend_iff {D : ℝ → (ℝ → FramePair A) → ℝ → FramePair A}
    {L : ℝ → PairJets g ho hA hB →L[ℝ] PairValues g ho hA}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, (IsSlowSpace.fasterSpaces hΦ hδ).Realises (D t) (L t))
    (hD' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ φ ∈ testSections P, D t φ ∈ testSections P)
    (hLc : ContinuousOn L (Icc 0 1)) (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ 𝒟) (hb : IsTestBorder P b) (hc : IsTestBorder P c)
    {s₀ s₁ s : ℤ} (h₀ : (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (L 0) σ b s₀)
    (h₁ : (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (L 1) σ c s₁) :
    TransportSign (fun t => InstantonFloer.Admissible.extend P δ (D t)) (sobolevSubmodule P δ 1)
      (sobolevSubmodule P δ 0) (classForms A) (classBorder b) (classBorder c) s ↔ s = s₀ * s₁ :=
  have l₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have l₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  FloerAnalysis.Orientation.Realisation.transportSign_iff_of_hasSign
    (R := sobolevRealisation g ho hA hB δ)
    (fun t ht => realises_extend g ho hA hB hΦ hδ (hD t ht) (hD' t ht)) hLc h𝒟 hσ hL
    ((hasSign_classBorder_iff g ho hA hB hΦ hδ (hD 0 l₀) hσ (hL 0 l₀) hb).2 h₀)
    ((hasSign_classBorder_iff g ho hA hB hΦ hδ (hD 1 l₁) hσ (hL 1 l₁) hc).2 h₁)
    (isBorderOf_classBorder hΦ hδ hb).form_mem (isBorderOf_classBorder hΦ hδ hc).form_mem

end FurtherProofs.Orbifold.Official
