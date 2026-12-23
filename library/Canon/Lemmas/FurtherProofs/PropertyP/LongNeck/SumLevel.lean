/-
The levels of connections on disjoint unions of three-manifolds.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.TwistedCut
import Canon.Lemmas.FurtherProofs.PropertyP.Index.OppositeLevel
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SumFlow
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteepUnion

/-!
# Levels on disjoint unions

The operator on the slices of a disjoint union of framed three-manifolds is the orthogonal sum of
the operators on the parts, also with the terms of a connection and of a slice term.  So it has no
kernel if those on the parts have none, and the level of a connection is the sum of the levels on
the parts.

## Main results

* `FurtherProofs.PropertyP.exists_isOperatorSum`: the operator on the slices.
* `FurtherProofs.PropertyP.chernSimons_eq_sum`: the Chern-Simons function.
* `FurtherProofs.PropertyP.SliceTerm.hasNoKernel_union`: operators without kernel.
* `FurtherProofs.PropertyP.SliceTerm.level_union`: the level of a connection.
-/

open scoped Manifold ContDiff Quaternion ENNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Function

open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Union

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y}

section Part

variable {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [MulAction G K]
  {e : Fin 3 → (y : K) → TangentSpace J y} {φ : K → N}

/-- A part is cut off by a function without derivative. -/
private theorem IsFrameEmbedding.exists_isTwistedCutoff [CompactSpace K] [Nonempty K]
    (h : IsFrameEmbedding J J G e f φ) :
    ∃ (i : OpenPartialHomeomorph K N) (χ : N → ℝ), ⇑i = φ ∧ i.source = univ ∧
      IsTwistedCutoff G e f i 0 (fun _ => 1) χ ∧ ∀ z ∉ range φ, χ z = 0 := by
  classical
  obtain ⟨i, his, hit, hi, hi1, hi2⟩ := exists_openPartialHomeomorph_of_injOn isOpen_univ
    h.injective.injOn fun x _ => h.isLocalDiffeomorph x
  have hc : IsClopen (range φ) := ⟨(isCompact_range
    h.isLocalDiffeomorph.contMDiff.continuous).isClosed,
      h.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range⟩
  let χ : N → ℝ := (range φ).indicator fun _ => 1
  have h1 : ∀ z, ∃ c : ℝ, χ =ᶠ[𝓝 z] fun _ => c := fun z => by
    by_cases hz : z ∈ range φ
    · exact ⟨1, Filter.eventually_of_mem (hc.isOpen.mem_nhds hz) fun y hy => indicator_of_mem hy _⟩
    · exact ⟨0, Filter.eventually_of_mem (hc.compl.isOpen.mem_nhds hz) fun y hy =>
        indicator_of_notMem hy _⟩
  have h2 : ContMDiff J 𝓘(ℝ) ∞ χ := fun z =>
    let ⟨_, hc⟩ := h1 z
    contMDiffAt_const.congr_of_eventuallyEq hc
  rw [image_univ] at hit
  refine ⟨i, χ, hi, his, ⟨⟨hi1, hi2, fun x _ k => hi ▸ h.mfderiv_eq k x⟩, ⟨contMDiff_const, h2,
    fun x _ => his ▸ mem_univ x, ?_, fun x _ => ?_, fun z => ?_, le_rfl, fun k z => ?_⟩,
    fun g x _ => his ▸ mem_univ _, fun g x _ => by rw [hi, h.map_smul], fun g z => ?_⟩,
    fun z hz => indicator_of_notMem hz _⟩
  · rw [hit]
    exact closure_minimal support_indicator_subset hc.isClosed
  · rw [hi]
    exact indicator_of_mem (mem_range_self x) _
  · by_cases hz : z ∈ range φ <;> simp [χ, hz]
  · obtain ⟨c, hc⟩ := h1 z
    rw [frameDeriv, hc.mfderiv_eq, mfderiv_const]
    exact (abs_zero (α := ℝ)).le
  · have h3 : g • z ∈ range φ ↔ z ∈ range φ := by
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨g⁻¹ • x, by rw [h.map_smul, hx, inv_smul_smul]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨g • x, h.map_smul g x⟩
    simp only [χ, indicator_apply, h3]

/-- The operator on the slices restricts to parts. -/
private theorem IsFrameEmbedding.sliceAt_comp [FiniteDimensional ℝ E] [IsManifold J ∞ N]
    [BoundarylessManifold J N] [CompactSpace N] [IsManifold J ∞ K] [BoundarylessManifold J K]
    [CompactSpace K] [T2Space K] (h : IsFrameEmbedding J J G e f φ)
    (hf : IsLocalFrameOn J E ∞ f univ) (he : IsLocalFrameOn J E ∞ e univ) {w : N → FormSpace}
    (hw : ContMDiff J 𝓘(ℝ, FormSpace) ∞ w) (y : K) :
    sliceAt he (fun y => w (φ y)) y = sliceAt hf w (φ y) := by
  have h2 := structureFunction_eq_of_mfderiv hf he (h.isLocalDiffeomorph.contMDiff y)
    (.of_forall fun y k => h.mfderiv_eq k y)
  have h3 : ∀ k, frameDeriv e k (fun y => w (φ y)) y = frameDeriv f k w (φ y) := fun k =>
    frameDeriv_eq_of_mfderiv (h.isLocalDiffeomorph.mdifferentiable (by simp) y)
      (h.mfderiv_eq k y) (hw.mdifferentiableAt (by simp))
  have h4 : deformationPotential (isLocalFrameOn_cylinderFrame he) 0 (0, y) (w (φ y)) =
      deformationPotential (isLocalFrameOn_cylinderFrame hf) 0 (0, φ y) (w (φ y)) := by
    rw [deformationPotential_cylinderFrame he, deformationPotential_cylinderFrame hf]
    simp only [frameDivergence, h2]
  simp only [sliceAt, sliceField, add_sub_cancel, h3, h4]

omit [T2Space N] in
/-- Smooth forms restrict to parts. -/
private theorem IsFrameEmbedding.isSmoothJet_comp [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [IsManifold J ∞ N] [BoundarylessManifold J N] [MeasurableSpace N] [BorelSpace N]
    [IsManifold J ∞ K] [BoundarylessManifold J K] [MeasurableSpace K] [BorelSpace K]
    (h : IsFrameEmbedding J J G e f φ)
    {hf : IsLocalFrameOn J E ∞ f univ} {he : IsLocalFrameOn J E ∞ e univ}
    {A : TwistedJets (twistForm q) imaginaryForms hf} {w : N → FormSpace} (hw : IsSmoothJet A w)
    {B : TwistedJets (twistForm q) imaginaryForms he}
    (hB : B.1.1 =ᵐ[frameVolume e] fun x => A.1.1 (φ x))
    (hA : ∀ᵐ x ∂frameVolume e, A.1.1 (φ x) = (w (φ x), fun i => frameDeriv f i w (φ x))) :
    IsSmoothJet B fun x => w (φ x) where
  contMDiff := hw.contMDiff.comp h.isLocalDiffeomorph.contMDiff
  isCarried := ⟨fun x => hw.isCarried.mem _, fun g x => by
    rw [h.map_smul, hw.isCarried.smul]⟩
  ae_eq := by
    filter_upwards [hB, hA] with x h1 h2
    rw [h1, h2]
    exact Prod.ext rfl (funext fun i => (frameDeriv_eq_of_mfderiv
      (h.isLocalDiffeomorph.mdifferentiable (by simp) x) (h.mfderiv_eq i x)
        (hw.contMDiff.mdifferentiableAt (by simp))).symm)

end Part

variable [FiniteDimensional ℝ E] [IsManifold J ∞ N] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace N] [BorelSpace N] {α : Type*} [Fintype α] {K : α → Type*}
  [∀ a, TopologicalSpace (K a)]
  [∀ a, ChartedSpace H (K a)] [∀ a, IsManifold J ∞ (K a)] [∀ a, MulAction G (K a)]
  [∀ a, MeasurableSpace (K a)] [∀ a, BorelSpace (K a)] [∀ a, BoundarylessManifold J (K a)]
  [∀ a, CompactSpace (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {φ : ∀ a, K a → N} (h : ∀ a, IsFrameEmbedding J J G (e a) f (φ a))
  (hb : Bijective fun p : Σ a, K a => φ p.1 p.2)
include h hb

omit [T2Space N] in
/-- A property holds almost everywhere on a disjoint union if it does on the parts. -/
private theorem ae_union_iff {p : N → Prop} : (∀ᵐ z ∂frameVolume f, p z) ↔
    ∀ a, ∀ᵐ x ∂frameVolume (e a), p (φ a x) := by
  have h1 : ⋃ a, range (φ a) = univ := eq_univ_of_forall fun z => by
    obtain ⟨⟨a, x⟩, rfl⟩ := hb.2 z
    exact mem_iUnion.2 ⟨a, x, rfl⟩
  rw [← Measure.restrict_univ (μ := frameVolume f), ← h1, ae_restrict_iUnion_iff]
  refine forall_congr' fun a => ?_
  rw [← (h a).map_frameVolume, ((h a).isLocalDiffeomorph.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective (h a).injective).measurableEmbedding.ae_map_iff]

/-- Spaces of classes of functions on a disjoint union are products. -/
private theorem exists_union_equiv {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Z : α → Type*} [∀ a, NormedAddCommGroup (Z a)]
    [∀ a, NormedSpace ℝ (Z a)] {v : Y → Lp W 2 (frameVolume f)} (hv : Injective v)
    {w : ∀ a, Z a → Lp W 2 (frameVolume (e a))} (hw : ∀ a, Injective (w a))
    (hRS : ∀ a (i : OpenPartialHomeomorph (K a) N) (χ : N → ℝ),
      IsTwistedCutoff G (e a) f i 0 (fun _ => 1) χ →
        ∃ (R : Y →L[ℝ] Z a) (S : Z a →L[ℝ] Y),
          (∀ F, w a (R F) =ᵐ[frameVolume (e a)] fun x => v F (i x)) ∧
          ∀ F, v (S F) =ᵐ[frameVolume f] fun z => χ z • w a F (i.symm z)) :
    ∃ T : Y ≃L[ℝ] ∀ a, Z a, ∀ F a, w a (T F a) =ᵐ[frameVolume (e a)] fun x => v F (φ a x) := by
  classical
  have hd : ∀ {a b x}, b ≠ a → φ b x ∉ range (φ a) := fun {a b x} hba ⟨y, hy⟩ =>
    hba (congrArg Sigma.fst (hb.1 (a₁ := ⟨a, y⟩) (a₂ := ⟨b, x⟩) hy)).symm
  have h1 : ∀ a, ∃ (R : Y →L[ℝ] Z a) (S : Z a →L[ℝ] Y),
      (∀ F, w a (R F) =ᵐ[frameVolume (e a)] fun x => v F (φ a x)) ∧
      (∀ F, (fun x => v (S F) (φ a x)) =ᵐ[frameVolume (e a)] w a F) ∧
      ∀ F b, b ≠ a → (fun x => v (S F) (φ b x)) =ᵐ[frameVolume (e b)] fun x => v 0 (φ b x) :=
    fun a => by
    rcases isEmpty_or_nonempty (K a) with ha | ha
    · exact ⟨0, 0, fun F => .of_forall fun x => isEmptyElim x, fun F => .of_forall isEmptyElim,
        fun F b _ => .rfl⟩
    · obtain ⟨i, χ, hi, his, hχ, hχ0⟩ := (h a).exists_isTwistedCutoff
      obtain ⟨R, S, hR, hS⟩ := hRS a i χ hχ
      refine ⟨R, S, hi ▸ hR, fun F => ?_, fun F b hba => ?_⟩
      · filter_upwards [(ae_union_iff h hb).1 (hS F) a] with x hx
        have hx' : x ∈ i.source := his ▸ mem_univ x
        rw [hx, ← hi, hχ.cutoff.apply_eq x hx', one_smul, i.left_inv hx']
      · filter_upwards [(ae_union_iff h hb).1 (hS F) b, (ae_union_iff h hb).1 (hS 0) b]
          with x hx hx0
        rw [hx, hχ0 _ (hd hba), zero_smul, ← map_zero S, hx0, hχ0 _ (hd hba), zero_smul]
  choose R S hR hS hS0 using h1
  have h2 : ∀ b F a, R a (S b F) = Pi.single (M := Z) b F a := fun b F a => by
    rcases eq_or_ne a b with rfl | hab
    · rw [Pi.single_eq_same]
      exact hw a (Lp.ext ((hR a (S a F)).trans (hS a F)))
    · rw [Pi.single_eq_of_ne hab, ← map_zero (R a)]
      exact hw a (Lp.ext ((hR a (S b F)).trans ((hS0 b F a hab).trans (hR a 0).symm)))
  have h3 : ∀ F, (∀ a, R a F = 0) → F = 0 := fun F hF =>
    hv (Lp.ext ((ae_union_iff h hb).2 fun a => by
      have h3 := hR a F
      rw [hF, ← map_zero (R a)] at h3
      exact h3.symm.trans (hR a 0)))
  have h4 : ∀ K, ContinuousLinearMap.pi R ((∑ b, S b ∘L .proj b) K) = K := fun K =>
    funext fun a => by simp [h2]
  exact ⟨.equivOfInverse (.pi R) (∑ b, S b ∘L .proj b) (fun F => sub_eq_zero.1 (h3 _ fun a => by
    rw [map_sub, sub_eq_zero]
    exact congrFun (h4 _) a)) h4, fun F a => hR a F⟩

omit [T2Space N] in
/-- The integral of a function on a disjoint union. -/
private theorem integral_eq_sum {F : N → ℝ} (hF : Integrable F (frameVolume f)) :
    ∫ z, F z ∂frameVolume f = ∑ a, ∫ y, F (φ a y) ∂frameVolume (e a) := by
  have h1 := fun a => ((h a).isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
    (h a).injective).measurableEmbedding
  rw [frameVolume_eq_sum h hb] at hF ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.1 hF)]
  exact Finset.sum_congr rfl fun a _ => (h1 a).integral_map _

variable [BoundarylessManifold J N] [CompactSpace N]

/-- **Twisted square integrable functions** on a disjoint union. -/
private theorem exists_union_lp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (s : G → W →L[ℝ] W) (W₀ : Submodule ℝ W) :
    ∃ T : ↥(twistedLp s W₀ 2 (frameVolume f)) ≃L[ℝ] ∀ a, ↥(twistedLp s W₀ 2 (frameVolume (e a))),
      ∀ F a, (T F a).1 =ᵐ[frameVolume (e a)] fun x => F.1 (φ a x) := by
  refine exists_union_equiv h hb (W := W) (Y := ↥(twistedLp s W₀ 2 (frameVolume f)))
    (Z := fun a => ↥(twistedLp s W₀ 2 (frameVolume (e a)))) (v := fun F => F.1)
    Subtype.val_injective (w := fun a F => F.1) (fun a => Subtype.val_injective) fun a i χ h => ?_
  obtain ⟨R, -, hR⟩ := h.exists_cutLp (s := s) (W₀ := W₀)
  obtain ⟨S, -, hS⟩ := h.symm.exists_cutLp (s := s) (W₀ := W₀)
  exact ⟨R, S, fun F => (hR F).trans (.of_forall fun x => one_smul ℝ _), hS⟩

/-- **Twisted functions of class `L²_1`** on a disjoint union. -/
private theorem exists_union_jets [∀ a, T2Space (K a)]
    (hf : IsLocalFrameOn J E ∞ f univ) (he : ∀ a, IsLocalFrameOn J E ∞ (e a) univ)
    (ht : IsTwist f q) (ht' : ∀ a, IsTwist (e a) q) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (r : G → V →L[ℝ] V) (V₀ : Submodule ℝ V) :
    ∃ T : ↥(twistedJets r V₀ hf) ≃L[ℝ] ∀ a, ↥(twistedJets r V₀ (he a)),
      ∀ F a, (T F a).1.1 =ᵐ[frameVolume (e a)] fun x => F.1.1 (φ a x) := by
  exact exists_union_equiv h hb (W := V × (Fin 3 → V)) (Y := TwistedJets r V₀ hf)
    (Z := fun a => TwistedJets r V₀ (he a)) (v := fun F => F.1.1)
    (Subtype.val_injective.comp Subtype.val_injective) (w := fun a F => F.1.1)
    (fun a => Subtype.val_injective.comp Subtype.val_injective) fun a i χ h => by
      obtain ⟨R, -, hR⟩ := h.exists_cutJets (r := r) (V₀ := V₀) (ht' a) hf (he a)
      obtain ⟨S, -, hS⟩ := h.symm.exists_cutJets (r := r) (V₀ := V₀) ht (he a) hf
      refine ⟨R, S, fun F => (hR F).trans (.of_forall fun x => ?_), fun F => (hS F).trans
        (.of_forall fun z => Prod.ext rfl (funext fun k => ?_))⟩
      · simp [frameDeriv_fun_const]
      · simp [abs_nonpos_iff.1 (h.cutoff.abs_frameDeriv_le k z)]

/-- **The operator on the slices of a disjoint union** is the sum of those on the parts. -/
theorem exists_isOperatorSum [Fintype G] [∀ a, T2Space (K a)] (hf : IsLocalFrameOn J E ∞ f univ)
    (he : ∀ a, IsLocalFrameOn J E ∞ (e a) univ) (ht : IsTwist f q) (ht' : ∀ a, IsTwist (e a) q) :
    ∃ (U : ↥(twistedJets (twistForm q) imaginaryForms hf) ≃L[ℝ]
        ∀ a, ↥(twistedJets (twistForm q) imaginaryForms (he a)))
      (V : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) ≃L[ℝ]
        ∀ a, ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a)))),
      IsOperatorSum (twistedValue (twistForm q) imaginaryForms hf) (sliceOperator ht hf)
        (fun a => twistedValue (twistForm q) imaginaryForms (he a))
        (fun a => sliceOperator (ht' a) (he a)) U V ∧
      ∀ v a, (V v a).1 =ᵐ[frameVolume (e a)] fun x => v.1 (φ a x) := by
  obtain ⟨U, hU⟩ := exists_union_jets h hb hf he ht ht' (twistForm q) imaginaryForms
  obtain ⟨V, hV⟩ := exists_union_lp h hb (twistForm q) imaginaryForms
  refine ⟨U, V, ⟨fun v w => ?_, fun x a => ?_, fun x a => ?_⟩, hV⟩
  · refine (integral_eq_sum h hb (L2.integrable_inner (𝕜 := ℝ) v.1 w.1)).trans
      (Finset.sum_congr rfl fun a _ => integral_congr_ae ?_)
    filter_upwards [hV v a, hV w a] with x h1 h2
    exact (congrArg₂ (fun a b : FormSpace => ⟪a, b⟫) h1 h2).symm
  · refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hV (twistedValue (twistForm q) imaginaryForms hf x) a, hU x a,
      (ae_union_iff h hb).1 (SeibergWitten.coeFn_jetValue hf x.1) a,
      SeibergWitten.coeFn_jetValue (he a) (U x a).1] with y h1 h2 h3 h4
    exact h1.trans (h3.trans ((congrArg Prod.fst h2).symm.trans h4.symm))
  · refine (SliceTerm.denseRange_smoothJet_twistForm (he := hf) ht).induction_on (p := fun x =>
      V (sliceOperator ht hf x) a = sliceOperator (ht' a) (he a) (U x a)) x ?_ fun w => ?_
    · exact isClosed_eq ((continuous_apply a).comp (V.continuous.comp
        (sliceOperator ht hf).continuous)) ((sliceOperator (ht' a) (he a)).continuous.comp
          ((continuous_apply a).comp U.continuous))
    · have hw := isSmoothJet_smoothJet w
      have hw' := (h a).isSmoothJet_comp hw (hU _ a) ((ae_union_iff h hb).1 hw.ae_eq a)
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [hV (sliceOperator ht hf (smoothJet (twistForm q) imaginaryForms hf w)) a,
        (ae_union_iff h hb).1 (coeFn_sliceOperator ht hf hw) a,
        coeFn_sliceOperator (ht' a) (he a) hw'] with y h1 h2 h3
      exact h1.trans (h2.trans (((h a).sliceAt_comp hf (he a) hw.contMDiff y).symm.trans h3.symm))

variable [Fintype G] [∀ a, T2Space (K a)] {hf : IsLocalFrameOn J E ∞ f univ}
  {he : ∀ a, IsLocalFrameOn J E ∞ (e a) univ} {β : Fin 3 → N → ℍ[ℝ]}
  {V : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) ≃L[ℝ]
    ∀ a, ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a)))}
  (hV : ∀ v a, (V v a).1 =ᵐ[frameVolume (e a)] fun x => v.1 (φ a x))
include hV

/-- The derivative of a term restricts to parts. -/
private theorem operator_restrict {S : SliceTerm hf q} {P : ∀ a, SliceTerm (he a) q}
    (hS : ∀ a A b i y, S.deriv A b i (φ a y) =
      (P a).deriv (fun i y => A i (φ a y)) (fun i y => b i (φ a y)) i y)
    (ht : IsTwist f q) (ht' : ∀ a, IsTwist (e a) q) (hβ : IsConnection J q β) (a : α)
    (hβ' : IsConnection J q fun i y => β i (φ a y))
    (v : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))) :
    V (S.operator hβ v) a = (P a).operator hβ' (V v a) := by
  obtain ⟨U, hU⟩ := exists_union_jets h hb hf he ht ht' (twistForm q) imaginaryForms
  refine (SliceTerm.denseRange_smoothForm (he := hf) ht).induction_on (p := fun v =>
    V (S.operator hβ v) a = (P a).operator hβ' (V v a)) v ?_ fun w => ?_
  · exact isClosed_eq ((continuous_apply a).comp (V.continuous.comp (S.operator hβ).continuous))
      (((P a).operator hβ').continuous.comp ((continuous_apply a).comp V.continuous))
  · have hw := isSmoothJet_smoothJet w
    have hw' := (h a).isSmoothJet_comp hw (hU _ a) ((ae_union_iff h hb).1 hw.ae_eq a)
    have h1 : (V (SliceTerm.smoothForm hf q w) a).1 =ᵐ[frameVolume (e a)] fun y => w.1 (φ a y) :=
      (hV _ a).trans ((ae_union_iff h hb).1 (SliceTerm.coeFn_smoothForm w) a)
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hV (S.operator hβ (SliceTerm.smoothForm hf q w)) a, (ae_union_iff h hb).1
      (SliceTerm.coeFn_operator (S := S) ht hβ w.2 (SliceTerm.coeFn_smoothForm w)) a,
      SliceTerm.coeFn_operator (S := P a) (ht' a) hβ' ⟨_, hw'⟩ h1] with y h2 h3 h4
    refine h2.trans (h3.trans (.trans ?_ h4.symm))
    ext i : 1
    refine Fin.cases rfl (fun i => ?_) i
    exact hS a β _ i y

/-- The term of a connection and a slice term restricts to parts. -/
private theorem term_restrict {S : SliceTerm hf q} {P : ∀ a, SliceTerm (he a) q}
    (hS : ∀ a A b i y, S.deriv A b i (φ a y) =
      (P a).deriv (fun i y => A i (φ a y)) (fun i y => b i (φ a y)) i y)
    (ht : IsTwist f q) (ht' : ∀ a, IsTwist (e a) q) (hβ : IsConnection J q β)
    (hβ' : ∀ a, IsConnection J q fun i y => β i (φ a y))
    (v : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))) (a : α) :
    V ((connectionTerm ht hf hβ + S.operator hβ) v) a =
      (connectionTerm (ht' a) (he a) (hβ' a) + (P a).operator (hβ' a)) (V v a) := by
  refine (congrFun (map_add V _ _) a).trans (congrArg₂ (· + ·) (Subtype.ext (Lp.ext ?_))
    (operator_restrict h hb hV hS ht ht' hβ a (hβ' a) v))
  filter_upwards [hV (connectionTerm ht hf hβ v) a, hV v a, (ae_union_iff h hb).1
    (coeFn_twistedField (hβ.memLp_top_sliceBracket hf)
      (hβ.isTwistedField_sliceBracket ht.ne_zero) v) a,
    coeFn_twistedField ((hβ' a).memLp_top_sliceBracket (he a))
      ((hβ' a).isTwistedField_sliceBracket (ht' a).ne_zero) (V v a)] with y h1 h2 h3 h4
  exact h1.trans (h3.trans ((congrArg (sliceBracket β (φ a y)) h2.symm).trans h4.symm))

end Union

section Level

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame chernSimons starCurvature)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {α : Type*} [Fintype α] {K : α → Type} [∀ a, TopologicalSpace (K a)]
  [∀ a, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (K a)] [∀ a, IsManifold (𝓡 3) ∞ (K a)]
  [∀ a, CompactSpace (K a)] [∀ a, MeasurableSpace (K a)] [∀ a, BorelSpace (K a)]
  [∀ a, MulAction G (K a)] {o' : ∀ a, Manifold.Orientation (𝓡 3) (K a)}
  {e : ∀ a, OrientedFrame (o' a)} {φ : ∀ a, K a → N}
  (h : ∀ a, IsFrameEmbedding (𝓡 3) (𝓡 3) G (e a).toFun f.toFun (φ a))
  (hb : Bijective fun p : Σ a, K a => φ p.1 p.2) {β : Fin 3 → N → ℍ[ℝ]}
include h hb

/-- **The Chern-Simons function** on a disjoint union. -/
theorem chernSimons_eq_sum (hβ : IsConnection (𝓡 3) q β) :
    chernSimons f β = ∑ a, chernSimons (e a) fun i y => β i (φ a y) := by
  have h1 : ∀ a k y, starCurvature (e a) (fun i y => β i (φ a y)) k y =
      starCurvature f β k (φ a y) := fun a k y =>
    curvature_eq_of_mfderiv f.isFrame (e a).isFrame (h a).isLocalDiffeomorph.contMDiff
      (fun y i => (h a).mfderiv_eq i y) (fun i => (hβ i).1.mdifferentiableAt (by simp)) _ _
  have hβc := fun i => (hβ i).1.continuous
  have hc := InstantonFloer.Closed.continuous_starCurvature f (A := β) fun i =>
    ⟨(hβ i).1, (hβ i).2.1⟩
  simp only [chernSimons, ← Finset.mul_sum]
  congr 1
  refine (integral_frameVolume_eq_sum h hb (he := fun a => (e a).isFrame) ?_).trans
    (Finset.sum_congr rfl fun a _ => integral_congr_ae (.of_forall fun y => ?_))
  · refine continuous_finsetSum _ fun k _ => (hβc k).inner ((hc k).sub ?_)
    simp only [Ring.lie_def]
    exact Continuous.const_smul (by fun_prop) (1 / 3 : ℝ)
  · simp only [Pi.sub_apply, Pi.smul_apply, h1]

variable [CompactSpace N] [T2Space N] [∀ a, T2Space (K a)] [Fintype G] {S : SliceTerm f.isFrame q}
  {P : ∀ a, SliceTerm (e a).isFrame q} {ht : IsTwist f.toFun q}
  {ht' : ∀ a, IsTwist (e a).toFun q} (hS : ∀ a A b i y, S.deriv A b i (φ a y) =
    (P a).deriv (fun i y => A i (φ a y)) (fun i y => b i (φ a y)) i y)
include hS

/-- **Operators without kernel** on a disjoint union. -/
theorem SliceTerm.hasNoKernel_union (hβ : IsConnection (𝓡 3) q β)
    (hβ' : ∀ a, IsConnection (𝓡 3) q fun i y => β i (φ a y))
    (hk : ∀ a, (P a).HasNoKernel (ht' a) (hβ' a)) : S.HasNoKernel ht hβ := by
  obtain ⟨U, V, hU, hV⟩ := exists_isOperatorSum h hb f.isFrame (fun a => (e a).isFrame) ht ht'
  exact hU.injective_perturbed (term_restrict h hb hV hS ht ht' hβ hβ') hk

/-- **The levels on a disjoint union** are the sums of those on the parts. -/
theorem SliceTerm.level_union {δ : ℝ} (hβ : IsConnection (𝓡 3) q β)
    (hβ' : ∀ a, IsConnection (𝓡 3) q fun i y => β i (φ a y)) :
    S.level ht (δ • ContinuousLinearMap.id ℝ _) hβ =
      ∑ a, (P a).level (ht' a) (δ • ContinuousLinearMap.id ℝ _) (hβ' a) := by
  obtain ⟨U, V, hU, hV⟩ := exists_isOperatorSum h hb f.isFrame (fun a => (e a).isFrame) ht ht'
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have := fun a => completeSpace_frameSobolevJets (V := FormSpace) (e a).isFrame
  have : ∀ a, CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms (e a).isFrame) := fun a =>
    (isClosed_twistedJets (e a).isFrame
      imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have h1 := hU.boundedFlow_eq_sum (compactResolvent_sliceOperator ht f.isFrame)
    (fun a => compactResolvent_sliceOperator (ht' a) (e a).isFrame)
    (K₀ := δ • ContinuousLinearMap.id ℝ _) (K₀' := fun a => δ • ContinuousLinearMap.id ℝ _)
    (fun v a => congrFun (map_smul V δ v) a) (smul_id_mem_symmOps δ)
    (term_restrict h hb hV hS ht ht' hβ hβ') (add_mem_symmOps
      (connectionTerm_mem_symmOps ht f.isFrame hβ) (operator_mem_symmOps ht hβ))
  refine (congrArg₂ (fun (m : ℤ) (r : ℝ) => (m : ℝ) - 2 * r) h1
    (chernSimons_eq_sum h hb hβ)).trans ?_
  simp only [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rfl

end Level

end FurtherProofs.PropertyP
