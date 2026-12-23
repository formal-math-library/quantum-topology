/-
Free variations of the almost complex structure of a cobordism.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.LocalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariationFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedFields
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearCobordisms

/-!
# Free variations between the ends of a cobordism

A bounded open set of long covectors carries countably many fields of antilinear maps whose sums
have all values at its points: small multiples of the antilinear parts of the vectors of a basis,
cut off to the sets of a countable basis of the topology.  Between the ends of a cobordism such
fields change its structure, and the varied structures are cobordisms with the same ends.

## Main results

* `KnotContact.exists_isLocalFamily`
* `KnotContact.Cobordism.exists_isLocalFamily`
-/

open Set Topology
open scoped ContDiff
open FloerAnalysis (HasUniformDerivBounds)

noncomputable section

namespace KnotContact

open Compactness (Target punctured fibreScaling)

/-- The derivatives of a function on an open set are bounded if it is zero near all points off a
compact set. -/
theorem exists_norm_iteratedFDerivWithin_le_of_isCompact {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {U s K : Set X}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hs : IsOpen s) (hK : IsCompact K) (hKU : K ⊆ U)
    (h0 : ∀ x ∈ s, x ∉ K → F =ᶠ[𝓝 x] 0) (k : ℕ) :
    ∃ C, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k F s x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn).mono hKU :
      ContinuousOn (iteratedFDerivWithin ℝ k F U) K)
  refine ⟨max C 0, fun x hx => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen k hs hx]
  by_cases hxK : x ∈ K
  · rw [← iteratedFDerivWithin_of_isOpen k hU (hKU hxK)]
    exact (hC x hxK).trans (le_max_left _ _)
  · rw [((h0 x hx hxK).iteratedFDeriv ℝ k).eq_of_nhds]
    simp

/-- Small multiples of countably many fields over a bounded part of space have uniformly bounded
derivatives at all scales, if each of them is seen at scales between `a` and `b`. -/
theorem exists_hasUniformDerivBounds_rescale {F : ℕ → Phase → Phase →L[ℝ] Phase} {R a b : ℝ}
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) {x | x.2 ≠ 0})
    (h0 : ∀ i (x : Phase), x.2 ≠ 0 → R < ‖x.1‖ → F i x = 0) (ha : 0 < a)
    (hs : ∀ i, ∀ c > 0, ∃ c' ∈ Icc a b,
      EqOn (rescale c (F i)) (rescale c' (F i)) {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2})
    {δ : ℕ → ℝ} (hδ : ∀ i, 0 < δ i) : ∃ c : ℕ → ℝ, (∀ i, 0 < c i ∧ c i ≤ δ i) ∧
      HasUniformDerivBounds ⊤ (fun (p : ℕ × Ioi (0 : ℝ)) x => c p.1 • rescale p.2 (F p.1) x)
        {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} := by
  have hS := IsVariedFamily.isOpen_shell
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ punctured) := isOpen_Ioi.prod Compactness.isOpen_punctured
  have hG i : ContDiffOn ℝ ∞ (fun y : ℝ × Phase => rescale y.1 (F i) y.2)
      (Ioi (0 : ℝ) ×ˢ punctured) :=
    (Target.contDiffOn_scale (T := ⟨F i, fun _ => 0⟩) (hF i) contDiffOn_const).1
  -- the scales between `a` and `b` and the bounded part of space
  set S : Set (ℝ × Phase) := Ioo (a / 2) (b + 1) ×ˢ {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2}
  have hS' : IsOpen S := isOpen_Ioo.prod hS
  have hSU : S ⊆ Ioi (0 : ℝ) ×ˢ punctured := fun y hy =>
    ⟨(half_pos ha).trans hy.1.1, norm_pos_iff.1 (one_half_pos.trans hy.2.1)⟩
  set K : Set (ℝ × Phase) := Icc (a / 2) (b + 1) ×ˢ (Metric.closedBall (0 : Space) R ×ˢ
    (Metric.closedBall (0 : Space) 2 ∩ {p | 1 / 2 ≤ ‖p‖}))
  have hK : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)))
  have hKU : K ⊆ Ioi (0 : ℝ) ×ˢ punctured := fun y hy =>
    ⟨(half_pos ha).trans_le hy.1.1, norm_pos_iff.1 (one_half_pos.trans_le hy.2.2.2)⟩
  have hfar i (y : ℝ × Phase) (hy : y ∈ S) (hyK : y ∉ K) :
      (fun y => rescale y.1 (F i) y.2) =ᶠ[𝓝 y] 0 := by
    have h1 : R < ‖y.2.1‖ := by
      by_contra h
      exact hyK ⟨Ioo_subset_Icc_self hy.1, by simpa using h, by simpa using hy.2.2.le, hy.2.1.le⟩
    filter_upwards [(hU.inter (isOpen_lt continuous_const continuous_snd.fst.norm)).mem_nhds
      ⟨hSU hy, h1⟩] with z hz
    have h2 : F i (scaleFibre z.1 z.2) = 0 := h0 i _ (smul_ne_zero (ne_of_gt hz.1.1) hz.1.2) hz.2
    simp [rescale, h2]
  obtain ⟨c, hc, hcb⟩ := exists_hasUniformDerivBounds hS'.uniqueDiffOn (fun i => (hG i).mono hSU)
    (fun i => exists_norm_iteratedFDerivWithin_le_of_isCompact (hG i) hU hS' hK hKU (hfar i)) hδ
  choose σ hσ hσs using fun p : ℕ × Ioi (0 : ℝ) => hs p.1 p.2 p.2.2
  refine ⟨c, hc, ((hcb.comp_index fun p : ℕ × Ioi (0 : ℝ) => p.1).comp_affine hS'.uniqueDiffOn
    hS.uniqueDiffOn (fun _ => ContinuousLinearMap.inr ℝ ℝ Phase) (fun p => (σ p, 0))
      (fun _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ Phase) fun p x hx => ?_).congr
        fun p x hx => ?_⟩
  · have h1 := hσ p
    simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hx⟩
  · simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
    rw [hσs p hx]

variable {J W : Phase → Phase →L[ℝ] Phase}

/-- Over a compact set a field of maps of norm less than one may be changed a little. -/
theorem exists_pairing_add_lt (hJ : ContinuousOn J punctured) (hW : ContinuousOn W punctured)
    {K : Set Phase} (hK : IsCompact K) (hK0 : K ⊆ punctured) (hc : ∀ x ∈ K, ∀ v, v ≠ 0 →
      liouvillePairing (W x v) (J x (W x v)) < liouvillePairing v (J x v)) :
    ∃ ε > 0, ∀ x ∈ K, ∀ S : Phase →L[ℝ] Phase, ‖S‖ < ε → ∀ v, v ≠ 0 →
      liouvillePairing ((W x + S) v) (J x ((W x + S) v)) < liouvillePairing v (J x v) := by
  let D : Set ((Phase × Phase) × (Phase →L[ℝ] Phase)) := {y | y.1.1 ∈ punctured}
  have hD : IsOpen D := Compactness.isOpen_punctured.preimage continuous_fst.fst
  have hp : Continuous fun y : Phase × Phase => liouvillePairing y.1 y.2 :=
    (continuous_fst.snd.inner continuous_snd.fst).sub (continuous_snd.snd.inner continuous_fst.fst)
  have hJ' : ContinuousOn (fun y => J y.1.1) D := hJ.comp continuousOn_fst.fst fun y hy => hy
  have hW' : ContinuousOn (fun y => W y.1.1) D := hW.comp continuousOn_fst.fst fun y hy => hy
  have h1 : ContinuousOn (fun y : (Phase × Phase) × (Phase →L[ℝ] Phase) =>
      (W y.1.1 + y.2) y.1.2) D := (hW'.add continuousOn_snd).clm_apply continuousOn_fst.snd
  have h2 := (hp.comp_continuousOn (continuousOn_fst.snd.prodMk
    (hJ'.clm_apply continuousOn_fst.snd))).sub (hp.comp_continuousOn (h1.prodMk (hJ'.clm_apply h1)))
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma
    (hK.prod (isCompact_sphere (0 : Phase) 1)) (isCompact_singleton (x := (0 : Phase →L[ℝ] Phase)))
    (h2.isOpen_inter_preimage hD (isOpen_Ioi (a := 0))) (by
      rintro ⟨⟨x, v⟩, S⟩ ⟨⟨hx, hv⟩, rfl⟩
      refine ⟨hK0 hx, ?_⟩
      have h3 := hc x hx v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)
      rw [← add_zero (W x)] at h3
      exact sub_pos.2 h3)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hB 0 (hB0 rfl)
  refine ⟨ε, hε, fun x hx S hS v hv => ?_⟩
  obtain ⟨r, hr, w, hw, rfl⟩ : ∃ r > (0 : ℝ), ∃ w ∈ Metric.sphere (0 : Phase) 1, v = r • w := by
    have hr := norm_pos_iff.2 hv
    exact ⟨‖v‖, hr, ‖v‖⁻¹ • v, by simp [norm_smul, hr.ne'], (smul_inv_smul₀ hr.ne' v).symm⟩
  have h3 : ((x, w), S) ∈ A ×ˢ B := ⟨hA ⟨hx, hw⟩, hb (mem_ball_zero_iff.2 hS)⟩
  have h4 := inter_subset_right (hAB h3)
  have h5 : liouvillePairing ((W x + S) w) (J x ((W x + S) w)) < liouvillePairing w (J x w) :=
    sub_pos.1 h4
  rw [map_smul, map_smul, map_smul, liouvillePairing_smul_left, liouvillePairing_smul_right,
    liouvillePairing_smul_left, liouvillePairing_smul_right]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h5 hr) hr

/-- Twice the antilinear part of an endomorphism. -/
def antilinearField (J : Phase → Phase →L[ℝ] Phase) (A : Phase →L[ℝ] Phase) (x : Phase) :
    Phase →L[ℝ] Phase :=
  A + (J x).comp (A.comp (J x))

/-- Some endomorphism has an antilinear part with a given value. -/
theorem exists_antilinearField_apply_eq (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0)
    {e : Phase} (he : e ≠ 0) (v : Phase) : ∃ A, antilinearField J A x e = v := by
  have h := hJ.isCompatible hx
  have h1 := h.pairing_pos e he
  let a : Phase →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun w => liouvillePairing w (J x e) / liouvillePairing e (J x e)
      map_add' := fun w w' => by rw [liouvillePairing_add_left, add_div]
      map_smul' := fun c w => by
        rw [liouvillePairing_smul_left, mul_div_assoc, RingHom.id_apply, smul_eq_mul] }
  have h2 : a e = 1 := div_self h1.ne'
  have h3 : a (J x e) = 0 := by
    have h4 := liouvillePairing_swap (J x e) (J x e)
    exact div_eq_zero_iff.2 (.inl (by linarith))
  exact ⟨a.smulRight v, by simp [antilinearField, h2, h3]⟩

theorem antilinearField_apply (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0)
    (A : Phase →L[ℝ] Phase) (v : Phase) :
    antilinearField J A x (J x v) = -J x (antilinearField J A x v) := by
  simp [antilinearField, hJ.apply_apply x hx]

theorem contDiffOn_antilinearField (hJ : IsCylindrical J) (A : Phase →L[ℝ] Phase) :
    ContDiffOn ℝ ∞ (antilinearField J A) punctured :=
  contDiffOn_const.add (hJ.contDiffOn.clm_comp (contDiffOn_const.clm_comp hJ.contDiffOn))

theorem antilinearField_eq_sum {ι : Type*} [Fintype ι] (E : Module.Basis ι ℝ (Phase →L[ℝ] Phase))
    (A : Phase →L[ℝ] Phase) (x : Phase) :
    antilinearField J A x = ∑ i, E.repr A i • antilinearField J (E i) x := by
  let T : (Phase →L[ℝ] Phase) →ₗ[ℝ] Phase →L[ℝ] Phase :=
    { toFun := fun A => antilinearField J A x
      map_add' := fun A B => by
        simp only [antilinearField, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
        abel
      map_smul' := fun c A => by
        simp only [antilinearField, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          RingHom.id_apply, smul_add] }
  have h := congrArg T (E.sum_repr A)
  rw [map_sum] at h
  exact h.symm.trans (Finset.sum_congr rfl fun i _ => map_smul T _ _)

/-- The structure of a smooth field is smooth. -/
theorem contDiffOn_vary {s : Set Phase} (hJ : ContDiffOn ℝ ∞ J s) (hW : ContDiffOn ℝ ∞ W s)
    (h : ∀ x ∈ s, IsContraction (J x) (W x)) : ContDiffOn ℝ ∞ (vary J W) s :=
  (contDiffOn_inverse (contDiffOn_const.sub hW) fun x hx => (h x hx).isInvertible_sub).clm_comp
    ((contDiffOn_const.add hW).clm_comp hJ)

theorem combine_eq_zero_of_forall {μ : ℕ → Phase → Phase →L[ℝ] Phase} {x : Phase} (t : Parameters)
    (h : ∀ i, μ i x = 0) : combine μ t x = 0 :=
  (tsum_congr fun i => (congrArg (t i • ·) (h i)).trans
    (smul_zero (A := Phase →L[ℝ] Phase) (t i : ℝ))).trans tsum_zero

/-- The sums of small antilinear maps are small and antilinear. -/
theorem norm_combine_lt {μ : ℕ → Phase → Phase →L[ℝ] Phase} {x : Phase} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i, ‖μ i x‖ ≤ ε) (hJ : ∀ i v, μ i x (J x v) = -J x (μ i x v)) {t : Parameters}
    (ht : ‖t‖ < 1) : ‖combine μ t x‖ < ε ∧
      ∀ v, combine μ t x (J x v) = -J x (combine μ t x v) := by
  have h1 : ∀ i, ‖t i • μ i x‖ ≤ ε * ‖t i‖ := fun i => by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
  have h2 : Summable fun i => t i • μ i x := .of_norm_bounded ((summable_norm_lp t).mul_left ε) h1
  constructor
  · refine (tsum_of_norm_bounded ((summable_norm_lp t).mul_left ε).hasSum h1).trans_lt ?_
    rw [tsum_mul_left, tsum_norm_lp]
    exact mul_lt_of_lt_one_right hε ht
  · intro v
    have h3 (w : Phase) : HasSum (fun i => t i • μ i x w) (combine μ t x w) :=
      h2.hasSum.mapL (ContinuousLinearMap.apply ℝ Phase w)
    have h4 := ((h3 v).mapL (J x)).neg
    simp only [map_smul, ← smul_neg, ← hJ] at h4
    exact (h3 _).unique h4

/-- An open set carries countably many fields of antilinear maps such that the sums of any multiples
of them have all values at its points. -/
theorem exists_antilinearFields (hJ : IsCylindrical J) {O : Set Phase} (hO : IsOpen O)
    (hO0 : O ⊆ punctured) : ∃ F : ℕ → Phase → Phase →L[ℝ] Phase,
      (∀ i, ContDiffOn ℝ ∞ (F i) punctured) ∧ (∀ i, ∀ x ∉ O, ∀ᶠ y in 𝓝 x, F i y = 0) ∧
      (∀ i, ∀ x ∈ punctured, ∀ v, F i x (J x v) = -J x (F i x v)) ∧
      ∀ c : ℕ → ℝ, (∀ i, c i ≠ 0) → ∀ x ∈ O, ∀ e ≠ 0, ∀ v : Phase,
        ∃ ν : Phase → Phase →L[ℝ] Phase, ContinuousAt ν x ∧ ν x e = v ∧ ∀ V ∈ 𝓝 x,
          ∃ (β : Phase → ℝ) (t : Parameters), Continuous β ∧ (∀ y, 0 ≤ β y) ∧ 0 < β x ∧
            (∀ y, β y ≠ 0 → y ∈ V) ∧ ∀ y, combine (fun i x => c i • F i x) t y = β y • ν y := by
  -- smooth functions which are positive on the sets of a basis
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis Phase
  have h1 := fun U : B => (hB.isOpen U.2 |>.inter
    (isOpen_const : IsOpen {_x | closure (U : Set Phase) ⊆ O})).exists_contDiff_support_eq (n := ⊤)
  choose f hfs hf hfr using h1
  have hf0 : ∀ U x, 0 ≤ f U x := fun U x => (hfr U (mem_range_self x)).1
  have hf1 : ∀ U y, f U y ≠ 0 ↔ y ∈ (U : Set Phase) ∧ closure (U : Set Phase) ⊆ O := fun U y =>
    Set.ext_iff.1 (hfs U) y
  have hfO : ∀ U, ∀ x ∉ O, ∀ᶠ y in 𝓝 x, f U y = 0 := fun U x hx => by
    by_cases hU : closure (U : Set Phase) ⊆ O
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hU h)] with y hy
      exact not_not.1 fun h => hy (subset_closure ((hf1 U y).1 h).1)
    · exact .of_forall fun y => not_not.1 fun h => hU ((hf1 U y).1 h).2
  -- the fields
  let E := Module.finBasis ℝ (Phase →L[ℝ] Phase)
  let F : B × Fin (Module.finrank ℝ (Phase →L[ℝ] Phase)) → Phase → Phase →L[ℝ] Phase :=
    fun p x => f p.1 x • antilinearField J (E p.2) x
  have : Countable B := hBc.to_subtype
  have : Nonempty B := by
    obtain ⟨U, hU, -⟩ := hB.exists_subset_of_mem_open (mem_univ (0 : Phase)) isOpen_univ
    exact ⟨⟨U, hU⟩⟩
  have : Nonempty (Fin (Module.finrank ℝ (Phase →L[ℝ] Phase))) :=
    Fin.pos_iff_nonempty.1 Module.finrank_pos
  obtain ⟨φ, hφ⟩ := exists_surjective_nat (B × Fin (Module.finrank ℝ (Phase →L[ℝ] Phase)))
  refine ⟨fun i => F (φ i), fun i => (hf _).contDiffOn.fun_smul (contDiffOn_antilinearField hJ _),
    fun i x hx => (hfO (φ i).1 x hx).mono fun y hy =>
      (congrArg (· • antilinearField J (E (φ i).2) y) hy).trans
        (zero_smul ℝ (antilinearField J (E (φ i).2) y)), fun i x hx v => ?_,
    fun c hc x hx e he v => ?_⟩
  · simp only [F, smul_apply, antilinearField_apply hJ hx, smul_neg, map_smul]
  obtain ⟨A, hA⟩ := exists_antilinearField_apply_eq hJ (hO0 hx) he v
  refine ⟨antilinearField J A, (contDiffOn_antilinearField hJ A).continuousOn.continuousAt
    (Compactness.isOpen_punctured.mem_nhds (hO0 hx)), hA, fun V hV => ?_⟩
  obtain ⟨U, hU, hxU, hUV⟩ := hB.exists_closure_subset (Filter.inter_mem (hO.mem_nhds hx) hV)
  choose N hN using fun j => hφ (⟨U, hU⟩, j)
  obtain ⟨t, ht⟩ := exists_combine_eq (fun i x => c i • F (φ i) x) N
    fun j => E.repr A j * (c (N j))⁻¹
  refine ⟨f ⟨U, hU⟩, t, (hf _).continuous, hf0 _, (hf0 _ _).lt_of_ne'
    ((hf1 _ _).2 ⟨hxU, fun y hy => (hUV hy).1⟩),
      fun y hy => (hUV (subset_closure ((hf1 _ _).1 hy).1)).2, fun y => ?_⟩
  rw [ht, antilinearField_eq_sum E, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : F (φ (N j)) y = f ⟨U, hU⟩ y • antilinearField J (E j) y := by rw [hN]
  rw [h2, smul_smul, smul_smul, smul_smul, inv_mul_cancel_right₀ (hc _), mul_comm]

/-- **Free variations.**  A bounded open set of long covectors carries countably many fields of
antilinear maps with all values at its points. -/
theorem exists_isLocalFamily (hJ : IsCylindrical J) (hW : ContDiffOn ℝ ∞ W punctured)
    (hc : ∀ x : Phase, x.2 ≠ 0 → IsContraction (J x) (W x))
    (hb : HasUniformDerivBounds ⊤ (fun c : Ioi (0 : ℝ) => rescale c W)
      {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2}) {O : Set Phase} (hO : IsOpen O)
    (hO' : Bornology.IsBounded O) (h1 : ∀ x ∈ O, 1 < ‖x.2‖) : ∃ μ, IsLocalFamily J W O μ := by
  obtain ⟨R, hR⟩ := hO'.exists_norm_le
  have h1' : closure O ⊆ punctured := fun x hx => norm_pos_iff.1 (one_pos.trans_le
    (closure_minimal (fun y hy => (h1 y hy).le) (isClosed_le continuous_const continuous_snd.norm)
      hx))
  obtain ⟨ε, hε, hεO⟩ := exists_pairing_add_lt hJ.contDiffOn.continuousOn hW.continuousOn
    hO'.isCompact_closure h1' fun x hx => (hc x (h1' hx)).pairing_lt
  obtain ⟨F, hFs, hFO, hFJ, hFr⟩ := exists_antilinearFields hJ hO (subset_closure.trans h1')
  choose M hM using fun i => hO'.isCompact_closure.exists_bound_of_continuousOn
    ((hFs i).continuousOn.mono h1')
  have hout : ∀ c : ℝ, 0 < c → c ∉ Icc (1 / 2) (max (1 / 2) (2 * R)) ∨ c = 1 / 2 → ∀ i,
      ∀ x ∈ {x : Phase | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2}, rescale c (F i) x = 0 := by
    intro c hc h i x hx
    have h2 : scaleFibre c x ∉ O := fun hO => by
      have h3 := h1 _ hO
      have h4 := (norm_snd_le (scaleFibre c x)).trans (hR _ hO)
      have h5 : ‖(scaleFibre c x).2‖ = c * ‖x.2‖ := by
        rw [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le]
      rw [h5] at h3 h4
      have h6 : 1 / 2 < c := by nlinarith [hx.2]
      refine h.elim (fun h => h ⟨h6.le, le_max_of_le_right ?_⟩) h6.ne'
      nlinarith [hx.1]
    have h3 : F i (scaleFibre c x) = 0 := (hFO _ _ h2).self_of_nhds
    simp [rescale, h3]
  obtain ⟨c, hc', hcb⟩ := exists_hasUniformDerivBounds_rescale (R := R)
    (a := 1 / 2) (b := max (1 / 2) (2 * R)) hFs (fun i x hx hxR =>
      (hFO _ x fun h => hxR.not_ge ((norm_fst_le x).trans (hR x h))).self_of_nhds) one_half_pos
    (fun i c hc => by
      by_cases h : c ∈ Icc (1 / 2) (max (1 / 2) (2 * R))
      · exact ⟨c, h, fun _ _ => rfl⟩
      · exact ⟨1 / 2, left_mem_Icc.2 (le_max_left _ _), fun x hx =>
          (hout c hc (.inl h) i x hx).trans (hout _ one_half_pos (.inr rfl) i x hx).symm⟩)
    (δ := fun i => ε / (|M i| + 1)) fun i => by positivity
  have hzero : ∀ i, ∀ x ∉ O, ∀ᶠ y in 𝓝 x, c i • F i y = 0 := fun i x hx =>
    (hFO i x hx).mono fun y hy => (congrArg (c i • ·) hy).trans
      (smul_zero (A := Phase →L[ℝ] Phase) (c i))
  refine ⟨fun i x => c i • F i x, ⟨hJ, ?_, fun t ht x hx => ?_⟩,
    fun i x hx _ => hzero i x hx, fun x hx e he v => ?_⟩
  · -- the bounds
    have h2 : HasUniformDerivBounds ⊤ (fun p : ℕ × Ioi (0 : ℝ) =>
        rescale p.2 fun x => c p.1 • F p.1 x) {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} :=
      hcb.congr fun p x _ => by
        refine ContinuousLinearMap.ext fun v => ?_
        simp [rescale]
    refine ⟨?_, fun k hk => ?_⟩
    · rintro ⟨_ | i, r⟩
      exacts [hb.1 r, h2.1 (i, r)]
    · obtain ⟨C, hC⟩ := hb.2 k hk
      obtain ⟨C', hC'⟩ := h2.2 k hk
      refine ⟨max C C', ?_⟩
      rintro ⟨_ | i, r⟩ x hx
      exacts [(hC r x hx).trans (le_max_left _ _), (hC' (i, r) x hx).trans (le_max_right _ _)]
  · -- the sums are small
    by_cases hxO : x ∈ O
    · have h2 : ∀ i, ‖c i • F i x‖ ≤ ε := fun i => by
        rw [norm_smul, Real.norm_of_nonneg (hc' i).1.le]
        refine (mul_le_mul (hc' i).2 ((hM i x (subset_closure hxO)).trans ((le_abs_self _).trans
          (lt_add_one _).le)) (norm_nonneg _) (by positivity)).trans_eq ?_
        exact div_mul_cancel₀ _ (by positivity)
      obtain ⟨h3, h4⟩ := norm_combine_lt (μ := fun i x => c i • F i x) hε h2 (J := J)
        (fun i v => by simp only [smul_apply, hFJ i x hx, map_smul, smul_neg]) ht
      refine ⟨fun v => ?_, hεO x (subset_closure hxO) _ h3⟩
      rw [add_apply, add_apply, h4, (hc x hx).anticommute, map_add, neg_add]
    · rw [combine_eq_zero_of_forall t fun i => (hzero i x hxO).self_of_nhds, add_zero]
      exact hc x hx
  · obtain ⟨ν, h2, h3, h4⟩ := hFr c (fun i => (hc' i).1.ne') x hx e he v
    refine ⟨ν, h2, h3, fun V hV => ?_⟩
    obtain ⟨β, t, h5, h6, h7, h8, h9⟩ := h4 V hV
    exact ⟨β, t, h5.continuousOn, h6, h7, h8, fun y _ => h9 y⟩

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)

/-- The structures of the cobordism and of its lower end agree far away. -/
theorem exists_acs_eq (hJ₀ : IsCylindrical J₀) :
    ∃ R : ℝ, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → C.acs x = J₀ x := by
  obtain ⟨R, hR⟩ := C.far
  refine ⟨R, fun x hx hxR => ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨r, hr, y, hy, rfl⟩ : ∃ r > 0, ∃ y : Phase, ‖y.2‖ = 1 ∧ x = scaleFibre r y :=
    ⟨‖x.2‖, norm_pos_iff.2 hx, scaleFibre ‖x.2‖⁻¹ x, norm_smul_inv_norm hx,
      (scaleFibre_inv (norm_ne_zero_iff.2 hx) x).symm⟩
  obtain ⟨w, rfl⟩ : ∃ w, v = scaleFibre r w := ⟨scaleFibre r⁻¹ v, (scaleFibre_inv hr.ne' v).symm⟩
  have hy0 : y.2 ≠ 0 := norm_ne_zero_iff.1 (hy ▸ one_ne_zero)
  have h1 : J₀ (scaleFibre r y) (scaleFibre r w) = scaleFibre r (J₀ y w) :=
    hJ₀.apply_scale y r hy0 hr w
  rw [h1, ← C.lower y hy0 hy.le, (hR _ hx hxR).2, (hR y hy0 hxR).2, hy]
  simp [scaleFibre, norm_smul, hy, abs_of_pos hr, hr.ne']

variable (hJ₀ : IsCylindrical J₀)
include hJ₀

theorem contDiffOn_cayley_acs : ContDiffOn ℝ ∞ (fun x => cayley (J₀ x) (C.acs x)) punctured :=
  contDiffOn_cayley.comp (hJ₀.contDiffOn.prodMk C.contDiffOn) fun _ hx =>
    (hJ₀.isCompatible hx).isInvertible_add (C.isTamed hx)

/-- The Cayley transforms of the structure of a cobordism have the same bounds at all scales. -/
theorem hasUniformDerivBounds_cayley_acs (hJ₁ : IsCylindrical J₁) : HasUniformDerivBounds ⊤
    (fun c : Ioi (0 : ℝ) => rescale c fun x => cayley (J₀ x) (C.acs x))
      {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} := by
  obtain ⟨R, hR⟩ := C.exists_acs_eq hJ₀
  obtain ⟨m, hm, hmC⟩ := Compactness.exists_mul_norm_le C
  have hW := C.contDiffOn_cayley_acs hJ₀
  -- the two ends
  have hlow : ∀ c > 0, c ≤ 1 / 2 → ∀ x ∈ {x : Phase | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2},
      rescale c (fun x => cayley (J₀ x) (C.acs x)) x = 0 := fun c hc h x hx => by
    have h1 : (scaleFibre c x).2 ≠ 0 :=
      smul_ne_zero (ne_of_gt hc) (norm_pos_iff.1 (one_half_pos.trans hx.1))
    have h2 : ‖(scaleFibre c x).2‖ ≤ 1 := by
      rw [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le]
      nlinarith [hx.1, hx.2]
    simp [rescale, C.lower _ h1 h2, cayley_self]
  have hup : ∀ c > 0, 2 * C.ratio / m ≤ c → ∀ x ∈ {x : Phase | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2},
      rescale c (fun x => cayley (J₀ x) (C.acs x)) x =
        cayley (J₀ x) (pullBack (cotangentLift C.map) J₁ x) := fun c hc h x hx => by
    have hx0 : x.2 ≠ 0 := norm_pos_iff.1 (one_half_pos.trans hx.1)
    have hcx : (scaleFibre c x).2 ≠ 0 := smul_ne_zero (ne_of_gt hc) hx0
    have h1 : C.ratio ≤ ‖(cotangentLift C.map (scaleFibre c x)).2‖ := by
      refine le_trans ?_ (hmC _)
      rw [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le]
      rw [div_le_iff₀ hm] at h
      nlinarith [hx.1, mul_pos hc hm]
    have h2 := cayley_comp (hJ₀.isCompatible hx0) (hJ₀.isCompatible hcx)
      (isTamed_pullBack C.map (hJ₁.isTamed (cotangentLift_snd_ne_zero C.map hx0)))
      (isTamed_pullBack C.map (hJ₁.isTamed (cotangentLift_snd_ne_zero C.map hcx)))
      (hJ₀.comp_fibreScaling hc hx0) (hJ₁.pullBack_comp_fibreScaling C.map hc hx0)
    rw [rescale, C.upper _ h1, h2, ← ContinuousLinearMap.comp_assoc]
    exact ContinuousLinearMap.ext fun v => Compactness.scaleFibre_inv_scaleFibre hc.ne'
      (cayley (J₀ x) (pullBack (cotangentLift C.map) J₁ x) v)
  obtain ⟨c, hc, hcb⟩ := exists_hasUniformDerivBounds_rescale (R := R)
    (a := 1 / 2) (b := max (1 / 2) (2 * C.ratio / m)) (fun _ : ℕ => hW) (fun _ x hx hxR => by
      rw [hR x hx hxR.le, cayley_self]) one_half_pos (fun _ c hc => by
      rcases le_or_gt c (1 / 2) with h | h
      · exact ⟨1 / 2, left_mem_Icc.2 (le_max_left _ _), fun x hx => (hlow c hc h x hx).trans
          (hlow _ one_half_pos le_rfl x hx).symm⟩
      rcases le_or_gt c (max (1 / 2) (2 * C.ratio / m)) with h' | h'
      · exact ⟨c, ⟨h.le, h'⟩, fun _ _ => rfl⟩
      · exact ⟨_, right_mem_Icc.2 (le_max_left _ _), fun x hx =>
          (hup c hc ((le_max_right _ _).trans h'.le) x hx).trans
            (hup _ (lt_max_of_lt_left one_half_pos) (le_max_right _ _) x hx).symm⟩)
    (δ := fun _ => 1) fun _ => one_pos
  refine ((hcb.comp_index fun r => (0, r)).clm_comp ((c 0)⁻¹ • ContinuousLinearMap.id ℝ _)
    IsVariedFamily.isOpen_shell.uniqueDiffOn).congr fun r x _ =>
      (inv_smul_smul₀ (hc 0).1.ne' _).symm

/-- **Enough changes of a cobordism.**  In a bounded open set between the ends of a cobordism its
structure can be varied freely, and the varied structures are cobordisms with the same ends. -/
theorem exists_isLocalFamily (hJ₁ : IsCylindrical J₁) {O : Set Phase} (hO : IsOpen O)
    (hb : Bornology.IsBounded O)
    (hm : ∀ x ∈ O, 1 < ‖x.2‖ ∧ ‖(cotangentLift C.map x).2‖ < C.ratio) :
    ∃ μ, IsLocalFamily J₀ (fun x => cayley (J₀ x) (C.acs x)) O μ ∧ ∀ t : Parameters, ‖t‖ < 1 →
      ∃ C' : Cobordism K₀ p₀ J₀ K₁ p₁ J₁, C'.map = C.map ∧ C'.ratio = C.ratio ∧
        C'.acs = vary J₀ ((fun x => cayley (J₀ x) (C.acs x)) + combine μ t) := by
  obtain ⟨μ, hμ⟩ := KnotContact.exists_isLocalFamily hJ₀ (C.contDiffOn_cayley_acs hJ₀)
    (fun x hx => (hJ₀.isCompatible hx).isContraction_cayley (C.isTamed hx))
      (C.hasUniformDerivBounds_cayley_acs hJ₀ hJ₁) hO hb fun x hx => (hm x hx).1
  refine ⟨μ, hμ, fun t ht => ?_⟩
  set W : Phase → Phase →L[ℝ] Phase := fun x => cayley (J₀ x) (C.acs x)
  have h1 (x : Phase) (hx : x.2 ≠ 0) : IsTamed (vary J₀ (W + combine μ t) x) :=
    (hJ₀.isCompatible hx).isTamed_uncayley (hμ.isContraction t ht x hx)
  -- nothing changes at the ends and far away
  have h2 (x : Phase) (hx : x.2 ≠ 0) (hxO : x ∉ O) : vary J₀ (W + combine μ t) x = C.acs x := by
    have h3 := combine_eq_zero_of_forall t fun i =>
      (hμ.eventually_eq_zero i x hxO hx).self_of_nhds
    rw [vary, Pi.add_apply, h3, add_zero]
    exact (hJ₀.isCompatible hx).uncayley_cayley (C.isTamed hx)
  have h3 := contDiffOn_vary hJ₀.contDiffOn (hμ.contDiffOn_base.add (hμ.contDiffOn_combine t))
    (hμ.isContraction t ht)
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨R', hR'⟩ := C.far
  refine ⟨{
    map := C.map
    map_knot := C.map_knot
    map_point := C.map_point
    acs := vary J₀ (W + combine μ t)
    ratio := C.ratio
    lift_lt := C.lift_lt
    contDiffOn := h3
    apply_apply := fun x hx => (h1 x hx).apply_apply
    pairing_pos := fun x hx => (h1 x hx).pairing_pos
    lower := fun x hx hx1 => (h2 x hx fun h => (hm x h).1.not_ge hx1).trans (C.lower x hx hx1)
    upper := fun x hx => (h2 x (fun h => (C.lift_lt x (by simp [h])).not_ge hx) fun h =>
      (hm x h).2.not_ge hx).trans (C.upper x hx)
    far := ⟨max (R + 1) R', fun x hx hxR => ?_⟩ }, rfl, rfl, rfl⟩
  rw [h2 x hx fun h => ?_]
  · exact hR' x hx ((le_max_right _ _).trans hxR)
  · linarith [(le_max_left _ _).trans hxR, (norm_fst_le x).trans (hR x h)]

end Cobordism

end KnotContact

end
