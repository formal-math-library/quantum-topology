/-
Countable families of variations of cylindrical structures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ContactFields

/-!
# Families of variations

An open cone over a bounded part of space carries countably many variations of a cylindrical
structure whose sums have all values at its points: small multiples of the symmetric antilinear
fields of the vectors of a basis, cut off to the sets of a countable basis of the topology.

## Main result

* `KnotContact.exists_isVariationFamily`
-/

open Set Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {J : Phase → Phase →L[ℝ] Phase}

/-- A small multiple of a field in the contact planes has norm at most one half. -/
theorem exists_pairing_le (hJ : IsCylindrical J) {F : Phase → Phase →L[ℝ] Phase}
    (hF : ContinuousOn F {x | x.2 ≠ 0}) (hs : ∀ (x : Phase) (c : ℝ), x.2 ≠ 0 → 0 < c →
      ∀ v : Phase, F (scaleFibre c x) (scaleFibre c v) = scaleFibre c (F x v)) {R : ℝ}
    (h0 : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → F x = 0) :
    ∃ δ > (0 : ℝ), ∀ c : ℝ, 0 ≤ c → c ≤ δ → ∀ x : Phase, x.2 ≠ 0 → ∀ v ∈ contactSpace x,
      4 * liouvillePairing (c • F x v) (J x (c • F x v)) ≤ liouvillePairing v (J x v) := by
  -- the unit vectors of the contact planes over a compact set
  have hp : Continuous fun y : Phase × Phase => liouvillePairing y.1 y.2 :=
    (continuous_fst.snd.inner continuous_snd.fst).sub (continuous_snd.snd.inner continuous_fst.fst)
  obtain ⟨S, hS, hSm⟩ : ∃ S : Set (Phase × Phase), IsCompact S ∧ ∀ y, y ∈ S ↔
      (‖y.1.1‖ ≤ R ∧ ‖y.1.2‖ = 1 ∧ ‖y.2‖ = 1) ∧ y.2 ∈ contactSpace y.1 := by
    have h1 := ((isCompact_closedBall (0 : Space) R).prod (isCompact_sphere (0 : Space) 1)).prod
      (isCompact_sphere (0 : Phase) 1)
    have h2 : IsClosed {y : Phase × Phase | ⟪y.1.2, y.2.1⟫ = 0} :=
      isClosed_eq (continuous_fst.snd.inner continuous_snd.fst) continuous_const
    have h3 : IsClosed {y : Phase × Phase | ⟪y.1.2, y.2.2⟫ = 0} :=
      isClosed_eq (continuous_fst.snd.inner continuous_snd.snd) continuous_const
    refine ⟨_, h1.inter_right (h2.inter h3), fun y => ?_⟩
    simp [contactSpace, and_assoc]
  have hS0 : ∀ y ∈ S, y.1.2 ≠ 0 := fun y hy => by
    rw [← norm_ne_zero_iff, ((hSm y).1 hy).1.2.1]
    exact one_ne_zero
  have hJS : ContinuousOn (fun y : Phase × Phase => J y.1) S :=
    hJ.contDiffOn.continuousOn.comp continuousOn_fst hS0
  have hFS : ContinuousOn (fun y : Phase × Phase => F y.1 y.2) S :=
    (hF.comp continuousOn_fst hS0).clm_apply continuousOn_snd
  have h1 : ContinuousOn (fun y : Phase × Phase => (y.2, J y.1 y.2)) S :=
    continuousOn_snd.prodMk (hJS.clm_apply continuousOn_snd)
  have h2 : ContinuousOn (fun y : Phase × Phase => (F y.1 y.2, J y.1 (F y.1 y.2))) S :=
    hFS.prodMk (hJS.clm_apply hFS)
  obtain ⟨m, hm, hm'⟩ := hS.exists_forall_le' (hp.comp_continuousOn h1) (a := 0) fun y hy =>
    hJ.pairing_pos _ (hS0 y hy) _ ((hSm y).1 hy).2 (norm_ne_zero_iff.1 (by
      rw [((hSm y).1 hy).1.2.2]
      exact one_ne_zero))
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hp.comp_continuousOn h2)
  refine ⟨min 1 (m / (4 * (|M| + 1))), by positivity, fun c hc hcδ x hx v hv => ?_⟩
  have hc1 := hcδ.trans (min_le_left _ _)
  have hc2 := (le_div_iff₀ (by positivity)).1 (hcδ.trans (min_le_right _ _))
  rw [map_smul, liouvillePairing_smul_left, liouvillePairing_smul_right]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [liouvillePairing]
  rcases lt_or_ge R ‖x.1‖ with hR | hR
  · rw [h0 x hx hR]
    simpa [liouvillePairing] using (hJ.pairing_pos x hx v hv hv0).le
  -- the vector is a multiple of one over the compact set
  have hr := norm_pos_iff.2 hx
  obtain ⟨r, hr0, x', v', rfl, rfl, hx1⟩ : ∃ r > 0, ∃ x' v', x = scaleFibre r x' ∧
      v = scaleFibre r v' ∧ ‖x'.2‖ = 1 := ⟨‖x.2‖, hr, scaleFibre ‖x.2‖⁻¹ x, scaleFibre ‖x.2‖⁻¹ v, by
    rw [scaleFibre_scaleFibre, mul_inv_cancel₀ hr.ne']
    simp [scaleFibre], by
    rw [scaleFibre_scaleFibre, mul_inv_cancel₀ hr.ne']
    simp [scaleFibre], by
    rw [scaleFibre, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']⟩
  have hx' : x'.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [hx1]; exact one_ne_zero)
  have hv0' : v' ≠ 0 := fun h => hv0 (by simp [h, scaleFibre])
  have hv' : v' ∈ contactSpace x' := by
    have h3 := hv.1
    have h4 := hv.2
    simp only [scaleFibre, real_inner_smul_left, real_inner_smul_right, mul_eq_zero, hr0.ne',
      false_or] at h3 h4
    exact ⟨h3, h4⟩
  have hJ' : ∀ v, J (scaleFibre r x') (scaleFibre r v) = scaleFibre r (J x' v) :=
    hJ.apply_scale x' r hx' hr0
  obtain ⟨t, ht, w, rfl, hw⟩ : ∃ t > (0 : ℝ), ∃ w, v' = t • w ∧ ‖w‖ = 1 :=
    ⟨‖v'‖, norm_pos_iff.2 hv0', ‖v'‖⁻¹ • v', by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0'), one_smul], by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0')]⟩
  have hw' : w ∈ contactSpace x' := by
    have h3 := hv'.1
    have h4 := hv'.2
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, mul_eq_zero, ht.ne',
      false_or] at h3 h4
    exact ⟨h3, h4⟩
  have hS' : (x', w) ∈ S := (hSm _).2 ⟨⟨hR, hx1, hw⟩, hw'⟩
  have h3 := hm' _ hS'
  have h4 := (le_abs_self _).trans ((hM _ hS').trans (le_abs_self M))
  rw [hs _ _ hx' hr0, hJ', hJ', liouvillePairing_scaleFibre, liouvillePairing_scaleFibre]
  simp only [map_smul, liouvillePairing_smul_left, liouvillePairing_smul_right]
  have h5 : 4 * (c * c * liouvillePairing (F x' w) (J x' (F x' w))) ≤
      liouvillePairing w (J x' w) := by
    refine le_trans ?_ h3
    refine le_trans ?_ hc2
    have h6 : c * c * liouvillePairing (F x' w) (J x' (F x' w)) ≤ c * 1 * |M| :=
      (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (by gcongr)
    linarith
  calc _ = r * (t * t) * (4 * (c * c * liouvillePairing (F x' w) (J x' (F x' w)))) := by ring
    _ ≤ r * (t * t) * liouvillePairing w (J x' w) := by gcongr
    _ = _ := by ring

/-- Small multiples of countably many functions have uniformly bounded derivatives. -/
theorem exists_hasUniformDerivBounds {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : ℕ → X → Y} {s : Set X} (hs : UniqueDiffOn ℝ s)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) s)
    (hb : ∀ i k, ∃ C, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k (g i) s x‖ ≤ C) {δ : ℕ → ℝ}
    (hδ : ∀ i, 0 < δ i) : ∃ c : ℕ → ℝ, (∀ i, 0 < c i ∧ c i ≤ δ i) ∧
      FloerAnalysis.HasUniformDerivBounds ⊤ (fun i x => c i • g i x) s := by
  choose C hC using hb
  have hpos : ∀ i, 0 < 1 + ∑ k ∈ Finset.range (i + 1), |C i k| := fun i => by positivity
  refine ⟨fun i => min (δ i) (1 + ∑ k ∈ Finset.range (i + 1), |C i k|)⁻¹,
    fun i => ⟨lt_min (hδ i) (inv_pos.2 (hpos i)), min_le_left _ _⟩, fun i => ?_, fun k _ =>
    ⟨1 + ∑ i ∈ Finset.range k, δ i * |C i k|, fun i x hx => ?_⟩⟩
  · exact contDiffOn_const.smul (hg i)
  · set c := min (δ i) (1 + ∑ k ∈ Finset.range (i + 1), |C i k|)⁻¹
    have hc : 0 < c := lt_min (hδ i) (inv_pos.2 (hpos i))
    have h1 : ‖iteratedFDerivWithin ℝ k (fun x => c • g i x) s x‖ ≤ c * |C i k| := by
      have h2 := iteratedFDerivWithin_const_smul_apply (a := c)
        (((hg i).of_le (by exact_mod_cast le_top) : ContDiffOn ℝ k (g i) s) x hx) hs hx
      rw [show (fun x => c • g i x) = c • g i from rfl, h2, norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left ((hC i k x hx).trans (le_abs_self _)) hc.le
    refine h1.trans ?_
    have h0 : ∀ i, 0 ≤ δ i * |C i k| := fun i => mul_nonneg (hδ i).le (abs_nonneg _)
    rcases lt_or_ge i k with hik | hik
    · have h2 := Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_range.2 hik)
      have h3 : c * |C i k| ≤ δ i * |C i k| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      linarith
    · have h2 := Finset.single_le_sum (f := fun k => |C i k|) (fun k _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hik))
      have h3 : c * |C i k| ≤ 1 := by
        calc c * |C i k| ≤ (1 + ∑ k ∈ Finset.range (i + 1), |C i k|)⁻¹ *
              (1 + ∑ k ∈ Finset.range (i + 1), |C i k|) := by
              gcongr
              · exact min_le_right _ _
              · linarith
          _ = 1 := inv_mul_cancel₀ (hpos i).ne'
      have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range k) => h0 i
      linarith

/-- The derivatives of a field over a bounded part of space are bounded. -/
theorem exists_norm_iteratedFDerivWithin_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Phase → Y} (hF : ContDiffOn ℝ ∞ F {x | x.2 ≠ 0}) {R : ℝ}
    (h0 : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → F x = 0) (k : ℕ) :
    ∃ C, ∀ x ∈ {x : Phase | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2},
      ‖iteratedFDerivWithin ℝ k F {x : Phase | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} x‖ ≤ C := by
  have hU : IsOpen {x : Phase | x.2 ≠ 0} := isOpen_compl_singleton.preimage continuous_snd
  have hs : IsOpen {x : Phase | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} :=
    (isOpen_lt continuous_const continuous_snd.norm).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hK : IsCompact (Metric.closedBall (0 : Space) R ×ˢ
      (Metric.closedBall (0 : Space) 2 ∩ {p | 1 / 2 ≤ ‖p‖})) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn).mono
      fun x hx => norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hx.2.2) : ContinuousOn
        (iteratedFDerivWithin ℝ k F {x | x.2 ≠ 0}) _)
  refine ⟨max C 0, fun x hx => ?_⟩
  have hx0 : x.2 ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) hx.1)
  rcases lt_or_ge R ‖x.1‖ with hR | hR
  · have h1 : F =ᶠ[𝓝[{x : Phase | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2}] x] 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hU.inter (isOpen_lt continuous_const
        continuous_fst.norm)).mem_nhds ⟨hx0, hR⟩)] with y hy
      exact h0 y hy.1 hy.2
    rw [h1.iteratedFDerivWithin_eq (h0 x hx0 hR)]
    simp
  · rw [iteratedFDerivWithin_of_isOpen k hs hx, ← iteratedFDerivWithin_of_isOpen k hU hx0]
    exact (hC x ⟨by simpa using hR, by simpa using hx.2.le, hx.1.le⟩).trans (le_max_left _ _)

/-- Finite sums of the fields of a family. -/
theorem exists_combine_eq {ι : Type*} [Fintype ι] (μ : ℕ → Phase → Phase →L[ℝ] Phase) (N : ι → ℕ)
    (a : ι → ℝ) : ∃ t : Parameters, ∀ y, combine μ t y = ∑ p, a p • μ (N p) y := by
  let t : Parameters := ∑ p, lp.single 1 (N p) (a p)
  have h1 : ∀ n, (t n : ℝ) = ∑ p, if n = N p then a p else 0 := fun n => by
    refine (congrFun (lp.coeFn_sum _ _) n).trans ((Finset.sum_apply _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun p _ => Pi.single_apply (N p) (a p) n
  refine ⟨t, fun y => ?_⟩
  have h2 : ∀ p, HasSum (fun n => (if n = N p then a p else 0) • μ n y) (a p • μ (N p) y) :=
    fun p => by
      have h3 := hasSum_single (f := fun n => (if n = N p then a p else 0) • μ n y) (N p)
        fun n hn => by
          rw [if_neg hn]
          exact zero_smul ℝ (μ n y)
      rwa [if_pos rfl] at h3
  refine Eq.trans (tsum_congr fun n => ?_) (hasSum_sum fun p _ => h2 p).tsum_eq
  rw [← Finset.sum_smul, ← h1]

/-- **Enough variations.**  An open cone over a bounded part of space carries countably many
variations of a cylindrical structure with all values at its points. -/
theorem exists_isVariationFamily (hJ : IsCylindrical J) {O : Set Phase} (hO : IsOpen O)
    (h0 : ∀ x ∈ O, x.2 ≠ 0) (hs : ∀ x ∈ O, ∀ c : ℝ, 0 < c → scaleFibre c x ∈ O)
    (hb : ∃ R : ℝ, ∀ x ∈ O, ‖x.1‖ ≤ R) : ∃ μ, IsVariationFamily J O μ := by
  obtain ⟨R, hR⟩ := hb
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis Phase
  -- smooth functions which are positive on the sets of a basis
  have h1 := fun U : B => (hB.isOpen U.2 |>.inter
    (isOpen_const : IsOpen {_x | closure (U : Set Phase) ⊆ O})).exists_contDiff_support_eq (n := ⊤)
  choose f hfs hf hfr using h1
  have hf0 : ∀ U x, 0 ≤ f U x := fun U x => (hfr U (mem_range_self x)).1
  let e := Module.finBasis ℝ Phase
  let β : B → Phase → ℝ := fun U x => f U (scaleFibre ‖x.2‖⁻¹ x)
  have hβ : ∀ U, ContDiffOn ℝ ∞ (β U) {x | x.2 ≠ 0} := fun U => by
    have hn : ContDiffOn ℝ ∞ (fun x : Phase => ‖x.2‖⁻¹) {x | x.2 ≠ 0} := fun x hx =>
      ((contDiffAt_snd.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).contDiffWithinAt
    exact (hf U).comp_contDiffOn (contDiffOn_fst.prodMk (hn.smul contDiffOn_snd))
  have hβs : ∀ U (x : Phase) (c : ℝ), x.2 ≠ 0 → 0 < c → β U (scaleFibre c x) = β U x :=
    fun U x c hx hc => by
      have h2 : ‖(scaleFibre c x).2‖⁻¹ * c = ‖x.2‖⁻¹ := by
        rw [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, mul_right_comm,
          inv_mul_cancel₀ hc.ne', one_mul]
      show f U _ = f U _
      rw [scaleFibre_scaleFibre, h2]
  have hβ0 : ∀ U (x : Phase), x.2 ≠ 0 → x ∉ O → ∀ᶠ y in 𝓝 x, β U y = 0 := fun U x hx hxO => by
    by_cases hU : closure (U : Set Phase) ⊆ O
    · have h2 : ContinuousAt (fun y : Phase => scaleFibre ‖y.2‖⁻¹ y) x :=
        continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 hx)).smul
          continuousAt_snd)
      have h3 : scaleFibre ‖x.2‖⁻¹ x ∉ closure (U : Set Phase) := fun h => by
        have h3 := hs _ (hU h) ‖x.2‖ (norm_pos_iff.2 hx)
        rw [scaleFibre_scaleFibre, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx)] at h3
        exact hxO (by simpa [scaleFibre] using h3)
      filter_upwards [h2 (isClosed_closure.isOpen_compl.mem_nhds h3)] with y hy
      by_contra h
      have h4 : scaleFibre ‖y.2‖⁻¹ y ∈ Function.support (f U) := h
      rw [hfs] at h4
      exact hy (subset_closure h4.1)
    · refine .of_forall fun y => ?_
      by_contra h
      have h4 : scaleFibre ‖y.2‖⁻¹ y ∈ Function.support (f U) := h
      rw [hfs] at h4
      exact hU h4.2
  -- the fields
  let F : B × Fin (Module.finrank ℝ Phase) × Fin (Module.finrank ℝ Phase) → Phase →
    Phase →L[ℝ] Phase := fun p x => β p.1 x • symmField J (e p.2.1) (e p.2.2) x
  have hF : ∀ p, ContDiffOn ℝ ∞ (F p) {x | x.2 ≠ 0} := fun p =>
    (hβ p.1).fun_smul (contDiffOn_symmField hJ _ _)
  have hFO : ∀ p (x : Phase), x.2 ≠ 0 → x ∉ O → ∀ᶠ y in 𝓝 x, F p y = 0 := fun p x hx hxO =>
    (hβ0 p.1 x hx hxO).mono fun y hy => (congrArg (· • symmField J (e p.2.1) (e p.2.2) y) hy).trans
      (zero_smul ℝ (symmField J (e p.2.1) (e p.2.2) y))
  have hF0 : ∀ p (x : Phase), x.2 ≠ 0 → R < ‖x.1‖ → F p x = 0 := fun p x hx hxR =>
    (hFO p x hx fun h => hxR.not_ge (hR x h)).self_of_nhds
  have hFs : ∀ p (x : Phase) (c : ℝ), x.2 ≠ 0 → 0 < c → ∀ v : Phase,
      F p (scaleFibre c x) (scaleFibre c v) = scaleFibre c (F p x v) := fun p x c hx hc v => by
    refine (congrArg₂ (· • ·) (hβs _ _ _ hx hc) (symmField_scaleFibre hJ hx hc _ _ v)).trans ?_
    ext1 <;> simp [F, scaleFibre, smul_comm c]
  choose δ hδ hδF using fun p => exists_pairing_le hJ (hF p).continuousOn (hFs p) (hF0 p)
  have : Countable B := hBc.to_subtype
  have : Nonempty B := by
    obtain ⟨U, hU, -⟩ := hB.exists_subset_of_mem_open (mem_univ (0 : Phase)) isOpen_univ
    exact ⟨⟨U, hU⟩⟩
  have : Nonempty (Fin (Module.finrank ℝ Phase)) := Fin.pos_iff_nonempty.1 Module.finrank_pos
  obtain ⟨φ, hφ⟩ := exists_surjective_nat
    (B × Fin (Module.finrank ℝ Phase) × Fin (Module.finrank ℝ Phase))
  have hs' : IsOpen {x : Phase | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} :=
    (isOpen_lt continuous_const continuous_snd.norm).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  obtain ⟨c, hc, hcb⟩ := exists_hasUniformDerivBounds (g := fun i => F (φ i)) hs'.uniqueDiffOn
    (fun i => (hF _).mono fun x hx => norm_pos_iff.1 (lt_trans (by norm_num) hx.1))
    (fun i k => exists_norm_iteratedFDerivWithin_le (hF _) (hF0 _) k) fun i => hδ (φ i)
  refine ⟨fun i x => c i • F (φ i) x, fun i => isContactVariation_symmField hJ (hβ _) (hβs _) _ _
    fun x hx v hv => hδF (φ i) _ (hc i).1.le (hc i).2 x hx v hv, fun i x hx hx0 => ?_, hcb,
    fun x hx a ha ha0 v hv => ?_⟩
  · exact (hFO (φ i) x hx0 hx).mono fun y hy => (congrArg (c i • ·) hy).trans
      (smul_zero (A := Phase →L[ℝ] Phase) (c i))
  -- a field with the given value
  have hx0 := h0 x hx
  have hr := norm_pos_iff.2 hx0
  obtain ⟨b, hb, hab⟩ := exists_symmMap_eq hJ hx0 ha ha0 hv
  have hT : ∀ a, scaleFibre ‖x.2‖ (scaleFibre ‖x.2‖⁻¹ a) = a := fun a => by
    rw [scaleFibre_scaleFibre, mul_inv_cancel₀ hr.ne']
    simp [scaleFibre]
  set a' := scaleFibre ‖x.2‖⁻¹ a
  set b' := scaleFibre ‖x.2‖⁻¹ (‖x.2‖ • b)
  refine ⟨symmField J a' b', ((contDiffOn_symmField hJ a' b').continuousOn.continuousAt
    ((isOpen_compl_singleton.preimage continuous_snd).mem_nhds hx0)), ?_, fun V hV => ?_⟩
  · have h2 : ∀ w, symmMap (J x) a (‖x.2‖ • b) w = ‖x.2‖ • symmMap (J x) a b w := fun w => by
      simp only [symmMap_apply, map_smul, liouvillePairing_smul_right]
      module
    have hb2 : ‖x.2‖ • b ∈ contactSpace x := by
      constructor <;> simp [inner_smul_right, hb.1, hb.2]
    rw [symmField, hT, hT, contactPart_of_mem ha, contactPart_of_mem hb2, _root_.smul_apply, h2,
      hab, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  -- a set of the basis
  have hV' : O ∩ {y | scaleFibre ‖x.2‖ y ∈ V} ∈ 𝓝 (scaleFibre ‖x.2‖⁻¹ x) := by
    have h2 : Continuous (scaleFibre ‖x.2‖) := by
      unfold scaleFibre
      fun_prop
    refine Filter.inter_mem (hO.mem_nhds (hs x hx _ (inv_pos.2 hr)))
      (h2.continuousAt.preimage_mem_nhds ?_)
    rwa [hT]
  obtain ⟨U, hU, hxU, hUV⟩ := hB.exists_closure_subset hV'
  choose N hN using fun p : Fin (Module.finrank ℝ Phase) × Fin (Module.finrank ℝ Phase) =>
    hφ (⟨U, hU⟩, p)
  obtain ⟨t, ht⟩ := exists_combine_eq (fun i x => c i • F (φ i) x) N
    fun p => e.repr a' p.1 * e.repr b' p.2 * (c (N p))⁻¹
  refine ⟨β ⟨U, hU⟩, t, (hβ _).continuousOn, fun y => hf0 _ _, ?_,
    fun y hy hβy => ⟨‖x.2‖ * ‖y.2‖⁻¹, ?_, ?_⟩, fun y hy => ?_⟩
  · refine lt_of_le_of_ne (hf0 _ _) (Ne.symm ?_)
    show scaleFibre ‖x.2‖⁻¹ x ∈ Function.support (f ⟨U, hU⟩)
    rw [hfs]
    exact ⟨hxU, fun y hy => (hUV hy).1⟩
  · have := norm_pos_iff.2 hy
    positivity
  · have h2 : scaleFibre ‖y.2‖⁻¹ y ∈ Function.support (f ⟨U, hU⟩) := hβy
    rw [hfs] at h2
    rw [← scaleFibre_scaleFibre]
    exact (hUV (subset_closure h2.1)).2
  · rw [ht, symmField_eq_sum e, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h2 : F (φ (N p)) y = β ⟨U, hU⟩ y • symmField J (e p.1) (e p.2) y := by rw [hN]
    rw [h2, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [(hc (N p)).1.ne']

end KnotContact

end
