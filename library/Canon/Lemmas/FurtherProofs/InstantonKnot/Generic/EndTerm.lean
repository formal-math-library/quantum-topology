/-
Perturbations of the Chern-Simons function of a slice on an end of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlicePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SymmetricTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CarriedSmoothTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LineTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Equation
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Products

/-!
# Weighted slice terms on an end

A perturbation of the Chern-Simons function on the slices of an end, multiplied by a function of the
time, is a perturbation of the equation of anti-self-duality on the four-manifold.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_isWeightedTerm`: the perturbation.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsWeightedTermAlong.isSliced`: it only depends on
  the connection on the slices.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace halfCut contDiff_halfCut halfCut_eq_one halfCut_eq_zero
  abs_halfCut_le exists_abs_deriv_halfCut_le)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A smooth step** between two times, with bounded derivatives. -/
theorem exists_step {ε r s : ℝ} (hε : ε * ε = 1) (hrs : r < s) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ m, ∃ C, ∀ t, |iteratedDeriv m φ t| ≤ C) ∧ (∀ t, |φ t| ≤ 1) ∧
      (∀ t ∈ tsupport φ, r ≤ ε * t) ∧ ∀ t, s ≤ ε * t → φ t = 1 := by
  have hc : Continuous fun t : ℝ => ε * t := by fun_prop
  set φ : ℝ → ℝ := fun t => Real.smoothTransition ((ε * t - r) / (s - r))
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h0 (t : ℝ) (ht : ε * t ≤ r) : φ t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hrs).le)
  have h1 (t : ℝ) (ht : s ≤ ε * t) : φ t = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hrs)).2 (sub_le_sub_right ht r))
  have h2 (t : ℝ) : |φ t| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  refine ⟨φ, hφ, fun m => ?_, h2, closure_minimal (fun t ht => ?_)
    (isClosed_le continuous_const hc), h1⟩
  · rcases m with _ | m
    · exact ⟨1, fun t => by simpa using h2 t⟩
    have h3 : HasCompactSupport (deriv φ) := by
      refine .intro (isCompact_closedBall (0 : ℝ) (|r| + |s|)) fun t ht => ?_
      have h3 : |r| + |s| < |ε * t| := by
        rw [mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at ht
        rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simpa using ht
      rcases lt_abs.1 h3 with h3 | h3
      · refine (EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const t 1)
        filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h3] with u hu
        have hu : |r| + |s| < ε * u := hu
        exact h1 u (by linarith [le_abs_self s, abs_nonneg r])
      · refine (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const t 0)
        filter_upwards [(isOpen_lt continuous_const hc.neg).mem_nhds h3] with u hu
        have hu : |r| + |s| < -(ε * u) := hu
        exact h0 u (by linarith [neg_abs_le r, abs_nonneg s])
    obtain ⟨C, hC⟩ := ((contDiff_infty_iff_deriv.1 hφ).2.continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support (h3.iteratedFDeriv m)
    refine ⟨C, fun t => ?_⟩
    rw [iteratedDeriv_succ', ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC t
  · by_contra h
    exact ht (h0 t (le_of_not_ge h))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ}

/-- The points of an end after a positive time are a closed set. -/
theorem IsEndSystem.isClosed_inter {n : ℕ} {T : MetricFrame I M (n + 1)} {Ψ : κ → T.End J}
    (h : IsEndSystem τ Ψ) (k : κ) {δ : ℝ} (hδ : 0 < δ) :
    IsClosed ((Ψ k).map.target ∩ {x | δ ≤ τ x}) := by
  have h1 : (Ψ k).map.target ∩ {x | δ ≤ τ x} =
      {x | δ ≤ τ x} ∩ (⋃ l ∈ {l | l ≠ k}, (Ψ l).map.target)ᶜ := by
    ext x
    refine ⟨fun hx => ⟨hx.2, fun hx' => ?_⟩, fun hx => ⟨?_, hx.1⟩⟩
    · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx'
      exact (h.disjoint hl).notMem_of_mem_left hxl hx.1
    · obtain ⟨l, p, hp, rfl⟩ := h.exists_map_eq (hδ.trans_le hx.1)
      by_contra hx'
      refine hx.2 (mem_iUnion₂.2 ⟨l, ?_, (Ψ l).map.map_source hp⟩)
      rintro rfl
      exact hx' ((Ψ l).map.map_source hp)
  rw [h1]
  exact (isClosed_le continuous_const h.contMDiff.continuous).inter
    (isOpen_biUnion fun l _ => (Ψ l).map.open_target).isClosed_compl

/-- **Functions of the time on an end** are cut-offs. -/
private theorem IsEndSystem.isSharedCutoff {n : ℕ} {T : MetricFrame I M (n + 1)}
    {Ψ : κ → T.End J} (h : IsEndSystem τ Ψ) (k : κ) {δ : ℝ} (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ1 : ∀ t, |φ t| ≤ 1) {D : ℝ} (hD : ∀ t, |deriv φ t| ≤ D)
    (h0 : ∀ t ∈ tsupport φ, δ ≤ (Ψ k).sign * t) :
    (Ψ k).frame.cylinder.IsSharedCutoff T (Ψ k).map D (fun p => φ p.1)
      ((Ψ k).map.target.indicator fun x => φ ((Ψ k).sign * τ x)) := by
  set e := Ψ k
  have he (t : ℝ) : e.sign * (e.sign * t) = t := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  set χ' : M → ℝ := e.map.target.indicator fun x => φ (e.sign * τ x)
  have h1 (x : M) (hx : x ∉ e.map.target ∩ {x | δ ≤ τ x}) : χ' x = 0 :=
    indicator_apply_eq_zero.2 fun hx' => image_eq_zero_of_notMem_tsupport fun h => hx
      ⟨hx', (h0 _ h).trans_eq (he _)⟩
  have hcl := h.isClosed_inter k hδ
  have hχ' : ContMDiff I 𝓘(ℝ) ∞ χ' := fun x => by
    by_cases hx : x ∈ e.map.target
    · refine ((hφ.contMDiff.comp
        (contMDiff_const (c := e.sign) |>.mul h.contMDiff)) x).congr_of_eventuallyEq ?_
      filter_upwards [e.map.open_target.mem_nhds hx] with z hz using indicator_of_mem hz _
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds fun h => hx h.1] with z hz using h1 z hz
  exact (show T.IsSharedCutoff e.frame.cylinder e.map.symm D χ' fun p => φ p.1 from
    { toIsIdentification := e.isIdentification.symm
      contMDiff := hχ'
      contMDiff' := hφ.contMDiff.comp contMDiff_fst
      tsupport_subset := (closure_minimal (fun x (hx : χ' x ≠ 0) => by_contra fun h => hx (h1 x h))
        hcl).trans inter_subset_left
      tsupport_subset' := fun p hp => (e.mem_source_map p).2 (hδ.trans_le (h0 _
        (tsupport_comp_subset_preimage φ continuous_fst hp)))
      apply_eq := fun x hx => by
        rw [show χ' x = φ (e.sign * τ x) from indicator_of_mem (s := e.map.target) hx _]
        conv_rhs => rw [← e.map.right_inv hx, h.apply_map k _ (e.map.map_target hx), he]
      abs_le := fun p => hφ1 _
      nonneg := (abs_nonneg _).trans (hD 0)
      sum_sq_frameDeriv_le := fun p => by
        have h2 (i) : frameDeriv e.frame.cylinder.frame i (fun p => φ p.1) p =
            deriv φ p.1 * if i = 0 then 1 else 0 := by
          rw [PropertyP.frameDeriv_comp_real (p := φ) (t := Prod.fst)
            (hφ.differentiable (by simp) _) mdifferentiableAt_fst, e.frame.frameDeriv_fst]
        have h3 : ∑ i : Fin (n + 1), (if i = 0 then (1 : ℝ) else 0) ^ 2 = 1 := by
          rw [Fin.sum_univ_succ]
          simp
        simp only [h2, mul_pow, ← Finset.mul_sum, h3]
        rw [mul_one, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hD _) 2 }).symm

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Φ : κ → F.End J}

/-- A cut-off which is one after a given time. -/
private theorem IsEndSystem.exists_isSharedCutoff (h : IsEndSystem τ fun k => (Φ k).toEnd) (k : κ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ (ρ : ℝ → ℝ) (D : ℝ) (χ' : M → ℝ), ContDiff ℝ ∞ ρ ∧
      (∀ m, ∃ C, ∀ t, |iteratedDeriv m ρ t| ≤ C) ∧
      (∀ t ∈ tsupport ρ, δ / 4 ≤ (Φ k).toEnd.sign * t) ∧
      (Φ k).toEnd.frame.cylinder.IsSharedCutoff T (Φ k).toEnd.map D (fun p => ρ p.1) χ' ∧
      ∀ p : ℝ × (Φ k).toEnd.Slice, δ ≤ (Φ k).toEnd.sign * p.1 → (fun p => ρ p.1) =ᶠ[𝓝 p] 1 := by
  obtain ⟨ρ, hρ, hρ', hρ1, hρ0, h1⟩ := exists_step (Φ k).toEnd.sign_mul_self
    (show δ / 4 < δ / 2 by linarith)
  obtain ⟨D, hD⟩ := hρ' 1
  refine ⟨ρ, D, _, hρ, hρ', hρ0, h.isSharedCutoff k (show 0 < δ / 4 by linarith) hρ hρ1
    (by simpa only [iteratedDeriv_one] using hD) hρ0, fun p hp => ?_⟩
  have hc : Continuous fun p : ℝ × (Φ k).toEnd.Slice => (Φ k).toEnd.sign * p.1 := by fun_prop
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds
    (show δ / 2 < (Φ k).toEnd.sign * p.1 by linarith)] with q hq using h1 _ (le_of_lt hq)

variable [FiniteDimensional ℝ E] [J.Boundaryless]

/-- The derivatives of forms on an end which are cut off. -/
private theorem IsEndSystem.exists_orderSize_le (h : IsEndSystem τ fun k => (Φ k).toEnd) (k : κ)
    (m : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ m, ∃ C, ∀ t, |iteratedDeriv m φ t| ≤ C)
    {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ t ∈ tsupport φ, δ ≤ (Φ k).toEnd.sign * t) :
    ∃ B : ℝ≥0, ∀ a, F.IsConnection a → ∀ p : ℝ × (Φ k).toEnd.Slice,
      (Φ k).bundle.cylinder.forms.orderSize m (fun p => φ p.1 • a ((Φ k).toEnd.map p)) p ≤
        B * (Φ k).toEnd.map.source.indicator (F.forms.orderSize m a ∘ (Φ k).toEnd.map) p := by
  obtain ⟨ρ, D, χ', -, -, -, hρ, h1⟩ := h.exists_isSharedCutoff k hδ
  obtain ⟨B, hB⟩ := (Φ k).toEnd.frame.exists_orderSize_smul_le m hφ hφ'
  refine ⟨B, fun a ha p => ?_⟩
  by_cases hp : p.1 ∈ tsupport φ
  · have hp' := ((Φ k).toEnd.mem_source_map p).2 (hδ.trans_le (h0 _ hp))
    have h2 : (fun p => ρ p.1 • a ((Φ k).toEnd.map p)) =ᶠ[𝓝 p] a ∘ (Φ k).toEnd.map := by
      filter_upwards [h1 p (h0 _ hp)] with q hq
      rw [hq, Pi.one_apply, one_smul, Function.comp_apply]
    have h3 := hB _ (Φ k).bundle.cylinder.forms _
      (hρ.isSmooth_smul_comp (Φ k).isIdentification.forms ha.1) p
    rw [MetricBundle.orderSize_congr_of_eventuallyEq m h2] at h3
    rw [indicator_of_mem hp']
    refine (MetricBundle.orderSize_congr_of_eventuallyEq m ?_).trans_le (h3.trans_eq (congrArg _
      ((Φ k).isIdentification.forms.orderSize_comp m hp' (ha.1.isSmoothAt _))))
    filter_upwards [h2] with q hq
    rw [hq, Function.comp_apply]
  · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m]
    · exact zero_le
    · exact fun h' => hp (tsupport_comp_subset_preimage φ continuous_fst
        (tsupport_smul_subset_left (fun p : ℝ × (Φ k).toEnd.Slice => φ p.1) _ h'))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **Weighted slice terms on an end are perturbations**, and these are smooth if the terms are. -/
theorem IsEndSystem.exists_isWeightedTerm (h : IsEndSystem τ fun k => (Φ k).toEnd) (k : κ)
    (S : SliceTerm (Φ k).bundle) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ m, ∃ C, ∀ t, |iteratedDeriv m φ t| ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t ∈ tsupport φ, δ ≤ (Φ k).toEnd.sign * t) :
    ∃ P : Perturbation F, (Φ k).IsWeightedTerm S φ {t | 0 < (Φ k).toEnd.sign * t} P.toFun ∧
      P.support = (Φ k).toEnd.map '' (Prod.fst ⁻¹' tsupport φ) ∧
      (∀ f g, EqOn f g P.support → P.majorant.toFun f = P.majorant.toFun g) ∧
      P.IsLocalOver τ ∧ (S.IsSmoothTerm → P.HasSmoothBounds) := by
  obtain ⟨ρ, D, χ', hρ, hρ', hρ0, hχ, h1⟩ := h.exists_isSharedCutoff k hδ
  have h2 {p : ℝ × (Φ k).toEnd.Slice} (hp : p ∈ Prod.fst ⁻¹' tsupport φ) :
      (fun p => ρ p.1) =ᶠ[𝓝 p] 1 := h1 p (h0 _ hp)
  obtain ⟨P, hP, hPJ, hPA⟩ := hχ.exists_perturbation (F' := (Φ k).bundle.cylinder)
    (Q := S.perturbation φ hφ hφ') (C := Prod.fst ⁻¹' tsupport φ) (fun p hp => h2 hp)
    (Φ k).isIdentification (fun f g hfg p hp => S.majorant_perturbation_congr hφ hφ' fun _ y =>
      hfg (show (p.1, y) ∈ Prod.fst ⁻¹' tsupport φ from hp))
    ((isClosed_tsupport φ).preimage continuous_fst) subset_rfl
  obtain ⟨B, hB⟩ := h.exists_orderSize_le k 2 hρ hρ' (show 0 < δ / 4 by linarith) hρ0
  refine ⟨P, fun A hA t ht y => ?_, hP, fun f g hfg => ?_, fun f g x hfg => ?_, fun hS =>
    hχ.hasSmoothBounds (fun p hp => h2 hp) (Φ k).isIdentification (fun f g hfg p hp =>
      S.majorant_perturbation_congr hφ hφ' fun _ y => hfg (show (p.1, y) ∈ Prod.fst ⁻¹' tsupport φ
        from hp)) ((isClosed_tsupport φ).preimage continuous_fst)
          (hS.hasSmoothBounds_perturbation hφ hφ') hB hP hPJ hPA⟩
  rotate_left
  · rw [hPJ, hPJ, show _ = _ from indicator_congr (f := f ∘ (Φ k).toEnd.map)
      (g := g ∘ (Φ k).toEnd.map) fun p hp => hfg (hP ▸ mem_image_of_mem _ hp)]
  · rw [hPJ, hPJ]
    by_cases hx : x ∈ (Φ k).toEnd.map '' (Prod.fst ⁻¹' tsupport φ)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      obtain ⟨p, hp, rfl⟩ := hx
      have hp' {q : ℝ × (Φ k).toEnd.Slice} (hq : q.1 = p.1) : q ∈ (Φ k).toEnd.map.source :=
        ((Φ k).toEnd.mem_source_map q).2 (hq ▸ hδ.trans_le (h0 _ hp))
      rw [(Φ k).toEnd.map.left_inv (hp' rfl)]
      refine S.majorant_perturbation_congr hφ hφ' fun _ y => indicator_eq_indicator Iff.rfl ?_
      exact hfg _ ((h.apply_map k (p.1, y) (hp' rfl)).trans (h.apply_map k p (hp' rfl)).symm)
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hp : (t, y) ∈ (Φ k).toEnd.map.source := ((Φ k).toEnd.mem_source_map _).2 ht
  rw [hPA, indicator_of_mem ((Φ k).toEnd.map.map_source hp), (Φ k).toEnd.map.left_inv hp]
  refine (S.perturbation_toFun hφ hφ' _ _).trans ?_
  by_cases ht' : t ∈ tsupport φ
  · refine congrArg (fun b => φ t • headForm 3 ℍ[ℝ] (S.toFun b y)) (funext fun z =>
      PiLp.ext fun i => ?_)
    show ρ t • A ((Φ k).toEnd.map (t, z)) i.succ = A ((Φ k).toEnd.map (t, z)) i.succ
    rw [(h2 (show (t, z) ∈ Prod.fst ⁻¹' tsupport φ from ht')).eq_of_nhds, Pi.one_apply, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport ht', zero_smul, zero_smul]

omit [J.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Weighted slice terms only depend on the connection on the slices. -/
theorem QuaternionBundle.IsWeightedTermAlong.isSliced {L : Type*} [TopologicalSpace L]
    [ChartedSpace H' L] [IsManifold J ∞ L] [MeasurableSpace L] [BorelSpace L]
    {T' : MetricFrame J L 3} {G : QuaternionBundle T'} {j : ℝ × L → M} {S : SliceTerm G} {φ : ℝ → ℝ}
    {O : Set ℝ} {Q : Perturbation F} (hQ : F.IsWeightedTermAlong j S φ O Q.toFun) {Ω : Set M}
    (hΩ : Disjoint Q.support Ω) {t : κ → M → ℝ} {N : κ → Set M} {k : κ} (hk : Q.support ⊆ N k)
    (hN : ∀ l x, x ∈ N k → x ∈ N l → k = l) (hj : ∀ x ∈ N k, ∃ p : ℝ × L, p.1 ∈ O ∧ j p = x)
    (ht : ∀ s ∈ O, ∀ y, j (s, y) ∈ N k ∧ t k (j (s, y)) = s) : F.IsSliced Ω t N Q.toFun where
  eq_zero _ hx := Q.eq_zero fun h => hΩ.notMem_of_mem_left h hx
  eq_of_slice l A B x hA hB hx hAB := by
    by_cases hxk : x ∈ N k
    · obtain rfl := hN l x hxk hx
      obtain ⟨⟨s, y⟩, hs, rfl⟩ := hj x hxk
      rw [hQ A hA s hs y, hQ B hB s hs y]
      exact congrArg (fun b => φ s • liftForm (S.toFun b y)) (funext fun z =>
        congrArg (tailForm 3 ℍ[ℝ]) (hAB _ (ht s hs z).1 ((ht s hs z).2.trans (ht s hs y).2.symm)))
    · have h1 (A) : Q.toFun A x = 0 := Q.eq_zero fun h => hxk (hk h)
      rw [h1, h1]

omit [J.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Weighted slice terms on an end only depend on the connection on the slices. -/
theorem QuaternionBundle.End.IsWeightedTerm.isSliced {e : F.End J} {S : SliceTerm e.bundle}
    {φ : ℝ → ℝ} {Q : Perturbation F}
    (hQ : e.IsWeightedTerm S φ {t | 0 < e.toEnd.sign * t} Q.toFun) {L : Set M} (hQL : Q.support ⊆ L)
    {Ω : Set M} (hL : Disjoint L Ω) {t : κ → M → ℝ} {N : κ → Set M} {k : κ}
    (hk : N k = e.toEnd.map.target) (htk : t k = fun x => (e.toEnd.map.symm x).1)
    (hLk : L ⊆ N k) (hN : ∀ l x, x ∈ N k → x ∈ N l → k = l) : F.IsSliced Ω t N Q.toFun := by
  refine IsWeightedTermAlong.isSliced (j := e.toEnd.map) hQ (hL.mono_left hQL) (hQL.trans hLk) hN
    (fun x hx => ?_) fun s hs y => ?_
  · obtain ⟨p, hp, rfl⟩ := e.toEnd.map.image_source_eq_target.superset (hk ▸ hx)
    exact ⟨p, (e.toEnd.mem_source_map _).1 hp, rfl⟩
  · have hp := (e.toEnd.mem_source_map (s, y)).2 hs
    rw [hk, htk]
    exact ⟨e.toEnd.map.map_source hp, congrArg Prod.fst (e.toEnd.map.left_inv hp)⟩

end FurtherProofs.InstantonKnot
