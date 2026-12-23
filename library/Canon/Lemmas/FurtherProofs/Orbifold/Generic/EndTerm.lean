/-
Perturbations of the Chern-Simons function of a slice on an end of a four-dimensional orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.EndTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TermSupport
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SymmetricTerms
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedSmoothTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.LineTerm
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.SmallerSupport
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Products

/-!
# Weighted slice terms on an end over orbifolds

A perturbation of the Chern-Simons function on the slices of an end, multiplied by a function of the
time, is a perturbation of the equation of anti-self-duality on the four-dimensional orbifold.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.exists_isWeightedTerm`: the perturbation.
* `FurtherProofs.Orbifold.IsEndSystem.exists_isWeightedTerm_over`: perturbations which live over a
  part of the slice.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (exists_step headForm)
open FurtherProofs.PropertyP (abs_halfCut_le exists_abs_deriv_halfCut_le)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {κ : Type*} {τ : M → ℝ}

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
  have hχ' : IsSmoothFunction I χ' := fun y => by
    by_cases hy : proj y ∈ e.map.target
    · refine ((hφ.contMDiff.comp
        (contMDiff_const (c := e.sign) |>.mul h.contMDiff)) y).congr_of_eventuallyEq ?_
      filter_upwards [(e.map.open_target.preimage continuous_proj).mem_nhds hy] with z hz
        using indicator_of_mem (s := e.map.target) hz fun x => φ (e.sign * τ x)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hcl.preimage continuous_proj).isOpen_compl.mem_nhds fun h => hy h.1]
        with z hz using h1 (proj z) hz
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
        have h2 (i) : e.frame.cylinder.frameDeriv i (fun p => φ p.1) p =
            deriv φ p.1 * if i = 0 then 1 else 0 := by
          rw [e.frame.cylinder.frameDeriv_comp_real i (f := Prod.fst)
            (hφ.differentiable (by simp) _) (IsSmoothFunctionAt.isDiffFunctionAt contMDiffAt_fst),
            e.frame.frameDeriv_fst]
        have h3 : ∑ i : Fin (n + 1), (if i = 0 then (1 : ℝ) else 0) ^ 2 = 1 := by
          rw [Fin.sum_univ_succ]
          simp
        simp only [h2, mul_pow, ← Finset.mul_sum, h3]
        rw [mul_one, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hD _) 2 }).symm

variable [MeasurableSpace E'] [BorelSpace E'] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Φ : κ → F.End J}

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

variable [I.Boundaryless] [J.Boundaryless]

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

omit [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The averages over the slices of a cylinder. -/
private theorem exists_majorant_eq {G : F.End J} (S : SliceTerm G.bundle) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ m, ∃ C, ∀ t, |iteratedDeriv m φ t| ≤ C) :
    ∃ c : ℝ≥0∞, ∀ (f : ℝ × G.toEnd.Slice → ℝ≥0∞) (p),
      (S.perturbation φ hφ hφ').majorant.toFun f p = c * (Prod.fst ⁻¹' tsupport φ).indicator
        (fun p => S.majorant.toFun (fun y => f (p.1, y)) p.2) p :=
  ⟨_, fun _ _ => rfl⟩

/-- **Weighted slice terms on an end are perturbations**, and these are smooth if the terms are.
They live over each closed set of the slice on which the terms live. -/
theorem IsEndSystem.exists_isWeightedTerm_over (h : IsEndSystem τ fun k => (Φ k).toEnd) (k : κ)
    (S : SliceTerm (Φ k).bundle) {Z : Set (Φ k).toEnd.Slice} (hZ : IsClosed Z)
    (hSZ : DependsOn S.majorant.toFun Z) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ m, ∃ C, ∀ t, |iteratedDeriv m φ t| ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t ∈ tsupport φ, δ ≤ (Φ k).toEnd.sign * t) :
    ∃ P : Perturbation F, (Φ k).IsWeightedTerm S φ {t | 0 < (Φ k).toEnd.sign * t} P.toFun ∧
      P.support = (Φ k).toEnd.map '' tsupport φ ×ˢ Z ∧ DependsOn P.majorant.toFun P.support ∧
      P.IsLocalOver τ ∧ (S.IsSmoothTerm → P.HasSmoothBounds) := by
  obtain ⟨ρ, D, χ', hρ, hρ', hρ0, hχ, h1⟩ := h.exists_isSharedCutoff k hδ
  have h2 {p : ℝ × (Φ k).toEnd.Slice} (hp : p ∈ tsupport φ ×ˢ Z) : (fun p => ρ p.1) =ᶠ[𝓝 p] 1 :=
    h1 p (h0 _ hp.1)
  obtain ⟨Q, hQC, hQJ, hQA, hQS⟩ := (S.perturbation φ hφ hφ').exists_support_eq
    (C := tsupport φ ×ˢ Z) fun A hA p hp => by
      rw [S.perturbation_toFun]
      by_cases hp' : p.1 ∈ tsupport φ
      · rw [S.toFun_eq_zero_of_notMem hZ hSZ (hA.isConnectionPath_timeSlice.isConnection p.1)
          fun h => hp ⟨hp', h⟩, map_zero, smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hp', zero_smul]
  obtain ⟨c, hc⟩ := exists_majorant_eq S hφ hφ'
  have hJ {f g : ℝ × (Φ k).toEnd.Slice → ℝ≥0∞} {p} (hfg : ∀ y ∈ Z, f (p.1, y) = g (p.1, y)) :
      Q.majorant.toFun f p = Q.majorant.toFun g p := by
    rw [hQJ, hc, hc]
    exact congrArg (c * ·) (indicator_eq_indicator Iff.rfl (congrFun (hSZ hfg) p.2))
  have hQ {f g : ℝ × (Φ k).toEnd.Slice → ℝ≥0∞} (hfg : EqOn f g (tsupport φ ×ˢ Z)) :
      EqOn (Q.majorant.toFun f) (Q.majorant.toFun g) (tsupport φ ×ˢ Z) := fun p hp =>
    hJ fun y hy => hfg ⟨hp.1, hy⟩
  have hC : IsClosed (tsupport φ ×ˢ Z) := (isClosed_tsupport φ).prod hZ
  obtain ⟨P, hP, hPJ, hPA⟩ := hχ.exists_perturbation (F' := (Φ k).bundle.cylinder) (Q := Q)
    (C := tsupport φ ×ˢ Z) (fun p hp => h2 hp) (Φ k).isIdentification (fun f g => hQ) hC hQC.le
  obtain ⟨B, hB⟩ := h.exists_orderSize_le k 2 hρ hρ' (show 0 < δ / 4 by linarith) hρ0
  refine ⟨P, fun A hA t ht y => ?_, hP, fun f g hfg => ?_, fun f g x hfg => ?_, fun hS =>
    hχ.hasSmoothBounds (fun p hp => h2 hp) (Φ k).isIdentification (fun f g => hQ) hC
      (hQS (hS.hasSmoothBounds_perturbation hφ hφ')) hB hP hPJ hPA⟩
  rotate_left
  · rw [hPJ, hPJ, show _ = _ from indicator_congr (f := f ∘ (Φ k).toEnd.map)
      (g := g ∘ (Φ k).toEnd.map) fun p hp => hfg _ (hP ▸ mem_image_of_mem _ hp)]
  · rw [hPJ, hPJ]
    by_cases hx : x ∈ (Φ k).toEnd.map '' tsupport φ ×ˢ Z
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      obtain ⟨p, hp, rfl⟩ := hx
      have hp' {q : ℝ × (Φ k).toEnd.Slice} (hq : q.1 = p.1) : q ∈ (Φ k).toEnd.map.source :=
        ((Φ k).toEnd.mem_source_map q).2 (hq ▸ hδ.trans_le (h0 _ hp.1))
      rw [(Φ k).toEnd.map.left_inv (hp' rfl)]
      refine hJ fun y _ => indicator_eq_indicator Iff.rfl ?_
      exact hfg _ ((h.apply_map k (p.1, y) (hp' rfl)).trans (h.apply_map k p (hp' rfl)).symm)
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hp : (t, y) ∈ (Φ k).toEnd.map.source := ((Φ k).toEnd.mem_source_map _).2 ht
  have hA' : (Φ k).bundle.cylinder.IsConnection fun p => ρ p.1 • A ((Φ k).toEnd.map p) :=
    ⟨hχ.isSmooth_smul_comp (Φ k).isIdentification.forms hA.1, fun p i => by
      show (ρ p.1 • A ((Φ k).toEnd.map p) i).re = 0
      rw [Quaternion.re_smul, hA.2, smul_zero]⟩
  rw [hPA, indicator_of_mem ((Φ k).toEnd.map.map_source hp), (Φ k).toEnd.map.left_inv hp, hQA _ hA']
  refine (S.perturbation_toFun hφ hφ' _ _).trans ?_
  by_cases ht' : t ∈ tsupport φ
  · refine congrArg (fun b => φ t • headForm 3 ℍ[ℝ] (S.toFun b y)) (funext fun z =>
      PiLp.ext fun i => ?_)
    show ρ t • A ((Φ k).toEnd.map (t, z)) i.succ = A ((Φ k).toEnd.map (t, z)) i.succ
    rw [(h1 (t, z) (h0 t ht')).eq_of_nhds, Pi.one_apply, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport ht', zero_smul, zero_smul]

/-- **Weighted slice terms on an end are perturbations**, and these are smooth if the terms are. -/
theorem IsEndSystem.exists_isWeightedTerm (h : IsEndSystem τ fun k => (Φ k).toEnd) (k : κ)
    (S : SliceTerm (Φ k).bundle) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ m, ∃ C, ∀ t, |iteratedDeriv m φ t| ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t ∈ tsupport φ, δ ≤ (Φ k).toEnd.sign * t) :
    ∃ P : Perturbation F, (Φ k).IsWeightedTerm S φ {t | 0 < (Φ k).toEnd.sign * t} P.toFun ∧
      P.support = (Φ k).toEnd.map '' (Prod.fst ⁻¹' tsupport φ) ∧
      (∀ f g, EqOn f g P.support → P.majorant.toFun f = P.majorant.toFun g) ∧
      P.IsLocalOver τ ∧ (S.IsSmoothTerm → P.HasSmoothBounds) := by
  obtain ⟨P, hP, hs, hJ, hP'⟩ :=
    h.exists_isWeightedTerm_over k S isClosed_univ (dependsOn_univ _) hφ hφ' hδ h0
  exact ⟨P, hP, by rw [hs, prod_univ], fun f g hfg => hJ hfg, hP'⟩

end FurtherProofs.Orbifold
