/-
Connections near a regular instanton are regular.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Close
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.NearTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermCombination
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Inverse
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.RoughTerms

/-!
# Regularity is open

Let an instanton be regular together with finitely many terms.  Then this is true for all instantons
near it, also if small multiples of other terms are added to the equation.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.eventually_isRegularWith`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart timeSlice toForm
  toForm_imaginaryPart)

section Hilbert

variable {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] {D D' D'' : X →L[ℝ] Y} {p : Y} {x : X} {a b K : ℝ}

/-- A vector orthogonal to the range of an operator is almost orthogonal to that of a near one. -/
private theorem abs_inner_le_of_norm_sub_le (h : ⟪p, D'' x⟫ = 0) (ha : ‖D - D'‖ ≤ a)
    (hb : ‖D'' - D'‖ ≤ b) : |⟪p, D x⟫| ≤ ‖p‖ * ((a + b) * ‖x‖) := by
  have h1 : D x = (D - D') x - (D'' - D') x + D'' x := by
    simp only [sub_apply]
    abel
  rw [h1, inner_add_right, h, add_zero, add_mul]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_le
    ((D - D').le_of_opNorm_le ha x) ((D'' - D').le_of_opNorm_le hb x)) (norm_nonneg _))

/-- A vector which is almost orthogonal to its summands is zero. -/
private theorem eq_zero_of_abs_inner_le [Fintype ι] {q : ι → Y} {r b : ι → ℝ}
    (h : D x + ∑ i, r i • q i = p) (ha : |⟪p, D x⟫| ≤ ‖p‖ * (a * ‖x‖))
    (hb : ∀ i, |⟪p, q i⟫| ≤ ‖p‖ * b i) (hx : ‖x‖ ≤ K * ‖p‖) (hr : ∀ i, |r i| ≤ K * ‖p‖)
    (ha0 : 0 ≤ a) (hK : K * (a + ∑ i, b i) < 1) : p = 0 := by
  by_contra hp
  have hp0 : 0 < ‖p‖ ^ 2 := by positivity
  have h1 : ‖p‖ ^ 2 = ⟪p, D x⟫ + ∑ i, r i * ⟪p, q i⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 2 [← h]
    simp only [inner_add_right, inner_sum, real_inner_smul_right]
  have h2 : ⟪p, D x⟫ ≤ ‖p‖ ^ 2 * (K * a) := by
    refine (le_abs_self _).trans (ha.trans ?_)
    calc _ ≤ ‖p‖ * (a * (K * ‖p‖)) := by gcongr
      _ = _ := by ring
  have h3 (i) : r i * ⟪p, q i⟫ ≤ ‖p‖ ^ 2 * (K * b i) := by
    refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
    calc _ ≤ K * ‖p‖ * (‖p‖ * b i) :=
          mul_le_mul (hr i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (hr i))
      _ = _ := by ring
  have h4 := add_le_add h2 (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i)
  rw [← h1, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add] at h4
  exact (h4.trans_lt (mul_lt_of_lt_one_right hp0 hK)).false

end Hilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S Q : SliceTerm F} {ι : Type*} [Fintype ι] {R : ι → SliceTerm F}
  {A B : ℝ × N → FormSpace}

/-- **Directions are square integrable** at instantons. -/
theorem IsInstanton.memLp_toFun [ConnectedSpace N] (hS : S.IsRegular) (hB : S.IsInstanton B)
    (hQ : S.IsDirection Q) : MemLp (Q.line.toFun B) 2 T.cylinder.volume := by
  obtain ⟨r, hr⟩ := hB.exists_toFun_eq_zero hS hQ
  have hK : IsCompact (Icc (-r) r ×ˢ (univ : Set N)) := isCompact_Icc.prod isCompact_univ
  have h1 := (memLp_indicator_iff_restrict hK.measurableSet).2
    ((Q.line.isSmooth hB.isConnection).memLp_restrict 2 hK)
  have h2 : (Icc (-r) r ×ˢ (univ : Set N)).indicator (Q.line.toFun B) = Q.line.toFun B :=
    indicator_eq_self.2 fun p hp => by
      refine ⟨abs_le.1 (not_lt.1 fun h => hp ?_), mem_univ _⟩
      rw [line_toFun, hr p.1 h.le, Pi.zero_apply, map_zero]
  rwa [h2] at h1

/-- The linearised equation with small multiples of other terms. -/
theorem norm_sliceDeriv_add_combination_sub_le (R : ι → SliceTerm F) (c : ι → ℝ)
    (hA : F.cylinder.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) :
    ‖(S + combination R c).line.sliceDeriv hA hb hC 0 - S.line.sliceDeriv hA hb hC 0‖ ≤
      (∑ j, ‖c j‖₊ * (R j).line.majorant.bound : ℝ≥0) := by
  refine Perturbation.norm_sliceDeriv_sub_le_of_deriv hA hb hC fun a ha => ?_
  have h1 : (S + combination R c).line.deriv A a - S.line.deriv A a =
      ∑ j, c j • (R j).line.deriv A a := by
    funext p
    have h2 := congrFun (combination_deriv R c (hA.isConnectionPath_timeSlice.isConnection p.1)
      (ha.isConnectionPath_timeSlice.isConnection p.1)) p.2
    have h3 : (S + combination R c).deriv (timeSlice A p.1) (timeSlice a p.1) p.2 -
        S.deriv (timeSlice A p.1) (timeSlice a p.1) p.2 =
          (combination R c).deriv (timeSlice A p.1) (timeSlice a p.1) p.2 := add_sub_cancel_left _ _
    rw [Pi.sub_apply, line_deriv, line_deriv, ← map_sub, h3, h2, Finset.sum_apply, Finset.sum_apply,
      map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
      (congrArg (c j • ·) (line_deriv (R j) p).symm)
  rw [h1]
  refine (eLpNorm_sum_le (fun j _ => (((R j).line.isSmooth_deriv hA
    ha).stronglyMeasurable.const_smul (c j)).aestronglyMeasurable) one_le_two).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [eLpNorm_const_smul, ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ((eLpNorm_mono_enorm fun p => ?_).trans
    (((R j).line.majorant.eLpNorm_le ha.1.stronglyMeasurable.enorm one_le_two).trans_eq ?_)) _
  · exact (R j).line.enorm_deriv_le p hA ha
  · rw [eLpNorm_enorm]

omit [I.Boundaryless] [T2Space N] [CompactSpace N] in
/-- A section which is orthogonal to a term at a connection is almost orthogonal to the term at a
near connection. -/
private theorem abs_inner_le_of_toFun {P : Perturbation F.cylinder} {ψ : ℝ × N → FormSpace}
    (hA : F.cylinder.IsConnection A) (hB : F.cylinder.IsConnection B)
    {p q : Lp (ImaginaryForm 4) 2 T.cylinder.volume}
    (hp : ∀ᵐ x ∂T.cylinder.volume, toForm (p x) = ψ x)
    (hq : ∀ᵐ x ∂T.cylinder.volume, toForm (q x) = P.toFun B x)
    (h0 : ∫ x, ⟪ψ x, P.toFun A x⟫ ∂T.cylinder.volume = 0) {ε : ℝ≥0}
    (h : eLpNorm (fun x => A x - B x) 2 T.cylinder.volume ≤ ε) :
    |⟪p, q⟫| ≤ ‖p‖ * (P.majorant.bound * ε) := by
  set f := P.toFun A - P.toFun B
  have hf : eLpNorm f 2 T.cylinder.volume ≤ P.majorant.bound * ε :=
    (eLpNorm_mono_enorm fun x => P.enorm_toFun_sub_le hA hB x).trans
      ((P.majorant.eLpNorm_le (hA.1.sub hB.1).stronglyMeasurable.enorm one_le_two).trans
        (mul_le_mul_right ((eLpNorm_enorm _).trans_le h) _))
  have hf2 : MemLp f 2 T.cylinder.volume := ⟨((P.isSmooth hA).sub
    (P.isSmooth hB)).stronglyMeasurable.aestronglyMeasurable, hf.trans_lt (by finiteness)⟩
  have hfi (x : ℝ × N) : toForm (imaginaryPart (f x)) = f x := toForm_imaginaryPart fun i => by
    simp [f, P.re_eq_zero x i hA, P.re_eq_zero x i hB]
  have hf3 := imaginaryPart.comp_memLp' hf2
  have h1 : ⟪p, q⟫ + ⟪p, hf3.toLp _⟫ = 0 := by
    rw [← inner_add_right, L2.inner_def, ← h0]
    refine integral_congr_ae ?_
    filter_upwards [hp, hq, Lp.coeFn_add q (hf3.toLp _), hf3.coeFn_toLp] with x h1 h2 h3 h4
    rw [h3, Pi.add_apply, h4, ← toForm.inner_map_map, map_add, h1, h2, Function.comp_apply, hfi]
    exact congrArg _ (add_sub_cancel _ _)
  have h2 : ‖hf3.toLp _‖ₑ ≤ (P.majorant.bound * ε : ℝ≥0) := by
    rw [Lp.enorm_toLp, ENNReal.coe_mul]
    refine (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)).trans_le hf
    rw [Function.comp_apply, ← toForm.norm_map, hfi]
  rw [eq_neg_of_add_eq_zero_left h1, abs_neg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (enorm_le_coe.1 h2)
    (norm_nonneg _))

/-- **Regularity is open.** -/
theorem eventually_isRegularWith [IsNearlyDouble I N] [ConnectedSpace N] (hS : S.IsRegular)
    {𝓢 : Set (SliceTerm F)} (h𝓢 : 𝓢.Finite) (h𝓢' : ∀ Q ∈ 𝓢, S.IsDirection Q) (hB : S.IsInstanton B)
    (hb : ∃ K, ∀ x, ‖B x‖ ≤ K) (hBS : S.IsRegularWith 𝓢 B) {κ : Type*} {l : Filter κ}
    {c : κ → ι → ℝ} (hc : Tendsto c l (𝓝 0)) {A : κ → ℝ × N → FormSpace}
    (hA : ∀ n, (S + combination R (c n)).IsInstanton (A n))
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l, ∃ g ∈ F.cylinder.gaugeGroup,
      T.cylinder.IsClose K (F.cylinder.gaugeTransform g (A n)) B ε) :
    ∀ᶠ n in l, (S + combination R (c n)).IsRegularWith 𝓢 (A n) := by
  have := h𝓢.fintype
  obtain ⟨C, hC⟩ : ∃ C, F.cylinder.imaginaryForms.IsEmbedded C :=
    T.exists_isSobolevPiece_cylinder.imp' _ fun _ h => F.cylinder.imaginaryForms.isEmbedded h
  -- the terms at the limit
  have hq (Q : 𝓢) : MemLp (fun x => imaginaryPart (Q.1.line.toFun B x)) 2 T.cylinder.volume :=
    imaginaryPart.comp_memLp' (hB.memLp_toFun hS (h𝓢' Q Q.2))
  have hqB (Q : 𝓢) : ∀ᵐ x ∂T.cylinder.volume, toForm ((hq Q).toLp _ x) = Q.1.line.toFun B x := by
    filter_upwards [(hq Q).coeFn_toLp] with x hx
    rw [hx, toForm_imaginaryPart fun i => Q.1.line.re_eq_zero x i hB.isConnection]
  obtain ⟨K, hK, hinv⟩ := hB.exists_preimage hS hb hC hBS hqB
  lift K to ℝ≥0 using hK.le
  -- the size of the errors
  set k : ℝ≥0 := S.line.linearBound C + ∑ Q : 𝓢, Q.1.line.majorant.bound
  obtain ⟨ε, hε, hεk⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ K * (k * ε) < 1 / 2 := by
    refine ⟨(2 * (K * k) + 1)⁻¹, by positivity, ?_⟩
    rw [← mul_assoc, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) two_pos, one_mul, mul_comm]
    exact lt_add_one _
  obtain ⟨Z, -, hZ⟩ := h ε (ENNReal.coe_pos.2 hε)
  have hm : ∀ᶠ n in l, K * ∑ j, ‖c n j‖₊ * (R j).line.majorant.bound < 1 / 2 := by
    have h1 : Continuous fun c : ι → ℝ => K * ∑ j, ‖c j‖₊ * (R j).line.majorant.bound := by
      fun_prop
    refine hc.eventually (h1.tendsto' 0 0 (by simp) |>.eventually_lt_const (by positivity))
  filter_upwards [hZ, hm] with n hgn hn
  obtain ⟨g, hg, hgB⟩ := hgn
  rw [← isRegularWith_gaugeTransform_iff (hA n).isConnection hg]
  have hA' := (hA n).isConnection.gaugeTransform hg
  set A' := F.cylinder.gaugeTransform g (A n)
  have hb' : ∃ K, ∀ x, ‖A' x‖ ≤ K := by
    obtain ⟨K, hK⟩ := hb
    obtain ⟨K', hK'⟩ := hgB.exists_norm_le
    exact ⟨K' + K, fun x => (norm_le_norm_sub_add _ (B x)).trans (add_le_add (hK' x) (hK x))⟩
  intro ψ hψ hψQ
  have hψ2 : MemLp (fun x => imaginaryPart (ψ x)) 2 T.cylinder.volume :=
    imaginaryPart.comp_memLp' hψ.memLp
  set p := hψ2.toLp _
  have hp : ∀ᵐ x ∂T.cylinder.volume, toForm (p x) = ψ x := by
    filter_upwards [hψ2.coeFn_toLp] with x hx
    rw [hx, toForm_imaginaryPart (hψ.re_eq_zero x)]
  obtain ⟨J, r, hJ, hJp, hr⟩ := hinv p
  set m : ℝ≥0 := ∑ j, ‖c n j‖₊ * (R j).line.majorant.bound
  have h1 := abs_inner_le_of_norm_sub_le (x := J) (hψ.inner_sliceDeriv_eq_zero hA' hb' hC hp J)
    (Perturbation.norm_sliceDeriv_sub_le_of_near (P := S.line) hA' hB.isConnection hb' hb hC
      (hgB.symm.eLpNorm_le 4 (by simp)))
    (norm_sliceDeriv_add_combination_sub_le (S := S) R (c n) hA' hb' hC)
  have h2 (Q : 𝓢) := abs_inner_le_of_toFun hA' hB.isConnection hp (hqB Q) (hψQ Q Q.2)
    (hgB.eLpNorm_le 2 (by simp))
  have h3 : K * ((S.line.linearBound C * ε + m) + ∑ Q : 𝓢, Q.1.line.majorant.bound * ε) < 1 := by
    refine (add_lt_add hεk hn).trans_eq' ?_ |>.trans_eq (add_halves 1)
    rw [← Finset.sum_mul]
    ring
  have hp0 : p = 0 := eq_zero_of_abs_inner_le hJ h1 h2 hJp hr (by positivity) (by exact_mod_cast h3)
  have h4 : (fun x => ‖ψ x‖) =ᵐ[T.cylinder.volume] fun _ => 0 := by
    filter_upwards [hp, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with x h1 h2
    rw [← h1, hp0, h2, Pi.zero_apply, map_zero, norm_zero]
  exact funext fun x => norm_eq_zero.1 (congrFun ((hψ.isSmooth.continuous_norm.ae_eq_iff_eq
    T.cylinder.volume continuous_const).1 h4) x)

end FurtherProofs.Orbifold.SliceTerm
