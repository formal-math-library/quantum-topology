/-
The spectral flow along the radial path on quotients of the three-sphere.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Conjugation
import Canon.Lemmas.FurtherNotions.PoincareGrade.QuotientPairs
import Canon.Lemmas.FurtherNotions.PoincareGrade.WindowFlow

/-!
# Four eigenvalues rise along the radial path

Let `G` be a finite group of unit quaternions that contains `i` and `j`.  On `S³ / G`, in the
descended quaternion frame, the path `t (i, j, k)` leads from the trivial connection to a flat one.
Along it the eigenvalue zero of the three constant functions rises at once, and the eigenvalue
`4 t - 2` of the form `(i, j, k)` rises through zero at `t = 1 / 2`; no other eigenvalue comes near
zero, so the flow of the shifted Hessians is four.

## Main results

* `FurtherNotions.PoincareGrade.isSpectralFlow_radial`: the flow.
-/

open Set Module InstantonFloer.Closed FarTopology.InstantonClosed GaugeAnalysis Manifold3
  GaugeAnalysis.SphereGrade FurtherNotions.InstantonFloer
open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold (RoundThree)
open SingularInstanton (imUnit)

noncomputable section

namespace FurtherNotions.PoincareGrade

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The four eigenvectors are imaginary. -/
theorem modes_mem (s : ℝ) (b : Fin 4) : modes s b ∈ imaginaryValues := fun k => by
  fin_cases b <;> fin_cases k <;> simp [modes, imUnit_re]

/-- The constant eigenvectors for one eigenvalue. -/
theorem mem_span_modes_iff {s ν : ℝ} (h0 : 0 ≤ s) (hν : -(17 / 10) < ν) (p : PairSpace) :
    p ∈ Submodule.span ℝ (modes s '' {b | modeValue s b = ν}) ↔
      p ∈ imaginaryValues ∧ radialTerm s p = ν • p := by
  refine ⟨fun h => ?_, fun h => mem_span_modes h0 hν h.1 h.2⟩
  have hle : Submodule.span ℝ (modes s '' {b | modeValue s b = ν}) ≤ imaginaryValues ⊓
      LinearMap.ker ((radialTerm s).toLinearMap - ν • LinearMap.id) := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl, rfl⟩
    refine ⟨modes_mem s b, ?_⟩
    simp [radialTerm_modes]
  obtain ⟨h1, h2⟩ := hle h
  exact ⟨h1, by simpa [sub_eq_zero] using h2⟩

variable {G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)} [Finite G]
  {e : OrientedFrame (SphereQuotient.orientation G)}
  (he : ∀ a x, mfderiv (𝓡 3) (𝓡 3) (sphereCover G) x (sphereModel.toFun a x) =
    e.toFun a (sphereCover G x))
  (hG : ∀ k x, sphereCover G (leftPoint k x) = sphereCover G x ∧
    sphereCover G (-leftPoint k x) = sphereCover G x)
  [MeasurableSpace (SphereQuotient G)] [BorelSpace (SphereQuotient G)]
  (π : (loopFreeFamily e).Element)

omit [MeasurableSpace (SphereQuotient G)] [BorelSpace (SphereQuotient G)] in
/-- The path is smooth. -/
theorem isPath_radial : IsPath (0 : Form (SphereQuotient G)) (unitForm (SphereQuotient G))
    fun t => t • unitForm (SphereQuotient G) :=
  ⟨zero_smul _ _, one_smul _ _, fun t a => ⟨contMDiff_const (c := t • imUnit a), fun x => by
    simp [unitForm, imUnit_re]⟩, fun a => contMDiff_fst.smul (contMDiff_const (c := imUnit a))⟩

include he hG in
/-- The eigenspaces for small eigenvalues. -/
theorem eigenspace_radial {s δ μ : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hμ : |μ + δ| + 3 * s < 4)
    (hμ' : -(17 / 10) < μ + δ) :
    SpectralFlow.eigenspace
        (shiftedHessian (loopFreeFamily e) π δ (s • unitForm (SphereQuotient G))) μ =
      Submodule.span ℝ ((fun b => constantPair (SphereQuotient G) (modes s b)) ''
        {b | modeValue s b - δ = μ}) := by
  have hS : {b | modeValue s b - δ = μ} = {b | modeValue s b = μ + δ} := by
    ext b
    exact sub_eq_iff_eq_add
  rw [hS, ← image_image (constantPair (SphereQuotient G)) (modes s), Submodule.span_image]
  ext u
  rw [mem_eigenspace_shiftedHessian_iff _ _ _ (isPath_radial.2.2.1 s), Submodule.mem_map]
  have hg : (loopFreeFamily e).gradientDeriv π (s • unitForm (SphereQuotient G)) u.2 = 0 := by
    funext a x
    simp [PerturbationFamily.gradientDeriv, gradient_loopFreeFamily]
  rw [hessian, hg, Prod.mk_zero_zero, add_zero, sub_eq_iff_eq_add, ← add_smul,
    isEigenpair_iff he hG h0 h1 hμ]
  simp only [mem_span_modes_iff h0 hμ', and_assoc]

omit [Finite G] [MeasurableSpace (SphereQuotient G)] [BorelSpace (SphereQuotient G)] in
/-- The constant pairs of the four eigenvectors are independent. -/
theorem linearIndependent_constantPair_modes (s : ℝ) :
    LinearIndependent ℝ fun b => constantPair (SphereQuotient G) (modes s b) :=
  (linearIndependent_modes s).map' _
    (LinearMap.ker_eq_bot.2 (constantPair_injective (SphereQuotient G)))

/-- The eigenvalues move continuously. -/
theorem continuous_modeValue (b : Fin 4) : Continuous fun s => modeValue s b := by
  fin_cases b
  · exact continuous_radialValue
  · exact continuous_radialValue
  · exact continuous_radialValue
  · exact (continuous_const.mul continuous_id).sub continuous_const

include he hG in
/-- **The flow in one window.** -/
theorem isSpectralFlow_window {δ a α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) (ha : 0 < a)
    (ha' : a + δ + 3 * β < 4) (hδ : 0 ≤ δ) (ha2 : a < 17 / 10)
    (hda : ∀ t ∈ Icc α β, ∀ b, |modeValue t b - δ| ≠ a) :
    SpectralFlow.IsSpectralFlow
      (fun t => shiftedHessian (loopFreeFamily e) π δ (t • unitForm (SphereQuotient G))) α β
      ((ncard {b | modeValue β b - δ ∈ Icc 0 a} : ℤ) -
        (ncard {b | modeValue α b - δ ∈ Icc 0 a} : ℤ)) :=
  isSpectralFlow_of_eigenvectors hαβ ha
    (E := fun t b => constantPair (SphereQuotient G) (modes t b))
    (d := fun t b => modeValue t b - δ) (fun t _ => linearIndependent_constantPair_modes t)
    (fun b => ((continuous_modeValue b).sub continuous_const).continuousOn) hda
    fun t ht μ hμ => by
      refine eigenspace_radial he hG π (hα.trans ht.1) (ht.2.trans hβ) ?_ (by linarith [hμ.1])
      have h1 : |μ + δ| ≤ a + δ := abs_le.2 ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
      linarith [ht.2]

open Classical in
/-- The eigenvalues in a window are counted in two steps. -/
theorem ncard_modeValue (s δ a : ℝ) : (ncard {b | modeValue s b - δ ∈ Icc 0 a} : ℤ) =
    (if radialValue s - δ ∈ Icc 0 a then 3 else 0) +
      if 4 * s - 2 - δ ∈ Icc 0 a then 1 else 0 := by
  rw [ncard_eq_toFinset_card', toFinset_ofPred, Finset.card_filter, Fin.sum_univ_four]
  change ((((if radialValue s - δ ∈ Icc 0 a then 1 else 0) +
    (if radialValue s - δ ∈ Icc 0 a then 1 else 0) +
    (if radialValue s - δ ∈ Icc 0 a then 1 else 0) +
    if 4 * s - 2 - δ ∈ Icc 0 a then 1 else 0 : ℕ)) : ℤ) = _
  split_ifs <;> rfl

include he hG in
/-- **Four eigenvalues rise along the radial path.** -/
theorem isSpectralFlow_radial {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    SpectralFlow.IsSpectralFlow
      (fun t => shiftedHessian (loopFreeFamily e) π δ (t • unitForm (SphereQuotient G))) 0 1 4 := by
  have hlow : ∀ s, 0 ≤ radialValue s := fun s => by
    have := Real.le_sqrt_of_sq_le (x := 1 - s) (y := (s - 1) ^ 2 + 8 * s ^ 2) (by nlinarith)
    rw [radialValue]
    linarith
  have hup : ∀ s c, 0 ≤ 1 - s + c → (s - 1) ^ 2 + 8 * s ^ 2 ≤ (1 - s + c) ^ 2 →
      radialValue s ≤ c := fun s c hc h => by
    have := Real.sqrt_le_iff.2 ⟨hc, h⟩
    rw [radialValue]
    linarith
  have hge : ∀ s c, (1 - s + c) ^ 2 ≤ (s - 1) ^ 2 + 8 * s ^ 2 → c ≤ radialValue s :=
    fun s c h => by
      have := Real.le_sqrt_of_sq_le h
      rw [radialValue]
      linarith
  have habs : ∀ (t : ℝ) (b : Fin 4) (a : ℝ), |radialValue t - δ| ≠ a → |4 * t - 2 - δ| ≠ a →
      |modeValue t b - δ| ≠ a := fun t b a ha hb => by
    fin_cases b
    exacts [ha, ha, ha, hb]
  have w1 := isSpectralFlow_window he hG π (δ := δ) (a := 3 / 5) (α := 0) (β := 3 / 10) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by linarith) h0.le (by norm_num)
    fun t ht b => habs t b _ (ne_of_lt (abs_lt.2 ⟨by linarith [hlow t], by
      linarith [hup t (2 / 5) (by linarith [ht.2]) (by nlinarith [ht.1, ht.2])]⟩))
      (ne_of_gt (lt_abs.2 (Or.inr (by linarith [ht.2]))))
  have w2 := isSpectralFlow_window he hG π (δ := δ) (a := 3 / 2) (α := 3 / 10) (β := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) h0.le (by norm_num)
    fun t ht b => habs t b _ (ne_of_lt (abs_lt.2 ⟨by linarith [hlow t], by
      linarith [hup t (7 / 5) (by linarith [ht.2]) (by nlinarith [ht.1, ht.2])]⟩))
      (ne_of_lt (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have w3 := isSpectralFlow_window he hG π (δ := δ) (a := 1 / 5) (α := 3 / 5) (β := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) h0.le (by norm_num)
    fun t ht b => habs t b _ (ne_of_gt (lt_abs.2 (Or.inl (by
      linarith [hge t 1 (by nlinarith [ht.1, ht.2])]))))
      (ne_of_gt (lt_abs.2 (Or.inl (by linarith [ht.1]))))
  have hl1 := hge (3 / 10) (1 / 100) (by norm_num)
  have hl1' := hup (3 / 10) (3 / 5) (by norm_num) (by norm_num)
  have hl2 := hge (3 / 5) (13 / 10) (by norm_num)
  have hl2' := hup (3 / 5) (3 / 2) (by norm_num) (by norm_num)
  have hl3 := hge 1 1 (by norm_num)
  have h := (w1.append w2).append w3
  simp only [ncard_modeValue] at h
  rw [if_pos ⟨by linarith, by linarith⟩, if_neg fun h => by linarith [h.1],
    if_neg fun h => by linarith [h.1, radialValue_zero], if_neg fun h => by linarith [h.1],
    if_pos ⟨by linarith, by linarith⟩, if_pos ⟨by linarith, by linarith⟩,
    if_pos ⟨by linarith, by linarith⟩, if_neg fun h => by linarith [h.1],
    if_neg fun h => by linarith [h.2], if_neg fun h => by linarith [h.2],
    if_neg fun h => by linarith [h.2], if_neg fun h => by linarith [h.2]] at h
  exact h

end FurtherNotions.PoincareGrade
