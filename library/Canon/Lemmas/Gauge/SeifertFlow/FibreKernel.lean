/-
The kernel of the fibre part for pairs with fibre components that differ by no integer.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.Reading
import Canon.Lemmas.Gauge.SeifertFlow.ContactInvariant
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Reading
import Canon.Lemmas.Gauge.SeifertFlow.MatrixPair

/-!
# The kernel along the fibres

Let two forms read in frames as forms with the fibre components `c` and `c'`. A pair of matrix
forms which the Lie derivative along the fibres kills satisfies on the chart, in the two frames,
`f' = -i (c i - c' j) f` in the entry `(i, j)`, and is periodic. So it vanishes if no difference of
components is an integer, and then the fibre part of the twisted operator is injective.

## Main results

* `Gauge.SeifertFlow.eq_zero_of_liePair_eq_zero`: the kernel is trivial.
* `Gauge.SeifertFlow.eq_zero_of_fibreOp_eq_zero`: the fibre part is injective.
-/

open Set Function Filter Topology Manifold3.SeifertBlocks
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

/-- A periodic solution of the transport equation between two periodic unitary frames with
constant diagonal coefficients that differ by no integer vanishes. -/
theorem eq_zero_of_periodic_transport {G H G' H' W : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ t, G t ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hH : ∀ t, H t ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hGd : ∀ t, HasDerivAt G (G' t) t) (hHd : ∀ t, HasDerivAt H (H' t) t)
    {c c' : Fin 2 → ℝ} (hne : ∀ i j (k : ℤ), c i - c' j ≠ k)
    (hW : ∀ t, HasDerivAt W (W t * (H t * imagDiag c' * star (H t) - H' t * star (H t)) -
      (G t * imagDiag c * star (G t) - G' t * star (G t)) * W t) t)
    (hGp : ∀ t, G (t + 2 * Real.pi) = G t) (hHp : ∀ t, H (t + 2 * Real.pi) = H t)
    (hWp : ∀ t, W (t + 2 * Real.pi) = W t) (t : ℝ) : W t = 0 := by
  set f : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s => star (G s) * W s * H s with hf
  have hg1 : ∀ s, star (G s) * G s = 1 := fun s => Matrix.mem_unitaryGroup_iff'.1 (hG s)
  have hg2 : ∀ s, G s * star (G s) = 1 := fun s => Matrix.mem_unitaryGroup_iff.1 (hG s)
  have hh1 : ∀ s, star (H s) * H s = 1 := fun s => Matrix.mem_unitaryGroup_iff'.1 (hH s)
  have hh2 : ∀ s, H s * star (H s) = 1 := fun s => Matrix.mem_unitaryGroup_iff.1 (hH s)
  have hfd : ∀ s, HasDerivAt f (f s * imagDiag c' - imagDiag c * f s) s := fun s => by
    have hzero : star (G' s) * G s + star (G s) * G' s = 0 :=
      (((hGd s).star.mul (hGd s)).congr_of_eventuallyEq
        (Eventually.of_forall fun r => (hg1 r).symm)).unique (hasDerivAt_const s 1)
    have hsG : star (G' s) = -(star (G s) * G' s * star (G s)) := by
      calc star (G' s) = star (G' s) * G s * star (G s) := by rw [mul_assoc, hg2, mul_one]
        _ = -(star (G s) * G' s) * star (G s) := by rw [eq_neg_of_add_eq_zero_left hzero]
        _ = _ := by rw [neg_mul]
    refine (((hGd s).star.mul (hW s)).mul (hHd s)).congr_deriv ?_
    rw [hsG]
    simp only [hf, Pi.mul_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.neg_mul,
      Matrix.add_mul]
    simp only [← Matrix.mul_assoc (star (G s)) (G s), hg1, hh1, Matrix.one_mul, Matrix.mul_one]
    abel
  have hf0 : f t = 0 := Matrix.ext fun i j => by
    have hd : ∀ s, HasDerivAt (fun r : ℝ => f r i j)
        ((f s * imagDiag c' - imagDiag c * f s) i j) s := fun s =>
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt
        s (hfd s)
    set δ : ℂ := ((c i - c' j : ℝ) : ℂ) * Complex.I with hδ
    have hg : ∀ s, HasDerivAt (fun r : ℝ => Complex.exp ((r : ℂ) * δ) * f r i j) 0 s := fun s => by
      refine ((((hasDerivAt_id s).ofReal_comp).mul_const δ).cexp.mul (hd s)).congr_deriv ?_
      simp only [Matrix.sub_apply, imagDiag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hδ,
        Complex.ofReal_sub, id, Complex.ofReal_one]
      ring
    have h2 := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) (t + 2 * Real.pi) t
    have hper : f (t + 2 * Real.pi) = f t := by simp only [hf, hGp, hHp, hWp]
    rw [hper, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc] at h2
    rw [Matrix.zero_apply]
    by_contra hne0
    have h1 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * δ) = 1 :=
      mul_right_cancel₀ hne0 ((mul_left_cancel₀ (Complex.exp_ne_zero _) h2).trans (one_mul _).symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    refine hne i j k ?_
    have h3 := congrArg Complex.im hk
    simp [hδ] at h3
    nlinarith [Real.pi_pos]
  calc W t = G t * star (G t) * W t * (H t * star (H t)) := by
        rw [hg2, hh2, one_mul, mul_one]
    _ = G t * f t * star (H t) := by simp only [hf, mul_assoc]
    _ = 0 := by rw [hf0, mul_zero, zero_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : Manifold3.SeifertBlocks o α β a b} {n n' : Fin 3 → Fin 2 → ℤ}
  {G H : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {D D' : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
  {A A' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
  {c c' : Fin 2 → ℝ}

section Transport

variable (hβ : ∀ i, 0 < β i) (hG : IsPantsFrame α β a b n G) (hH : IsPantsFrame α β a b n' H)
  (hA : HasReading B G D A) (hA' : HasReading B H D' A')
  (hc : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → D p (1, 0) = imagDiag c)
  (hc' : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → D' p (1, 0) = imagDiag c')
  (hne : ∀ i j (k : ℤ), c i - c' j ≠ k)

include hG hH hA hA' hc hc' hne in
/-- A periodic function on the chart which the twisted derivative along the fibre kills
vanishes. -/
theorem eq_zero_of_chartDeriv_eq_zero {s : ℝ × ℂ → MatrixValues}
    (hs : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → DifferentiableAt ℝ s p)
    (hper : ∀ φ z, z ∈ ({0, 1} : Set ℂ)ᶜ → s (φ + 2 * Real.pi, z) = s (φ, z))
    (h : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      chartDeriv B (matrixPairForm A A') s p (1, 0) = 0)
    {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) : s p = 0 := by
  obtain ⟨φ, z⟩ := p
  have hU : IsOpen ((univ : Set ℝ) ×ˢ ({0, 1} : Set ℂ)ᶜ) :=
    isOpen_univ.prod (toFinite _).isClosed.isOpen_compl
  have hline : ∀ t : ℝ, HasDerivAt (fun r : ℝ => ((r, z) : ℝ × ℂ)) ((1, 0) : ℝ × ℂ) t := fun t =>
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have hd : ∀ {F : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ},
      ContDiffOn ℝ ∞ F (univ ×ˢ {0, 1}ᶜ) → ∀ t : ℝ,
      HasDerivAt (fun r : ℝ => F (r, z)) (fderiv ℝ F (t, z) (1, 0)) t := fun hF t =>
    ((hF.contDiffAt (hU.mem_nhds (mk_mem_prod (mem_univ t) hp))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hline t)
  refine valueMatrix.map_eq_zero_iff.1 (eq_zero_of_periodic_transport
    (G := fun t => G (t, z)) (H := fun t => H (t, z))
    (W := fun t => valueMatrix (s (t, z)))
    (fun t => hG.mem_unitaryGroup t z hp) (fun t => hH.mem_unitaryGroup t z hp)
    (hd hG.contDiffOn) (hd hH.contDiffOn) hne (fun t => ?_)
    (fun t => hG.periodic t z hp) (fun t => hH.periodic t z hp)
    (fun t => by rw [hper t z hp]) φ)
  refine (valueMatrix.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hs (t, z) hp).hasFDerivAt.comp_hasDerivAt t (hline t))).congr_deriv ?_
  have h1 := congrArg valueMatrix (h (t, z) hp)
  rw [chartDeriv, map_add, valueMatrix_matrixPairForm, map_zero] at h1
  have e : A (B.chart (t, z)) ![chartVector B (t, z) ((1, 0) : ℝ × ℂ)] = _ := hA (t, z) hp (1, 0)
  have e' : A' (B.chart (t, z)) ![chartVector B (t, z) ((1, 0) : ℝ × ℂ)] = _ :=
    hA' (t, z) hp (1, 0)
  rw [e, e', gaugeForm_apply, gaugeForm_apply, hc (t, z) hp, hc' (t, z) hp] at h1
  exact (eq_neg_of_add_eq_zero_left h1).trans (neg_sub _ _)

include hβ in
/-- The chart is periodic. -/
theorem chart_add_two_pi (φ : ℝ) {z : ℂ} (hz : z ∈ ({0, 1} : Set ℂ)ᶜ) :
    B.chart (φ + 2 * Real.pi, z) = B.chart (φ, z) :=
  (B.chart_eq_iff hβ _ _ hz hz).2 ⟨rfl, 1, by simp⟩

include hβ hG hH hA hA' hc hc' hne in
/-- **The kernel is trivial.** -/
theorem eq_zero_of_liePair_eq_zero
    (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      twistedCurvature (matrixPairForm A A') x ((B.fibreData hβ).field x) v = 0)
    (hΦ : Manifold.IsSmoothForm (𝓡 3) (matrixPairForm A A'))
    {v : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
    (hv : ((B.fibreData hβ).circleCalculus hF hΦ).liePair v = 0) : v = 0 := by
  set C := (B.fibreData hβ).circleCalculus hF hΦ
  have hfield : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      (B.fibreData hβ).field (B.chart p) = chartVector B p ((1, 0) : ℝ × ℂ) := fun p hp =>
    B.circleField_chart hβ hp
  have hcon : ∀ {k : ℕ} (η : valuedForms (𝓡 3) M MatrixValues (k + 1)),
      Manifold.IsSmoothForm (𝓡 3) ((B.fibreData hβ).contractForm k η.1) := fun {k} η =>
    (C.contract k η).2
  have hlie : ∀ (η : valuedForms (𝓡 3) M MatrixValues 1) (p : ℝ × ℂ),
      p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ w : ℝ × ℂ, (C.lie 0 η).1 (B.chart p) ![chartVector B p w] =
        chartDeriv B (matrixPairForm A A') (chartValue B η.1 w) p (1, 0) := fun η p hp w => by
    change (B.fibreData hβ).contractForm 1 (twistedExtDeriv (matrixPairForm A A') η.1) (B.chart p)
        ![chartVector B p w] + twistedExtDeriv (matrixPairForm A A')
        ((B.fibreData hβ).contractForm 0 η.1) (B.chart p) ![chartVector B p w] = _
    rw [FibreData.contractForm_apply, hfield p hp,
      twistedExtDeriv_chart_one hβ η.2 hp, twistedExtDeriv_chart_zero hβ (hcon η) hp]
    have he : chartFunction B ((B.fibreData hβ).contractForm 0 η.1) =ᶠ[𝓝 p]
        chartValue B η.1 (1, 0) :=
      eventually_of_mem (((toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.preimage
        continuous_snd).mem_nhds hp) fun q hq => by
        rw [chartFunction, FibreData.contractForm_apply, hfield q hq]
        rfl
    simp only [chartDeriv, he.fderiv_eq, he.self_of_nhds]
    abel
  have h0 : C.lie 0 v.1 = 0 := congrArg Prod.fst hv
  have h2 : C.lie 2 v.2 = 0 := congrArg Prod.snd hv
  have hone : v.1 = 0 := by
    refine Subtype.ext (B.eq_zero_of_forall_chart hβ v.1.2 fun p hp => ?_)
    refine ContinuousAlternatingMap.ext fun w => ?_
    obtain ⟨u, hu⟩ : ∃ u : ℝ × ℂ, chartVector B p u = w 0 :=
      (B.bijective_mfderiv_chart hβ hp).2 (w 0)
    rw [show w = ![chartVector B p u] from funext fun i => by fin_cases i; exact hu.symm]
    refine (eq_zero_of_chartDeriv_eq_zero hG hH hA hA' hc hc' hne
      (s := chartValue B v.1.1 u)
      (fun q hq => (contDiffAt_chartValue hβ v.1.2 u hq).differentiableAt (by simp))
      (fun φ z hz => ?_) (fun q hq => ?_) hp).trans rfl
    · have hch := chart_add_two_pi (B := B) hβ φ hz
      have hev : ∀ᶠ q in 𝓝 ((φ, z) : ℝ × ℂ), B.chart (q + (2 * Real.pi, 0)) = B.chart q :=
        eventually_of_mem (((toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.preimage
          continuous_snd).mem_nhds hz) fun q hq => by
          obtain ⟨r, y⟩ := q
          simpa using chart_add_two_pi (B := B) hβ r hq
      have hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart ((φ, z) + (2 * Real.pi, 0)) :=
        (B.contMDiffAt_chart hβ (by simpa using hz)).mdifferentiableAt (by simp)
      have hmf := mfderiv_add_right hev hT u
      have key : ∀ x y : M, x = y → ∀ z : EuclideanSpace ℝ (Fin 3),
          (v.1.1 x : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] MatrixValues) ![z] =
            (v.1.1 y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] MatrixValues) ![z] := by
        rintro x _ rfl z
        rfl
      have h' : chartValue B v.1.1 u ((φ, z) + (2 * Real.pi, 0)) = chartValue B v.1.1 u (φ, z) :=
        (congrArg (fun z : EuclideanSpace ℝ (Fin 3) =>
          (v.1.1 _ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] MatrixValues) ![z]) hmf).trans
            (key _ _ (hev.self_of_nhds) _)
      simpa using h'
    · rw [← hlie v.1 q hq u, h0]
      rfl
  have hstar : C.star 3 0 v.2 = 0 := by
    refine Subtype.ext (B.eq_zero_of_forall_chart hβ (C.star 3 0 v.2).2 fun p hp => ?_)
    refine FibreData.ext_zero ?_
    refine eq_zero_of_chartDeriv_eq_zero hG hH hA hA' hc hc' hne
      (s := chartFunction B (C.star 3 0 v.2).1)
      (fun q hq => (contDiffAt_chartFunction hβ (C.star 3 0 v.2).2 hq).differentiableAt (by simp))
      (fun φ z hz => ?_) (fun q hq => ?_) hp
    · have key : ∀ x y : M, x = y →
          (C.star 3 0 v.2).1 x ![] = (C.star 3 0 v.2).1 y ![] := by
        rintro x _ rfl
        rfl
      exact key _ _ (chart_add_two_pi (B := B) hβ φ hz)
    · have hz0 : C.lieZero (C.star 3 0 v.2) = 0 := by
        rw [(B.isStarInvariant_fibreData hβ hF hΦ).lieZero_star v.2, h2, map_zero]
      rw [← twistedExtDeriv_chart_zero hβ (C.star 3 0 v.2).2 hq, ← hfield q hq]
      exact ((B.fibreData hβ).contractForm_apply _ _ ![]).symm.trans
        (congrArg (fun η : valuedForms (𝓡 3) M MatrixValues 0 => η.1 (B.chart q) ![]) hz0)
  refine Prod.ext hone ?_
  rw [← C.star_star 3 0 v.2 rfl, hstar, map_zero]
  rfl

include hβ hG hH hA hA' hc hc' hne in
/-- **The fibre part is injective.** -/
theorem eq_zero_of_fibreOp_eq_zero
    (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      twistedCurvature (matrixPairForm A A') x ((B.fibreData hβ).field x) v = 0)
    (hΦ : Manifold.IsSmoothForm (𝓡 3) (matrixPairForm A A'))
    {p : (pairCharts (B.contactMetric hβ one_ne_zero) o MatrixValues).SmoothSection}
    (hp : (B.fibreData hβ).fibreOp hF hΦ p = 0) : p = 0 := by
  set C := (B.fibreData hβ).circleCalculus hF hΦ
  set e := pairEquiv (B.contactMetric hβ one_ne_zero) o MatrixValues
  have h1 : C.symbol (C.liePair (e p)) = 0 := by
    rw [FibreData.fibreOp, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm] at hp
    exact e.symm.map_eq_zero_iff.1 hp
  have h2 := C.symbol_symbol (C.liePair (e p))
  rw [h1, map_zero, eq_comm, neg_eq_zero] at h2
  exact e.map_eq_zero_iff.1 (eq_zero_of_liePair_eq_zero hβ hG hH hA hA' hc hc' hne hF hΦ h2)

end Transport

end Gauge.SeifertFlow

end
