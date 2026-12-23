/-
The derivatives of the values of vacua at moving words.
-/
import Canon.Lemmas.ConformalBlock.Integrable.SlModule
import Canon.Lemmas.FurtherProofs.LaszloSection.FrameSeries

/-!
# The derivatives of the values of vacua

The words that glue the bundles of a family of representations move the value of a linear form by
the linear form of the gluing at the logarithmic derivative of the frames, and by the one-form of
the words. In a direction in which the curve does not move, two families of frames differ by
functions regular off the marked point, so that for a vacuum they give the same value.

## Main results

* `FurtherProofs.LaszloSection.IsFrameSeries.hasLineDerivAt_apply_mul`: the derivative.
* `FurtherProofs.LaszloSection.IsFrameSeries.gluingForm_eq`: two families of frames.
-/

open FarTopology.ConformalBlocks FlatConnection LaszloLoops LaszloRoute Matrix QuantumRep.SUn
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear
open Filter Topology Set
open scoped MatrixGroups TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {n : WithTop ℕ∞}
  {J : Set T} {t e : T} {K : ℕ}

/-- Coefficients that vanish for all parameters have derivatives that vanish. -/
theorem HasMatrixDerivAt.vanishesBelow {Y : T → Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    {Y' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} (hY : HasMatrixDerivAt Y Y' t e) {b : ℤ}
    {i j : Fin N} (hb : ∀ᶠ s in 𝓝 t, VanishesBelow b (Y s i j)) : VanishesBelow b (Y' i j) := by
  intro k hk
  have h1 := (hY i j k).congr_of_eventuallyEq (hb.mono fun s hs => (hs k hk).symm)
  exact HasDerivAt.unique h1 (hasDerivAt_const (0 : ℝ) (0 : ℂ))

/-- **The derivative of the action of a family of loops of matrices on a vector.** -/
theorem hasLineDerivAt_matrixAction [NeZero N] (hN : 2 ≤ N)
    {Y : T → Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    {Y' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} (hY : IsMatrixFamily n J Y)
    (hY' : HasMatrixDerivAt Y Y' t e) (u : vacuumModule hN K)
    (φ : Module.Dual ℂ (vacuumModule hN K)) :
    HasLineDerivAt ℝ (fun s => φ (matrixAction (vacuumRep hN K) (Y s) u))
      (φ (matrixAction (vacuumRep hN K) Y' u)) t e := by
  have h1 : ∀ X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ), φ (matrixAction (vacuumRep hN K) X u) =
      ∑ i, ∑ j, φ ((vacuumRep hN K).toLieHom
        (loop _ _ (X i j ⊗ₜ slProjection (Matrix.single i j 1))) u) := fun X => by
    rw [matrixAction, LinearMap.comp_apply, matrixLoop_apply]
    simp only [map_sum, LinearMap.sum_apply]
    rfl
  simp only [h1]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  obtain ⟨m, hm⟩ := isSmoothModule_slRep hN (w := vacuumWeight hN K) u
  obtain ⟨b, hb⟩ := (hY i j).2
  have h2 : ∀ d : LaurentSeries ℂ, VanishesBelow b d → φ ((vacuumRep hN K).toLieHom
      (loop _ _ (d ⊗ₜ slProjection (Matrix.single i j 1))) u) = ∑ k ∈ Finset.Icc b m,
        d.coeff k * φ (modeMap (vacuumRep hN K) k (slProjection (Matrix.single i j 1)) u) :=
    fun d hd => by
      rw [AffineLaurent.loop_apply_eq_sum (vacuumRep hN K) (fun d hd => hm d _ hd) hd (hi := m)
        (le_add_of_nonneg_right zero_le_one), map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  have h3 : VanishesBelow b (Y' i j) := hY'.vanishesBelow (.of_forall fun s => hb s)
  simp only [h2 _ h3, h2 _ (hb _)]
  exact HasDerivAt.fun_sum fun k _ => HasDerivAt.mul_const (hY' i j k) _

/-- The derivative of the linear form of a gluing along a family of loops. -/
theorem hasLineDerivAt_gluingForm [NeZero N] (hN : 2 ≤ N)
    {Y : T → Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    {Y' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} (hY : IsMatrixFamily n J Y)
    (hY' : HasMatrixDerivAt Y Y' t e) (P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ))
    (w : List (RootFactor N)) (φ : Module.Dual ℂ (vacuumModule hN K)) :
    HasLineDerivAt ℝ (fun s => gluingForm hN P w φ (Y s)) (gluingForm hN P w φ Y') t e := by
  have h1 := ((hasMatrixDerivAt_const ((P⁻¹).1 * eulerMatrix P.1) t e).mul
    (isMatrixFamily_const _) hY hY').hasLineDerivAt_coeff_trace 0
  rw [zero_mul, zero_add] at h1
  exact HasDerivAt.fun_sub (hasLineDerivAt_matrixAction hN hY hY' (loopOrbitVector hN K w) φ)
    (HasDerivAt.mul_const (HasDerivAt.const_mul (K : ℂ) h1) (φ (loopOrbitVector hN K w)))

variable {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : T → Rep g N}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ))}
  {P : T → SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}

/-- The derivative of the value of a linear form at the orbit vectors of the words, through the
logarithmic derivative of the frame. -/
theorem IsFrameSeries.hasLineDerivAt_apply_mul [NeZero N] (hN : 2 ≤ N)
    (hP : IsFrameSeries h ρ n J L P) (hn : n ≠ 0) (ht : t ∈ J)
    {P' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hP' : HasMatrixDerivAt (fun s => (P s).1) P' t e) (φ : Module.Dual ℂ (vacuumModule hN K)) :
    HasLineDerivAt ℝ (fun s => φ (loopOrbitVector hN K (wordAt L s)))
      (-gluingForm hN (P t) (wordAt L t) φ (((P t)⁻¹).1 * P') -
        K * transportForm t L (P t) e * φ (loopOrbitVector hN K (wordAt L t))) t e := by
  have h0 : ∀ s ∈ J, P s * wordSeries (wordAt L s) ∈ regularLoops N := fun s hs =>
    (hP.isFrameExpansion s hs).mul_wordSeries_mem
  have h1 := hP'.mul hP.isMatrixFamily (isMatrixFamily_wordSeries hP.contDiffOn)
    (hasMatrixDerivAt_wordSeries hP.isOpen hn ht hP.contDiffOn e)
  have h2 : ∀ i j, VanishesBelow 0 _ := fun i j => h1.vanishesBelow (b := 0) (i := i) (j := j) (by
    filter_upwards [hP.isOpen.mem_nhds ht] with s hs using mem_regularLoops_iff.1 (h0 s hs) i j)
  have h3 := gluingForm_conj_eq_zero hN (φ := φ) (h0 t ht)
    (vanishesBelow_mul h2 (mem_regularLoops_iff.1 (inv_mem (h0 t ht))))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = wordVelocity t e L := ⟨_, rfl⟩
  have h4 : ((P t)⁻¹).1 * ((P' * (wordSeries (wordAt L t)).1 +
      (P t).1 * (Z * (wordSeries (wordAt L t)).1)) * ((P t * wordSeries (wordAt L t))⁻¹).1) *
        (P t).1 = ((P t)⁻¹).1 * P' + Z := by
    have h5 : (wordSeries (wordAt L t)).1 * ((wordSeries (wordAt L t))⁻¹).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (wordSeries (wordAt L t)))
    have h6 : ((P t)⁻¹).1 * (P t).1 = 1 := congrArg Subtype.val (inv_mul_cancel (P t))
    have h7 : ((P t * wordSeries (wordAt L t))⁻¹).1 = ((wordSeries (wordAt L t))⁻¹).1 *
      ((P t)⁻¹).1 := congrArg Subtype.val (mul_inv_rev (P t) (wordSeries (wordAt L t)))
    rw [h7]
    generalize ((P t)⁻¹).1 = Q at *
    generalize (P t).1 = P at *
    generalize ((wordSeries (wordAt L t))⁻¹).1 = V at *
    generalize (wordSeries (wordAt L t)).1 = W at *
    calc _ = Q * P' * (W * V) * (Q * P) + Q * P * Z * (W * V) * (Q * P) := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = _ := by simp only [h5, h6, mul_one, one_mul]
  rw [← hZ] at h3
  rw [h4, map_add, ← eq_neg_iff_add_eq_zero] at h3
  refine (congrArg (HasLineDerivAt ℝ _ · t e) ?_).mp
    (hasWeakLineDerivAt_loopOrbitVector hN K hP.isOpen hn ht hP.contDiffOn e (P t) φ)
  rw [h3, neg_neg, map_sub, map_smul, smul_eq_mul, hZ]
  change _ = φ (matrixAction _ _ _) - K * conjugationResidue (P t) _ * _ - _
  ring

/-- The quotient of two frames of one bundle expands a matrix of functions regular off the marked
point. -/
theorem IsFrameExpansion.exists_isRegularOffOrbit {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w w' : List (RootFactor N)}
    {P P' : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)} (hP : IsFrameExpansion h R w P)
    (hP' : IsFrameExpansion h R w' P') : ∃ G : ℂ → Matrix (Fin N) (Fin N) ℂ,
      (∀ i j, IsRegularOffOrbit (mirrorMarking h) fun z => G z i j) ∧
        IsMatrixExpansion ((P⁻¹).1 * P'.1) fun s => G (Complex.I + s) := by
  obtain ⟨r, A, B, -, hAB, hPA⟩ := hP
  obtain ⟨r', A', B', -, hAB', hPA'⟩ := hP'
  refine ⟨fun z => (A z).adjugate * A' z, fun i j => ⟨?_, fun x z hz =>
    congrFun (congrFun ?_ i) j⟩, ?_⟩
  · have h1 := fun i j => differentiableOn_adjugate hAB.isHolomorphicOffOrbit i j
    simp only [IsHolomorphicOffOrbit, Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun l _ => (h1 i l).fun_mul (hAB'.isHolomorphicOffOrbit l j)
  · have hz' : ((markedGenerator (mirrorMarking h) x • z : UpperHalfPlane) : ℂ) ∉
        markedOrbit (mirrorMarking h) := fun hm =>
      hz ((smul_mem_markedOrbit_iff _ (PresentedGroup.of (some x)) z).1 hm)
    have hR : (R x).adjugate * R x = 1 := by
      have h2 := hAB.det_eq_one _ hz'
      rw [hAB.map_generator x z hz, Matrix.det_mul, hAB.det_eq_one z hz, mul_one] at h2
      rw [Matrix.adjugate_mul, h2, one_smul]
    rw [hAB.map_generator x z hz, hAB'.map_generator x z hz, Matrix.adjugate_mul_distrib, mul_assoc,
      ← mul_assoc (R x).adjugate, hR, one_mul]
  · rw [show (P⁻¹).1 = P.1.adjugate from Matrix.SpecialLinearGroup.coe_inv P]
    exact hPA.adjugate.mul hPA'

/-- **The logarithmic derivatives of two families of frames** have the same value under the linear
form of the first, in a direction in which the curve does not move. -/
theorem IsFrameSeries.gluingForm_eq [NeZero N] (hg : 2 ≤ g) (hN : 2 ≤ N)
    (hP : IsFrameSeries h ρ n J L P) (hn : n ≠ 0) (ht : t ∈ J) (hh : IsTeichmullerPoint (h t))
    {m : WithTop ℕ∞} {J' : Set T} {L' : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ))}
    {Q : T → SpecialLinearGroup (Fin N) (LaurentSeries ℂ)} (hQ : IsFrameSeries h ρ m J' L' Q)
    (ht' : t ∈ J') (he : ∀ᶠ τ : ℝ in 𝓝 0, h (t + τ • e) = h t)
    {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking (h t)))
    {P' Q' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hP' : HasMatrixDerivAt (fun s => (P s).1) P' t e)
    (hQ' : HasMatrixDerivAt (fun s => (Q s).1) Q' t e) :
    gluingForm hN (P t) (wordAt L t) φ (((P t)⁻¹).1 * P') =
      gluingForm hN (P t) (wordAt L t) φ (((P t)⁻¹).1 * (Q' * ((Q t)⁻¹).1) * (P t).1) := by
  have hPF := hP.isMatrixFamily.inv.mono zero_le (inter_subset_left : J ∩ J' ⊆ J)
  have hQF := hQ.isMatrixFamily.mono zero_le (inter_subset_right : J ∩ J' ⊆ J')
  have h1 := ((hP'.inv hP.isOpen hn ht hP.isMatrixFamily).mul hPF hQF hQ').mul (hPF.mul hQF)
    (isMatrixFamily_const (((Q t)⁻¹).1 * (P t).1)) (hasMatrixDerivAt_const _ t e)
  have h2 := hasLineDerivAt_gluingForm hN ((hPF.mul hQF).mul (isMatrixFamily_const _)) h1 (P t)
    (wordAt L t) φ
  have hl : Tendsto (fun τ : ℝ => t + τ • e) (𝓝 0) (𝓝 t) := by
    have h3 : Continuous fun τ : ℝ => t + τ • e := by fun_prop
    simpa using h3.tendsto 0
  have h3 := h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
  · have h6 : ((P t)⁻¹).1 * (P t).1 = 1 := congrArg Subtype.val (inv_mul_cancel (P t))
    have h7 : (Q t).1 * ((Q t)⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel (Q t))
    have h8 : (-(((P t)⁻¹).1 * P' * ((P t)⁻¹).1) * (Q t).1 + ((P t)⁻¹).1 * Q') *
        (((Q t)⁻¹).1 * (P t).1) + ((P t)⁻¹).1 * (Q t).1 * 0 =
          ((P t)⁻¹).1 * (Q' * ((Q t)⁻¹).1) * (P t).1 - ((P t)⁻¹).1 * P' := by
      generalize ((P t)⁻¹).1 = A at *
      generalize (P t).1 = P at *
      generalize ((Q t)⁻¹).1 = B at *
      generalize (Q t).1 = Q at *
      calc _ = A * (Q' * B) * P - A * P' * A * (Q * B) * P := by
            rw [mul_zero, add_zero, add_mul, Matrix.neg_mul, Matrix.neg_mul, neg_add_eq_sub]
            simp only [mul_assoc]
        _ = _ := by rw [h7, mul_one, mul_assoc (A * P'), h6, mul_one]
    rw [h8, map_sub, sub_eq_zero] at h3
    exact h3.symm
  · filter_upwards [he, hl.eventually (hP.isOpen.mem_nhds ht), hl.eventually
      (hQ.isOpen.mem_nhds ht')] with τ h4 h5 h6
    obtain ⟨G, hG, hGX⟩ := (hP.isFrameExpansion _ h5).exists_isRegularOffOrbit
      (hQ.isFrameExpansion _ h6)
    obtain ⟨G', hG', hGX'⟩ := (hQ.isFrameExpansion _ ht').exists_isRegularOffOrbit
      (hP.isFrameExpansion _ ht)
    rw [h4] at hG
    obtain ⟨r, A, B, -, hAB, hPA⟩ := hP.isFrameExpansion t ht
    refine gluingForm_eq_zero_of_isRegular hN hg hh hAB hPA hφ (f := fun z => G z * G' z)
      (fun i j => ⟨?_, fun x z hz => ?_⟩) (hGX.mul hGX')
    · simp only [IsHolomorphicOffOrbit, Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun l _ => (hG i l).1.fun_mul (hG' l j).1
    · simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ =>
        congrArg₂ (· * ·) ((hG i l).2 x z hz) ((hG' l j).2 x z hz)

end FurtherProofs.LaszloSection
