/-
Flat connections on the neck of the product of a torus and a covering of the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTransform
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.EndFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FlatTori
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearSlice
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SliceSeparation

/-!
# Flat connections on the neck of a product with a torus

A flat connection on the product of a torus and a covering of the plane has on each sheet of the
neck the sign of its limit there.  A double-valued gauge transformation carries the trivial
connection to a transform of it, and on the neck it does not depend on the time.

## Main results

* `FurtherProofs.PropertyP.sign_eq_of_isAsymptotic`: the signs are those of the limit.
* `FurtherProofs.PropertyP.exists_isDoubleGauge_neck`: the double-valued gauge transformation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section DoubleGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {w g : M → ℍ[ℝ]} {A B : Fin 4 → M → ℍ[ℝ]}

/-- **Products** with gauge transformations. -/
theorem IsDoubleGauge.mul (h : IsDoubleGauge e q w A B) (hq : ∀ a, q a ≠ 0)
    (hg : g ∈ gaugeGroup I q) :
    IsDoubleGauge e q (fun x => w x * g x) A (gaugeTransform e g B) where
  norm_eq_one x := by rw [norm_mul, h.norm_eq_one, hg.2.1, one_mul]
  smul a x := by
    have h1 : g (a • x) = q a * g x * (q a)⁻¹ := (eq_mul_inv_iff_mul_eq₀ (hq a)).2 (hg.2.2 a x)
    refine (h.smul a x).imp (fun h2 => ?_) fun h2 => ?_ <;> rw [h2, h1]
    · simp only [mul_assoc, inv_mul_cancel_left₀ (hq a)]
    · simp only [neg_mul, mul_assoc, inv_mul_cancel_left₀ (hq a)]
  exists_contMDiffAt x := by
    obtain ⟨u, hu, hwu, hB⟩ := h.exists_contMDiffAt x
    have hu0 : u x ≠ 0 := fun h0 => by
      have h1 := hwu.self_of_nhds
      rw [h0, neg_zero, or_self] at h1
      exact h.ne_zero x h1
    refine ⟨u * g, contDiff_mul.comp_contMDiffAt (hu.prodMk_space (hg.1 x)), hwu.mono fun y hy =>
      hy.imp (fun hy => congrArg (· * g y) hy) fun hy => by rw [hy, neg_mul, Pi.mul_apply],
      fun i => ?_⟩
    rw [gaugeTransform_mul_apply (hu.mdifferentiableAt (by simp))
      (hg.1.mdifferentiable (by simp) x) hu0]
    simp only [gaugeTransform, hB]

end DoubleGauge

/-- The inversion of space does not change the sign. -/
theorem IsSignedTurn.neg {σ : ℤˣ} {u : (Fin 3 → ℝ) → ℍ[ℝ]} (hu : IsSignedTurn σ u) :
    IsSignedTurn σ fun x => u (-x) where
  contDiff := hu.contDiff.comp contDiff_neg
  norm_eq_one x := hu.norm_eq_one _
  add_halfShift g x := by
    have h1 := hu.add_halfShift g fun i => -x i - halfShift g i
    have h2 : (fun i => -x i - halfShift g i) = -fun i => x i + halfShift g i := funext fun i => by
      simp only [Pi.neg_apply]
      ring
    have h3 : (fun i => -x i - halfShift g i + halfShift g i) = -x := funext fun i =>
      sub_add_cancel _ _
    rw [h3, h2] at h1
    have h4 : pairTwist g * pairTwist g = 1 ∨ pairTwist g * pairTwist g = -1 := by
      have h5 := pairTwist_mul g g
      rw [show g * g = 1 from funext fun i => Int.units_mul_self (g i),
        show pairTwist 1 = 1 by simp [pairTwist]] at h5
      exact h5.imp Eq.symm fun h => neg_eq_iff_eq_neg.1 h.symm
    refine mul_left_cancel₀ (pairTwist_ne_zero g) ?_
    rw [← mul_assoc, ← h1, mul_assoc, ← mul_assoc (pairTwist g) (pairTwist g)]
    rcases h4 with h4 | h4 <;> simp [h4]
  add_single x := by
    have h1 := hu.add_single (-(x + Pi.single 2 1))
    rw [neg_add, neg_add_cancel_right] at h1
    rw [neg_add, h1]
    rcases Int.units_eq_one_or σ with h | h <;> simp [h]

variable {k : ℕ}

/-- The slices of the neck. -/
theorem isHalfTorusUnion_slicePoint :
    IsHalfTorusUnion (slicePoint (k := k)) fun i y => -slicesFrame k i y where
  toIsTorusUnion := isTorusUnion_slicePoint
  mfderiv_eq ζ x i := (congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (slicePoint ζ) x)
    (one_smul ℝ (Pi.single i 1 : Fin 3 → ℝ))).trans (mfderiv_slicePoint ζ x i)
  smul_eq g ζ x := smul_slicePoint g ζ x

/-- Gauge transformations of the slices in the coordinates. -/
theorem isSignedTurn_of_mem_gaugeGroup {v : HalfTori k → ℍ[ℝ]}
    (hv : v ∈ gaugeGroup (𝓡 3) pairTwist) (ζ : rootsOfUnity k ℂ) :
    IsSignedTurn 1 fun x => v (slicePoint ζ x) where
  contDiff := (hv.1.comp (isTorusUnion_slicePoint.isLocalDiffeomorph ζ).contMDiff).contDiff
  norm_eq_one x := hv.2.1 _
  add_halfShift g x := by rw [← smul_slicePoint, hv.2.2]
  add_single x := by
    rw [Units.val_one, one_smul]
    exact congrArg v ((isTorusUnion_slicePoint.eq_iff _ _ _ _).2
      ⟨rfl, Pi.single 2 1, fun i => by fin_cases i <;> simp⟩)

variable [NeZero k] {Z : PuncturedPlane k} {n : Fin 2 → ℤ}
  {A : Fin 4 → torusPiece n Z.isLocalFrameOn_frame → ℍ[ℝ]} {σ ε : rootsOfUnity k ℂ → ℤˣ}
  {a : rootsOfUnity k ℂ → ℝ × (Fin 3 → ℝ) → ℍ[ℝ]} {X : Fin 3 → HalfTori k → ℍ[ℝ]}

/-- The slices of a connection with parallel frames on the ends. -/
theorem isTurned_slice (ha : ∀ ζ, (Z.outerEnd ζ).IsEndFrame A (σ ζ) (a ζ)) (r : ℝ) :
    IsTurned slicePoint (fun ζ x => (a ζ (r, x))⁻¹) fun i y =>
      productForm (fun y => -slicesTurn n y) (torusHalf Z n).neck A i.succ (Real.exp r, y) := by
  intro ζ i x
  have hj := (torusHalf Z n).isProductEnd
  have hr := Real.exp_pos r
  have he := (torusHalf Z n).toPiece.isLocalFrameOn
  have h1 : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => (r, x) := contDiff_const.prodMk contDiff_id
  have h2 : (Z.outerEnd ζ).logEnd n Z.isLocalFrameOn_frame ∘ (fun x => (r, x)) =
      fun x => (torusHalf Z n).neck (Real.exp r, slicePoint ζ x) :=
    funext fun x => (torusHalf_neck Z n ζ hr x).symm
  have h3 : IsFrameAlong (.id ℝ (Fin 3 → ℝ))
      (formPullback he (fun x => (torusHalf Z n).neck (Real.exp r, slicePoint ζ x)) A) univ
        (a ζ ∘ fun x => (r, x)) :=
    (ha ζ).isFrameAlong.comp isOpen_univ isOpen_univ h1.contDiffOn (mapsTo_univ _ _) fun x _ => by
      rw [← h2]
      exact formPullback_comp
        ((((Z.outerEnd ζ).isOddMap_logEnd n _).contMDiff _).mdifferentiableAt (by simp))
          (h1.differentiable (by simp) x)
  have h4 : mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 4)
      (fun x => (torusHalf Z n).neck (Real.exp r, slicePoint ζ x)) x (Pi.single i 1 : Fin 3 → ℝ) =
        ∑ l, -slicesTurn n (slicePoint ζ x) i.succ l • (torusHalf Z n).toPiece.frame l
          ((torusHalf Z n).neck (Real.exp r, slicePoint ζ x)) := by
    have h4 := ((hj.contMDiffAt (p := (Real.exp r, slicePoint ζ x)) hr).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp x ((hasMFDerivAt_const (Real.exp r) x).prodMk
        ((isTorusUnion_slicePoint.isLocalDiffeomorph ζ x).mdifferentiableAt (by simp)).hasMFDerivAt)
    refine (DFunLike.congr_fun h4.mfderiv _).trans (Eq.trans ?_ (hj.mfderiv_eq _ i.succ hr))
    exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (torusHalf Z n).neck
      (Real.exp r, slicePoint ζ x)) (Prod.ext rfl (mfderiv_slicePoint ζ x i))
  have h5 : formPullback he (fun x => (torusHalf Z n).neck (Real.exp r, slicePoint ζ x)) A x
      (Pi.single i 1) = productForm (fun y => -slicesTurn n y) (torusHalf Z n).neck A i.succ
        (Real.exp r, slicePoint ζ x) := formPullback_apply_of_mfderiv_eq h4 A
  have h6 := h3.fderiv_eq x (Pi.single i 1) (mem_univ x)
  have h7 : a ζ (r, x) ≠ 0 := ((ha ζ).isSignedTurn r).ne_zero x
  refine h5.symm.trans ?_
  rw [fderiv_inv_apply (((ha ζ).isSignedTurn r).contDiff.differentiable (by simp) x) h7, inv_inv]
  have h8 : fderiv ℝ (fun x => a ζ (r, x)) x (Pi.single i 1) = -(formPullback he
      (fun x => (torusHalf Z n).neck (Real.exp r, slicePoint ζ x)) A x (Pi.single i 1) *
        a ζ (r, x)) := h6
  rw [h8]
  simp [mul_assoc, h7]

/-- **The signs of a flat connection** on the neck are those of its limit. -/
theorem sign_eq_of_isAsymptotic
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -slicesFrame k i y) univ}
    (ha : ∀ ζ, (Z.outerEnd ζ).IsEndFrame A (σ ζ) (a ζ)) {u : rootsOfUnity k ℂ → (Fin 3 → ℝ) → ℍ[ℝ]}
    (hu : ∀ ζ, IsSignedTurn (ε ζ) (u ζ)) (hX : IsTurned slicePoint u X)
    (hAX : IsAsymptotic pairTwist hf (fun y => -slicesTurn n y) (torusHalf Z n).neck A X) :
    σ = ε := by
  let _ : MeasurableSpace (HalfTori k) := borel _
  have : BorelSpace (HalfTori k) := ⟨rfl⟩
  have h := isHalfTorusUnion_slicePoint (k := k)
  have hinv (r : ℝ) (ζ) := ((ha ζ).isSignedTurn r).inv
  have hB := isTurned_slice ha
  have key {τ : rootsOfUnity k ℂ → ℤˣ} {u : rootsOfUnity k ℂ → (Fin 3 → ℝ) → ℍ[ℝ]}
      {C : Fin 3 → HalfTori k → ℍ[ℝ]} (hu : ∀ ζ, IsSignedTurn (τ ζ) (u ζ))
      (hC : IsTurned slicePoint u C) : IsConnection (𝓡 3) pairTwist C := by
    obtain ⟨C', hC', h1⟩ := h.exists_isTurned hu
    have h2 : C = C' := funext₂ fun i y => by
      obtain ⟨ζ, x, rfl⟩ := h.exists_eq y
      rw [hC, h1]
    rwa [h2]
  by_contra hne
  obtain ⟨δ, hδ, H⟩ := exists_lt_norm_gaugeTransform_sub hf h.isTwist (key (hinv 0) (hB 0))
    (key hu hX) fun h1 => hne (h.eq_of_isGaugeEquivalent (hinv 0) hu (hB 0) hX h1)
  obtain ⟨t, ht, hnear⟩ := hAX δ hδ
  obtain ⟨g, hg, hgX⟩ := (hnear t le_rfl).exists_gauge
  obtain ⟨g', hg', h2⟩ := h.isGaugeEquivalent (hinv 0) (hinv (Real.log t)) (hB 0) (hB (Real.log t))
  rw [Real.exp_log ht] at h2
  obtain ⟨i, y, hiy⟩ := H (g' * g) (mul_mem hg' hg)
  rw [gaugeTransform_mul (hg'.1.mdifferentiable (by simp)) (hg.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hg'), h2] at hiy
  exact (hgX i y).not_gt hiy

/-- A gauge transformation which removes the dependence on the time on the neck. -/
theorem exists_neckGauge (ha : ∀ ζ, (Z.outerEnd ζ).IsEndFrame A (σ ζ) (a ζ)) :
    ∃ g ∈ gaugeGroup (𝓡 4) pairTwist, ∃ v ∈ gaugeGroup (𝓡 3) pairTwist, ∀ ζ t x, 2 ≤ t →
      g ((torusHalf Z n).neck (t, slicePoint ζ x)) =
        a ζ (Real.log t, x) * (a ζ (0, x))⁻¹ * v (slicePoint ζ x) := by
  have h := isHalfTorusUnion_slicePoint (k := k)
  have hj := (torusHalf Z n).isProductEnd
  have h1 (r : ℝ) (ζ) : IsSignedTurn 1 fun x => a ζ (r, x) * (a ζ (0, x))⁻¹ := by
    have h1 := ((ha ζ).isSignedTurn r).mul ((ha ζ).isSignedTurn 0).inv
    rwa [Int.units_mul_self] at h1
  choose W hW hWa using fun r => h.exists_mem_gaugeGroup (h1 r)
  have hWs (p : ℝ × HalfTori k) (hp : 0 < p.1) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p => W (Real.log p.1) p.2) p := by
    obtain ⟨t, y⟩ := p
    obtain ⟨ζ, x, rfl⟩ := h.exists_eq y
    refine contMDiffAt_of_comp_isLocalDiffeomorphAt (x := (t, x))
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap (h.isLocalDiffeomorph ζ x)) ?_
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) ∞
        (fun p : ℝ × (Fin 3 → ℝ) => (Real.log p.1, p.2)) (t, x) :=
      ((Real.contDiffAt_log.2 hp.ne').contMDiffAt.comp (t, x) contMDiffAt_fst).prodMk_space
        contMDiffAt_snd
    have h3 := (contDiffOn_univ.1 (ha ζ).isFrameAlong.contDiffOn).contMDiff.contMDiffAt.comp _ h2
    have h4 := ((ha ζ).isSignedTurn 0).inv.contDiff.contMDiff.contMDiffAt.comp (t, x)
      (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, Fin 3 → ℝ)))
    refine (contDiff_mul.comp_contMDiffAt (h3.prodMk_space h4)).congr_of_eventuallyEq
      (.of_forall fun p => hWa _ ζ p.2)
  obtain ⟨w, hw, -, hwW⟩ := hj.isProductPart.exists_isTwisted (q := pairTwist) hWs
    fun t _ g y => isTwisted_of_mem_gaugeGroup h.isTwist (hW _) g y
  obtain ⟨v, hv, g, hg, -, hgw⟩ := hj.exists_mem_gaugeGroup_eq_mul
    (torusHalf Z n).toPiece.isTwist.ne_zero
    (torusHalf Z n).isNeckTimeFunction.contMDiff.continuous hw one_pos fun x hx => by
      obtain ⟨y, hy⟩ := hj.exists_eq (one_pos.trans_le hx)
      obtain ⟨h2, h3⟩ := hwW (_, y) (one_pos.trans_le hx)
      rw [hy] at h2 h3
      exact ⟨h3, h2 ▸ (hW _).2.1 y⟩
  refine ⟨g, hg, v, hv, fun ζ t x ht => ?_⟩
  have ht0 : 0 < t := two_pos.trans_le ht
  rw [hgw _ (by rw [hj.height _ ht0]; linarith), (hwW (t, slicePoint ζ x) ht0).1,
    (torusHalf Z n).neck.left_inv (hj.mem_source ht0), hWa]

/-- **A double-valued gauge transformation** carries the trivial connection to a transform of a flat
connection.  It does not depend on the time on the neck, and its signs there are those of the
limit. -/
theorem exists_isDoubleGauge_neck
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -slicesFrame k i y) univ}
    (hA : IsConnection (𝓡 4) pairTwist A)
    (hF : ∀ i j x, curvature (torusHalf Z n).toPiece.isLocalFrameOn A i j x = 0)
    {u : rootsOfUnity k ℂ → (Fin 3 → ℝ) → ℍ[ℝ]}
    (hu : ∀ ζ, IsSignedTurn (ε ζ) (u ζ)) (hX : IsTurned slicePoint u X)
    (hAX : IsAsymptotic pairTwist hf (fun y => -slicesTurn n y) (torusHalf Z n).neck A X) :
    ∃ g ∈ gaugeGroup (𝓡 4) pairTwist, ∃ w, IsDoubleGauge (torusHalf Z n).toPiece.frame pairTwist w 0
      (gaugeTransform (torusHalf Z n).toPiece.frame g A) ∧ ∀ ζ, ∃ u, IsSignedTurn (ε ζ) u ∧
        ∀ t y, 2 ≤ t → w ((torusHalf Z n).neck (t, slicePoint ζ y)) = u y ∨
          w ((torusHalf Z n).neck (t, slicePoint ζ y)) = -u y := by
  obtain ⟨w, hw, hwt, hwf⟩ := exists_isTwisted_isDoubleGauge_zero hA hF
  choose σ a ha using fun ζ => (Z.outerEnd ζ).exists_isEndFrame hA hF
  obtain rfl := sign_eq_of_isAsymptotic ha hu hX hAX
  obtain ⟨g, hg, v, hv, hgv⟩ := exists_neckGauge ha
  refine ⟨g, hg, _, hw.inv.mul (torusHalf Z n).toPiece.isTwist.ne_zero hg, fun ζ =>
    ⟨fun x => (a ζ (0, x))⁻¹ * v (slicePoint ζ x), ?_, fun t y ht => ?_⟩⟩
  · have h1 := ((ha ζ).isSignedTurn 0).inv.mul (isSignedTurn_of_mem_gaugeGroup hv ζ)
    rwa [mul_one] at h1
  · have ht0 : 0 < t := two_pos.trans_le ht
    have h1 := (ha ζ).eq_or_eq_neg hA hwt hwf (Real.log t, y)
    have h2 : (Z.outerEnd ζ).logEnd n Z.isLocalFrameOn_frame (Real.log t, y) =
        (torusHalf Z n).neck (t, slicePoint ζ y) := by
      rw [torusHalf_neck Z n ζ ht0, SurfaceEnd.logEnd, Real.exp_log ht0]
    have h3 := ((ha ζ).isSignedTurn (Real.log t)).ne_zero y
    rw [h2] at h1
    refine h1.imp (fun h1 => ?_) fun h1 => ?_ <;> simp [h1, hgv ζ t y ht, mul_assoc, inv_neg, h3]

end FurtherProofs.PropertyP
