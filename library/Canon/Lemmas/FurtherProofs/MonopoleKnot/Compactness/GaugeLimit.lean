/-
Limits of gauge transformations between sequences of paths of monopole fields.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TurnPath

/-!
# Limits of gauge transformations

If a sequence of paths of fields and the sequence of its transforms under gauge transformations of
`Y` both converge, the one-forms of the gauge transformations converge, too.  The gauge
transformations solve linear equations with these coefficients, so by the theorem of Arzelà and
Ascoli a subsequence converges with all derivatives, and it acts on all paths that converge.

## Main results

* `FurtherProofs.MonopoleKnot.tendsToPath_gaugeField`: transforms of paths that converge by gauge
  transformations that converge.
* `FurtherProofs.MonopoleKnot.exists_subseq_isSupClose`,
  `FurtherProofs.MonopoleKnot.exists_subseq_gaugeGroup`: gauge transformations between paths that
  converge.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion ComplexConjugate
open Set Manifold MeasureTheory Module Filter MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The quaternion by which a complex number multiplies spinors, for the complex structure of the
unit vector `n`. -/
def phaseFactor (n : Fin 3 → ℝ) : ℂ →L[ℝ] ℍ[ℝ] :=
  Complex.reCLM.smulRight 1 - Complex.imCLM.smulRight (imQCLM n)

/-- The product of a spinor with a complex number. -/
theorem mul_phaseFactor (n : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) :
    ψ * phaseFactor n z = spinorSMul n z ψ := by
  simp [phaseFactor, spinorSMul, imQCLM_apply, ← Quaternion.coe_mul_eq_smul]

/-- The bilinear map `i r z`. -/
def linearPhase : ℝ →L[ℝ] ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (ContinuousLinearMap.mul ℝ ℂ Complex.I)).comp
    (ContinuousLinearMap.lsmul ℝ ℝ)

/-- Its values. -/
theorem linearPhase_apply (r : ℝ) (z : ℂ) : linearPhase r z = Complex.I * r * z := by
  simp [linearPhase]
  ring

/-- The imaginary part of the product of a number with the conjugate of another one. -/
def imMul : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp (ContinuousLinearMap.mul ℝ ℂ)).comp
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The quaternions of a smooth family of complex structures. -/
theorem contMDiff_phaseFactor {n : Y → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ →L[ℝ] ℍ[ℝ]) ∞ fun y ↦ phaseFactor (n y) :=
  contMDiff_const.sub ((((ContinuousLinearMap.smulRightL ℝ ℂ ℍ[ℝ] Complex.imCLM).comp
    imQCLM).contMDiff).comp hn)

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {g : Y → ℂ}

/-- The one-form `g⁻¹ dg / i` of a gauge transformation. -/
def gaugeShift (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (g : Y → ℂ) (y : Y) (i : Fin 3) : ℝ :=
  ((g y)⁻¹ * frameDeriv e i g y).im

/-- The one-form of a gauge transformation as a product. -/
theorem gaugeShift_apply (hg : g ∈ gaugeGroup Y) (y : Y) (i : Fin 3) :
    gaugeShift e g y i = imMul (g y) (frameDeriv e i g y) := by
  rw [gaugeShift, inv_eq_conj hg]
  rfl

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- The one-form of a gauge transformation is smooth. -/
theorem contMDiff_gaugeShift (hg : g ∈ gaugeGroup Y) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (gaugeShift e g) :=
  contMDiff_pi_space.2 fun i ↦ (contMDiff_bilin imMul hg.1 (contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i) hg.1)).congr fun y ↦ gaugeShift_apply hg y i

section Limit

variable [CompactSpace Y] {α : Type*} {l : Filter α} {g : α → Y → ℂ} {k : Y → ℂ}
  (hg : ∀ a, g a ∈ gaugeGroup Y) (hk : k ∈ gaugeGroup Y)
  (hgk : ∀ j, IsSupClose e univ j l g fun _ ↦ k)
include he hg hk hgk

/-- The one-forms of gauge transformations that converge. -/
theorem isSupClose_gaugeShift (j : ℕ) :
    IsSupClose e univ j l (fun a ↦ gaugeShift e (g a)) fun _ ↦ gaugeShift e k := by
  have hd {v : Y → ℂ} (hv : v ∈ gaugeGroup Y) (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
      (frameDeriv e i v) := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hv.1
  refine isSupClose_pi he (fun a ↦ contMDiff_gaugeShift he (hg a))
    (fun _ ↦ contMDiff_gaugeShift he hk) fun i ↦ ?_
  have h1 := (hgk (j + 1)).frameDeriv he (fun a ↦ (hg a).1) (fun _ ↦ hk.1) i
  obtain ⟨C, hC⟩ := h1.eventually_le_limit he (fun a ↦ hd (hg a) i) (hd hk i) isCompact_univ
  have h2 := (hgk j).bilin he (fun a ↦ (hg a).1) (fun _ ↦ hk.1) imMul (fun a ↦ hd (hg a) i)
    (fun _ ↦ hd hk i) h1 (C := (supSize e univ j k).toNNReal) (Eventually.of_forall fun _ ↦
      (ENNReal.coe_toNNReal (supSize_lt_top he isCompact_univ hk.1).ne).ge) hC
  simpa only [gaugeShift_apply (hg _), gaugeShift_apply hk] using h2

/-- The quaternions of gauge transformations that converge. -/
theorem isSupClose_phaseFactor {n : Y → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (j : ℕ) : IsSupClose e univ j l (fun a y ↦ phaseFactor (n y) (g a y)) fun _ y ↦
      phaseFactor (n y) (k y) := by
  have hN := contMDiff_phaseFactor hn
  obtain ⟨C, hC⟩ := (hgk j).eventually_le_limit he (fun a ↦ (hg a).1) hk.1 isCompact_univ
  exact (isSupClose_refl l fun _ y ↦ phaseFactor (n y)).bilin he (fun _ ↦ hN) (fun _ ↦ hN)
    (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℍ[ℝ])) (fun a ↦ (hg a).1) (fun _ ↦ hk.1) (hgk j)
    (C := (supSize e univ j fun y ↦ phaseFactor (n y)).toNNReal) (Eventually.of_forall fun _ ↦
      (ENNReal.coe_toNNReal (supSize_lt_top he isCompact_univ hN).ne).ge) hC

end Limit

/-- The bilinear map which multiplies the spinor of a pair. -/
def mulSpinor : ℍ[ℝ] →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] :=
  (ContinuousLinearMap.compL ℝ ((Fin 3 → ℝ) × ℍ[ℝ]) ℍ[ℝ] ((Fin 3 → ℝ) × ℍ[ℝ])
    (.inr ℝ (Fin 3 → ℝ) ℍ[ℝ])).comp (((ContinuousLinearMap.compL ℝ ((Fin 3 → ℝ) × ℍ[ℝ]) ℍ[ℝ]
      ℍ[ℝ]).flip (.snd ℝ (Fin 3 → ℝ) ℍ[ℝ])).comp (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip)

/-- The product. -/
theorem mulSpinor_apply (q : ℍ[ℝ]) (x : (Fin 3 → ℝ) × ℍ[ℝ]) : mulSpinor q x = (0, x.2 * q) := rfl

variable {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- A gauge transform as a function on the cylinder. -/
theorem cylinderField_gaugeField (G : ℝ → Y → ℂ) (w : ℝ → MonopoleFloer.Field Y) (p : ℝ × Y) :
    cylinderField (fun t ↦ gaugeField he u (G t) (w t)) p =
      (.inl ℝ (Fin 3 → ℝ) ℍ[ℝ] ∘L .fst ℝ (Fin 3 → ℝ) ℍ[ℝ]) (cylinderField w p) +
        mulSpinor (phaseFactor (direction he u p.2) (G p.1 p.2)) (cylinderField w p) +
          (-2 : ℝ) • (gaugeShift e (G p.1) p.2, 0) := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp [cylinderField, gaugeField, mulSpinor_apply, gaugeShift]
    ring
  · simp [cylinderField, gaugeField, mulSpinor_apply, mul_phaseFactor]

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

set_option maxSynthPendingDepth 3 in
/-- **Transforms of paths that converge** by gauge transformations that converge. -/
theorem tendsToPath_gaugeField {g : ℕ → Y → ℂ} {k : Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
    (hk : k ∈ gaugeGroup Y) (hgk : ∀ j, IsSupClose e univ j atTop g fun _ ↦ k) {J : Set ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) (h : TendsToPath e J z w) :
    TendsToPath e J (fun n t ↦ gaugeField he u (g n) (z n t)) fun t ↦ gaugeField he u k (w t) := by
  have hc := isLocalFrameOn_cylinderFrame he
  have hn := contMDiff_direction he u hu hu0
  have hG {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {w : ℝ → MonopoleFloer.Field Y}
      (hw : IsSmoothFamily w) : IsSmoothFamily fun t ↦ gaugeField he u g (w t) :=
    isSmoothFamily_gaugeField he hu hu0 hw (G := fun _ ↦ g) (hg.1.comp contMDiff_snd)
      fun _ ↦ hg.2
  have hF {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y ↦
      phaseFactor (direction he u y) (g y) :=
    contMDiff_bilin (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℍ[ℝ])) (contMDiff_phaseFactor hn) hg.1
  refine (tendsToPath_iff he (fun n ↦ hG (hg n) (hz n)) (hG hk hw)).2 fun a ha b hb j ↦ ?_
  have hK : IsCompact (Icc a b ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have h0 := (tendsToPath_iff he hz hw).1 h a ha b hb j
  have hd (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      (cylinderField (z n) - cylinderField w) :=
    (contMDiff_cylinderField (hz n)).sub (contMDiff_cylinderField hw)
  -- the four parts of the difference
  have hΦ := isSupClose_phaseFactor he hg hk hgk hn j
  obtain ⟨C, hC⟩ := hΦ.eventually_le_limit he (fun n ↦ hF (hg n)) (hF hk) isCompact_univ
  have h1 : Tendsto (fun n ↦ sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) j fun p ↦
      (.inl ℝ (Fin 3 → ℝ) ℍ[ℝ] ∘L .fst ℝ (Fin 3 → ℝ) ℍ[ℝ])
        ((cylinderField (z n) - cylinderField w) p)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := exists_sobolevSize_apply_le hc hK (contMDiff_const
      (c := .inl ℝ (Fin 3 → ℝ) ℍ[ℝ] ∘L .fst ℝ (Fin 3 → ℝ) ℍ[ℝ])) j
    exact tendsto_zero_of_le_mul ENNReal.coe_ne_top h0 (Eventually.of_forall fun n ↦ hC _ (hd n))
  have h2 : Tendsto (fun n ↦ sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) j fun p ↦
      mulSpinor (phaseFactor (direction he u p.2) (g n p.2))
        ((cylinderField (z n) - cylinderField w) p)) atTop (𝓝 0) := by
    refine tendsto_zero_of_le_mul (C := ‖mulSpinor‖ₑ * C)
      (ENNReal.mul_ne_top enorm_ne_top ENNReal.coe_ne_top) h0 ?_
    filter_upwards [hC] with n hn
    refine (sobolevSize_bilin_le hc hK mulSpinor ((hF (hg n)).comp contMDiff_snd) (hd n)).trans ?_
    rw [mul_assoc]
    gcongr
    exact (supSize_comp_snd_le he (hF (hg n)) _ j).trans hn
  have h3 : Tendsto (fun n ↦ sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) j fun p ↦
      mulSpinor (((fun y ↦ phaseFactor (direction he u y) (g n y)) - fun y ↦
        phaseFactor (direction he u y) (k y)) p.2) (cylinderField w p)) atTop (𝓝 0) := by
    refine tendsto_zero_of_le_mul (C := ‖mulSpinor‖ₑ * sobolevSize (cylinderFrame e)
      (Icc a b ×ˢ univ) j (cylinderField w)) (ENNReal.mul_ne_top enorm_ne_top
        (sobolevSize_lt_top hc hK (contMDiff_cylinderField hw)).ne) hΦ
          (Eventually.of_forall fun n ↦ ?_)
    have h4 := (hF (hg n)).sub (hF hk)
    refine (sobolevSize_bilin_le hc hK mulSpinor (h4.comp contMDiff_snd)
      (contMDiff_cylinderField hw)).trans ?_
    rw [mul_assoc, mul_comm (supSize _ _ _ _)]
    gcongr
    exact supSize_comp_snd_le he h4 _ j
  set L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] := (-2 : ℝ) • .inl ℝ (Fin 3 → ℝ) ℍ[ℝ]
  have hL (n : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      ((fun y ↦ L (gaugeShift e (g n) y)) - fun y ↦ L (gaugeShift e k y)) :=
    (L.contMDiff.comp (contMDiff_gaugeShift he (hg n))).sub
      (L.contMDiff.comp (contMDiff_gaugeShift he hk))
  have h4 : Tendsto (fun n ↦ sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) j fun p ↦
      ((fun y ↦ L (gaugeShift e (g n) y)) - fun y ↦ L (gaugeShift e k y)) p.2) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := exists_sobolevSize_le hc hK j ((Fin 3 → ℝ) × ℍ[ℝ])
    exact tendsto_zero_of_le_mul ENNReal.coe_ne_top ((isSupClose_gaugeShift he hg hk hgk j).clm he
      (fun n ↦ contMDiff_gaugeShift he (hg n)) (fun _ ↦ contMDiff_gaugeShift he hk) L)
        (Eventually.of_forall fun n ↦ (hC _ ((hL n).comp contMDiff_snd)).trans
          (mul_le_mul' le_rfl (supSize_comp_snd_le he (hL n) _ j)))
  have h5 := ((h1.add h2).add h3).add h4
  simp only [add_zero] at h5
  refine tendsto_zero_of_le_mul ENNReal.one_ne_top h5 (Eventually.of_forall fun n ↦ ?_)
  have s1 := (.inl ℝ (Fin 3 → ℝ) ℍ[ℝ] ∘L .fst ℝ (Fin 3 → ℝ) ℍ[ℝ] :
    (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ]).contMDiff.comp (hd n)
  have s2 := contMDiff_bilin mulSpinor ((hF (hg n)).comp contMDiff_snd) (hd n)
  have s3 := contMDiff_bilin mulSpinor (((hF (hg n)).sub (hF hk)).comp contMDiff_snd)
    (contMDiff_cylinderField hw)
  rw [one_mul]
  refine le_trans (le_of_eq (congrArg _ (funext fun p ↦ ?_))) ((sobolevSize_add_le hc
    ((s1.add s2).add s3) ((hL n).comp contMDiff_snd)).trans (add_le_add ((sobolevSize_add_le hc
      (s1.add s2) s3).trans (add_le_add (sobolevSize_add_le hc s1 s2) le_rfl)) le_rfl))
  simp only [Pi.add_apply, Pi.sub_apply, cylinderField_gaugeField he fun _ ↦ _,
    Function.comp_apply, map_sub, sub_apply, L, smul_apply, ContinuousLinearMap.inl_apply]
  abel

/-- **Quotients of gauge transformations.**  If a sequence of paths and its transforms converge, the
gauge transformations converge with all derivatives after passing to a subsequence. -/
theorem exists_subseq_isSupClose {a b : ℝ} (hab : a < b) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {w w' : ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w)
    (hw' : IsSmoothFamily w') {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
    (h : TendsToPath e (Icc a b) z w)
    (h' : TendsToPath e (Icc a b) (fun n t => gaugeField he u (g n) (z n t)) w') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k ∈ gaugeGroup Y,
      ∀ j, IsSupClose e univ j atTop (fun n => g (φ n)) fun _ => k := by
  have hG {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {w : ℝ → MonopoleFloer.Field Y}
      (hw : IsSmoothFamily w) : IsSmoothFamily fun t ↦ gaugeField he u g (w t) :=
    isSmoothFamily_gaugeField he hu hu0 hw (G := fun _ ↦ g) (hg.1.comp contMDiff_snd)
      fun _ ↦ hg.2
  have hab' : a ∈ Icc a b ∧ b ∈ Icc a b := ⟨left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le⟩
  -- the one-forms of the gauge transformations converge
  obtain ⟨t, ht⟩ := exists_between hab
  have hK : IsCompact ({t} ×ˢ (univ : Set Y)) := isCompact_singleton.prod isCompact_univ
  have hKab : {t} ×ˢ (univ : Set Y) ⊆ Ioo a b ×ˢ univ := prod_mono_left (singleton_subset_iff.2 ht)
  have hform {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y}
      (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) (h : TendsToPath e (Icc a b) z w)
      (k : ℕ) : IsSupClose e univ k atTop (fun n ↦ (z n t).1) fun _ ↦ (w t).1 :=
    ((h.isSupClose he hz hw hab'.1 hab'.2 hK hKab k).clm (isLocalFrameOn_cylinderFrame he)
      (fun n ↦ contMDiff_cylinderField (hz n)) (fun _ ↦ contMDiff_cylinderField hw)
        (.fst ℝ (Fin 3 → ℝ) ℍ[ℝ])).slice he (fun n ↦ (hz n).1) fun _ ↦ hw.1
  have hs {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) :
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (w t).1 :=
    hw.1.comp (contMDiff_const.prodMk contMDiff_id)
  set A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := (1 / 2 : ℝ) • .id ℝ (Fin 3 → ℝ)
  have hA {f : Y → Fin 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y ↦ A (f y) := A.contMDiff.comp hf
  have hA' {f : Y → Fin 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y ↦ (-A) (f y) := (-A).contMDiff.comp hf
  have hshift (k : ℕ) : IsSupCauchy e univ k fun n ↦ gaugeShift e (g n) := by
    have h1 := ((hform hz hw h k).clm he (fun n ↦ hs (hz n)) (fun _ ↦ hs hw) A).add he
      (fun n ↦ hA (hs (hz n))) (fun _ ↦ hA (hs hw)) (fun n ↦ hA' (hs (hG (hg n) (hz n))))
      (fun _ ↦ hA' (hs hw')) ((hform (fun n ↦ hG (hg n) (hz n)) hw' h' k).clm he
        (fun n ↦ hs (hG (hg n) (hz n))) (fun _ ↦ hs hw') (-A))
    have h2 := h1.isSupCauchy he (fun n ↦ (hA (hs (hz n))).add (hA' (hs (hG (hg n) (hz n)))))
      ((hA (hs hw)).add (hA' (hs hw')))
    have h3 : (fun n ↦ gaugeShift e (g n)) = fun n ↦ (fun y ↦ A ((z n t).1 y)) + fun y ↦
        (-A) ((gaugeField he u (g n) (z n t)).1 y) := by
      funext n y i
      simp only [A, gaugeField, gaugeShift, Pi.add_apply, smul_apply, neg_apply, Pi.smul_apply,
        ContinuousLinearMap.id_apply, Pi.neg_apply, smul_eq_mul]
      ring
    rwa [h3]
  have hshift' (k : ℕ) (i : Fin 3) : IsSupCauchy e univ k fun n y ↦ gaugeShift e (g n) y i :=
    (hshift k).clm he (fun n ↦ contMDiff_gaugeShift he (hg n)) (.proj i)
  -- the gauge transformations solve a linear equation with these coefficients
  have hgB (n : ℕ) (i : Fin 3) (y : Y) :
      frameDeriv e i (g n) y = linearPhase (gaugeShift e (g n) y i) (g n y) := by
    rw [linearPhase_apply, gaugeShift, inv_eq_conj (hg n)]
    exact frameDeriv_eq_I_mul_im_mul (hg n).1 (hg n).2 i y
  choose C hC using fun i ↦ (hshift' 0 i).exists_le he (fun n ↦
    contMDiff_pi_space.1 (contMDiff_gaugeShift he (hg n)) i) isCompact_univ
  have h1 (n : ℕ) : supSize e univ 0 (g n) ≤ 1 := iSup₂_le fun y _ ↦ by
    rw [← ofReal_norm, (hg n).2 y, ENNReal.ofReal_one]
  obtain ⟨φ, hφ, h0⟩ := exists_subseq_isSupCauchy he (fun n ↦ (hg n).1)
    (C := 1 + ∑ i, ‖linearPhase‖₊ * C i) fun n ↦ by
      rw [supSize_succ, ENNReal.coe_add, ENNReal.coe_one, ENNReal.ofNNReal_finsetSum]
      refine add_le_add (h1 n) (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [funext (hgB n i), ENNReal.coe_mul]
      refine (supSize_bilin_le he linearPhase (contMDiff_pi_space.1
        (contMDiff_gaugeShift he (hg n)) i) (hg n).1).trans (mul_le_mul' le_rfl ?_)
      exact (mul_le_mul' (hC i n) (h1 n)).trans_eq (mul_one _)
  obtain ⟨k, hk, hlim⟩ := exists_limit_of_isSupCauchy he (fun n ↦ (hg (φ n)).1) isOpen_univ
    isClosed_univ subset_rfl fun k K hK _ ↦ (isSupCauchy_of_frameDeriv_eq he
      (fun n ↦ (hg (φ n)).1) isCompact_univ linearPhase
      (a := fun n i y ↦ gaugeShift e (g (φ n)) y i)
      (fun n i ↦ contMDiff_pi_space.1 (contMDiff_gaugeShift he (hg (φ n))) i)
      (fun n i y ↦ hgB (φ n) i y) h0 (fun k i ↦ (hshift' k i).comp hφ.tendsto_atTop) k).mono hK
  replace hlim (j : ℕ) := hlim j univ subset_rfl isCompact_univ
  exact ⟨φ, hφ, k, ⟨hk, fun y ↦ tendsto_nhds_unique ((hlim 0).tendsto_apply (mem_univ y)).norm
    (by simp [(hg _).2 y])⟩, hlim⟩

/-- **Quotients of gauge transformations act** on all paths that converge. -/
theorem exists_subseq_gaugeGroup {a b : ℝ} (hab : a < b) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {w w' : ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w)
    (hw' : IsSmoothFamily w') {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
    (h : TendsToPath e (Icc a b) z w)
    (h' : TendsToPath e (Icc a b) (fun n t => gaugeField he u (g n) (z n t)) w') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k ∈ gaugeGroup Y,
      (∀ t ∈ Icc a b, w' t = gaugeField he u k (w t)) ∧
      ∀ (J : Set ℝ) (v : ℕ → ℝ → MonopoleFloer.Field Y) (v₀ : ℝ → MonopoleFloer.Field Y),
        (∀ n, IsSmoothFamily (v n)) → IsSmoothFamily v₀ → TendsToPath e J v v₀ →
        TendsToPath e J (fun n t => gaugeField he u (g (φ n)) (v n t)) fun t =>
          gaugeField he u k (v₀ t) := by
  obtain ⟨φ, hφ, k, hk, hlim⟩ := exists_subseq_isSupClose he hu hu0 hab hz hw hw' hg h h'
  have hG {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {w : ℝ → MonopoleFloer.Field Y}
      (hw : IsSmoothFamily w) : IsSmoothFamily fun t ↦ gaugeField he u g (w t) :=
    isSmoothFamily_gaugeField he hu hu0 hw (G := fun _ ↦ g) (hg.1.comp contMDiff_snd)
      fun _ ↦ hg.2
  refine ⟨φ, hφ, k, hk, fun t ht ↦ ?_, fun J v v₀ hv hv₀ hJ ↦
    tendsToPath_gaugeField he hu hu0 (fun n ↦ hg (φ n)) hk hlim hv hv₀ hJ⟩
  exact TendsToPath.eq he (h'.comp hφ.tendsto_atTop) (tendsToPath_gaugeField he hu hu0
    (fun n ↦ hg (φ n)) hk hlim (fun n ↦ hz (φ n)) hw (h.comp hφ.tendsto_atTop))
      (fun n ↦ hG (hg (φ n)) (hz (φ n))) hw' (hG hk hw) (left_mem_Icc.2 hab.le)
        (right_mem_Icc.2 hab.le) hab ht

end FurtherProofs.MonopoleKnot
