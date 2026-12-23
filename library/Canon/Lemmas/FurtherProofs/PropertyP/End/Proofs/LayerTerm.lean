/-
The term of the layer of loops in an odd covering of the closed manifold of a knot.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.Classes
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.Regular
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Coordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Iterate
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The term of the layer

In an odd covering of the closed manifold of a knot, let a twisted frame be constant in the
coordinates of the layer of loops near the loop in the middle.  Then these loops are a layer of
loops in the sense of slice terms, and the odd functions of the holonomy round them are terms of
the equation of critical points.

## Main definitions and results

* `FurtherProofs.PropertyP.IsCoordinates.isLoopCoordinates`: the coordinates.
* `FurtherProofs.PropertyP.IsCoordinates.isLoopWeight`: the weights.
* `FurtherProofs.PropertyP.IsCoordinates.isLayerTerm`: the term.
-/

open Set Filter Topology MeasureTheory GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior Gauge
open InstantonFloer.Closed FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

/-! ### Weights -/

/-- The points over the square of half the width `δ` in the middle of the rectangle. -/
def layerBox (δ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  {t | |t.2 0 - 1 / 2| < δ ∧ |t.2 1| < δ}

theorem isOpen_layerBox (δ : ℝ) : IsOpen (layerBox δ) :=
  have h (c : ℝ) (i : Fin 2) :
      Continuous fun t : ℝ × EuclideanSpace ℝ (Fin 2) => |t.2 i - c| := by fun_prop
  (isOpen_lt (h (1 / 2) 0) continuous_const).and (isOpen_lt (by simpa using h 0 1) continuous_const)

theorem layerBox_subset {δ : ℝ} (hδ : δ ≤ 1 / 2) : layerBox δ ⊆ layerDomain := fun t ht => by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht.1
  obtain ⟨h3, h4⟩ := abs_lt.1 ht.2
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable (β : ContDiffBump (0 : ℝ))

/-- A weight of integral one near the middle of the rectangle. -/
def layerWeight (r s : ℝ) : ℝ :=
  β.normed volume (r - 1 / 2) * β.normed volume s

theorem contDiff_layerWeight : ContDiff ℝ ∞ fun z : ℝ × ℝ => layerWeight β z.1 z.2 :=
  (β.contDiff_normed.comp (contDiff_fst.sub contDiff_const)).mul
    (β.contDiff_normed.comp contDiff_snd)

variable {β}

theorem abs_lt_of_layerWeight_ne_zero {r s : ℝ} (h : layerWeight β r s ≠ 0) :
    |r - 1 / 2| < β.rOut ∧ |s| < β.rOut := by
  have h1 : ∀ {r : ℝ}, β.normed volume r ≠ 0 → |r| < β.rOut := fun {r} hr => by
    have h2 : r ∈ Function.support (β.normed volume) := hr
    rwa [β.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at h2
  exact ⟨h1 (left_ne_zero_of_mul h), h1 (right_ne_zero_of_mul h)⟩

theorem integral_layerWeight (hβ : β.rOut ≤ 1 / 2) :
    ∫ s in (-(1 / 2) : ℝ)..(1 / 2), ∫ r in (0 : ℝ)..1, layerWeight β r s = 1 := by
  have h1 : ∫ r in (-(1 / 2) : ℝ)..(1 / 2), β.normed volume r = 1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset, β.integral_normed]
    rw [β.support_normed_eq]
    intro r hr
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hr
    obtain ⟨h2, h3⟩ := abs_lt.1 hr
    exact ⟨by linarith, by linarith⟩
  have h2 : ∀ s, ∫ r in (0 : ℝ)..1, layerWeight β r s = β.normed volume s := fun s => by
    simp only [layerWeight]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_right]
    norm_num [h1]
  simp only [h2, h1]

/-! ### The layer -/

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {π : N → Closed T} {g h : G}
  {K₁ K₂ : C(ℝ × ℝ, N)} {φ : C(ℝ × EuclideanSpace ℝ (Fin 2), N)} {R : C(K.complement, N)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The layer is periodic. -/
theorem IsCoordinates.rect_add_int (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (x : ℝ × EuclideanSpace ℝ (Fin 2)) (m : ℤ) : φ (x.1 + m * (2 * Real.pi), x.2) = φ x :=
  Function.Periodic.int_mul (f := fun p => φ (p, x.2)) (fun p => hco.rect_periodic p _) m x.1

/-- **The points of the layer with the same image** up to the group of the covering. -/
theorem IsCoordinates.eq_of_smul_rect_eq {κ : Type*} {e : κ → (x : N) → TangentSpace (𝓡 3) x}
    (hco : IsCoordinates T π g h K₁ K₂ φ R) (hp : IsQuotientCoveringMap π G) (ht : IsTwist e q)
    {k : G} {x y : ℝ × EuclideanSpace ℝ (Fin 2)} (hx : x.2 0 ∈ Icc 0 1)
    (hx' : x.2 1 ∈ Icc (-(1 / 2)) (1 / 2)) (hy : y ∈ layerDomain) (he : k • φ x = φ y) :
    k = 1 ∧ x.2 = y.2 ∧ ∃ m : ℤ, x.1 = y.1 + m * (2 * Real.pi) := by
  have h1 : layerPoint T x = layerPoint T y :=
    (hco.map_rect x.1 x.2).symm.trans ((hp.map_smul k).symm.trans
      ((congrArg π he).trans (hco.map_rect y.1 y.2)))
  obtain ⟨h2, m, hm⟩ := eq_of_layerPoint_eq T hx (Ioo_subset_Icc_self hy.1) hx' hy.2 h1
  refine ⟨ht.eq_one_of_smul_eq k (φ x) (he.trans ?_), h2, m, hm⟩
  rw [← hco.rect_add_int y m, ← hm, ← h2]

section Coordinates

variable {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x} {δ : ℝ}
  {b : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2)} (hco : IsCoordinates T π g h K₁ K₂ φ R)
  (hp : IsQuotientCoveringMap π G) (ht : IsTwist e q) (hδ : δ ≤ 1 / 2)
include hco hp ht hδ

/-- **The coordinates of the layer**, if the frame is constant in them. -/
theorem IsCoordinates.isLoopCoordinates (hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π)
    (hb : b 0 = (1, 0)) (he : ∀ t ∈ layerBox δ, ∀ i,
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ t (b i) = e i (φ t)) :
    IsLoopCoordinates q e φ (layerBox δ) b 0 (2 * Real.pi) where
  isOpen := isOpen_layerBox δ
  isLocalDiffeomorphAt t htb := by
    refine IsLocalDiffeomorphAt.of_comp_left (I₃ := 𝓡 3) (q := π) φ.continuous.continuousAt
      (hπ (φ t)) ?_
    rw [show π ∘ φ = layerPoint T from funext fun t => hco.map_rect t.1 t.2]
    exact isLocalDiffeomorphAt_layerPoint T (layerBox_subset hδ htb).1
  mfderiv_eq t i htb := he t htb i
  add_mem t s htb := by simpa [layerBox, hb] using htb
  smul_add k x y s hx hy hxy := by
    have hx' := layerBox_subset hδ hx
    obtain ⟨rfl, h1, m, hm⟩ := hco.eq_of_smul_rect_eq hp ht (Ioo_subset_Icc_self hx'.1)
      (Ioo_subset_Icc_self hx'.2) (layerBox_subset hδ hy) hxy
    have h2 := hco.rect_add_int (y + s • b 0) m
    rw [one_smul, ← h2]
    refine congrArg φ (Prod.ext ?_ ?_)
    · simp only [hb, Prod.fst_add, hm, Prod.smul_fst]
      ring
    · simp only [hb, Prod.snd_add, h1, Prod.smul_snd]
  exists_add_period t htb := by
    refine ⟨1, ?_, ht.commute_one⟩
    rw [one_smul, hb]
    exact (congrArg φ (Prod.ext (by simp) (by simp))).trans (hco.rect_periodic t.1 t.2)

/-- **The weights of the layer.** -/
theorem IsCoordinates.isLoopWeight (hb : b 0 = (1, 0)) (hβ : β.rOut < δ) (k : ℝ) :
    IsLoopWeight G φ (layerBox δ) (b 0) ((fun z : ℝ × ℝ × ℝ => (z.1, !₂[z.2.1, z.2.2])) ''
      (Icc 0 (2 * Real.pi) ×ˢ Icc (1 / 2 - β.rOut) (1 / 2 + β.rOut) ×ˢ Icc (-β.rOut) β.rOut))
      fun t => k * layerWeight β (t.2 0) (t.2 1) where
  contDiffOn := (contDiff_const.mul ((contDiff_layerWeight β).comp
    (f := fun t : ℝ × EuclideanSpace ℝ (Fin 2) => (t.2 0, t.2 1)) (by fun_prop))).contDiffOn
  add_smul t s _ := by simp [hb]
  eq_of_smul_eq l x y hx hy hxy := by
    have hx' := layerBox_subset hδ hx
    rw [(hco.eq_of_smul_rect_eq hp ht (Ioo_subset_Icc_self hx'.1) (Ioo_subset_Icc_self hx'.2)
      (layerBox_subset hδ hy) hxy).2.1]
  isCompact := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (by
    simp only [toLp_eq_add_smul]
    fun_prop)
  subset := by
    rintro _ ⟨⟨p, r, s⟩, ⟨-, ⟨h1, h2⟩, hs⟩, rfl⟩
    have h3 : |r - 1 / 2| ≤ β.rOut := abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨h3.trans_lt hβ, (abs_le.2 hs).trans_lt hβ⟩
  exists_of_ne_zero t _ h0 := by
    obtain ⟨h1, h2⟩ := abs_lt_of_layerWeight_ne_zero (right_ne_zero_of_mul h0)
    obtain ⟨p, hp', hpt⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun p => φ (p, t.2))
      (fun p => hco.rect_periodic p _) Real.two_pi_pos t.1
    refine ⟨1, _, ⟨(p, t.2 0, t.2 1), ⟨Ico_subset_Icc_self hp', ?_, abs_le.1 h2.le⟩, rfl⟩, ?_⟩
    · obtain ⟨h3, h4⟩ := abs_lt.1 h1
      exact ⟨by linarith, by linarith⟩
    · rw [one_smul]
      refine Eq.trans (congrArg (fun w => φ (p, w)) ?_) hpt.symm
      ext i
      fin_cases i <;> rfl

end Coordinates

section Term

variable [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {δ : ℝ}
  {b : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2)}

/-- The velocity of the loops in a frame which is constant in the coordinates. -/
theorem layerCoeff_eq {t v : ℝ × EuclideanSpace ℝ (Fin 2)} {i : Fin 3}
    (h : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ t v = e.toFun i (φ t)) (a : Fin 3) :
    layerCoeff e φ t v a = if i = a then 1 else 0 := by
  rw [layerCoeff, h]
  exact e.isFrame.coeff_self (mem_univ _) a i

/-- The Jacobian in a frame which is constant in the coordinates. -/
theorem layerJacobian_eq_sign {t : ℝ × EuclideanSpace ℝ (Fin 2)} {σ : Equiv.Perm (Fin 3)}
    (h : ∀ i, mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ t (layerVec (σ i)) =
      e.toFun i (φ t)) : layerJacobian e φ t = Equiv.Perm.sign σ := by
  have h1 : (Matrix.of fun a i => layerCoeff e φ t (layerVec i) a) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix id σ.symm := by
    ext a i
    have h2 := layerCoeff_eq (h (σ.symm i)) a
    rw [σ.apply_symm_apply] at h2
    rw [Matrix.of_apply, h2, Matrix.submatrix_apply, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  rw [layerJacobian, h1, Matrix.det_permute', Matrix.det_one, mul_one, Equiv.Perm.sign_symm]

variable [T2Space N] [Finite G]

/-- **The holonomy round the loops.** -/
theorem holonomy_loopLayer (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
    (hl : IsLoopCoordinates q e.toFun φ (layerBox δ) b 0 (2 * Real.pi)) (hb : b 0 = (1, 0))
    (ht : IsTwist e.toFun q) {D : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    {W : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} (hW : IsLoopWeight G φ (layerBox δ) (b 0) D W)
    {A : Form N} (hA : IsConnection (𝓡 3) q A) {t : ℝ × EuclideanSpace ℝ (Fin 2)}
    (htb : t ∈ layerBox δ) :
    (hl.loopLayer e.isFrame ht hW).holonomy A (φ t) = layerHolonomy e φ A t := by
  set L := hl.loopLayer e.isFrame ht hW with hL
  have hpi := Real.two_pi_pos.ne'
  have hmem : φ t ∈ L.region := ⟨1, t, htb, one_smul _ _⟩
  have hflow : ∀ s, L.flow s (φ t) = φ (t.1 + 2 * Real.pi * s, t.2) := fun s => by
    have h1 := hl.loopLayer_flow e.isFrame ht hW 1 htb s
    rw [one_smul, one_smul, hb] at h1
    exact h1.trans (congrArg φ (Prod.ext (by simp) (by simp)))
  have hb' := LoopLayer.isImaginaryPath_along hA hmem
  have hd : ∀ r, HasDerivAt (fun r' : ℝ => ((t.1 + r', t.2) : ℝ × EuclideanSpace ℝ (Fin 2)))
      (b 0) r := fun r => by
    rw [hb]
    exact ((hasDerivAt_id r).const_add t.1).prodMk (hasDerivAt_const r t.2)
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 fun r : ℝ => φ (t.1 + r, t.2) :=
    (hs.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const).contMDiff).of_le (by simp)
  refine ((holonomy_eq_of_isTransport e (fun a => (hA a).1.continuous) hcurve
    (u := fun r => transport (L.along A (φ t)) (r / (2 * Real.pi))) ⟨?_, fun r _ => ?_⟩).trans
      ?_).symm
  · show transport _ (0 / _) = 1
    rw [zero_div, transport_zero hb'.continuous]
  · have h1 : alongCurve e A (fun r' => φ (t.1 + r', t.2)) r = A 0 (φ (t.1 + r, t.2)) := by
      have hm : (t.1 + r, t.2) ∈ layerBox δ := htb
      refine (alongCurve_comp hs (hd r)).trans ?_
      simp only [layerPullback, layerCoeff_eq (hl.mfderiv_eq _ 0 hm), ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h2 := (hasDerivAt_transport hb'.continuous (r / (2 * Real.pi))).scomp r
      ((hasDerivAt_id r).div_const (2 * Real.pi))
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    have h3 : L.along A (φ t) (r / (2 * Real.pi)) = (2 * Real.pi) • A 0 (φ (t.1 + r, t.2)) := by
      rw [LoopLayer.along, hflow, mul_div_cancel₀ _ hpi]
      rfl
    rw [h1, h3, one_div, smul_neg, smul_mul_assoc, inv_smul_smul₀ hpi, neg_mul]
  · show transport _ (2 * Real.pi / (2 * Real.pi)) = _
    rw [div_self hpi]
    rfl

variable [CompactSpace N] [MeasurableSpace N] [BorelSpace N]

/-- **The term of the layer** with the coefficients `c`. -/
theorem IsCoordinates.isLayerTerm (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (hp : IsQuotientCoveringMap π G) (ht : IsTwist e.toFun q) (hδ : δ ≤ 1 / 2)
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
    (hl : IsLoopCoordinates q e.toFun φ (layerBox δ) b 0 (2 * Real.pi)) (hb : b 0 = (1, 0))
    (hβ : β.rOut < δ) (k : ℝ) (c : ℕ →₀ ℝ) :
    IsLayerTerm ((hl.loopLayer e.isFrame ht (hco.isLoopWeight hp ht hδ hb hβ k)).oddTerm ht c) φ
      (Icc (1 / 2 - β.rOut) (1 / 2 + β.rOut) ×ˢ Icc (-β.rOut) β.rOut)
      (fun t => -(k * layerWeight β (t.2 0) (t.2 1))) c := by
  have hW := hco.isLoopWeight hp ht hδ hb hβ k
  set L := hl.loopLayer e.isFrame ht hW
  have hL : L.direction = 0 := rfl
  have h0 : ∀ {x : N}, (∀ (k' : G), ∀ t ∈ layerBox δ, layerWeight β (t.2 0) (t.2 1) ≠ 0 →
      k' • φ t ≠ x) → L.weight x = 0 := fun {x} hx => by
    by_contra h1
    by_cases h2 : x ∈ IsLoopCoordinates.region G φ (layerBox δ)
    · obtain ⟨k', t, ht', rfl⟩ := h2
      refine hx k' t ht' (fun h3 => h1 ?_) rfl
      exact (hl.loopLayer_weight e.isFrame ht hW k' ht').trans (by rw [h3, mul_zero])
    · exact h1 (coordinateWeight_eq_zero (W := fun t : ℝ × EuclideanSpace ℝ (Fin 2) =>
        k * layerWeight β (t.2 0) (t.2 1)) h2)
  refine ⟨fun hA x hx i => ?_, fun {A} hA p r s hr hs' i => ?_⟩
  · rw [L.oddTerm_toFun ht c hA, h0, zero_smul, ite_self]
    intro k' t _ ht0
    obtain ⟨h1, h2⟩ := abs_lt_of_layerWeight_ne_zero ht0
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    have h5 : !₂[t.2 0, t.2 1] = t.2 := by
      ext i
      fin_cases i <;> rfl
    have h6 := hx k' t.1 (t.2 0) (t.2 1) ⟨⟨by linarith, by linarith⟩, abs_le.1 h2.le⟩
    rwa [h5] at h6
  · rw [L.oddTerm_toFun ht c hA, hL]
    by_cases h1 : (p, !₂[r, s]) ∈ layerBox δ
    · have h2 : L.weight (φ (p, !₂[r, s])) = k * layerWeight β r s := by
        have h3 := hl.loopLayer_weight e.isFrame ht hW 1 h1
        rwa [one_smul] at h3
      have h3 := layerCoeff_eq (e := e) (hl.mfderiv_eq _ 0 h1) i
      rw [hb] at h3
      rw [h2, holonomy_loopLayer hs hl hb ht hW hA h1, show layerVec 0 = (1, 0) from rfl, h3]
      by_cases hi : i = 0
      · subst hi
        simp [oddValue]
      · simp [hi, Ne.symm hi]
    · have h2 : layerWeight β r s = 0 := by
        by_contra h2
        obtain ⟨h3, h4⟩ := abs_lt_of_layerWeight_ne_zero h2
        exact h1 ⟨h3.trans hβ, h4.trans hβ⟩
      rw [h0, zero_smul, ite_self]
      · simp [h2]
      · intro k' t ht' ht0 he
        have h3 := layerBox_subset hδ ht'
        have h4 : k'⁻¹ • φ (p, !₂[r, s]) = φ t := by rw [← he, inv_smul_smul]
        have h5 := (hco.eq_of_smul_rect_eq hp ht hr hs' h3 h4).2.1
        refine h1 ⟨?_, ?_⟩
        · exact (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => |w 0 - 1 / 2|) h5).trans_lt ht'.1
        · exact (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => |w 1|) h5).trans_lt ht'.2

end Term

end FurtherProofs.PropertyP
