/-
Compatible fields with corresponding spinor lifts on the two sides of a dividing set.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.HomotopyWithin
import Canon.Lemmas.FloerAnalysis.SpinClass.LenSmul
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.FrameRotation
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.LowerLifts
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Quotient
import Canon.Lemmas.Sutured.Spinc.BallForm

/-!
# Homologous fields from lifts on two sides

Let two closed sets cover a sutured manifold and meet only in a closed set `B` that holds the
boundary, and let the segment of two compatible fields have no zero on `B`.  If on each of the
two sets the fields have spinors in a frame, the second the projection of the first on `B`, the
fields are homologous: the second is moved to the first near `B`, and the quotient of the lifts on
each side is homotopic to `(1, 0)` off finitely many points inside that side.

## Main definitions and results

* `FarFloer.Sutured.HasSnapLifts`: the lifts on one side.
* `FarFloer.Sutured.areHomologousFields_of_snap_lifts`: the fields are homologous.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Metric PoleDegree EulerVect
open _root_.Sutured
open FloerAnalysis.SpinClass (snap isSpinor_snap continuousOn_snap snap_eq_self len_smul_pos)

noncomputable section

namespace FarFloer.Sutured

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Over `K` the fields `u` and `u'` have spinors in a frame, and on `B` that of `u'` is the
projection of that of `u`. -/
def HasSnapLifts (o : Manifold.Orientation (𝓡∂ 3) M) (K B : Set M)
    (u u' : ∀ q : M, TangentSpace (𝓡∂ 3) q) : Prop :=
  ∃ e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q,
    (∀ i, Continuous fun q => (⟨q, e q i⟩ : TangentBundle (𝓡∂ 3) M)) ∧
    (∀ q ∈ K, IsPositiveFrame o q (e q)) ∧
    ∃ s t : M → ℂ × ℂ, ContinuousOn s K ∧ ContinuousOn t K ∧
      (∀ q ∈ K, IsSpinor (frameCoordinates (e q) (u q)) (s q) ∧ s q ≠ 0) ∧
      (∀ q ∈ K, IsSpinor (frameCoordinates (e q) (u' q)) (t q) ∧ t q ≠ 0) ∧
      ∀ q ∈ K ∩ B, t q = snap (frameCoordinates (e q) (u' q)) (s q)

/-! ### Spinors -/

/-- The projection to the spinors of a vector is symmetric for the inner product. -/
theorem re_spinorQuotient_snap (v : ℝ × ℂ) (s t : ℂ × ℂ) :
    (spinorQuotient (snap v t) s).1.re = (spinorQuotient t (snap v s)).1.re := by
  simp [spinorQuotient, snap, project, Complex.mul_re, Complex.mul_im]
  ring

/-- A real combination of spinors of one vector is a spinor of it. -/
theorem isSpinor_smul_add_smul {v : ℝ × ℂ} {s t : ℂ × ℂ} (hs : IsSpinor v s) (ht : IsSpinor v t)
    (a b : ℝ) : IsSpinor v (a • s + b • t) :=
  ⟨by simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
      linear_combination (a : ℂ) * hs.1 + (b : ℂ) * ht.1,
    by simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
       linear_combination (a : ℂ) * hs.2 + (b : ℂ) * ht.2⟩

/-- The real part of the quotient is linear in the first pair. -/
theorem re_spinorQuotient_smul_add_smul (a b : ℝ) (t t' s : ℂ × ℂ) :
    (spinorQuotient (a • t + b • t') s).1.re =
      a * (spinorQuotient t s).1.re + b * (spinorQuotient t' s).1.re := by
  simp [spinorQuotient, Complex.mul_re, Complex.mul_im]
  ring

/-- Pairs of complex numbers as pairs in `ℝ × ℝ³`. -/
private def toPair (p : ℂ × ℂ) : ℝ × E3 := (p.1.re, !₂[p.1.im, p.2.re, p.2.im])

/-- Pairs in `ℝ × ℝ³` as pairs of complex numbers. -/
private def ofPair (p : ℝ × E3) : ℂ × ℂ :=
  ((p.1 : ℂ) + (p.2 0 : ℂ) * Complex.I, (p.2 1 : ℂ) + (p.2 2 : ℂ) * Complex.I)

private theorem continuous_toPair : Continuous toPair := by
  unfold toPair
  fun_prop

private theorem continuous_ofPair : Continuous ofPair := by
  unfold ofPair
  fun_prop

private theorem ofPair_toPair (p : ℂ × ℂ) : ofPair (toPair p) = p := by
  simp [ofPair, toPair, Complex.re_add_im]

private theorem toPair_one : toPair (1, 0) = (1, 0) := by
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> simp [toPair]

private theorem ofPair_one : ofPair (1, 0) = (1, 0) := by simp [ofPair]

private theorem ofPair_eq_zero {p : ℝ × E3} (hp : ofPair p = 0) : p = 0 := by
  have h1 := congrArg (fun a : ℂ × ℂ => a.1.re) hp
  have h2 := congrArg (fun a : ℂ × ℂ => a.1.im) hp
  have h3 := congrArg (fun a : ℂ × ℂ => a.2.re) hp
  have h4 := congrArg (fun a : ℂ × ℂ => a.2.im) hp
  simp [ofPair] at h1 h2 h3 h4
  refine Prod.ext h1 ?_
  ext i
  fin_cases i <;> simp [h2, h3, h4]

/-! ### One side -/

variable [CompactSpace M] [T2Space M]

/-- **The homotopy on one side.**  Over a side `K` with lifts, the field `u` is homotopic to a
field `v` that is `u` near `B` and joined to `u'` without zeros, off finitely many points of the
inside of the side, through fields without zeros that are `u` on the other side and on `B`. -/
theorem exists_side_homotopy {u u' v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hu : Continuous fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M)) (hu0 : ∀ q, u q ≠ 0)
    (hv : Continuous fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M))
    (hseg : ∀ q, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • u' q + τ • v q ≠ 0)
    {K L B W : Set M} (hK : IsClosed K) (hL : IsClosed L) (hKL : K ∪ L = univ) (hB : IsClosed B)
    (hBb : (𝓡∂ 3).boundary M ⊆ B) (hKLB : K ∩ L ⊆ B) (hW : IsOpen W) (hBW : B ⊆ W)
    (hvW : ∀ q ∈ W, v q = u q) (hlift : HasSnapLifts o K B u u') :
    ∃ (F : Set M) (Z : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q), F.Finite ∧ F ⊆ (L ∪ B)ᶜ ∧
      ContinuousOn (fun p : ℝ × M => (⟨p.2, Z p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
        (Icc 0 1 ×ˢ (K \ F)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ K \ F, Z τ q ≠ 0) ∧
      (∀ q ∈ K, Z 0 q = u q ∧ Z 1 q = v q) ∧ ∀ τ, ∀ q ∈ K ∩ (L ∪ B), Z τ q = u q := by
  classical
  obtain ⟨e, he, hpos, s, t, hs, ht, hsn, htn, hsnap⟩ := hlift
  set n : M → ℝ × ℂ := fun q => frameCoordinates (e q) (u q) with hn
  set m : M → ℝ × ℂ := fun q => frameCoordinates (e q) (v q) with hm
  have hcoord : ∀ w : ∀ q : M, TangentSpace (𝓡∂ 3) q,
      Continuous (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) →
      ContinuousOn (fun q => frameCoordinates (e q) (w q)) K := fun w hw =>
    ContinuousOn.comp (f := fun q : M => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
      (continuousOn_frameCoordinates (o := o) he hpos) hw.continuousOn fun q hq => hq
  have hne : ∀ q ∈ K, ∀ w : TangentSpace (𝓡∂ 3) q, w ≠ 0 → frameCoordinates (e q) w ≠ 0 :=
    fun q hq w hw h0 => hw (injective_frameCoordinates (hpos q hq)
      (h0.trans (LinearMap.map_zero _).symm))
  have hn0 : ∀ q ∈ K, n q ≠ 0 := fun q hq => hne q hq _ (hu0 q)
  have hv0 : ∀ q, v q ≠ 0 := fun q => by simpa using hseg q 1 (by simp)
  have hm0 : ∀ q ∈ K, m q ≠ 0 := fun q hq => hne q hq _ (hv0 q)
  have hmW : ∀ q ∈ W, m q = n q := fun q hq => by rw [hm, hn]; simp only; rw [hvW q hq]
  -- the lift of the middle field
  set σ₀ : M → ℂ × ℂ := fun q => snap (m q) (t q)
  have hσ₀ : ContinuousOn σ₀ K := continuousOn_snap (hcoord v hv) ht hm0
  have hσ₀0 : ∀ q ∈ K, σ₀ q ≠ 0 := fun q hq => by
    refine snap_ne_zero_of_segment (fun τ hτ => ?_) (htn q hq).1 (htn q hq).2
    have h := hne q hq _ (hseg q τ hτ)
    rwa [map_add, map_smul, map_smul] at h
  have hsq : ∀ q ∈ K, 0 < (spinorQuotient (s q) (s q)).1.re := fun q hq => by
    rw [spinorQuotient_self, Complex.ofReal_re]
    exact normSq_add_pos (hsn q hq).2
  have hre : ∀ q ∈ K ∩ B, 0 < (spinorQuotient (σ₀ q) (s q)).1.re := fun q hq => by
    show 0 < (spinorQuotient (snap (m q) (t q)) (s q)).1.re
    rw [re_spinorQuotient_snap, hmW q (hBW hq.2), snap_eq_self (hn0 q hq.1) (hsn q hq.1).1,
      hsnap q hq]
    refine re_spinorQuotient_snap_pos (fun h0 => (htn q hq.1).2 ?_) fun h0 => (htn q hq.1).2 ?_
    · rw [hsnap q hq]; simp [snap, project, h0, len]
    · rw [hsnap q hq]; simp [snap, h0]
  obtain ⟨V₀, hV₀, hV₀K⟩ := continuousOn_iff'.1
    (Complex.continuous_re.comp_continuousOn (continuousOn_spinorQuotient hσ₀ hs).fst) (Ioi 0)
    isOpen_Ioi
  set V : Set M := W ∩ (V₀ ∪ Kᶜ)
  have hVo : IsOpen V := hW.inter (hV₀.union hK.isOpen_compl)
  have hBV : B ⊆ V := fun q hq => ⟨hBW hq, (em (q ∈ K)).elim
    (fun hqK => Or.inl (hV₀K.subset ⟨hre q ⟨hqK, hq⟩, hqK⟩).1) Or.inr⟩
  obtain ⟨W', hW', hBW', hW'V⟩ := normal_exists_closure_subset hB hVo hBV
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_continuous_zero_one_of_isClosed hVo.isClosed_compl
    (isClosed_closure (s := W')) (disjoint_compl_left_iff_subset.2 hW'V)
  set σ : M → ℂ × ℂ := fun q => (1 - φ q) • σ₀ q + φ q • s q with hσdef
  have hσ : ContinuousOn σ K :=
    ((continuous_const.sub φ.continuous).continuousOn.smul hσ₀).add
      (φ.continuous.continuousOn.smul hs)
  have hσn : ∀ q ∈ K, IsSpinor (m q) (σ q) ∧ σ q ≠ 0 := fun q hq => by
    by_cases hqV : q ∈ V
    · have e1 : IsSpinor (m q) (s q) := by rw [hmW q hqV.1]; exact (hsn q hq).1
      refine ⟨isSpinor_smul_add_smul (isSpinor_snap _ _) e1 _ _, fun h0 => ?_⟩
      have hp : 0 < (spinorQuotient (σ₀ q) (s q)).1.re :=
        (hV₀K.symm.subset ⟨hqV.2.resolve_right (not_not.2 hq), hq⟩).1
      have h := re_spinorQuotient_smul_add_smul (1 - φ q) (φ q) (σ₀ q) (s q) (s q)
      rw [show (1 - φ q) • σ₀ q + φ q • s q = 0 from h0] at h
      simp only [spinorQuotient, Prod.fst_zero, Prod.snd_zero, map_zero, zero_mul, add_zero,
        Complex.zero_re] at h
      rcases (hφ q).2.lt_or_eq with h1 | h1
      · have := mul_pos (sub_pos.2 h1) hp
        have := mul_nonneg (hφ q).1 (hsq q hq).le
        simp only [spinorQuotient] at *
        linarith
      · rw [h1, sub_self, zero_mul, zero_add, one_mul] at h
        exact (hsq q hq).ne (by simpa [spinorQuotient] using h)
    · have e1 : σ q = σ₀ q := by simp [σ, hφ0 hqV]
      rw [e1]
      exact ⟨isSpinor_snap _ _, hσ₀0 q hq⟩
  -- the quotient
  set N : M → ℝ := fun q => Complex.normSq (s q).1 + Complex.normSq (s q).2
  have hN : ∀ q ∈ K, 0 < N q := fun q hq => normSq_add_pos (hsn q hq).2
  have hNc : ContinuousOn N K := (Complex.continuous_normSq.comp_continuousOn hs.fst).add
    (Complex.continuous_normSq.comp_continuousOn hs.snd)
  set Q : M → ℂ × ℂ := fun q => (N q)⁻¹ • spinorQuotient (σ q) (s q) with hQdef
  have hQ : ContinuousOn Q K :=
    (hNc.inv₀ fun q hq => (hN q hq).ne').smul (continuousOn_spinorQuotient hσ hs)
  have hQ1 : ∀ q ∈ K, φ q = 1 → Q q = (1, 0) := fun q hq h1 => by
    have e1 : σ q = s q := by simp [σ, h1]
    simp only [Q, e1, spinorQuotient_self]
    refine Prod.ext ?_ (smul_zero _)
    rw [Prod.smul_fst, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (hN q hq).ne',
      Complex.ofReal_one]
  set G : M → ℝ × E3 := fun q => if q ∈ K then toPair (Q q) else (1, 0) with hGdef
  have hGW : ∀ q, q ∉ K ∨ q ∈ closure W' → G q = (1, 0) := fun q hq => by
    by_cases hqK : q ∈ K
    · rw [hGdef]
      simp only
      rw [if_pos hqK, hQ1 q hqK (hφ1 (hq.resolve_left (not_not.2 hqK))), toPair_one]
    · exact if_neg hqK
  have hLK : ∀ q ∈ L ∪ B, q ∉ K ∨ q ∈ closure W' := fun q hq => by
    by_cases hqK : q ∈ K
    · exact Or.inr (subset_closure (hBW' (hq.elim (fun h => hKLB ⟨hqK, h⟩) id)))
    · exact Or.inl hqK
  have hGc : Continuous G := by
    rw [← continuousOn_univ, ← hKL]
    refine ContinuousOn.union_of_isClosed
      ((continuous_toPair.comp_continuousOn hQ).congr fun q hq => if_pos hq)
      (continuousOn_const.congr fun q hq => hGW q (hLK q (Or.inl hq))) hK hL
  have hG0 : ∀ q, G q ≠ 0 := fun q h => by
    simp only [G] at h
    split_ifs at h with hq
    · refine smul_ne_zero (inv_ne_zero (hN q hq).ne')
        (spinorQuotient_ne_zero (hσn q hq).2 (hsn q hq).2) ?_
      have h' := congrArg ofPair h
      rw [ofPair_toPair, show ofPair 0 = 0 by simp [ofPair]] at h'
      exact h'
    · simpa using congrArg Prod.fst h
  have hU : (L ∪ B)ᶜ ⊆ (𝓡∂ 3).interior M := fun q hq => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
    exact fun h => hq (Or.inr (hBb h))
  have hUK : ∀ q ∈ (L ∪ B)ᶜ, q ∈ K := fun q hq =>
    (hKL.symm.subset (mem_univ q)).resolve_right fun h => hq (Or.inl h)
  obtain ⟨F, H, hF, hFU, hH, hH01, hH0, hHU⟩ := exists_homotopy_one_within hGc hG0
    (C := K ∩ W'ᶜ) (U := (L ∪ B)ᶜ) (hK.inter hW'.isClosed_compl).isCompact
    (hL.union hB).isOpen_compl
    (fun q hq h => hq.2 (hBW' (h.elim (fun h => hKLB ⟨hq.1, h⟩) id))) hU
    fun q hq => hGW q ((em (q ∈ K)).elim
      (fun hqK => Or.inr (subset_closure (not_not.1 fun h => hq ⟨hqK, h⟩))) Or.inl)
  -- the turned vector, scaled to end at `v`
  let r : ℝ → M → ℝ × ℂ := fun τ q =>
    ((1 - τ) + τ * (len (m q) / len (spinorRotation (Q q) (n q)))) •
      spinorRotation (ofPair (H (1 - τ) q)) (n q)
  let Z : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q := fun τ q =>
    (r τ q).1 • e q 0 + ((r τ q).2.re • e q 1 + (r τ q).2.im • e q 2)
  have hZr : ∀ τ, ∀ q ∈ K, ∀ w, r τ q = frameCoordinates (e q) w → Z τ q = w :=
    fun τ q hq w hw => by
      simp only [Z, hw]
      exact (frameCoordinates_combine (hpos q hq) w).symm
  have hrot : ∀ q ∈ K, ∃ k : ℝ, 0 < k ∧ spinorRotation (Q q) (n q) = k • m q := fun q hq => by
    obtain ⟨k, hk, hk'⟩ := exists_spinorRotation_quotient (hn0 q hq) (hm0 q hq) (hsn q hq).1
      (hsn q hq).2 (hσn q hq).1 (hσn q hq).2
    refine ⟨(N q)⁻¹ ^ 2 * k, mul_pos (pow_pos (inv_pos.2 (hN q hq)) 2) hk, ?_⟩
    simp only [Q]
    rw [spinorRotation_smul, hk', smul_smul]
  have hlen : ∀ q ∈ K, 0 < len (spinorRotation (Q q) (n q)) := fun q hq => by
    obtain ⟨k, hk, e1⟩ := hrot q hq
    rw [e1, len_smul_pos hk.le]
    exact mul_pos hk (len_pos (hm0 q hq))
  have hr : ContinuousOn (fun p : ℝ × M => r p.1 p.2) (Icc 0 1 ×ˢ (K \ F)) := by
    have hmaps : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ (K \ F)) K := fun p hp => hp.2.1
    refine ((continuous_const.sub continuous_fst).continuousOn.add
      (continuous_fst.continuousOn.mul ?_)).smul ?_
    · exact ((continuous_len.comp_continuousOn (hcoord v hv)).div
        (continuous_len.comp_continuousOn ((continuousOn_spinorRotation hQ).clm_apply
          (hcoord u hu))) fun q hq => (hlen q hq).ne').comp continuous_snd.continuousOn hmaps
    · exact (continuousOn_spinorRotation (continuous_ofPair.comp_continuousOn
        (hH.comp (by fun_prop : Continuous fun p : ℝ × M =>
          (1 - p.1, p.2))).continuousOn)).clm_apply
            ((hcoord u hu).comp continuous_snd.continuousOn hmaps)
  refine ⟨F, Z, hF, hFU, ?_, fun τ hτ q hq h0 => ?_, fun q hq => ⟨?_, ?_⟩, fun τ q hq => ?_⟩
  · have hei : ∀ i, ContinuousOn
        (fun p : ℝ × M => (⟨p.2, e p.2 i⟩ : TangentBundle (𝓡∂ 3) M)) (Icc 0 1 ×ˢ (K \ F)) :=
      fun i => ((he i).comp continuous_snd).continuousOn
    have h12 := Manifold.continuousOn_tangent_smul_add_smul (hei 1) (hei 2)
      (Complex.continuous_re.comp_continuousOn hr.snd)
      (Complex.continuous_im.comp_continuousOn hr.snd)
    have h := Manifold.continuousOn_tangent_smul_add_smul (hei 0) h12 hr.fst
      (continuousOn_const (c := (1 : ℝ)))
    simpa [Z] using h
  · let f : E3 →ₗ[ℝ] ℝ × ℂ := frameCoordinates (e q)
    obtain ⟨w, hw⟩ : ∃ w : TangentSpace (𝓡∂ 3) q, frameCoordinates (e q) w = r τ q :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f)
        (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1
        (injective_frameCoordinates (hpos q hq.1)) (r τ q)
    rw [hZr τ q hq.1 w hw.symm] at h0
    rw [h0, LinearMap.map_zero] at hw
    refine smul_ne_zero (ne_of_gt ?_) (fun h => hn0 q hq.1 (injective_spinorRotation
      (fun h' => hH0 (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ q hq.2 (ofPair_eq_zero h'))
      (h.trans (map_zero _).symm))) hw.symm
    have := div_pos (len_pos (hm0 q hq.1)) (hlen q hq.1)
    rcases hτ.2.lt_or_eq with h1 | h1
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hτ.1 this.le)
    · rw [h1]; linarith
  · refine hZr 0 q hq _ ?_
    simp only [r]
    rw [sub_zero, zero_mul, add_zero, one_smul, (hH01 q).2, ofPair_one, spinorRotation_one]
  · refine hZr 1 q hq _ ?_
    obtain ⟨k, hk, e1⟩ := hrot q hq
    simp only [r]
    rw [sub_self, zero_add, one_mul, (hH01 q).1, show ofPair (G q) = Q q by
      rw [show G q = toPair (Q q) from if_pos hq, ofPair_toPair], e1, len_smul_pos hk.le,
      smul_smul]
    have := len_pos (hm0 q hq)
    rw [show len (m q) / (k * len (m q)) * k = 1 by field_simp, one_smul]
  · refine hZr τ q hq.1 _ ?_
    have hqB : q ∈ B := hq.2.elim (fun h => hKLB ⟨hq.1, h⟩) id
    have hQ' : Q q = (1, 0) := hQ1 q hq.1 (hφ1 (subset_closure (hBW' hqB)))
    simp only [r]
    rw [hHU (1 - τ) q (fun h => h hq.2), ofPair_one, hQ', spinorRotation_one, hmW q (hBW hqB),
      div_self (len_pos (hn0 q hq.1)).ne', mul_one, sub_add_cancel, one_smul]

/-! ### The fields -/

omit [CompactSpace M] in
/-- Finitely many interior points lie inside disjoint interior balls. -/
theorem exists_interiorBalls_of_finite {F : Set M} (hF : F.Finite)
    (hFi : F ⊆ (𝓡∂ 3).interior M) :
    ∃ B : F → Set M, (∀ k, BalancedDiagram.IsInteriorBall (B k)) ∧
      (Pairwise fun k l => Disjoint (B k) (B l)) ∧ F ⊆ ⋃ k, interior (B k) := by
  obtain ⟨U, hU, hUd⟩ := hF.t2_separation
  have hball : ∀ x : F, ∃ (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞) (r : ℝ), 0 < r ∧
      (x : M) ∈ Φ.source ∧ closedBall (Φ x) r ⊆ Φ.target ∩ Φ.symm ⁻¹' U x := fun x => by
    set Φ := Manifold.interiorFlatChart _
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 3) (n := ∞) (x : M))
    have hx : (x : M) ∈ Φ.source := by
      rw [Manifold.interiorFlatChart_source]
      exact ⟨mem_chart_source _ _, hFi x.2⟩
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      ((Φ.symm.toOpenPartialHomeomorph.isOpen_inter_preimage (hU (x : M)).2).mem_nhds
        (show Φ x ∈ Φ.target ∩ Φ.symm ⁻¹' U x from ⟨Φ.map_source' hx, by
          show Φ.symm (Φ x) ∈ U x
          rw [show Φ.symm (Φ x) = (x : M) from Φ.left_inv' hx]
          exact (hU (x : M)).1⟩))
    exact ⟨Φ, r, hr, hx, hsub⟩
  choose Φ r hr hx hsub using hball
  refine ⟨fun x => (Φ x).symm '' closedBall (Φ x x) (r x),
    fun x => BalancedDiagram.isInteriorBall_of_flat (Φ x) (hr x)
      fun z hz => (hsub x hz).1, fun x y hxy => ?_, fun q hq => ?_⟩
  · refine (hUd x.2 y.2 fun h => hxy (Subtype.ext h)).mono ?_ ?_ <;>
      exact image_subset_iff.2 fun z hz => (hsub _ hz).2
  · refine mem_iUnion.2 ⟨⟨q, hq⟩, interior_maximal (image_mono ball_subset_closedBall)
      ((Φ ⟨q, hq⟩).symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
        fun z hz => (hsub ⟨q, hq⟩ (ball_subset_closedBall hz)).1)
      ⟨_, mem_ball_self (hr ⟨q, hq⟩), (Φ ⟨q, hq⟩).left_inv' (hx ⟨q, hq⟩)⟩⟩

/-- **Homologous fields from lifts.**  Compatible fields whose segment has no zero on a closed
set holding the boundary and dividing the manifold, and which have corresponding lifts on the
two sides, are homologous. -/
theorem areHomologousFields_of_snap_lifts {γ : SuturedManifold o}
    {u u' : ∀ q : M, TangentSpace (𝓡∂ 3) q} (hu : γ.IsBoundaryCompatible u)
    (hu' : γ.IsBoundaryCompatible u') {K₁ K₂ B : Set M} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂)
    (hK : K₁ ∪ K₂ = univ) (hB : IsClosed B) (hBb : (𝓡∂ 3).boundary M ⊆ B) (h12 : K₁ ∩ K₂ ⊆ B)
    (hseg : ∀ q ∈ B, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • u q + τ • u' q ≠ 0)
    (hside : ∀ K, K = K₁ ∨ K = K₂ → HasSnapLifts o K B u u') :
    γ.AreHomologousFields u u' := by
  classical
  -- near `B` the segment has no zero
  have hO : IsOpen {q | ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • u q + τ • u' q ≠ 0} := by
    have hc := Manifold.continuous_tangent_smul_add_smul (p := fun p : M × ℝ => p.1)
      (σ := fun p : M × ℝ => u p.1) (τ := fun p : M × ℝ => u' p.1) (hu.1.comp continuous_fst)
      (hu'.1.comp continuous_fst) ((continuous_const (y := (1 : ℝ))).sub continuous_snd)
      continuous_snd
    refine isOpen_iff_eventually.2 fun q hq => ?_
    exact isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ =>
      (Manifold.isOpen_setOf_tangent_ne_zero hc).mem_nhds (hq τ hτ)
  set O := {q | ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • u q + τ • u' q ≠ 0}
  obtain ⟨W, hW, hBW, hWO⟩ := normal_exists_closure_subset hB hO hseg
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl
    (isClosed_closure (s := W)) (disjoint_compl_left_iff_subset.2 hWO)
  -- the middle field
  set v : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => (1 - χ q) • u' q + χ q • u q with hvdef
  have hmid : ∀ q, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • u' q + τ • v q ≠ 0 := fun q τ hτ => by
    have e1 : (1 - τ) • u' q + τ • v q =
        (1 - (1 - τ * χ q)) • u q + (1 - τ * χ q) • u' q := by
      rw [hvdef]
      module
    rw [e1]
    by_cases hq : q ∈ O
    · exact hq _ ⟨sub_nonneg.2 (mul_le_one₀ hτ.2 (hχ q).1 (hχ q).2),
        sub_le_self _ (mul_nonneg hτ.1 (hχ q).1)⟩
    · rw [hχ0 hq]
      simpa using hu'.2.1 q
  have hv : γ.IsBoundaryCompatible v :=
    ⟨Manifold.continuous_tangent_smul_add_smul (p := fun q : M => q) hu'.1 hu.1
      (continuous_const.sub χ.continuous) χ.continuous,
      fun q => by simpa using hmid q 1 (by simp),
      fun q => (hu'.2.2.1 q).segment (hu.2.2.1 q) (hχ q), hu.2.2.2⟩
  refine SuturedManifold.AreHomologousFields.trans ?_
    (SuturedManifold.areHomologousFields_of_segment_ne_zero hu' hv fun τ hτ q => hmid q τ hτ).symm
  have hvW : ∀ q ∈ W, v q = u q := fun q hq => by
    simp [hvdef, hχ1 (subset_closure hq)]
  -- the homotopies on the sides
  obtain ⟨F₁, Z₁, hF₁, hF₁U, hZ₁, hZ₁0, hZ₁01, hZ₁B⟩ := exists_side_homotopy hu.1 hu.2.1 hv.1
    hmid h₁ h₂ hK hB hBb h12 hW hBW hvW (hside K₁ (Or.inl rfl))
  obtain ⟨F₂, Z₂, hF₂, hF₂U, hZ₂, hZ₂0, hZ₂01, hZ₂B⟩ := exists_side_homotopy hu.1 hu.2.1 hv.1
    hmid h₂ h₁ (by rw [union_comm, hK]) hB hBb (by rwa [inter_comm]) hW hBW hvW
    (hside K₂ (Or.inr rfl))
  let Z : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q := fun τ q =>
    if q ∈ K₁ then Z₁ τ q else Z₂ τ q
  have hZ2 : ∀ τ, ∀ q ∈ K₂, Z τ q = Z₂ τ q := fun τ q hq => by
    simp only [Z]
    split_ifs with hq1
    · rw [hZ₁B τ q ⟨hq1, Or.inl hq⟩, hZ₂B τ q ⟨hq, Or.inl hq1⟩]
    · rfl
  have hmem : ∀ q, q ∉ K₁ → q ∈ K₂ := fun q hq =>
    (hK.symm.subset (mem_univ q)).resolve_left hq
  obtain ⟨D, hD, hDd, hDF⟩ := exists_interiorBalls_of_finite (hF₁.union hF₂) fun q hq => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
    exact fun h => hq.elim (fun hq => hF₁U hq (Or.inr (hBb h)))
      fun hq => hF₂U hq (Or.inr (hBb h))
  have := (hF₁.union hF₂).to_subtype
  set X : Set M := (⋃ k, interior (D k))ᶜ
  have hX : ∀ q ∈ X, q ∉ F₁ ∧ q ∉ F₂ := fun q hq =>
    ⟨fun h => hq (hDF (Or.inl h)), fun h => hq (hDF (Or.inr h))⟩
  refine SuturedManifold.areHomologousFields_of_homotopy_off_balls hu hv hD hDd (H := Z) ?_
    (fun τ hτ q hq => ⟨?_, ?_⟩) fun q hq => ?_
  · have hXc : IsClosed X := (isOpen_iUnion fun k => isOpen_interior).isClosed_compl
    show ContinuousOn _ (Icc (0 : ℝ) 1 ×ˢ X)
    rw [show X = X ∩ K₁ ∪ X ∩ K₂ by rw [← inter_union_distrib_left, hK, inter_univ], prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod (hXc.inter h₁))
      (isClosed_Icc.prod (hXc.inter h₂))
    · refine (hZ₁.mono (prod_mono subset_rfl fun q hq => ⟨hq.2, (hX q hq.1).1⟩)).congr
        fun p hp => congrArg (Bundle.TotalSpace.mk p.2) (if_pos hp.2.2)
    · refine (hZ₂.mono (prod_mono subset_rfl fun q hq => ⟨hq.2, (hX q hq.1).2⟩)).congr
        fun p hp => congrArg (Bundle.TotalSpace.mk p.2) (hZ2 p.1 p.2 hp.2.2)
  · simp only [Z]
    split_ifs with hq1
    exacts [hZ₁0 τ hτ q ⟨hq1, (hX q hq).1⟩, hZ₂0 τ hτ q ⟨hmem q hq1, (hX q hq).2⟩]
  · by_cases hqb : q ∈ (𝓡∂ 3).boundary M
    · have e1 : Z τ q = u q := by
        simp only [Z]
        split_ifs with hq1
        exacts [hZ₁B τ q ⟨hq1, Or.inr (hBb hqb)⟩, hZ₂B τ q ⟨hmem q hq1, Or.inr (hBb hqb)⟩]
      rw [e1]
      exact hu.2.2.1 q
    · refine SuturedManifold.isBoundaryVector_of_isInteriorPoint ?_ _
      rwa [← ModelWithCorners.compl_boundary, mem_compl_iff]
  · simp only [Z]
    split_ifs with hq1
    exacts [hZ₁01 q hq1, hZ₂01 q (hmem q hq1)]

end FarFloer.Sutured
