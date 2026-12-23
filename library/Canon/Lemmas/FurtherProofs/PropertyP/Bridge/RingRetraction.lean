/-
The covering of the ring off two arcs is retracted to the half over the region between them.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingPush
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandRetraction
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandRing
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Excision
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfRetraction

/-!
# Retractions of the ring to the half over the region

The covering of the ring off the zeros of `smoothHole` is moved to the inner part of the ring, and
there to the part over the region in the coordinates in which the zeros are straight strands.  So it
is retracted to the half which the covering of the region is.

## Main results

* `FurtherProofs.PropertyP.IsStrandMap.exists_isRetraction`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- Near the boundary of the ring the function `smoothHole` is homogeneous. -/
private theorem smoothHole_ringLift {k : ℝ} {q : ℂ × ℂ} (hq : q.1 ≠ 0) (h : 2 ≤ ringHeight q)
    (h' : 2 ≤ k ^ 2 * ringHeight q) :
    smoothHole (ringLift (k • ·) q) = k ^ 2 * smoothHole q := by
  have h1 := ballPoint_ringLift (k • ·) hq
  have h2 : Real.log ‖(ringLift (k • ·) q).1‖ = k * Real.log ‖q.1‖ := congrArg Prod.fst h1
  have h3 : (ringLift (k • ·) q).2 = k * q.2 := congrArg Prod.snd h1
  have h4 : ringBump q = 0 := by
    rw [ringBump, sub_sub]
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)
  have h5 : ringBump (ringLift (k • ·) q) = 0 := by
    rw [ringBump, sub_sub, h2, h3]
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (h'.trans_eq ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ringHeight]
    ring
  rw [smoothHole, smoothHole, h2, h3, h4, h5]
  push_cast
  ring

/-- **The covering of the ring is moved to its inner part.** -/
private theorem exists_contraction (m : ℕ) {d : ℝ} (hd : 2 ≤ d) (hd' : d < 4) :
    ∃ φ : smoothRing.piece m → smoothRing.piece m, ContMDiff (𝓡 4) (𝓡 4) ∞ φ ∧
      (∀ (g : Fin 2 → ℤˣ) x, φ (g • x) = g • φ x) ∧
      (∀ x, ringHeight (smoothRing.base m x) ≤ d → φ x = x) ∧
      (∀ x, d < ringHeight (smoothRing.base m x) → d < ringHeight (smoothRing.base m (φ x))) ∧
      ∀ x, ringHeight (smoothRing.base m (φ x)) < 4 := by
  let κ (s N : ℝ) : ℝ := Real.smoothTransition s * Real.smoothTransition ((N - d) / (4 - d))
  have hκ (s N : ℝ) : κ s N ∈ Icc 0 1 := ⟨mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  have hκ0 {s N : ℝ} (h : N ≤ d) : κ s N = 0 := by
    simp only [κ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 h) (sub_nonneg.2 hd'.le)), mul_zero]
  have hκ1 {N : ℝ} (h : 4 ≤ N) : κ 1 N = 1 := by
    simp only [κ, Real.smoothTransition.one_of_one_le le_rfl, one_mul]
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have h0 (q : ℂ × ℂ) : 0 ≤ ringHeight q := by rw [ringHeight]; positivity
  have hκ2 (s : ℝ) (q : ℂ × ℂ) : κ s (ringHeight q) < 1 ∨ 0 < ringHeight q := by
    rcases (h0 q).eq_or_lt with h | h
    · exact .inl (by rw [hκ0 (by linarith)]; exact one_pos)
    · exact .inr h
  let k (p : ℝ × (ℂ × ℂ)) : ℝ := meanFactor (κ p.1 (ringHeight p.2)) (ringHeight p.2) ((d + 4) / 2)
  have hk {p : ℝ × (ℂ × ℂ)} (h : ringHeight p.2 ≤ d) : k p = 1 := by
    simp only [k, hκ0 h, meanFactor_zero]
  have hk' (p : ℝ × (ℂ × ℂ)) := mem_uIcc.1 (meanFactor_sq_mul_mem (hκ p.1 (ringHeight p.2))
    (by linarith : 0 < (d + 4) / 2) (h0 p.2) (hκ2 p.1 p.2))
  let f (p : ℝ × (ℂ × ℂ)) : ℂ × ℂ := ringLift (k p • ·) p.2
  have hf1 {p : ℝ × (ℂ × ℂ)} (h : ringHeight p.2 ≤ d) : f p = p.2 :=
    ringLift_of_eq (by rw [hk h, one_smul])
  have hfh {p : ℝ × (ℂ × ℂ)} (h : p.2.1 ≠ 0) : ringHeight (f p) = k p ^ 2 * ringHeight p.2 := by
    show ballHeight (ballPoint (f p)) = _
    rw [ballPoint_ringLift _ h]
    exact ballHeight_smul _ _
  have hfs : ContDiffOn ℝ ∞ f (univ ×ˢ smoothRing.part) := fun p hp => by
    have hU : {q : ℂ × ℂ | q.1 ≠ 0} ∈ 𝓝 p.2 :=
      (isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp.2.1.1
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => ringHeight p.2) p :=
      (contDiffOn_ringHeight.contDiffAt hU).comp p contDiffAt_snd
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => κ p.1 (ringHeight p.2)) p :=
      (Real.smoothTransition.contDiffAt.comp p contDiffAt_fst).mul
        (Real.smoothTransition.contDiffAt.comp p ((h1.sub contDiffAt_const).div_const _))
    have h3 : ContDiffAt ℝ ∞ k p := contDiffAt_meanFactor (hκ _ _)
      (by linarith : 0 < (d + 4) / 2) (h0 _) (hκ2 _ _) h2 h1 contDiffAt_const
    have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => ballPoint p.2) p :=
      (contDiffOn_ballPoint.contDiffAt hU).comp p contDiffAt_snd
    have h5 := h3.smul h4
    exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp p (Real.contDiff_exp.contDiffAt.comp p
      (h5.fst.sub h4.fst))).mul contDiffAt_snd.fst).prodMk h5.snd).contDiffWithinAt
  obtain ⟨H, hH, hH0, hHg, hHb, hHc⟩ := RingHole.exists_homotopy (F := smoothRing) m hfs
    (fun q _ => ringLift_of_eq (by
      have h1 : κ 0 (ringHeight q) = 0 := by simp only [κ, Real.smoothTransition.zero, zero_mul]
      show k (0, q) • _ = _
      simp only [k, h1, meanFactor_zero, one_smul])) fun s q hq => by
    rcases le_or_gt (ringHeight q) d with h1 | h1
    · rwa [hf1 h1]
    have h2 : 2 ≤ k (s, q) ^ 2 * ringHeight q := by
      rcases hk' (s, q) with h2 | h2 <;> linarith [h2.1, h2.2]
    refine ⟨⟨ringLift_ne_zero _ hq.1.1, ?_⟩, ?_⟩
    · show ringHeight (f (s, q)) < _
      rw [hfh hq.1.1]
      have h3 : ringHeight q < 3 ^ 2 := hq.1.2
      rcases hk' (s, q) with h4 | h4 <;> linarith [h4.1, h4.2]
    · refine (smoothHole_ringLift hq.1.1 (hd.trans h1.le) h2).trans_ne (mul_ne_zero
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 fun h3 => ?_)) hq.2)
      rw [h3] at h2
      linarith
  refine ⟨fun x => H (1, x), hH.comp (contMDiff_const.prodMk contMDiff_id), hHg 1,
    fun x hx => hHc x (fun s => hf1 hx) 1, fun x hx => ?_, fun x => ?_⟩
  · rw [hHb, hfh (smoothRing.base_mem x).1.1]
    rcases hk' (1, smoothRing.base m x) with h1 | h1 <;> linarith [h1.1, h1.2]
  · rw [hHb, hfh (smoothRing.base_mem x).1.1]
    rcases lt_or_ge (ringHeight (smoothRing.base m x)) 4 with h1 | h1
    · rcases hk' (1, smoothRing.base m x) with h2 | h2 <;> linarith [h2.1, h2.2]
    · have h2 := meanFactor_one_sq_mul (by linarith : 0 < (d + 4) / 2)
        (by linarith : 0 < ringHeight (smoothRing.base m x))
      simp only [k, hκ1 h1, h2]
      linarith

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {s : N → ℍ[ℝ]}
  {R : TwistedHalf f A s} {m : ℕ} {τ : R.toPiece → smoothRing.piece m}

namespace IsStrandMap

variable {F G : ℝ × ℂ → ℝ × ℂ} (h : IsStrandMap F G) {c : ℝ}

include h

private theorem smoothHole_ne_zero {q : ℂ × ℂ} (hq : q.1 ≠ 0) {p : ℝ × ℂ} (hp : F p = ballPoint q)
    (h1 : p.2 ≠ Complex.I ∧ p.2 ≠ -Complex.I) : smoothHole q ≠ 0 := fun h0 => by
  obtain ⟨z, hz⟩ := exists_pointOver_eq hq
  have h2 := h.hole_div_mem p h1.1 h1.2
  have h3 : strandPoint F (z, p) = q := by rw [strandPoint, hp, hz]
  rw [← smoothHole_strandPoint F (z, p), h3, h0, zero_div] at h2
  exact Complex.zero_notMem_slitPlane h2

variable (hc : 0 < c) (hc' : c ≤ 1 / 16)

include hc hc'

/-- **The covering of the ring is retracted to the part over the region.** -/
private theorem exists_retraction (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ ψ : smoothRing.piece m → smoothRing.piece m, ContMDiff (𝓡 4) (𝓡 4) ∞ ψ ∧
      (∀ (g : Fin 2 → ℤˣ) x, ψ (g • x) = g • ψ x) ∧
      ∀ x, smoothRing.base m (ψ x) ∈ strandPoint F '' {p | 0 < strandHeight c p.2} ∧
        (smoothRing.base m x ∈ strandPoint F '' {p | r ≤ strandHeight c p.2} → ψ x = x) ∧
        (smoothRing.base m (ψ x) ∈ strandPoint F '' {p | r ≤ strandHeight c p.2} → ψ x = x) := by
  have hb (x : smoothRing.piece m) : smoothRing.base m x ∈ smoothRing.part := smoothRing.base_mem x
  have hC : IsCompact {p | r ≤ strandHeight c p} :=
    (isCompact_le_strandHeight hc hc').of_isClosed_subset
      (isClosed_le continuous_const (contDiff_strandHeight c).continuous) fun p hp =>
        (neg_one_lt_zero.le.trans hr.le).trans hp
  obtain ⟨e, he, heC⟩ := hC.exists_forall_le' (f := fun p => 4 - ballHeight (F p))
    (continuous_const.sub ((h.contDiff.continuous.fst.pow 2).add
      (h.contDiff.continuous.snd.norm.pow 2))).continuousOn fun p _ => sub_pos.2 (h.lt_four p)
  obtain ⟨φ, hφ, hφg, hφd, hφd', hφ4⟩ :=
    exists_contraction m (le_max_left 2 (4 - e)) (max_lt (by norm_num) (by linarith))
  obtain ⟨κ, hκ, hκ0, hκr, hκ1⟩ := exists_strandRetraction hc hc' hr
  -- the places of the points in the inner part of the ring
  let q (x : smoothRing.piece m) : ℂ × ℂ := smoothRing.base m (φ x)
  let u (x : smoothRing.piece m) : ℝ × ℂ := G (ballPoint (q x))
  have hu (x) : F (u x) = ballPoint (q x) := h.right_inv _ (hφ4 x)
  have hu' (x) : (u x).2 ≠ Complex.I ∧ (u x).2 ≠ -Complex.I := by
    refine not_or.1 fun h1 => (hb (φ x)).2 ?_
    obtain ⟨z, hz⟩ := h.exists_strandPoint_eq (hb (φ x)).1.1 (hφ4 x)
    rw [← hz]
    exact (smoothHole_strandPoint F _).trans (h.hole_eq_zero _ h1)
  let f (p : ℝ × smoothRing.piece m) : ℂ × ℂ := ringLift (fun _ => F (κ p.1 (u p.2))) (q p.2)
  have hf (p) : ballPoint (f p) = F (κ p.1 (u p.2)) := ballPoint_ringLift _ (hb _).1.1
  have hfs : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × ℂ) ∞ f := by
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × ℂ) ∞ fun p : ℝ × smoothRing.piece m => q p.2 :=
      smoothRing.contMDiff_base.comp (hφ.comp contMDiff_snd)
    have h2 := contDiffOn_ballPoint.contMDiffOn.comp_contMDiff h1 fun p => (hb _).1.1
    have h3 := h.contDiffOn_symm.contMDiffOn.comp_contMDiff h2 fun p => hφ4 _
    have h4 := h.contDiff.comp_contMDiff (hκ.contMDiffOn.comp_contMDiff
      (contMDiff_fst.prodMk_space h3) fun p => ⟨trivial, hu' p.2⟩)
    have h5 : ContDiff ℝ ∞ fun w : (ℝ × ℂ) × ((ℝ × ℂ) × (ℂ × ℂ)) =>
        ((Real.exp (w.1.1 - w.2.1.1) : ℂ) * w.2.2.1, w.1.2) :=
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_fst.fst.sub
        contDiff_snd.fst.fst))).mul contDiff_snd.snd.fst).prodMk contDiff_fst.snd
    exact h5.comp_contMDiff (h4.prodMk_space (h2.prodMk_space h1))
  obtain ⟨H, hH, hH0, hHb, hHg, hHc⟩ := IsLabelling.exists_homotopy (hA := smoothRing.isLabelling m)
    (hE := RingHole.finrank_ring) (he := isLocalFrameOn_ringFrame) (J := 𝓡 4) hφ hfs
    (fun p => ⟨⟨ringLift_ne_zero _ (hb _).1.1, (congrArg ballHeight (hf p)).trans_lt
      ((h.lt_four _).trans (by norm_num))⟩, h.smoothHole_ne_zero (ringLift_ne_zero _ (hb _).1.1)
        (hf p).symm ((hκ1 _ (hu' p.2)).1 p.1)⟩)
    fun x => ringLift_of_eq (by rw [hκ0 0 le_rfl, hu])
  have hH1 (x) : G (ballPoint (smoothRing.base m (H (1, x)))) = κ 1 (u x) :=
    (congrArg (G ∘ ballPoint) (hHb (1, x))).trans ((congrArg G (hf (1, x))).trans (h.left_inv _))
  have hfr {x} (hx : r ≤ strandHeight c (u x)) : H (1, x) = x := by
    have h1 : ringHeight (q x) = ballHeight (F (u x)) := congrArg ballHeight (hu x).symm
    have h2 := heC _ hx
    rw [hHc x (fun s => by simp only [f, hκr _ _ hx]) 1]
    exact hφd x (not_lt.1 fun h3 => (hφd' x h3).not_ge ((by linarith : _ ≤ 4 - e).trans
      (le_max_right _ _)))
  refine ⟨fun x => H (1, x), hH.comp (contMDiff_const.prodMk contMDiff_id), fun g x =>
    hHg g x _ (hφg g x) (fun s => ?_) 1, fun x => ⟨?_, ?_, ?_⟩⟩
  · simp only [f, u, q, hφg, RingHole.base_smul]
  · obtain ⟨z, hz⟩ := h.exists_strandPoint_eq (q := f (1, x)) (ringLift_ne_zero _ (hb _).1.1)
      ((congrArg ballHeight (hf (1, x))).trans_lt (h.lt_four _))
    refine ⟨_, ?_, hz.trans (hHb (1, x)).symm⟩
    show 0 < strandHeight c (G (ballPoint (f (1, x))))
    rw [hf, h.left_inv]
    exact (hκ1 _ (hu' x)).2.1
  · rintro ⟨p, hp, hpx⟩
    have h1 := heC _ hp
    have h2 : ringHeight (smoothRing.base m x) = ballHeight (F p.2) := by
      rw [← hpx]
      exact congrArg ballHeight (ballPoint_pointOver _)
    have h3 : φ x = x := hφd x ((by linarith : _ ≤ 4 - e).trans (le_max_right _ _))
    refine hfr ?_
    simp only [u, q, h3, ← hpx, h.symm_ballPoint_strandPoint]
    exact hp
  · rintro ⟨p, hp, hpx⟩
    refine hfr (not_lt.1 fun h1 => ((hκ1 _ (hu' x)).2.2 h1).not_ge ?_)
    rw [← hH1, ← hpx, h.symm_ballPoint_strandPoint]
    exact hp

/-- **The covering of the ring is retracted to the half over the region.** -/
theorem exists_isRetraction (hR : R.card = 0) (hτ : Piece.IsPart τ)
    (hr : range τ = smoothRing.base m ⁻¹' h.region c (isOpen_Ioi (a := (0 : ℝ)))) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : ∃ ρ, R.IsRetraction τ a b ρ := by
  have hp (x : R.toPiece) : ∃ p : Circle × (ℝ × ℂ), 0 < strandHeight c p.2 ∧
      strandPoint F p = smoothRing.base m (τ x) := hr.subset ⟨x, rfl⟩
  let η (x : R.toPiece) : ℝ := strandHeight c (G (ballPoint (smoothRing.base m (τ x))))
  have hη (x : R.toPiece) : 0 < η x := by
    obtain ⟨p, hp, hpx⟩ := hp x
    simp only [η, ← hpx, h.symm_ballPoint_strandPoint, hp]
  have hηc : Continuous η := (contDiff_strandHeight c).continuous.comp
    (h.contDiffOn_symm.continuousOn.comp_continuous
      (contDiffOn_ballPoint.continuousOn.comp_continuous (smoothRing.contMDiff_base.continuous.comp
        hτ.contMDiff.continuous) fun x => (smoothRing.base_mem _).1.1) fun x => by
          obtain ⟨p, -, hpx⟩ := hp x
          rw [← hpx]
          exact h.ringHeight_strandPoint_lt p)
  obtain ⟨r, hr0, hrK⟩ := (R.isCompact_neckTime_le hR a).exists_forall_le' hηc.continuousOn
    fun x _ => hη x
  have hrK' (x) (hx : R.neckTime x ≤ a) :
      smoothRing.base m (τ x) ∈ strandPoint F '' {p | r ≤ strandHeight c p.2} := by
    obtain ⟨p, -, hpx⟩ := hp x
    have h1 := hrK x hx
    simp only [η, ← hpx, h.symm_ballPoint_strandPoint] at h1
    exact ⟨p, h1, hpx⟩
  obtain ⟨φ, hφ, hφg, hφ'⟩ := h.exists_retraction hc hc' m hr0
  have hψ (x) : ∃ y, τ y = φ x := hr.superset (hφ' x).1
  choose ψ hψ using hψ
  have h1 : ContMDiff (𝓡 4) (𝓡 4) ∞ (τ ∘ ψ) := (funext hψ : τ ∘ ψ = φ) ▸ hφ
  refine TwistedHalf.exists_isRetraction ha hab (ρ := ψ)
    ((hτ.isLocalDiffeomorph.contMDiff_comp_iff_left
      (hτ.isOpenEmbedding.isInducing.continuous_iff.2 h1.continuous)).1 h1)
    (fun g x => hτ.injective ?_) (fun x hx => hτ.injective ?_) fun y hy => ?_
  · rw [hψ, hτ.map_smul, hψ, hφg]
  · rw [hψ]
    exact (hφ' _).2.1 (hrK' x hx)
  · by_contra! h2
    exact hy ⟨ψ y, h2, (hψ y).trans ((hφ' y).2.2 (hψ y ▸ hrK' _ h2))⟩

end IsStrandMap

end FurtherProofs.PropertyP
