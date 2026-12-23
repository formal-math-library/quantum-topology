/-
Complex frames of the strip that are real on the edges and rotations at the ends.
-/
import Canon.Lemmas.FloerAnalysis.CR.RealFrame
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Intertwiner

/-!
# Gauges of fields of complex structures

Let `K` be a smooth field of complex structures of `ℂ^d` on the strip with limits at both ends,
for which the real vectors are totally real on the edges.  When at each end a complex basis is
given that spans over the real numbers the space of the lower edge and, rotated by given angles,
that of the upper edge, there is a complex frame of `K` on the whole strip that carries exactly
the real vectors to real vectors on the edges and tends to these bases, rotated with speeds that
agree with the given angles up to multiples of `π`.  No frame of the two boundary conditions is
needed: along an edge `x + i y ↦ x + K y` is one.

## Main results

* `SeidelSmith.StripIndex.exists_real_path`: paths of real matrices.
* `SeidelSmith.StripIndex.exists_gauge`: the frame.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Matrix
open scoped ContDiff Topology

noncomputable section

namespace SeidelSmith.StripIndex

variable {d : ℕ}

/-- An invertible complex linear map that carries real vectors to real vectors. -/
structure IsRealUnit (R : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  isUnit : IsUnit R
  commute : Commute R (Gauge.mulI d)
  mem : ∀ v ∈ realVectors d, R v ∈ realVectors d

/-- The image is real only for real vectors. -/
theorem IsRealUnit.mem_iff {R : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsRealUnit R)
    (v : Fin d → ℂ) : R v ∈ realVectors d ↔ v ∈ realVectors d := by
  refine ⟨fun hv => ?_, h.mem v⟩
  have hre : Gauge.realPart d v ∈ realVectors d := fun k => by simp
  have him : Gauge.imagPart d v ∈ realVectors d := fun k => by simp
  have hdec : v = Gauge.realPart d v + Complex.I • Gauge.imagPart d v := by
    funext k
    refine Complex.ext ?_ ?_ <;> simp
  have hR : R v = R (Gauge.realPart d v) + Complex.I • R (Gauge.imagPart d v) := by
    conv_lhs => rw [hdec]
    rw [map_add]
    congr 1
    exact DFunLike.congr_fun h.commute.eq _
  have h0 : R (Gauge.imagPart d v) = 0 := by
    funext k
    refine Complex.ext ?_ (h.mem _ him k)
    have h1 := hv k
    have h2 := h.mem _ hre k
    have h3 := h.mem _ him k
    rw [hR] at h1
    simpa [h2, h3] using h1
  have h4 := (ContinuousLinearMap.isUnit_iff_bijective.1 h.isUnit).1 (h0.trans (map_zero R).symm)
  intro k
  simpa using congrFun h4 k

/-- Products of such maps. -/
theorem IsRealUnit.mul {R S : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hR : IsRealUnit R)
    (hS : IsRealUnit S) : IsRealUnit (R * S) :=
  ⟨hR.isUnit.mul hS.isUnit, hR.commute.mul_left hS.commute, fun v hv => hR.mem _ (hS.mem v hv)⟩

/-- The map of an invertible real matrix. -/
theorem isRealUnit_ofMatrix {r : Matrix (Fin d) (Fin d) ℝ} (hr : r.det ≠ 0) :
    IsRealUnit (ofMatrix (Complex.ofRealHom.mapMatrix r)) := by
  refine ⟨isUnit_ofMatrix (CR.det_ofReal_ne_zero hr), commute_ofMatrix _, fun v hv k => ?_⟩
  rw [ofMatrix_apply, Matrix.mulVec, dotProduct, Complex.im_sum]
  exact Finset.sum_eq_zero fun j _ => by simp [hv j]

/-- Such a map is that of an invertible real matrix. -/
theorem IsRealUnit.exists_matrix {R : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsRealUnit R) :
    ∃ r : Matrix (Fin d) (Fin d) ℝ, r.det ≠ 0 ∧ ofMatrix (Complex.ofRealHom.mapMatrix r) = R := by
  have e : Complex.ofRealHom.mapMatrix (Matrix.of fun i j => (toMatrixC R i j).re) =
      toMatrixC R := by
    ext i j
    refine Complex.ext (by simp) ?_
    have := h.mem (Pi.single j 1) (fun k => by
      by_cases hk : k = j
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]) i
    simpa [toMatrixC] using this.symm
  refine ⟨Matrix.of fun i j => (toMatrixC R i j).re, fun h0 => ?_, by
    rw [e, ofMatrix_toMatrixC h.commute]⟩
  refine det_toMatrixC_ne_zero h.commute h.isUnit ?_
  rw [← e, ← RingHom.map_det, h0, map_zero]

/-- The rotation by multiples of `π` is real. -/
theorem isRealUnit_endRotation {ψ : Fin d → ℝ} (h : ∀ k, ∃ n : ℤ, ψ k = n * Real.pi) :
    IsRealUnit (TR.endRotation ψ 1) := by
  refine ⟨isUnit_endRotation ψ 1, commute_endRotation ψ 1, fun v hv k => ?_⟩
  obtain ⟨n, hn⟩ := h k
  have e : Complex.exp ((ψ k : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) = ((-1 : ℝ) ^ n : ℝ) := by
    rw [hn, Complex.ofReal_one, mul_one, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
    push_cast
    rfl
  rw [TR.endRotation_apply]
  beta_reduce
  rw [e, Complex.im_ofReal_mul, hv k, mul_zero]

/-- **Paths of real matrices.** Two invertible real maps are joined by a smooth path of such maps,
constant up to the time `0` and from the time `1` on, after the second is changed by a rotation by
multiples of `π`. -/
theorem exists_real_path {R S : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hR : IsRealUnit R)
    (hS : IsRealUnit S) :
    ∃ (γ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (ψ : Fin d → ℝ), ContDiff ℝ ∞ γ ∧
      (∀ t, IsRealUnit (γ t)) ∧ (∀ k, ∃ n : ℤ, ψ k = n * Real.pi) ∧ (∀ t, t ≤ 0 → γ t = R) ∧
      ∀ t, 1 ≤ t → γ t = S * TR.endRotation ψ 1 := by
  obtain ⟨r, hr, rfl⟩ := hR.exists_matrix
  have key : ∀ s : Matrix (Fin d) (Fin d) ℝ, 0 < r.det * s.det →
      ∃ γ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiff ℝ ∞ γ ∧ (∀ t, IsRealUnit (γ t)) ∧
        (∀ t, t ≤ 0 → γ t = ofMatrix (Complex.ofRealHom.mapMatrix r)) ∧
        ∀ t, 1 ≤ t → γ t = ofMatrix (Complex.ofRealHom.mapMatrix s) := by
    intro s hs
    have hA : 0 < (r⁻¹ * s).det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have h2 : 0 < r.det ^ 2 := by positivity
      have e : r.det⁻¹ * s.det = r.det * s.det / r.det ^ 2 := by
        field_simp
      rw [e]
      exact div_pos hs h2
    obtain ⟨g, hg, hg0, hg1, hgd⟩ := exists_smoothPath_of_det_pos hA
    refine ⟨fun t => ofMatrix (Complex.ofRealHom.mapMatrix (r * g (Real.smoothTransition t))),
      contDiff_ofMatrix (CR.contDiff_ofReal_matrix (contDiff_mul_entries (fun i j => contDiff_const)
        fun i j => (hg i j).comp Real.smoothTransition.contDiff)), fun t => ?_, fun t ht => ?_,
      fun t ht => ?_⟩
    · exact isRealUnit_ofMatrix (by rw [Matrix.det_mul]; exact mul_ne_zero hr (hgd _))
    · simp only [Real.smoothTransition.zero_of_nonpos ht, hg0, mul_one]
    · simp only [Real.smoothTransition.one_of_one_le ht, hg1]
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hr)]
  obtain ⟨s, hs, rfl⟩ := hS.exists_matrix
  rcases lt_or_gt_of_ne (mul_ne_zero hr hs) with h | h
  · obtain ⟨k₀⟩ : Nonempty (Fin d) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      rw [Matrix.det_isEmpty, Matrix.det_isEmpty] at h
      norm_num at h
    set D : Matrix (Fin d) (Fin d) ℝ := diagonal (Function.update 1 k₀ (-1)) with hD
    have hψ : TR.endRotation (Function.update 0 k₀ Real.pi) 1 =
        ofMatrix (Complex.ofRealHom.mapMatrix D) := by
      rw [endRotation_eq_ofMatrix, hD, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
      congr 2
      funext k
      by_cases hk : k = k₀
      · subst hk; simp [Complex.exp_pi_mul_I]
      · simp [Function.update_of_ne hk]
    obtain ⟨γ, hγ, hγr, hγ0, hγ1⟩ := key (s * D) (by
      rw [Matrix.det_mul, hD, CR.det_flip]
      linarith)
    refine ⟨γ, Function.update 0 k₀ Real.pi, hγ, hγr, fun k => ?_, hγ0, fun t ht => ?_⟩
    · by_cases hk : k = k₀
      · subst hk; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Function.update_of_ne hk]⟩
    · rw [hγ1 t ht, hψ, ← ofMatrix_mul, map_mul]
  · obtain ⟨γ, hγ, hγr, hγ0, hγ1⟩ := key s h
    refine ⟨γ, 0, hγ, hγr, fun k => ⟨0, by simp⟩, hγ0, fun t ht => ?_⟩
    rw [hγ1 t ht, show TR.endRotation (0 : Fin d → ℝ) 1 = 1 from
      ContinuousLinearMap.ext fun v => by rw [TR.endRotation_apply]; funext k; simp, mul_one]

/-- An edge gauge fixes real vectors and its inverse does. -/
theorem inverse_edgeMap_of_real {k : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hk : IsUnit (Gauge.edgeMap k)) {v : Fin d → ℂ} (hv : v ∈ realVectors d) :
    Ring.inverse (Gauge.edgeMap k) v = v := by
  conv_lhs => rw [← Gauge.edgeMap_of_real k hv]
  exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hk) v

/-- The edge gauge is a complex frame. -/
theorem edgeMap_intertwines {k : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hk : k * k = -1) :
    k * Gauge.edgeMap k = Gauge.edgeMap k * Gauge.mulI d :=
  ContinuousLinearMap.ext fun v => (Gauge.edgeMap_I (fun w => DFunLike.congr_fun hk w) v).symm

/-- A complex frame followed by a complex linear map that together carry real vectors to real
vectors differs from the edge gauge by a real map. -/
theorem isRealUnit_of_frame {k m B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hk : IsUnit (Gauge.edgeMap k)) (hm : IsUnit m) (hkm : k * m = m * Gauge.mulI d)
    (hB : IsUnit B) (hBI : Commute B (Gauge.mulI d))
    (hr : ∀ v ∈ realVectors d, m (B v) ∈ realVectors d) :
    IsRealUnit (Ring.inverse (Gauge.edgeMap k) * (m * B)) := by
  have hk2 := mul_self_of_intertwines hm hkm
  refine ⟨hk.ringInverse.mul (hm.mul hB), ?_, fun v hv => ?_⟩
  · refine IndexBridge.commute_ringInverse_mul hk (edgeMap_intertwines hk2).symm ?_
    rw [mul_assoc, hBI.eq, ← mul_assoc, ← hkm, mul_assoc]
  · show Ring.inverse (Gauge.edgeMap k) (m (B v)) ∈ _
    rw [inverse_edgeMap_of_real hk (hr v hv)]
    exact hr v hv

/-- **The gauge.** For complex frames `mm`, `mp` of the limits of `K` and complex linear maps
`Bm`, `Bp` such that `mm 0 ∘ Bm` and `mm 1 ∘ Bm ∘ rotation by θm`, and the same at the right end,
carry real vectors to real vectors, there is a complex frame `G` of `K` that does so exactly for
real vectors on the edges and tends to `mm s ∘ Bm ∘ rotation by s θm` at the left end, at the right
end to `mp s ∘ B ∘ rotation by s φ`, where `φ` and `θp` differ by multiples of `π`. -/
theorem exists_gauge {K : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {km kp mm mp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hK : ContDiffOn ℝ ∞ K strip)
    (hK2 : ∀ p ∈ strip, K p * K p = -1) (hkm : EndLimit K km (-1)) (hkp : EndLimit K kp 1)
    (hmm : ContDiffOn ℝ ∞ mm (Icc 0 1)) (hmp : ContDiffOn ℝ ∞ mp (Icc 0 1))
    (hmmI : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (mm s) ∧ km s * mm s = mm s * Gauge.mulI d)
    (hmpI : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (mp s) ∧ kp s * mp s = mp s * Gauge.mulI d)
    (hedge : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → IsUnit (Gauge.edgeMap (K p)))
    (hedgem : ∀ c : ℝ, c = 0 ∨ c = 1 → IsUnit (Gauge.edgeMap (km c)))
    (hedgep : ∀ c : ℝ, c = 0 ∨ c = 1 → IsUnit (Gauge.edgeMap (kp c)))
    {Bm Bp : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θm θp : Fin d → ℝ}
    (hBm : IsUnit Bm) (hBmI : Commute Bm (Gauge.mulI d))
    (hBp : IsUnit Bp) (hBpI : Commute Bp (Gauge.mulI d))
    (hrm : ∀ v ∈ realVectors d, mm 0 (Bm v) ∈ realVectors d ∧
      mm 1 (Bm (TR.endRotation θm 1 v)) ∈ realVectors d)
    (hrp : ∀ v ∈ realVectors d, mp 0 (Bp v) ∈ realVectors d ∧
      mp 1 (Bp (TR.endRotation θp 1 v)) ∈ realVectors d) :
    ∃ (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (φ : Fin d → ℝ), ContDiffOn ℝ ∞ G strip ∧
      (∀ p ∈ strip, IsUnit (G p) ∧ K p * G p = G p * Gauge.mulI d) ∧
      (∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v, G p v ∈ realVectors d ↔ v ∈ realVectors d) ∧
      EndLimit G (fun s => mm s * Bm * TR.endRotation θm s) (-1) ∧
      EndLimit G (fun s => mp s * B * TR.endRotation φ s) 1 ∧
      IsUnit B ∧ Commute B (Gauge.mulI d) ∧
      (∀ v ∈ realVectors d, mp 0 (B v) ∈ realVectors d ∧
        mp 1 (B (TR.endRotation φ 1 v)) ∈ realVectors d) ∧
      ∀ k, ∃ n : ℤ, φ k = θp k + n * Real.pi := by
  obtain ⟨Θ, c, hΘs, hΘ, hcu, hcI, hΘm, hΘp⟩ :=
    exists_intertwiner hK hK2 hkm hkp hmm hmp hmmI hmpI
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hrot : ∀ θ : Fin d → ℝ, IsUnit (TR.endRotation θ 1) ∧
      Commute (TR.endRotation θ 1) (Gauge.mulI d) := fun θ =>
    ⟨isUnit_endRotation θ 1, commute_endRotation θ 1⟩
  -- the edges in the frame
  set path : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a p =>
    Ring.inverse (Θ (a, p.2)) * Gauge.edgeMap (K (a, p.2)) with hpath
  have hedgeC : ContDiff ℝ ∞ (Gauge.edgeMap (d := d)) :=
    contDiff_const.add (contDiff_id.clm_comp contDiff_const)
  have key : ∀ {a : ℝ}, a = 0 ∨ a = 1 →
      ContDiff ℝ ∞ (path a) ∧ (∀ p, IsUnit (path a p) ∧ Commute (path a p) (Gauge.mulI d)) ∧
      EndLimit (path a) (fun _ => Ring.inverse (mm a) * Gauge.edgeMap (km a)) (-1) ∧
      EndLimit (path a) (fun _ => Ring.inverse (mp a * c) * Gauge.edgeMap (kp a)) 1 := by
    intro a ha
    have haI : a ∈ Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> assumption
    have has : ∀ q : ℝ × ℝ, (a, q.2) ∈ strip := fun q => ⟨haI, mem_univ _⟩
    have hin : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((a, q.2) : ℝ × ℝ)) univ :=
      (contDiff_const.prodMk contDiff_snd).contDiffOn
    refine ⟨contDiffOn_univ.1 ((contDiffOn_inverse (hΘs.comp hin fun q _ => has q)
        fun q _ => (hΘ _ (has q)).1).mul (hedgeC.comp_contDiffOn (hK.comp hin fun q _ => has q))),
      fun p => ⟨(hΘ _ (has p)).1.ringInverse.mul (hedge _ (has p) ha),
        IndexBridge.commute_ringInverse_mul (hΘ _ (has p)).1 (hΘ _ (has p)).2.symm
          (edgeMap_intertwines (hK2 _ (has p))).symm⟩, ?_, ?_⟩
    · exact ((hΘm.inverse fun s hs => (hmmI s hs).1).atEdge haI).mul
        ((hkm.comp_contDiff hedgeC).atEdge haI)
    · exact ((hΘp.inverse fun s hs => (hmpI s hs).1.mul hcu).atEdge haI).mul
        ((hkp.comp_contDiff hedgeC).atEdge haI)
  obtain ⟨has, hau, ham, hap⟩ := key (Or.inl rfl)
  obtain ⟨hbs, hbu, hbm, hbp⟩ := key (Or.inr rfl)
  -- the real corrections
  have hrotc : ∀ (θ : Fin d → ℝ) (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsUnit B →
      Commute B (Gauge.mulI d) → IsUnit (B * TR.endRotation θ 1) ∧
        Commute (B * TR.endRotation θ 1) (Gauge.mulI d) := fun θ B hB hBI =>
    ⟨hB.mul (hrot θ).1, hBI.mul_left (hrot θ).2⟩
  obtain ⟨γ₀, ψ₀, hγ₀, hγ₀r, hψ₀, hγ₀m, hγ₀p⟩ := exists_real_path
    (isRealUnit_of_frame (hedgem 0 (Or.inl rfl)) (hmmI 0 h0).1 (hmmI 0 h0).2 hBm hBmI
      fun v hv => (hrm v hv).1)
    (isRealUnit_of_frame (hedgep 0 (Or.inl rfl)) (hmpI 0 h0).1 (hmpI 0 h0).2 hBp hBpI
      fun v hv => (hrp v hv).1)
  obtain ⟨γ₁, ψ₁, hγ₁, hγ₁r, hψ₁, hγ₁m, hγ₁p⟩ := exists_real_path
    (isRealUnit_of_frame (hedgem 1 (Or.inr rfl)) (hmmI 1 h1).1 (hmmI 1 h1).2
      (hrotc θm Bm hBm hBmI).1 (hrotc θm Bm hBm hBmI).2 fun v hv => (hrm v hv).2)
    (isRealUnit_of_frame (hedgep 1 (Or.inr rfl)) (hmpI 1 h1).1 (hmpI 1 h1).2
      (hrotc θp Bp hBp hBpI).1 (hrotc θp Bp hBp hBpI).2 fun v hv => (hrp v hv).2)
  have hlim : ∀ {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {γ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {F R : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ}, EndLimit f (fun _ => F) σ →
      (∀ t, 1 ≤ ((σ : ℤ) : ℝ) * t → γ t = R) → EndLimit (fun p => f p * γ p.2) (fun _ => F * R) σ :=
    fun {f γ F R σ} hf hγ =>
      (hf.mul (EndLimit.const R σ)).congr (T₀ := 1) fun p _ ht => by rw [hγ p.2 ht]
  set ap : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := Ring.inverse c * (Bp * TR.endRotation ψ₀ 1) with hapdef
  have hapu : IsUnit ap := hcu.ringInverse.mul (hrotc ψ₀ Bp hBp hBpI).1
  have hcancel : ∀ {m k Z : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsUnit m → IsUnit (Gauge.edgeMap k) →
      Ring.inverse m * Gauge.edgeMap k * (Ring.inverse (Gauge.edgeMap k) * (m * Z)) = Z := by
    intro m k Z hm hk
    calc _ = Ring.inverse m * (Gauge.edgeMap k * Ring.inverse (Gauge.edgeMap k)) * m * Z := by
          simp only [mul_assoc]
      _ = Z := by
          rw [Ring.mul_inverse_cancel _ hk, mul_one, Ring.inverse_mul_cancel _ hm, one_mul]
  have hcancelc : ∀ {m k Z : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsUnit m →
      IsUnit (Gauge.edgeMap k) →
      Ring.inverse (m * c) * Gauge.edgeMap k * (Ring.inverse (Gauge.edgeMap k) * (m * Z)) =
        Ring.inverse c * Z := by
    intro m k Z hm hk
    rw [Ring.inverse_mul (Or.inl hm), mul_assoc (Ring.inverse c), mul_assoc (Ring.inverse c),
      hcancel hm hk]
  obtain ⟨n, W, hWs, hWu, hWe, hWl, hWr, -⟩ := exists_fill (θm := θm) (θp := θp + (ψ₁ - ψ₀))
    (a := fun p => path 0 p * γ₀ p.2) (b := fun p => path 1 p * γ₁ p.2) (am := Bm)
    (bm := Bm * TR.endRotation θm 1) (ap := ap)
    (bp := ap * TR.endRotation (θp + (ψ₁ - ψ₀)) 1)
    (has.mul (hγ₀.comp contDiff_snd)) (hbs.mul (hγ₁.comp contDiff_snd)) (fun p => rfl)
    (fun p => rfl)
    (fun p => ⟨(hau p).1.mul (hγ₀r p.2).isUnit, (hau p).2.mul_left (hγ₀r p.2).commute⟩)
    (fun p => ⟨(hbu p).1.mul (hγ₁r p.2).isUnit, (hbu p).2.mul_left (hγ₁r p.2).commute⟩)
    ((hlim ham fun t ht => hγ₀m t (by simp at ht; linarith)).congr_limit fun _ _ =>
      (hcancel (hmmI 0 h0).1 (hedgem 0 (Or.inl rfl))).symm)
    ((hlim hbm fun t ht => hγ₁m t (by simp at ht; linarith)).congr_limit fun _ _ =>
      (hcancel (hmmI 1 h1).1 (hedgem 1 (Or.inr rfl))).symm)
    ((hlim hap fun t ht => hγ₀p t (by simpa using ht)).congr_limit fun _ _ => by
      rw [← mul_assoc, hcancelc (hmpI 0 h0).1 (hedgep 0 (Or.inl rfl)), hapdef, mul_assoc])
    ((hlim hbp fun t ht => hγ₁p t (by simpa using ht)).congr_limit fun _ _ => by
      rw [← mul_assoc, hcancelc (hmpI 1 h1).1 (hedgep 1 (Or.inr rfl)), hapdef, mul_assoc,
        mul_assoc, mul_assoc, mul_assoc, ← endRotation_add, ← endRotation_add,
        show ψ₀ + (θp + (ψ₁ - ψ₀)) = θp + ψ₁ by abel])
    hBm hapu rfl rfl
  set φ : Fin d → ℝ := shiftEnd n (θp + (ψ₁ - ψ₀)) with hφ
  have hφ1 : TR.endRotation φ 1 = TR.endRotation (θp + (ψ₁ - ψ₀)) 1 := endRotation_shiftEnd_one n _
  have hψr : ∀ ψ : Fin d → ℝ, (∀ k, ∃ n : ℤ, ψ k = n * Real.pi) → ∀ v ∈ realVectors d,
      TR.endRotation ψ 1 v ∈ realVectors d := fun ψ hψ v hv => (isRealUnit_endRotation hψ).mem v hv
  refine ⟨fun p => Θ p * W p, Bp * TR.endRotation ψ₀ 1, φ, hΘs.mul hWs, fun p hp => ?_,
    fun p hp he v => ?_, ?_, ?_, (hrotc ψ₀ Bp hBp hBpI).1, (hrotc ψ₀ Bp hBp hBpI).2,
    fun v hv => ⟨(hrp _ (hψr ψ₀ hψ₀ v hv)).1, ?_⟩, fun k => ?_⟩
  · refine ⟨(hΘ p hp).1.mul (hWu p hp).1, ?_⟩
    rw [← mul_assoc, (hΘ p hp).2, mul_assoc, ← (hWu p hp).2.eq, mul_assoc]
  · have e : ∀ {a : ℝ} {γ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (t : ℝ), (a, t) ∈ strip →
        a = 0 ∨ a = 1 → (∀ t, IsRealUnit (γ t)) → W (a, t) = path a (0, t) * γ t →
        ∀ v, (Θ (a, t) * W (a, t)) v ∈ realVectors d ↔ v ∈ realVectors d := by
      intro a γ t hat ha hγ hW v
      have e1 : Θ (a, t) * W (a, t) = Gauge.edgeMap (K (a, t)) * γ t := by
        rw [hW, hpath]
        beta_reduce
        rw [mul_assoc, ← mul_assoc (Θ (a, t)), Ring.mul_inverse_cancel _ (hΘ _ hat).1, one_mul]
      rw [e1, ← (hγ t).mem_iff v]
      exact IndexBridge.edgeMap_real_iff (hedge _ hat ha) _
    obtain ⟨s, t⟩ := p
    rcases he with rfl | rfl
    · exact e t hp (Or.inl rfl) hγ₀r (hWe t).1 v
    · exact e t hp (Or.inr rfl) hγ₁r (hWe t).2 v
  · exact (hΘm.mul hWl).congr_limit fun s _ => by rw [mul_assoc]
  · refine (hΘp.mul hWr).congr_limit fun s _ => ?_
    beta_reduce
    rw [hapdef, mul_assoc (mp s) c, ← mul_assoc c, ← mul_assoc c, Ring.mul_inverse_cancel _ hcu,
      one_mul, mul_assoc (mp s)]
  · have e : (Bp * TR.endRotation ψ₀ 1) (TR.endRotation φ 1 v) =
        Bp (TR.endRotation θp 1 (TR.endRotation ψ₁ 1 v)) := by
      rw [hφ1]
      show Bp ((TR.endRotation ψ₀ 1 * TR.endRotation (θp + (ψ₁ - ψ₀)) 1) v) =
        Bp ((TR.endRotation θp 1 * TR.endRotation ψ₁ 1) v)
      rw [← endRotation_add, ← endRotation_add, show ψ₀ + (θp + (ψ₁ - ψ₀)) = θp + ψ₁ by abel]
    rw [e]
    exact (hrp _ (hψr ψ₁ hψ₁ v hv)).2
  · obtain ⟨a, ha⟩ := hψ₀ k
    obtain ⟨b, hb⟩ := hψ₁ k
    by_cases hk : (k : ℕ) = 0
    · refine ⟨b - a + 2 * n, ?_⟩
      simp only [hφ, shiftEnd, if_pos hk, Pi.add_apply, Pi.sub_apply, ha, hb]
      push_cast
      ring
    · refine ⟨b - a, ?_⟩
      simp only [hφ, shiftEnd, if_neg hk, Pi.add_apply, Pi.sub_apply, ha, hb]
      push_cast
      ring

end SeidelSmith.StripIndex
