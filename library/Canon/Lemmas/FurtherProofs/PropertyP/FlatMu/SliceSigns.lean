/-
The relative signs of the solutions with insertions near a peak.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyEnds
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.BorderPath
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SectionSegment
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceInsertion
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SlicePlace
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceValue
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Insertions
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Insertion

/-!
# The signs of the zeros of a section

The frame `f'` of the slices may be another than the frame `f` of the neck.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.frameDifferential_transportSum`: the derivative of the
  sum of transports.
* `FurtherProofs.PropertyP.IsProductPart.relSign_border_eq_one`: the relative signs are positive.
-/

open scoped ContDiff Quaternion Matrix
open Set Manifold Module
open FarTopology.InstantonClosed (det_transition_pos)
open InstantonFloer.Closed (OrientedFrame matForm)

noncomputable section

namespace FurtherProofs.PropertyP

theorem wordZero_mem_widePlane (n : Fin 2) : wordZero n ∈ widePlane := by
  have h1 : stepCenter n ∈ Icc (2 / 5 : ℝ) (3 / 5) := by fin_cases n <;> norm_num [stepCenter]
  intro m l
  left
  show 1 / 5 < |stepCenter n - m|
  rcases le_or_gt m 0 with h | h
  · have h2 : (m : ℝ) ≤ 0 := by exact_mod_cast h
    exact lt_abs.2 (.inl (by linarith [h1.1]))
  · have h2 : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact lt_abs.2 (.inr (by linarith [h1.2]))

section Points

variable {ι : Type*}

private theorem ofLp_pointTurn (R : ι → Matrix (Fin 4) (Fin 4) ℝ) (ξ : ι → ℍ[ℝ]) (i : ι) :
    (Quaternion.linearIsometryEquivTuple (pointTurn R ξ i)).ofLp =
      (R i)ᵀ *ᵥ (Quaternion.linearIsometryEquivTuple (ξ i)).ofLp := by
  have h : Quaternion.linearIsometryEquivTuple (pointTurn R ξ i) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (R i)ᵀ (Quaternion.linearIsometryEquivTuple (ξ i)) :=
    Quaternion.linearIsometryEquivTuple.apply_symm_apply _
  rw [h, Matrix.ofLp_toEuclideanCLM]

/-- The change of the components of vectors on a product which belongs to a change of the frame of
the slices. -/
private def productMatrix (T : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Matrix.vecCons (Matrix.vecCons 1 0) fun i => Matrix.vecCons 0 (T i))

private theorem vecMul_productMatrix (u : Fin 4 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    u ᵥ* productMatrix T = Matrix.vecCons (u 0) ((fun i : Fin 3 => u i.succ) ᵥ* T) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [productMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

private theorem det_productMatrix (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (productMatrix T).det = T.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ => by simp [productMatrix], add_zero]
  show (-1 : ℝ) ^ 0 * 1 * T.det = T.det
  rw [pow_zero, one_mul, one_mul]

theorem finrank_values_le [Unique ι] {n : ℕ} (hn : 2 ≤ n) :
    finrank ℝ (ι → ℍ[ℝ] × ℂ) ≤ n + finrank ℝ (ι → ℍ[ℝ]) := by
  rw [finrank_pi_fintype, finrank_pi_fintype]
  simp [Quaternion.finrank_eq_four, Complex.finrank_real_complex]
  omega

end Points

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space M] [MulAction (Fin 2 → ℤˣ) N]
  [MulAction (Fin 2 → ℤˣ) M] {o : Manifold.Orientation (𝓡 3) N} {f f' : OrientedFrame o}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {O : Set M} {p : M → ℂ} {ι ν : Type*} [Fintype ν]
  {γ : ν → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint))} {w : ν → N → ℝ} {χ : ℝ → ℝ}
  {σ : ℤˣ} {A a : Fin 4 → M → ℍ[ℝ]}

/-- **The derivative of the sum of transports** in the directions of the slice. -/
theorem IsProductPart.frameDifferential_transportSum
    (h : IsProductPart (Fin 2 → ℤˣ) f'.toFun e univ τ R j)
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (hs : IsNeckSection f.isFrame σ up low d d' γ w)
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1) (hχs : tsupport χ ⊆ Ioo (-1 / 2) (1 / 2))
    (hA : IsConnection I pairTwist A)
    (hB : IsNeckPeak f.isFrame σ up (matForm (f'.transition f) (sliceForm R j A 0)))
    (k : (Fin 2 × Fin 2) × Fin 2) {ξ : ℍ[ℝ]} {v : Fin 3 → ℝ}
    (hu : R (neckZero d d' up k) *ᵥ (Quaternion.linearIsometryEquivTuple ξ).ofLp =
      Matrix.vecCons 0 (v ᵥ* f'.transition f (neckZero d d' up k))) (h0 : v 0 = 0) (i : ι) :
    frameDifferential e (transportSum pairTwist
      ((h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O p).path i)
      ((h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O p).weight i) A)
      (j (0, neckZero d d' up k)) ξ =
        zeroTurn f.isFrame σ up low d d' (matForm (f'.transition f) (sliceForm R j A 0)) k
          (wordDeriv (neckTurn f.isFrame low (pairTwist (d' 2))
            (matForm (f'.transition f) (sliceForm R j A 0))) k.2 0 0 ⟨v 1, v 2⟩) := by
  have hw := hs.isTransportWeight.inFrame (he := f.isFrame) (he' := f'.isFrame)
  have h2 := (h.isTransportWeight_sliceInsertion (p := p) O hw hχ hχs
    i).contMDiff_transportSum (q := pairTwist) hA
  have h3 := h.hasDerivAt_up (hf' := f'.isFrame) hN (wordZero_mem_widePlane k.2) hu
    (h2.mdifferentiable (by simp) (j (0, neckZero d d' up k)))
  rw [h0] at h3
  refine h3.unique ?_
  refine (hN.hasDerivAt_transportSum f.isFrame hs hB k ⟨v 1, v 2⟩).congr_of_eventuallyEq
    (.of_forall fun r => ?_)
  simp only [mul_zero]
  exact (h.transportSum_sliceInsertion O p hw hχ0 hA i _).trans (transportSum_inFrame _ _ _)

section Signs

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {he : IsLocalFrameOn I E ∞ e univ} [Unique ι]

/-- **The relative sign of two zeros of a peak is positive**, if the segment between the derivatives
of the section is injective. -/
theorem IsProductPart.relSign_border_eq_one
    (h : IsProductPart (Fin 2 → ℤˣ) f'.toFun e univ τ R j)
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (hs : IsNeckSection f.isFrame σ up low d d' γ w)
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1) (hχs : tsupport χ ⊆ Ioo (-1 / 2) (1 / 2))
    (hp : IsSlicePlace (Fin 2 → ℤˣ) up low j O p) (hpd : MDifferentiable I 𝓘(ℝ, ℂ) p)
    (hA : IsConnection I pairTwist A)
    (hB : IsNeckPeak f.isFrame σ up (matForm (f'.transition f) (sliceForm R j A 0)))
    {P : Perturbation (I := I) e pairTwist}
    {D : TwistedJets (twistForm pairTwist) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume e)}
    (hD : Function.Surjective D) (hdim : 2 ≤ finrank ℝ D.ker) {k l : (Fin 2 × Fin 2) × Fin 2}
    {u v : ℍ[ℝ]} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hinj : ∀ K, D K = 0 → ∃ b, HasValueOn K {x | |τ x| < 1 / 2} b ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ,
      (1 - t) • (u * sectionDeriv f.isFrame σ low d d' γ w
        (matForm (f'.transition f) (sliceForm R j A 0))
        (matForm (f'.transition f) (sliceForm R j (components b) 0)) k ζ * v) +
      t • sectionDeriv f.isFrame σ low d d' γ w
        (matForm (f'.transition f) (sliceForm R j A 0))
        (matForm (f'.transition f) (sliceForm R j (components b) 0)) l ζ = 0 → K = 0 ∧ ζ = 0)
    {L L' : TwistedJets (twistForm pairTwist) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × ℂ}
    (hL : IsInsertionLinearization P
      (h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O p) A
      (fun _ => j (0, neckZero d d' up k)) D L)
    (hL' : IsInsertionLinearization P
      (h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O p) A
      (fun _ => j (0, neckZero d d' up l)) D L') :
    (border D L ((h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O
      p).derivPoints pairTwist A fun _ => j (0, neckZero d d' up k))).IsInvertible ∧
    (border D L' ((h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O
      p).derivPoints pairTwist A fun _ => j (0, neckZero d d' up l))).IsInvertible ∧
    relSign (border D L ((h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O
      p).derivPoints pairTwist A fun _ => j (0, neckZero d d' up k)))
        (border D L' ((h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O
          p).derivPoints pairTwist A fun _ => j (0, neckZero d d' up l))) = 1 := by
  have hw := hs.isTransportWeight.inFrame (he := f.isFrame) (he' := f'.isFrame)
  obtain ⟨Q, hQ, hpQ⟩ := hp.exists_frameDifferential_eq (hf' := f'.isFrame) h hN hpd
  have hR : ∀ y, (R y)ᵀ * R y = 1 ∧ R y * (R y)ᵀ = 1 ∧ (R y).det = 1 := fun y => by
    have h1 := Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)
    exact ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 h1.1,
      (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 h1.1, h1.2⟩
  set T : N → Matrix (Fin 4) (Fin 4) ℝ := fun y => productMatrix (f'.transition f y) with hT
  have hT0 : ∀ y, 0 < (T y).det := fun y => by
    rw [hT, det_productMatrix]
    exact det_transition_pos f' f y
  set S := (R (neckZero d d' up k))ᵀ * ((T (neckZero d d' up k))⁻¹ * T (neckZero d d' up l)) *
    R (neckZero d d' up l) with hS
  have hSdet : 0 < S.det := by
    rw [hS, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, (hR _).2.2, (hR _).2.2, one_mul,
      mul_one, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (inv_pos.2 (hT0 _)) (hT0 _)
  refine PropertyP.relSign_border_eq_one (B := conditionTurn ℂ (fun _ : ι => u) fun _ => v)
    (C := pointTurn fun _ => S) hD (finrank_values_le hdim)
    (det_conditionTurn_pos (fun _ => hu) fun _ => hv)
    (det_pointTurn_pos fun _ => hSdet) fun t ht K ξ hK h0 => ?_
  obtain ⟨b, hb, hb0⟩ := hinj K hK
  have h1 := congrFun h0 default
  have hd := fun k => h.derivForm_sliceInsertion (a := components b) (i := default)
    (x := fun _ : ι => j (0, neckZero d d' up k)) O p hw hχ0 hA rfl fun k =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).continuous.comp_continuousOn hb.1
  rw [hL.eq_derivForm hK fun _ => hb, hL'.eq_derivForm hK fun _ => hb] at h1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, conditionTurn_apply,
    Insertions.derivPoints_apply, hd, transportSumDeriv_inFrame] at h1
  set U := (R (neckZero d d' up k) *ᵥ (Quaternion.linearIsometryEquivTuple (ξ default)).ofLp) ᵥ*
    (T (neckZero d d' up k))⁻¹ with hU
  have hk : R (neckZero d d' up k) *ᵥ (Quaternion.linearIsometryEquivTuple (ξ default)).ofLp =
      Matrix.vecCons (U 0)
        ((fun i : Fin 3 => U i.succ) ᵥ* f'.transition f (neckZero d d' up k)) := by
    rw [← vecMul_productMatrix, hU, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (hT0 _).ne'.isUnit, Matrix.vecMul_one]
  have hl : R (neckZero d d' up l) *ᵥ
      (Quaternion.linearIsometryEquivTuple (pointTurn (fun _ => S) ξ default)).ofLp =
        Matrix.vecCons (U 0)
          ((fun i : Fin 3 => U i.succ) ᵥ* f'.transition f (neckZero d d' up l)) := by
    rw [← vecMul_productMatrix, hU, Matrix.vecMul_vecMul, ofLp_pointTurn, Matrix.mulVec_mulVec, hS,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← mul_assoc,
      (hR _).2.1, one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
  have h5 : Q (U 0, U 1) = 0 := by
    have h6 : frameDifferential e ((h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame)
        w χ O p).place default) (j (0, neckZero d d' up k)) (ξ default) = Q (U 0, U 1) :=
      hpQ _ _ (wordZero_mem_widePlane k.2) _ _ _ hk
    have h7 : frameDifferential e ((h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame)
        w χ O p).place default) (j (0, neckZero d d' up l)) (pointTurn (fun _ => S) ξ default) =
          Q (U 0, U 1) := hpQ _ _ (wordZero_mem_widePlane l.2) _ _ _ hl
    simp only [Prod.snd_add, Prod.smul_snd, h6, h7, zero_add, Prod.snd_zero, ← add_smul,
      sub_add_cancel, one_smul] at h4
    exact h4
  obtain ⟨h6, h7⟩ : U 0 = 0 ∧ U 1 = 0 := Prod.ext_iff.1 (hQ (h5.trans (map_zero Q).symm))
  rw [h6] at hk hl
  have hk' := h.frameDifferential_transportSum (O := O) (p := p) hN hs hχ hχ0 hχs hA hB k hk h7
    (default : ι)
  have hl' := h.frameDifferential_transportSum (O := O) (p := p) hN hs hχ hχ0 hχs hA hB l hl h7
    (default : ι)
  simp only [Prod.fst_add, Prod.smul_fst, hk', hl', Prod.fst_zero] at h3
  obtain ⟨h8, h9⟩ := hb0 t ht _ h3
  refine ⟨h8, ?_⟩
  have h10 : (fun i : Fin 3 => U i.succ) = 0 := by
    obtain ⟨h11, h12⟩ := Complex.ext_iff.1 h9
    ext i
    fin_cases i
    exacts [h7, h11, h12]
  have h11 : (Quaternion.linearIsometryEquivTuple (ξ default)).ofLp = 0 := by
    rw [← Matrix.one_mulVec (Quaternion.linearIsometryEquivTuple (ξ default)).ofLp,
      ← (hR (neckZero d d' up k)).1, ← Matrix.mulVec_mulVec, hk, h10, Matrix.zero_vecMul,
      Matrix.cons_zero_zero, Matrix.mulVec_zero]
  exact funext fun i => by
    rw [Unique.eq_default i]
    exact Quaternion.linearIsometryEquivTuple.map_eq_zero_iff.1 ((WithLp.ofLp_eq_zero 2).1 h11)

end Signs

end FurtherProofs.PropertyP
