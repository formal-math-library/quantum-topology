/-
The list of the solutions with insertions near a peak of the slice term of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.ClosedForms
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatInsertions
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineSurjective
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PeakKernel
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.MovedRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedList
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.LoopCrossing

/-!
# The solutions with insertions near a peak

On the product of the line with the neck of genus two the term of the neck is multiplied by a
function which falls from `1` to `-1`.  Then a flat connection at which the function of the term is
largest is a solution.  It has eight zeros on the slice, all of them regular and of the same sign.
The frame `f'` of the metric on the slices may be another than the frame `f` of the neck.

## Main result

* `FurtherProofs.PropertyP.IsProductPart.exists_forall_isSignedList`: the list of the eight
  solutions.
-/

open scoped ContDiff NNReal Quaternion
open Set Manifold Module
open InstantonFloer.Closed (Form OrientedFrame matForm)
open FarTopology.InstantonClosed (contMDiff_transition covDeriv_matForm matForm_smul matForm_sum
  matForm_transition_symm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N} {f f' : OrientedFrame o}

/-- Forms which are linearly independent modulo covariant derivatives are so in every frame. -/
private theorem eq_zero_of_sum_matForm_eq {B : Form N} {n : ℕ} {v : Fin n → Form N} {c : Fin n → ℝ}
    {u : N → ℍ[ℝ]} (hc : (∀ i y, ∑ m, c m • v m i y = covDeriv f.toFun B u i y) → c = 0)
    (h : ∀ i y, ∑ m, c m • matForm (f.transition f') (v m) i y =
      covDeriv f'.toFun (matForm (f.transition f') B) u i y) : c = 0 := by
  have h1 : matForm (f.transition f') (∑ m, c m • v m) =
      matForm (f.transition f') (covDeriv f.toFun B u) := by
    rw [matForm_sum]
    funext i y
    simp only [matForm_smul, Finset.sum_apply, Pi.smul_apply]
    exact (h i y).trans (congrFun (congrFun (covDeriv_matForm f f' B u) i) y)
  have h2 := congrArg (matForm (f'.transition f)) h1
  rw [matForm_transition_symm, matForm_transition_symm] at h2
  exact hc fun i y => by simpa using congrFun (congrFun h2 i) y

variable [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [MulAction (Fin 2 → ℤˣ) M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {B : Form N} {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {O : Set M} {p : M → ℂ} {ι ν : Type*} [Fintype ν]
  {γ : ν → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint))} {w : ν → N → ℝ} {χ : ℝ → ℝ}
  {σ : ℤˣ} {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]} {K₀ : ℝ≥0}

/-- **The list of the solutions with insertions** near a peak: the peak with its eight zeros, all
with the same sign. -/
theorem IsProductPart.exists_forall_isSignedList [Unique ι]
    (h : IsProductPart (Fin 2 → ℤˣ) f'.toFun e univ τ R j) (ht : IsTwist e pairTwist)
    (ht' : IsTwist f'.toFun pairTwist) (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (he : IsLocalFrameOn I E ∞ e univ) (hK₀ : IsEmbedded he pairTwist K₀)
    (hs : IsNeckSection f.isFrame σ up low d d' γ w) (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1)
    (hχs : tsupport χ ⊆ Ioo (-1 / 2) (1 / 2)) (hO : IsOpen O) (hOτ : O ⊆ {x | |τ x| < 1 / 2})
    (hp : IsSlicePlace (Fin 2 → ℤˣ) up low j O p) (hpc : ContMDiff I 𝓘(ℝ, ℂ) ∞ p)
    (hB : IsConnection (𝓡 3) pairTwist B)
    (hg : IsNeckFrame f.isFrame pairTwist d d' up low B s g g') (hs0 : s 0 = -σ) (hs1 : s 1 = -σ) :
    ∃ ε > 0, ∀ κ (hκ : IsLoopProfile κ), IsSmallProfile κ → (∀ k t r, σ • κ k t r ∈ Icc (-ε) 0) →
      ∀ (ρ : ℝ → ℝ) (P : Perturbation (I := I) e pairTwist) (A₀ : Fin 4 → M → ℍ[ℝ]), IsTurn ρ →
        P.IsProductTerm ((hN.term f.isFrame hκ).moved hN.isTwist ht') R j ρ →
        Disjoint {x | |τ x| < 1 / 2} P.support →
        IsConnection I pairTwist A₀ → (∀ t y, productForm R j A₀ 0 (t, y) = 0) →
        (∀ t, sliceForm R j A₀ t = matForm (f.transition f') B) →
        IsSignedList he P (h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O p)
          A₀ (fun _ => A₀) (fun k _ => j (0, neckZero d d' up k)) fun _ => 1 := by
  have hpeak := hg.isNeckPeak hN hB hs0 hs1
  have : Nonempty N := ⟨up 0⟩
  have := hN.preconnectedSpace
  have : ConnectedSpace N := { toNonempty := ⟨up 0⟩ }
  have hw := hs.isTransportWeight.inFrame (he := f.isFrame) (he' := f'.isFrame)
  have hT : ∀ {A : Form N}, IsConnection (𝓡 3) pairTwist A →
      IsConnection (𝓡 3) pairTwist (matForm (f.transition f') A) := fun hA =>
    hA.matForm (contMDiff_transition f f') (hN.isTwist.transition_smul ht')
  have hB0 := curvature_matForm_eq_zero f f' (fun i => ⟨(hB i).1, (hB i).2.1⟩)
    hpeak.curvature_eq_zero
  obtain ⟨v, hv, hvd, hv0⟩ := hN.exists_closedForm hB hg
  obtain ⟨ε₁, hε₁, h₁⟩ := h.exists_surjective_of_isLinearization he ht ht' (hT hB) hB0
    (fun m => matForm (f.transition f') (v m)) (fun m => hT (hv m))
    (fun m => covExtDeriv_matForm_eq_zero f f' (fun i => (hv m i).1) (hvd m))
    fun c u hu hu0 hut => eq_zero_of_sum_matForm_eq (hv0 c u hu hu0 hut)
  obtain ⟨ε₂, hε₂, h₂⟩ := h.exists_forall_ker_eq_zero he ht ht' hK₀ (hT hB) hB0
  obtain ⟨ε₃, hε₃, h₃⟩ := h.exists_forall_mem_insertionsNear (ι := ι) ht ht' hN he hs hχ0 hp
  obtain ⟨C₁, hC₁, h₄⟩ := hN.exists_isPeak_moved ht' σ
  obtain ⟨C₂, hC₂, h₅⟩ := hN.exists_neg_integral_inner_deriv_le ht' hs
  obtain ⟨θ, hθ, hθt, -, -⟩ := h.exists_isExhaustion_hasTranslations he
  obtain ⟨C, hC⟩ := hθt.exists_structureFunction_le he (hθ.isCompact_le 1)
  set ε := min (min ε₁ ε₂ / (C₁ + C₂)) ε₃
  have hε : 0 < ε := by positivity
  have hε' : (C₁ + C₂) * ε ≤ min ε₁ ε₂ := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_left _ _
  have hle : ∀ {c}, c ≤ C₁ + C₂ → c * ε ≤ min ε₁ ε₂ := fun hc =>
    (mul_le_mul_of_nonneg_right hc hε.le).trans hε'
  refine ⟨ε, hε, fun κ hκ hκ' hκε ρ P A₀ hρ hP hPs hA₀ hA₀0 hA₀B => ?_⟩
  have hpeak' := ((h₄ κ hκ ε B hε.le hκε hpeak).1).mono (hle (by linarith : C₁ ≤ C₁ + C₂))
  have hgrad := (hN.isHolonomyGradient hκ).moved hN.isTwist ht'
  have hcrit := hN.isCritical (hκ := hκ) hB hg
  have hreg := (hN.isRegular (fun _ _ => mul_comm _ _) hκ' hcrit).moved (hN.isHolonomyGradient hκ)
    hcrit hN.isTwist ht'
  have h₁' := fun D hD => h₁ _ ρ P A₀ D (hpeak'.mono (min_le_left _ _)) hgrad hreg hρ hP hA₀ hA₀0
    hA₀B hD
  have hm := h.memLp_deformationPotential_line he (hT hB) hA₀ hA₀0 hA₀B hC
  have hd := denseRange_smoothJet (he := he) ht ht.isIsometricAction_twistForm.isTwistedProjection
    h.isExhaustion
  have hCP := h.isAdmissible_sliceInsertion (ι := ι) (P := P) O p hw hχ hχs hO hOτ hpc hPs
  have hdom := fun k => hp.zeros_eq.superset ⟨_, neckZero_mem_neckSlice (d := d) (d' := d')
    (up := up) (low := low) k, rfl⟩
  set S := h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O p
  set x : (Fin 2 × Fin 2) × Fin 2 → ι → M := fun k _ => j (0, neckZero d d' up k)
  have hA₀B' : matForm (f'.transition f) (sliceForm R j A₀ 0) = B := by
    rw [hA₀B, matForm_transition_symm]
  have key : ∀ k l {D L L'}, IsInsertionLinearization (he := he) P S A₀ (x k) D L →
      IsInsertionLinearization P S A₀ (x l) D L' →
        (border D L (S.derivPoints pairTwist A₀ (x k))).IsInvertible ∧
          relSign (border D L (S.derivPoints pairTwist A₀ (x k)))
            (border D L' (S.derivPoints pairTwist A₀ (x l))) = 1 := fun k l {D L L'} hL hL' => by
    obtain ⟨hsurj, hdim⟩ := h₁' D hL.isLinearization
    obtain ⟨u, v, hu, hv, huv⟩ := h₅ B hpeak k l
    refine And.imp_right And.right (h.relSign_border_eq_one hN hs hχ hχ0 hχs hp
      (hpc.mdifferentiable (by simp)) hA₀ (hA₀B'.symm ▸ hpeak) hsurj hdim hu hv
      (fun K hK => ?_) hL hL')
    rw [hA₀B']
    by_cases hK0 : K = 0
    · refine ⟨0, hK0 ▸ HasValueOn.zero _, fun t ht ζ h0 => ⟨hK0, ?_⟩⟩
      have h4 : sliceForm R j (components (0 : M → FormSpace)) 0 = 0 := by
        funext i y
        simp [sliceForm, productForm, components]
      have h5 : ∀ i k y, ‖covExtDeriv f'.isFrame (matForm (f.transition f') B) 0 i k y‖ ≤ 0 :=
        fun i k y => by
          have h6 : ∀ i, frameDeriv f'.toFun i (0 : N → ℍ[ℝ]) y = 0 := fun i =>
            frameDeriv_fun_const _ i 0 y
          simp [covExtDeriv, extDeriv, h6, Ring.lie_def]
      rw [h4] at h0
      simpa using (huv κ hκ ε 0 0 t ζ hε.le hκε (isConnection_zero _) h5 ht h0).2
    · obtain ⟨b, δ, hb, hbc, hbδ, hb0⟩ := h₂ _ ρ P A₀ D (hpeak'.mono (min_le_right _ _)) hgrad hreg
        hρ hP hPs hA₀ hA₀0 hA₀B hL.isLinearization K hK
      exact ⟨b, hb, fun t ht ζ h0 => (hK0 (hb0 ((huv κ hκ ε _ δ t ζ hε.le hκε hbc hbδ ht
        h0).1.trans (mul_le_mul_of_nonneg_right ((hle (by linarith : C₂ ≤ C₁ + C₂)).trans
          (min_le_right _ _)) (sq_nonneg δ))))).elim⟩
  have hlin := isLinearization_sliceDeriv (P := P) ht hA₀ hm hK₀ hd
  have := finite_of_finrank_pos (two_pos.trans_le (h₁' _ hlin).2)
  refine ⟨fun k => ⟨?_, fun _ => (hdom k).1, ?_⟩, fun k => ?_, fun {z} hz => ?_,
    fun k l {D D' L L'} hL hL' => ?_⟩
  · exact h.mem_solutionsNear ht ht' hA₀ hA₀0 hA₀B hB0 hP (hpeak'.toFun_eq_zero (hT hB))
  · funext i
    refine (h.value_sliceInsertion O p hw hχ0 hA₀ (i := i) rfl).trans
      (Prod.ext ((transportSum_inFrame _ _ _).trans ?_) (hdom k).2)
    exact (congrArg (fun A => transportSum pairTwist γ w A _) hA₀B').trans
      ((hN.transportSum_eq_zero_iff hs hpeak (neckZero_mem_neckSlice k)).2 ⟨k, rfl⟩)
  · obtain ⟨L, hL⟩ := exists_isInsertionLinearization ht hA₀ hm hK₀ hd hCP
      (fun i => hOτ (hdom k).1) hlin
    exact ⟨(_, L), hL, (key k k hL hL).1⟩
  · obtain ⟨h4, k, h5⟩ := h₃ κ hκ (fun k t r => ⟨(neg_le_neg (min_le_right _ _)).trans
      (hκε k t r).1, (hκε k t r).2⟩) ρ P A₀ B hρ hP hCP hpeak hA₀ hA₀0 hA₀B z hz
    exact ⟨k, ⟨h4, h5⟩, fun l hl => hN.injective_neckZero (congrArg Prod.snd (j.injOn
      (h.mem_source (mem_univ _)) (h.mem_source (mem_univ _))
        (congrFun (hl.2.symm.trans h5) default)))⟩
  · obtain rfl := hL.isLinearization.eq hd hL'.isLinearization
    exact (key k l hL hL').2

end FurtherProofs.PropertyP
