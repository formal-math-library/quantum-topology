/-
Sections of a neck which are changed by null transports.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NullTransport
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SectionBound
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Curvature
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.MovedTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SectionFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.WeightSum

/-!
# Changes of the section of a neck

The sum of the section of a neck and a combination of null transports is a section of the neck,
since null transports are bounded by the curvature.  The null transports may belong to another frame
than that of the neck.

## Main result

* `FurtherProofs.PropertyP.IsNeckSection.exists_add_sum_smul`
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold
open InstantonFloer.Closed (OrientedFrame matForm)
open FarTopology.InstantonClosed (contMDiff_transition matForm_transition_symm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {f f' : OrientedFrame o} [MulAction (Fin 2 → ℤˣ) N]
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {σ : ℤˣ}
  {ν : Type} [Fintype ν] {γ : ν → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint))}
  {w : ν → N → ℝ} {n : ℕ} {s : Fin n → (Fin 3 → N → ℍ[ℝ]) → N → ℍ[ℝ]}

/-- **Changes of the section of a neck** by combinations of null transports in another frame. -/
theorem IsNeckSection.exists_add_sum_smul (h : IsNeckSection f.isFrame σ up low d d' γ w)
    (ht : IsTwist f.toFun pairTwist) (ht' : IsTwist f'.toFun pairTwist)
    (hs : ∀ k, IsNullTransport f'.isFrame pairTwist (up (0, ringPoint)) (s k)) :
    ∃ (κ : Type) (_ : Fintype κ) (γ' : κ → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint)))
      (w' : κ → N → ℝ) (u : Fin n → κ → N → ℝ), (∀ k, IsTransportWeight γ' (u k)) ∧
      (∀ c : Fin n → ℝ, IsNeckSection f.isFrame σ up low d d' γ' (w' + ∑ k, c k • u k)) ∧
      ∀ A y, IsConnection (𝓡 3) pairTwist A →
        transportSum pairTwist (fun i => (γ' i).inFrame f.isFrame f'.isFrame) w' A y =
          transportSum pairTwist (fun i => (γ i).inFrame f.isFrame f'.isFrame) w A y ∧
        ∀ k, transportSum pairTwist (fun i => (γ' i).inFrame f.isFrame f'.isFrame) (u k) A y =
          s k A y := by
  classical
  choose m _ g v hv hvs using fun k => (hs k).isTransportFunction
  choose B hB hBs using fun k => (hs k).exists_norm_le
  obtain ⟨C, hC, hCw⟩ := h.exists_norm_sub_le
  obtain ⟨C', hC', hf⟩ := exists_norm_curvature_matForm_le f f'
  let γ' : ν ⊕ (Σ k, m k) → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint)) :=
    Sum.elim γ fun p => (g p.1 p.2).inFrame f'.isFrame f.isFrame
  let u : Fin n → ν ⊕ (Σ k, m k) → N → ℝ := fun k =>
    Sum.elim 0 fun p => (Pi.single k 1 : Fin n → ℝ) p.1 • v p.1 p.2
  let w' : ν ⊕ (Σ k, m k) → N → ℝ := Sum.elim w 0
  have hu : ∀ k, IsTransportWeight γ' (u k) := fun k => by
    refine ⟨?_, ?_⟩
    · rintro (i | p)
      exacts [contMDiff_const, ((hv p.1).smul fun _ => (Pi.single k 1 : Fin n → ℝ) p.1).contMDiff _]
    · rintro (i | p)
      · simp [u]
      · exact ((hv p.1).smul fun _ => (Pi.single k 1 : Fin n → ℝ) p.1).tsupport_subset _
  have hw' : IsTransportWeight γ' w' := by
    refine ⟨?_, ?_⟩
    · rintro (i | p)
      exacts [h.isTransportWeight.contMDiff i, contMDiff_const]
    · rintro (i | p)
      · exact h.isTransportWeight.tsupport_subset i
      · simp [w']
  have hval : ∀ A y, IsConnection (𝓡 3) pairTwist A →
      transportSum pairTwist (fun i => (γ' i).inFrame f.isFrame f'.isFrame) w' A y =
        transportSum pairTwist (fun i => (γ i).inFrame f.isFrame f'.isFrame) w A y ∧
      ∀ k, transportSum pairTwist (fun i => (γ' i).inFrame f.isFrame f'.isFrame) (u k) A y =
        s k A y := fun A y hA => by
    refine ⟨by simp [transportSum, w', γ'], fun k => ?_⟩
    rw [hvs k A hA y]
    simp only [transportSum, Fintype.sum_sum_type, u, γ', Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, Fintype.sum_sigma,
      PathSystem.inFrame_inFrame, Pi.smul_apply, smul_assoc, ← Finset.smul_sum]
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_smul])
      (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same, one_smul]
  have hsum : ∀ c : Fin n → ℝ, IsTransportWeight γ' (w' + ∑ k, c k • u k) := hw'.add_sum_smul hu
  refine ⟨_, inferInstance, γ', w', u, hu, fun c => ⟨hsum c, C + ∑ k, |c k| * (B k * C'),
    add_nonneg hC (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hB k) hC')),
    fun A δ hA hδ0 hδ r i z hz => ?_⟩, hval⟩
  -- the connection in the other frame
  have hA' : IsConnection (𝓡 3) pairTwist (matForm (f.transition f') A) :=
    hA.matForm (contMDiff_transition f f') (ht.transition_smul ht')
  have h1 : ∀ (κ : Type) [Fintype κ] (γ : κ → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint)))
      (w : κ → N → ℝ) y, transportSum pairTwist γ w A y =
        transportSum pairTwist (fun i => (γ i).inFrame f.isFrame f'.isFrame) w
          (matForm (f.transition f') A) y := fun κ _ γ w y => by
    rw [transportSum_inFrame]
    exact congrArg (fun B => transportSum pairTwist γ w B y) (matForm_transition_symm f f' A).symm
  have h2 : ∀ y, transportSum pairTwist γ' (w' + ∑ k, c k • u k) A y =
      transportSum pairTwist γ w A y + ∑ k, c k • s k (matForm (f.transition f') A) y := fun y => by
    rw [transportSum_add_sum_smul, h1, (hval _ y hA').1, ← h1]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [h1, (hval _ y hA').2])
  rw [h2, add_sub_right_comm, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hCw A δ hA hδ0 hδ r i z hz) ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hBs k _ (C' * δ) hA' (mul_nonneg hC' hδ0)
    (hf A (fun i => ⟨(hA i).1, (hA i).2.1⟩) δ hδ) _) (abs_nonneg _)

end FurtherProofs.PropertyP
