/-
The discs are confined during the shift of the planes.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Components
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Confining
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Setting

/-!
# Confined discs

During the shift of a resolution the discs between the lines and the moving submanifold stay in a
compact set.  In each plane their boundary values lie on a line and on shifted axes, and in the
manifold they are bounded.

## Main results

* `SymplecticKhovanov.isConfining_box`: boxes that confine the discs.
* `SymplecticKhovanov.IsResolved.exists_isConfinedMotion`: the motion is confined.
-/

open EmbeddedKahler Function HeegaardFloer Metric SeidelSmith Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

/-- Points of the line `x + y = 0` on shifted axes are near the origin. -/
theorem norm_le_of_mem_cross {r : ℝ} {ζ : ℂ} (h : ζ.re + ζ.im = 0)
    (h' : ζ ∈ diagonalShift r '' cross) : ‖ζ‖ ≤ 3 := by
  obtain ⟨w, hw, rfl⟩ := h'
  have h1 : (diagonalShift r w).re - (diagonalShift r w).im = w.re - w.im := by
    rw [re_diagonalShift, im_diagonalShift, sub_sub_sub_cancel_right]
  have h2 : ‖diagonalShift r w‖ ^ 2 = (w.re - w.im) ^ 2 / 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← h1]
    have h3 : (diagonalShift r w).im = -(diagonalShift r w).re := by linarith
    rw [h3]
    ring
  by_cases h3 : (w.re - w.im) ^ 2 ≤ 9
  · nlinarith [norm_nonneg (diagonalShift r w)]
  have h4 : Real.smoothTransition (9 - (w.re - w.im) ^ 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [re_diagonalShift, im_diagonalShift, h4] at h
  have h5 := hw.1
  nlinarith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : M → E} {C : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {R : ℝ}
  {𝒜 : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}

/-- Boxes confine the discs with boundary values on the lines and the shifted axes. -/
theorem isConfining_box (hι : IsKahlerEmbedding (d := d) ι) (hJ : IsTamedStructure ι C J)
    (h𝒜 : ∀ r, IsSheared (fun _ => J) (planeShears N ι R) (𝒜 r)) {T : Set (M × (Fin N → ℂ))}
    {R₁ ρ : ℝ} (hR : R ≤ R₁) (hρ : 5 ≤ ρ) (hC : ∀ m ∈ C, ‖ι m‖ ≤ R₁) (hT : ∀ p ∈ T, ‖ι p.1‖ ≤ R₁)
    (hT' : ∀ p ∈ T, ∀ k, (p.2 k).re + (p.2 k).im = 0 ∨
      ∃ r ∈ Icc (0 : ℝ) 1, p.2 k ∈ diagonalShift r '' cross) :
    IsConfining 𝒜 T ((ι ⁻¹' closedBall 0 R₁) ×ˢ closedBall 0 ρ) := by
  have hW (p : M × (Fin N → ℂ)) : p ∈ (ι ⁻¹' closedBall 0 R₁) ×ˢ closedBall (0 : Fin N → ℂ) ρ ↔
      ‖ι p.1‖ ≤ R₁ ∧ ∀ k, ‖p.2 k‖ ≤ ρ := by
    rw [mem_prod, mem_preimage, mem_closedBall_zero_iff, mem_closedBall_zero_iff,
      pi_norm_le_iff_of_nonneg (by linarith)]
  intro v hv hol hb ⟨z₀, hz₀⟩ z
  simp only [hW] at hol hz₀ ⊢
  have he (z : closedBall (0 : ℂ) 1) : diskExtension v z = v z := dif_pos z.2
  have hd (z) (hz : z ∈ ball (0 : ℂ) 1) := (hv.contMDiffAt
    (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hs (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : (Fin N → ℂ) →L[ℝ] (Fin d → ℂ))
      (w : Fin (d + N) → ℂ) : (joinEquiv d N).symm (shearedMap A b w) =
        (A ((joinEquiv d N).symm w).1 + b ((joinEquiv d N).symm w).2,
          Complex.I • ((joinEquiv d N).symm w).2) := (joinEquiv d N).symm_apply_apply _
  refine ⟨?_, fun k => ?_⟩
  · let w : C(closedBall (0 : ℂ) 1, M) := ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ v
    have hw : diskExtension w = fun z => (diskExtension v z).1 :=
      funext fun z => MaslovTransport.diskExtension_comp _ v z
    refine FurtherTheory.SymplecticKhovanov.norm_disc_le (u := w)
      (fun p => (hι.1.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt) hι.2.2 ?_
      (fun z hz hz' => ?_) (fun z hz => hT _ (hb z hz)) z
    · rw [hw]
      exact fun z hz => (contMDiffAt_joined (hv.contMDiffAt
        (isOpen_ball.mem_nhds hz))).1.contMDiffWithinAt
    · rw [hw] at hz' ⊢
      obtain ⟨r, -, s, hs', h⟩ := hol z hz fun h => hz'.not_ge h.1
      rw [(h𝒜 r).eq_product s hs' _ fun h => (hR.trans_lt hz').not_gt h.1,
        hJ.eq_complexStructure s hs' _ fun h => hz'.not_ge (hC _ h)] at h
      have h1 := mfderiv_joined (hd z hz) Complex.I
      rw [h] at h1
      refine (congrArg Prod.fst h1).symm.trans ((congrArg Prod.fst (hs _ _ _)).trans ?_)
      rw [zero_apply, add_zero]
      exact congrArg (fun w : (Fin d → ℂ) × (Fin N → ℂ) => Complex.I • w.1)
        (mfderiv_joined (hd z hz) (1 : ℂ))
  · rw [← he]
    refine norm_le_of_cross (f := fun z => (diskExtension v z).2 k) ?_ hρ (fun z hz hz' => ?_)
      (fun z hz => ?_) ⟨z₀, z₀.2, ?_⟩ z.2
    · refine continuousOn_iff_continuous_domRestrict.2 (((continuous_apply k).comp
        (continuous_snd.comp v.continuous)).congr fun z => ?_)
      exact congrArg (fun p : M × (Fin N → ℂ) => p.2 k) (he z).symm
    · obtain ⟨r, -, s, hs', h⟩ := hol z hz fun h => hz'.not_ge (h.2 k)
      obtain ⟨b, hb⟩ := (h𝒜 r).exists_shear s hs' (diskExtension v z)
      have h1 := mfderiv_joined (hd z hz) Complex.I
      rw [h, hb] at h1
      let D : ℂ →L[ℝ] (Fin N → ℂ) :=
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin N → ℂ) (fun z => (diskExtension v z).2) z
      have h2 : D Complex.I = Complex.I • D 1 :=
        (congrArg Prod.snd h1).symm.trans ((congrArg Prod.snd (hs _ _ _)).trans
          (congrArg (fun w : (Fin d → ℂ) × (Fin N → ℂ) => Complex.I • w.2)
            (mfderiv_joined (hd z hz) (1 : ℂ))))
      have h3 : HasFDerivAt (fun z => (diskExtension v z).2) D z :=
        hasMFDerivAt_iff_hasFDerivAt.1 (((contMDiffAt_joined (hv.contMDiffAt
          (isOpen_ball.mem_nhds hz))).2.mdifferentiableAt (by simp)).hasMFDerivAt)
      exact ((hasFDerivAt_pi'.1 h3 k).complexOfReal_hasFDerivAt
        (congrFun h2 k)).differentiableAt
    · have h1 := hT' _ (hb ⟨z, sphere_subset_closedBall hz⟩ (mem_sphere_zero_iff_norm.1 hz)) k
      rwa [← he] at h1
    · rw [he]
      exact hz₀.2 k

variable {L₀ : Set M} {L : (Fin N → Bool) → Set M} {V : Set (M × (Fin N → ℂ))}

/-- **The discs are confined during the shift.** -/
theorem IsResolved.exists_isConfinedMotion [FiniteDimensional ℂ E] (hV : IsResolved (d := d) L V)
    (hι : IsKahlerEmbedding (d := d) ι) (hL₀ : IsCompact L₀) (hC : IsCompact C)
    (hJ : IsTamedStructure ι C J)
    (h𝒜 : ∀ r, IsSheared (fun _ => J) (planeShears N ι R) (𝒜 r)) :
    ∃ W W', IsConfinedMotion 𝒜 shiftPlanes (L₀ ×ˢ antidiagonal N) V W W' := by
  have hιc : IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have : T2Space M := hιc.isEmbedding.t2Space
  obtain ⟨C', hC', hVC⟩ := hV.exists_isCompact
  obtain ⟨R₀, hR₀⟩ := (((hC.union hL₀).union hC').image hιc.continuous).isBounded.exists_norm_le
  have h0 (m) (hm : m ∈ C ∪ L₀ ∪ C') : ‖ι m‖ ≤ max R R₀ :=
    (hR₀ _ (mem_image_of_mem ι hm)).trans (le_max_right _ _)
  have hT (p) (hp : p ∈ L₀ ×ˢ antidiagonal N ∪ ⋃ r ∈ Icc (0 : ℝ) 1, shiftPlanes r '' V) :
      ‖ι p.1‖ ≤ max R R₀ ∧ ∀ k, (p.2 k).re + (p.2 k).im = 0 ∨
        ∃ r ∈ Icc (0 : ℝ) 1, p.2 k ∈ diagonalShift r '' cross := by
    rcases hp with hp | hp
    · exact ⟨h0 _ (.inl (.inr hp.1)), fun k => .inl (hp.2 k)⟩
    · obtain ⟨r, hr, q, hq, rfl⟩ := mem_iUnion₂.1 hp
      exact ⟨h0 _ (.inr (hVC q hq)), fun k =>
        .inr ⟨r, hr, mem_image_of_mem _ (hV.mem_cross q hq k)⟩⟩
  have hW {t : ℝ} (ht : 0 ≤ t) := isConfining_box hι hJ h𝒜 (R₁ := max R R₀ + t) (ρ := 5 + t)
    ((le_max_left _ _).trans (le_add_of_nonneg_right ht)) (le_add_of_nonneg_right ht)
    (fun m hm => (h0 m (.inl (.inl hm))).trans (le_add_of_nonneg_right ht))
    (fun p hp => (hT p hp).1.trans (le_add_of_nonneg_right ht)) fun p hp => (hT p hp).2
  refine ⟨_, _, hL₀.isClosed.prod ?_, hV.isClosed, ?_, ?_, hW le_rfl, hW zero_le_one, ?_⟩
  · simp only [antidiagonal, ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq (by fun_prop) continuous_const
  · exact (hιc.isCompact_preimage (isCompact_closedBall 0 _)).prod (isCompact_closedBall 0 _)
  · rw [interior_prod_eq]
    refine prod_mono ((preimage_mono ?_).trans
      (preimage_interior_subset_interior_preimage hιc.continuous)) ?_ <;>
    exact (closedBall_subset_ball (by simp)).trans ball_subset_interior_closedBall
  · rintro r - p ⟨hp, q, hq, rfl⟩
    refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
    · exact (h0 _ (.inl (.inr hp.1))).trans (le_add_of_nonneg_right le_rfl)
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => ?_
      exact (norm_le_of_mem_cross (hp.2 k) (mem_image_of_mem _ (hV.mem_cross q hq k))).trans
        (by norm_num)

end SymplecticKhovanov
