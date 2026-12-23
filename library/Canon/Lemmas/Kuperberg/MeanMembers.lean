/-
The two framings of a presented mean determine each other up to homotopy.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Kuperberg.PresentedDiffeomorph
import Canon.Lemmas.Kuperberg.RightPartnerUnique
import Canon.Lemmas.Manifold.DiscTheoremIsotopy
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CarriedFraming
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingNumberHomotopy

/-!
# The two framings of a presented mean

A framed Heegaard diagram presents the mean of two framings `F` and `G`, which differ in a small
ball. Let another diagram present the mean of `F'` and `G'`. Then `F` and `F'` are homotopic if and
only if `G` and `G'` are.

The two balls correspond under a diffeomorphism which is isotopic to the identity. In one ball the
framing `G'`, changed as `F'` is changed to `F`, is a partner of `F`, so it is homotopic to `G`.

## Main result

* `Kuperberg.IsPresentedFraming.framingHomotopic_iff`
-/

open Manifold Manifold3.KKT Metric Module FurtherProofs.KuperbergFramed Set
open scoped ContDiff

namespace Kuperberg

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F F' G G' K K' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {χ χ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The change of the framing `G` to homotopic framings changes the framing `F` to homotopic
framings. -/
theorem framingHomotopic_frameMul_frameRatio (hF : IsFraming o F) (hG : IsFraming o G)
    (h : FramingHomotopic o K K') :
    FramingHomotopic o (frameMul F (frameRatio G K)) (frameMul F (frameRatio G K')) := by
  obtain ⟨L, hL, hLf, rfl, rfl⟩ := h
  exact framingHomotopic_frameMul hF (continuous_frameRatio hL hG)
    fun q => det_frameRatio_pos (hG.2 q.2) ((hLf q.1).2 q.2)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value of a framing which is changed as a second framing is changed to a third. -/
theorem frameMul_frameRatio_apply (p : M) (v : EuclideanSpace ℝ (Fin 3)) :
    frameMul F (frameRatio G K) p v = F p ((G p).symm (K p v)) :=
  (frameMul_apply F _ (bijective_frameRatio p) v).trans (congrArg (F p) (frameRatio_apply p v))

omit [IsManifold (𝓡 3) ∞ M] in
/-- Maps which agree on the closed unit ball have the same differential there. -/
theorem mfderiv_eq_of_eqOn_closedBall {f f' : EuclideanSpace ℝ (Fin 3) → M}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hf' : ContMDiff (𝓡 3) (𝓡 3) ∞ f')
    (h : EqOn f f' (closedBall 0 1)) {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 1)
    (w : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) (𝓡 3) f v w : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) f' v w := by
  have hv' : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := mem_closedBall_zero_iff.2 hv
  have hu : UniqueMDiffWithinAt (𝓡 3) (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) v :=
    (uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩).uniqueMDiffOn v hv'
  have h1 := mfderivWithin_eq_mfderiv hu (hf.mdifferentiableAt (x := v) (by simp))
  have h2 := mfderivWithin_eq_mfderiv hu (hf'.mdifferentiableAt (x := v) (by simp))
  have h3 := mfderivWithin_congr (I := 𝓡 3) (I' := 𝓡 3) h (h hv')
  rw [← h1, ← h2]
  exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A w) h3

variable [T2Space M]

/-- Let the first vectors of two framings be positive multiples of the same field in a ball. If the
partner of the second framing is changed as the second framing is changed to the first, then it is
homotopic to the partner of the first framing. -/
theorem framingHomotopic_frameMul_of_isPartner (hχ : ContMDiff (𝓡 3) (𝓡 3) ∞ χ)
    (hi : Function.Injective χ) (ho : (Manifold.Orientation.euclidean 3).Preserves o χ)
    (hF : IsFraming o F) (hF' : IsFraming o F')
    (hb : ∀ v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧ F (χ v) (EuclideanSpace.single 0 1) =
      c • F' (χ v) (EuclideanSpace.single 0 1))
    (h : IsPresentedFraming.IsPartner o F G χ)
    (h' : IsPresentedFraming.IsPartner o F' G' χ) :
    FramingHomotopic o (frameMul G' (frameRatio F' F)) G := by
  have hK : IsFraming o (frameMul G' (frameRatio F' F)) :=
    isFraming_frameMul h'.1 (continuous_frameRatio_of_isFraming hF' hF) fun p =>
      det_frameRatio_pos (hF'.2 p) (hF.2 p)
  refine framingHomotopic_of_forall_ne h.1 hK hχ hi ho (fun p hp => ?_)
    (r := IsPresentedFraming.rightCombing) ?_ (fun v _ h0 => ?_) h.2.2 fun v hv a ha e => ?_
  · refine LinearEquiv.ext fun v => ?_
    rw [frameMul_frameRatio_apply, h'.2.1 p hp, LinearEquiv.apply_symm_apply, h.2.1 p hp]
  · have h (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h0
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h0
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h0
    simp [IsPresentedFraming.rightCombing] at e0 e1 e2
    nlinarith
  · obtain ⟨c, hc, hb⟩ := hb v hv
    rw [frameMul_frameRatio_apply, hb, map_smul, LinearEquiv.symm_apply_apply, map_smul] at e
    refine h'.2.2 v hv (c⁻¹ * a) (by positivity) ?_
    rw [← inv_smul_smul₀ hc.ne' (G' (χ v) (EuclideanSpace.single 0 1)), e, smul_smul, mul_neg]

/-- Let the first vectors of two framings be positive multiples of the same field in a ball. Then
the framings are homotopic if and only if their partners are. -/
theorem framingHomotopic_iff_of_isPartner (hχ : ContMDiff (𝓡 3) (𝓡 3) ∞ χ)
    (hi : Function.Injective χ) (ho : (Manifold.Orientation.euclidean 3).Preserves o χ)
    (hF : IsFraming o F) (hF' : IsFraming o F')
    (hb : ∀ v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧ F (χ v) (EuclideanSpace.single 0 1) =
      c • F' (χ v) (EuclideanSpace.single 0 1))
    (h : IsPresentedFraming.IsPartner o F G χ)
    (h' : IsPresentedFraming.IsPartner o F' G' χ) :
    FramingHomotopic o F F' ↔ FramingHomotopic o G G' := by
  have key := framingHomotopic_frameMul_of_isPartner hχ hi ho hF hF' hb h h'
  have hself (A B : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) :
      frameMul A (frameRatio B B) = A := funext fun p => LinearEquiv.ext fun v => by
    rw [frameMul_frameRatio_apply, LinearEquiv.symm_apply_apply]
  refine ⟨fun hFF => ?_, fun hGG => ?_⟩
  · have := framingHomotopic_frameMul_frameRatio h'.1 hF' hFF
    rw [hself] at this
    exact key.symm.trans this
  · have := framingHomotopic_frameMul_frameRatio hF' h'.1 (key.trans hGG)
    rw [hself] at this
    convert this using 1
    exact funext fun p => LinearEquiv.ext fun v => by
      rw [frameMul_frameRatio_apply, frameMul_frameRatio_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.apply_symm_apply]

/-- The framings which two diagrams present as means determine each other up to homotopy: the first
members of the two means are homotopic if and only if the second members are. -/
theorem IsPresentedFraming.framingHomotopic_iff {g g' : ℕ} {H₁ H₂ K₁ K₂ : Set M}
    {α β : Fin g → Circle → M} {α' β' : Fin g' → Circle → M}
    (h : IsPresentedFraming o F G H₁ H₂ α β) (h' : IsPresentedFraming o F' G' K₁ K₂ α' β') :
    FramingHomotopic o F F' ↔ FramingHomotopic o G G' := by
  obtain ⟨hF, -, ⟨_, _, _, _, _, -, hD, -⟩, χ, -, hp, hG⟩ := h
  obtain ⟨hF', -, -, χ', -, hp', hG'⟩ := h'
  have := hD.isHeegaardSplitting.connectedSpace
  obtain ⟨hχ, hi, ho, -, -, hm, -⟩ := hp
  obtain ⟨hχ', hi', ho', -, -, hm', -⟩ := hp'
  -- the two balls correspond under a diffeomorphism isotopic to the identity
  obtain ⟨φ, hφ, hφχ⟩ := exists_isSmoothlyIsotopicRefl_eqOn_ball (ho.isLocalDiffeomorph hχ) hi ho
    (ho'.isLocalDiffeomorph hχ') hi' ho'
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hφ.exists_family
  obtain rfl : Ψ 1 = φ := Diffeomorph.ext h1
  have hφo : o.Preserves o (Ψ 1) :=
    Orientation.preserves_of_diffeomorph_family o Ψ hΨ (Diffeomorph.ext h0) 1
  obtain ⟨F₁, hF₁⟩ := exists_frame_map_diffeomorph (Ψ 1) F
  obtain ⟨G₁, hG₁⟩ := exists_frame_map_diffeomorph (Ψ 1) G
  have hFF := framingHomotopic_of_family hΨ h0 hF hF₁
  have hGG := framingHomotopic_of_family hΨ h0 hG.1 hG₁
  have hP := hG.map_diffeomorph (Ψ 1) hφo hF₁ hG₁ hχ
  have e : EqOn (Ψ 1 ∘ χ) χ' (closedBall 0 1) := hφχ
  have hcast (A : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) {p q : M}
      (h : p = q) (v : EuclideanSpace ℝ (Fin 3)) : (A p v : EuclideanSpace ℝ (Fin 3)) = A q v := by
    rw [h]
  have hd {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 1) (w : EuclideanSpace ℝ (Fin 3)) :=
    mfderiv_eq_of_eqOn_closedBall ((Ψ 1).contMDiff.comp hχ) hχ' e hv w
  have hP' : IsPresentedFraming.IsPartner o F₁ G₁ χ' := by
    refine ⟨hP.1, fun p hp => hP.2.1 p fun hp' => hp ?_, fun v hv c hc he => hP.2.2 v hv c hc ?_⟩
    · exact (image_congr fun v hv => e (ball_subset_closedBall hv)) ▸ hp'
    · refine (hcast G₁ (e (mem_closedBall_zero_iff.2 hv)) _).trans (he.trans ?_)
      exact congrArg (-c • ·) (hd hv _).symm
  have key := framingHomotopic_iff_of_isPartner hχ' hi' ho' hFF.isFraming_right hF'
    (fun v hv => ?_) hP' hG'
  · exact ⟨fun h => hGG.trans (key.1 (hFF.symm.trans h)),
      fun h => hFF.trans (key.2 (hGG.symm.trans h))⟩
  · obtain ⟨c, hc, e₁⟩ := hm v hv
    obtain ⟨c', hc', e₂⟩ := hm' v hv
    refine ⟨c * c'⁻¹, by positivity, ?_⟩
    rw [e₂, smul_smul, inv_mul_cancel_right₀ hc'.ne']
    refine (hcast F₁ (e (mem_closedBall_zero_iff.2 hv)).symm _).trans ((hF₁ _ _).trans ?_)
    rw [e₁, map_smul]
    refine congrArg (c • ·) (Eq.trans ?_ (hd hv _))
    exact (IsPresentedFraming.mfderiv_diffeomorph_comp (Ψ 1)
      (hχ.mdifferentiableAt (by simp)) _).symm

end Kuperberg
