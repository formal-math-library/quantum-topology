/-
Paths of framings changed by a family of matrices.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFanSide

/-!
# Changes of a framing along a path

A framing is changed by a path of matrices at every point. This gives a path of framings which keep
their form at the points where the first vector is normal to a surface, if nothing happens near
these points and no new ones appear, or if the matrices consist of two blocks: the first vector is
stretched, and the other two are changed in the plane which they span.

## Main results

* `isSideHomotopic_of_mem`: a path which rests near the normal points.
* `isSideHomotopic_of_block`: a path of block matrices.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {σ δ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : VecThree → M}

/-- The first coordinate of an image under a matrix of two blocks. -/
theorem apply_zero_of_block {k : EndThree} {c : ℝ}
    (h0 : k (EuclideanSpace.single 0 1) = c • EuclideanSpace.single 0 1)
    (hi : ∀ i : Fin 3, i ≠ 0 → k (EuclideanSpace.single i 1) 0 = 0) (v : VecThree) :
    k v 0 = c * v 0 := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  rw [hv]
  simp only [map_add, map_smul, h0]
  simp [hi 1, hi 2, mul_comm]

/-- The first vector of a framing is normal to the surface if the plane of the other two is tangent
to it. -/
theorem isCombingZero_iff_forall {p : M} : IsCombingZero F h p ↔
    ∀ v : VecThree, v 0 = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p (F p v) = 0 := by
  refine ⟨fun hz v hv => ?_, fun hz => ⟨hz _ (by simp), hz _ (by simp)⟩⟩
  have h1 : ∑ i, (F p).symm (F p v) i * frameGradient F h p i = 0 := by
    simp [Fin.sum_univ_three, hv, hz.1, hz.2]
  exact (mfderiv_eq_sum_frameGradient F h p _).trans h1

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **A framing may be changed along a path** which rests near the points at which its first vector
is normal to the surface on the given side, if no other such points appear on the way. -/
theorem isSideHomotopic_of_mem (hF : IsFraming o F) (hδ : 0 < δ)
    (hp : IsSidePinned h σ γ χ δ F) (hγ : ∀ j, Continuous (γ j))
    {k : unitInterval → M → EndThree} (hk : Continuous fun q : unitInterval × M => k q.1 q.2)
    (hk0 : ∀ p, k 0 p = 1) (hdet : ∀ t p, 0 < (k t p).det)
    (hfix : ∀ᶠ p in 𝓝ˢ (sideZeros γ χ σ), ∀ t, k t p = 1)
    (hmem : ∀ t p, h p = 0 → IsCombingZero (frameMul F (k t)) h p →
      0 < σ * frameGradient (frameMul F (k t)) h p 0 → p ∈ sideZeros γ χ σ) :
    IsSideHomotopic o h σ γ χ F (frameMul F (k 1)) := by
  obtain ⟨U, hU, hZU, hfixU⟩ := eventually_nhdsSet_iff_exists.1 hfix
  obtain ⟨δ', hδ', hγU⟩ := exists_pos_forall_mem_of_sideZeros hU hZU hγ
  have hmap : ∀ t, ∀ p ∈ U, frameMul F (k t) p = F p := fun t p hp =>
    frameMul_eq_self (hfixU p hp t)
  exact ⟨min δ δ', lt_min hδ hδ', fun t => frameMul F (k t), continuous_frameMul_family hF hk hdet,
    funext fun p => frameMul_eq_self (hk0 p), rfl, fun t => ⟨isFraming_frameMul hF
      (hk.comp (Continuous.prodMk_right t)) (hdet t), hp.congr hδ'
        (fun j τ hτ => ⟨rfl, hmap t _ (hγU j τ hτ)⟩)
        (fun v hv => hmap t _ (hZU (.inr (mem_image_of_mem χ hv)))) (hmem t)⟩⟩

/-- **A framing may be changed in blocks** away from the ball in which the fan starts: its first
vector is stretched, and the other two are changed in the plane which they span. -/
theorem isSideHomotopic_of_block (hF : IsFraming o F) (hδ : 0 < δ)
    (hp : IsSidePinned h σ γ χ δ F)
    {k : unitInterval → M → EndThree} (hk : Continuous fun q : unitInterval × M => k q.1 q.2)
    (hk0 : ∀ p, k 0 p = 1) (hdet : ∀ t p, 0 < (k t p).det)
    (hblock : ∀ t p, (∃ c : ℝ, 0 < c ∧
      k t p (EuclideanSpace.single 0 1) = c • EuclideanSpace.single 0 1) ∧
      ∀ i : Fin 3, i ≠ 0 → k t p (EuclideanSpace.single i 1) 0 = 0)
    (hfix : ∀ v ∈ startBall σ, ∀ t, k t (χ v) = 1) :
    IsSideHomotopic o h σ γ χ F (frameMul F (k 1)) := by
  refine ⟨δ, hδ, fun t => frameMul F (k t), continuous_frameMul_family hF hk hdet,
    funext fun p => frameMul_eq_self (hk0 p), rfl, fun t => ⟨isFraming_frameMul hF
      (hk.comp (Continuous.prodMk_right t)) (hdet t), ?_⟩⟩
  have hb : ∀ p, Function.Bijective (k t p) := fun p => bijective_of_det_pos (hdet t p)
  have hG : ∀ p v, frameMul F (k t) p v = F p (k t p v) := fun p => frameMul_apply F (k t) (hb p)
  choose c hc h0 using fun p => (hblock t p).1
  have hk' : ∀ p v, k t p v 0 = c p * v 0 := fun p =>
    apply_zero_of_block (h0 p) (hblock t p).2
  have hball : ∀ v ∈ startBall σ, frameMul F (k t) (χ v) = F (χ v) := fun v hv =>
    frameMul_eq_self (hfix v hv t)
  have hgrad : ∀ p, frameGradient (frameMul F (k t)) h p 0 = c p * frameGradient F h p 0 :=
    fun p => by
      rw [frameGradient, hG, h0, map_smul, map_smul]
      rfl
  have hzero : ∀ p, IsCombingZero (frameMul F (k t)) h p ↔ IsCombingZero F h p := fun p => by
    rw [isCombingZero_iff_forall, isCombingZero_iff_forall]
    refine ⟨fun hz v hv => ?_, fun hz v hv => ?_⟩
    · obtain ⟨w, rfl⟩ := (hb p).2 v
      rw [← hG]
      exact hz w ((mul_eq_zero.1 ((hk' p w).symm.trans hv)).resolve_left (hc p).ne')
    · rw [hG]
      exact hz _ (by rw [hk', hv, mul_zero])
  have hsymm : ∀ p w, (F p).symm w 0 = c p * (frameMul F (k t) p).symm w 0 := fun p w => by
    rw [← hk', ← LinearEquiv.symm_apply_apply (F p) (k t p _), ← hG, LinearEquiv.apply_symm_apply]
  change IsSidePinned h σ γ χ δ (frameMul F (k t))
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => hball v hv ▸ hp.model v hv,
    fun v hv => hball v hv ▸ hp.vertical v hv, fun p hp0 hz hpos => ?_⟩
  · rw [hzero, hgrad, mul_left_comm, mul_pos_iff_of_pos_left (hc _)]
    exact hp.zero j
  · have h1 := hp.leaves j τ hτ
    simp only [frameVelocity, hsymm] at h1
    exact ⟨pos_of_mul_pos_right h1.1 (hc _).le, neg_of_mul_neg_right h1.2 (hc _).le⟩
  · rw [hgrad, mul_left_comm, mul_pos_iff_of_pos_left (hc _)] at hpos
    exact hp.mem p hp0 ((hzero p).1 hz) hpos

end FurtherProofs.KuperbergFramed
