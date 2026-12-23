/-
Framings that are equal near the singular point differ by rotations, up to a pinned path.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotationHomotopy

/-!
# Rotations between loosely presented framings

A framing may be changed without moving the zeros of the combing, as long as the plane of its last
two vectors and the side of it to which the first vector points stay the same. So the process of
Gram and Schmidt, begun with the last vectors, joins a loosely presented framing to one which comes
from another framing by a rotation at every point.

## Main results

* `FurtherProofs.KuperbergFramed.IsSidePinned.frameMul`: changes which keep the plane of the last
  two vectors.
* `FurtherProofs.KuperbergFramed.exists_isPinnedHomotopic_rotation`: the rotations.
-/

open Set Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Quaternion

namespace FurtherProofs.KuperbergFramed

section

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {h : M → ℝ} {g : ℕ} {α β : Fin g → Circle → M}
  {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- The form of a loosely presented framing on both sides of the surface. -/
theorem IsLooselyPresented.exists_isFraming_isSidePinned (hF : IsLooselyPresented o F h α β χ) :
    ∃ δ > 0, IsFraming o F ∧ IsSidePinned h (-1) α χ δ F ∧ IsSidePinned h 1 β χ δ F := by
  obtain ⟨-, -, ⟨δ, hδ, K, -, rfl, -, hK⟩, -⟩ := hF.lower
  obtain ⟨-, -, ⟨δ', hδ', L, -, hL0, -, hL⟩, -⟩ := hF.upper
  exact ⟨min δ δ', lt_min hδ hδ', (hK 0).1, (hK 0).2.anti (min_le_left _ _),
    (hL0 ▸ (hL 0).2).anti (min_le_right _ _)⟩

omit [IsManifold I ∞ M] in
/-- The zeros of the combing are the same for two framings in which the first coordinates of vectors
are proportional. -/
theorem isCombingZero_of_symm_apply_zero {G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ]
    TangentSpace I p} {p : M} {c : ℝ} (hFG : ∀ w, (F p).symm w 0 = c * (G p).symm w 0)
    (hz : IsCombingZero F h p) :
    IsCombingZero G h p ∧ frameGradient G h p 0 = c * frameGradient F h p 0 := by
  have key (i) : frameGradient G h p i =
      c * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 *
        frameGradient F h p 0 := by
    refine (mfderiv_eq_sum_frameGradient F h p _).trans ?_
    rw [Fin.sum_univ_three, hz.1, hz.2, mul_zero, mul_zero, add_zero, add_zero, hFG,
      LinearEquiv.symm_apply_apply]
  exact ⟨⟨by simp [key], by simp [key]⟩, by simp [key]⟩

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {σ δ : ℝ} {g : ℕ} {α β γ : Fin g → Circle → M} {χ : VecThree → M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {T : M → EndThree}

/-- **A change of a framing which keeps the plane of the last two vectors**, and the side of it to
which the first one points, keeps the form of the framing on one side of the surface. -/
theorem IsSidePinned.frameMul (hF : IsSidePinned h σ γ χ δ F) (hdet : ∀ p, 0 < (T p).det)
    (hT : ∀ p, ∃ c : ℝ, 0 < c ∧ ∀ v, T p v 0 = c * v 0) (hχ : ∀ v ∈ startBall σ, T (χ v) = 1) :
    IsSidePinned h σ γ χ δ (frameMul F T) := by
  have key (p) : ∃ c : ℝ, 0 < c ∧
      (∀ w, (F p).symm w 0 = c * (Manifold3.KKT.frameMul F T p).symm w 0) ∧
      ∀ w, (Manifold3.KKT.frameMul F T p).symm w 0 = c⁻¹ * (F p).symm w 0 := by
    obtain ⟨c, hc, h⟩ := hT p
    have h' (w) : (F p).symm w 0 = c * (Manifold3.KKT.frameMul F T p).symm w 0 := by
      have h₀ : (F p).symm w = T p ((Manifold3.KKT.frameMul F T p).symm w) := by
        rw [LinearEquiv.symm_apply_eq, ← frameMul_apply F T (bijective_of_det_pos (hdet p)),
          LinearEquiv.apply_symm_apply]
      rw [h₀, h]
    exact ⟨c, hc, h', fun w => by rw [h', inv_mul_cancel_left₀ hc.ne']⟩
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => ?_, fun v hv => ?_, fun p hp hz hpos => ?_⟩
  · obtain ⟨c, hc, h₁, -⟩ := key (γ j 1)
    obtain ⟨h₂, h₃⟩ := isCombingZero_of_symm_apply_zero h₁ (hF.zero j).1
    refine ⟨h₂, ?_⟩
    rw [h₃, mul_left_comm]
    exact mul_pos hc (hF.zero j).2
  · obtain ⟨c, hc, -, h₁⟩ := key (γ j (Circle.exp τ))
    obtain ⟨c', hc', -, h₁'⟩ := key (γ j (Circle.exp (-τ)))
    rw [frameVelocity, frameVelocity, h₁, h₁']
    exact ⟨mul_pos (inv_pos.2 hc) (hF.leaves j τ hτ).1,
      mul_neg_of_pos_of_neg (inv_pos.2 hc') (hF.leaves j τ hτ).2⟩
  · rw [frameMul_eq_self (hχ v hv)]
    exact hF.model v hv
  · rw [frameMul_eq_self (hχ v hv)]
    exact hF.vertical v hv
  · obtain ⟨c, hc, -, h₁⟩ := key p
    obtain ⟨h₂, h₃⟩ := isCombingZero_of_symm_apply_zero h₁ hz
    refine hF.mem p hp h₂ ?_
    rw [h₃, mul_left_comm]
    exact mul_pos (inv_pos.2 hc) hpos

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Two framings which are equal near the singular point**: one of them is joined, along framings
which keep their form on both sides of the surface, to the other one turned by rotations. -/
theorem exists_isPinnedHomotopic_rotation (hF : IsFraming o F) (hG : IsLooselyPresented o G h α β χ)
    (hGF : ∀ p ∈ startSet χ, G p = F p) :
    ∃ R : M → EndThree, Continuous R ∧ (∀ p, ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R p = rotor q) ∧
      (∀ p ∈ startSet χ, R p = 1) ∧
      IsPinnedHomotopic o h α β χ G (Manifold3.KKT.frameMul F R) := by
  obtain ⟨δ, hδ, hGf, hl, hu⟩ := hG.exists_isFraming_isSidePinned
  have hA := continuous_frameRatio_of_isFraming hF hGf
  have hdet (p) : 0 < (frameRatio F G p).det := det_frameRatio_pos (hF.2 p) (hGf.2 p)
  obtain ⟨T, hT, hTdet, hTi, -, hT0, hT1⟩ := exists_gramSchmidt_path
    ((EuclideanSpace.basisFun (Fin 3) ℝ).reindex (Equiv.swap 0 2)) hA hdet
  have hA1 (p) (hp : p ∈ startSet χ) : frameRatio F G p = 1 := by
    ext1 v
    rw [frameRatio_apply, hGF p hp, LinearEquiv.symm_apply_apply]
    rfl
  have hχ (t) (p) (hp : p ∈ startSet χ) : T (t, p) = 1 := hT1 _ (.inr fun u v => by simp [hA1 p hp])
  have hT2 (t) (p) : ∃ c : ℝ, 0 < c ∧ ∀ v, T (t, p) v 0 = c * v 0 := by
    obtain ⟨c, hc, h⟩ := hT0 (t, p)
    exact ⟨c, hc, fun v => by simpa [EuclideanSpace.inner_single_left] using h v⟩
  have hR (p) : ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ frameRatio F G p * T (1, p) = rotor q := by
    refine exists_rotor_of_inner ?_ fun u v => by simpa using hTi (1, p) u v
    have h : (frameRatio F G p * T (1, p)).det = (frameRatio F G p).det * (T (1, p)).det :=
      LinearMap.det_comp _ _
    exact h ▸ mul_pos (hdet p) (hTdet _)
  have hTt (t) : Continuous fun p => T (t, p) := hT.comp (Continuous.prodMk_right t)
  refine ⟨fun p => frameRatio F G p * T (1, p), hA.mul (hTt 1), hR,
    fun p hp => by simp [hA1 p hp, hχ 1 p hp], δ, hδ,
    fun t => Manifold3.KKT.frameMul G fun p => T (t, p), continuous_frameMul_family hGf hT
      fun t p => hTdet _, ?_, ?_, fun t => ⟨isFraming_frameMul hGf (hTt t) fun p => hTdet _,
        hl.frameMul (fun p => hTdet _) (hT2 t) fun v hv => hχ t _ ⟨v, .inr hv, rfl⟩,
        hu.frameMul (fun p => hTdet _) (hT2 t) fun v hv => hχ t _ ⟨v, .inl hv, rfl⟩⟩⟩
  · exact funext fun p => frameMul_eq_self (hT1 (0, p) (.inl rfl))
  · rw [← frameMul_frameMul bijective_frameRatio fun p => bijective_of_det_pos (hTdet _),
      frameMul_frameRatio]

end FurtherProofs.KuperbergFramed
