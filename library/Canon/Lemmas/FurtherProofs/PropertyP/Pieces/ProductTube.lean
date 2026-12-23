/-
The frame of a four-manifold near an end which is a half cylinder over a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Ends with the coordinates of a cylinder

An end of a framed four-manifold which is a half cylinder over a closed framed three-manifold `N` as
a manifold becomes a product end in the sense of `FurtherProofs.PropertyP.IsProductEnd` when the
frame is changed far out.  The manifold `N` need not be connected, so this applies to all ends at
once.

## Main definitions

* `FurtherProofs.PropertyP.IsProductTube I J G Φ`: coordinates on an end.

## Main results

* `FurtherProofs.PropertyP.IsProductTube.exists_isProductEnd`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Manifold.ClosedBall
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  (G : Type*) [Group G] [MulAction G N] [MulAction G M]

/-- The map `Φ` gives coordinates on an end of the manifold `M` which is a half cylinder over the
manifold `N`, on which the group acts by its action on the slices. -/
structure IsProductTube (Φ : ℝ × N → M) : Prop extends IsCylinderMap I J G (Ioi 0) Φ where
  isClosed_image (a : ℝ) : 0 < a → IsClosed (Φ '' {p | a ≤ p.1})

variable {I J G} {Φ : ℝ × N → M} [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M]
  [IsManifold J ∞ N] [BoundarylessManifold J N]
  {e : Fin 4 → (x : M) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {q' : G → ℍ[ℝ]}

/-- **A product end.**  If the coordinates are positively oriented, the frame may be changed far out
so that the end becomes a product end. -/
theorem IsProductTube.exists_isProductEnd (h : IsProductTube I J G Φ) [Nonempty N]
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht' : IsTwist f q')
    (hpos : ∀ p : ℝ × N, 0 < p.1 → 0 < (Matrix.of fun i k =>
      he.coeff k (Φ p) (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p (cylinderFrame f i p))).det)
    {τ : M → ℝ} (hτ : ∀ p : ℝ × N, 0 < p.1 → τ (Φ p) = p.1)
    (hτ' : ∀ x, 0 < τ x → x ∈ Φ '' {p | 0 < p.1}) :
    ∃ e' : Fin 4 → (x : M) → TangentSpace I x, IsLocalFrameOn I E ∞ e' univ ∧ IsTwist e' q ∧
      (∀ x, frameVectors he e' x ∈ PositiveFrames 4) ∧
      (∀ x, x ∉ Φ '' {p | 1 ≤ p.1} → ∀ i, e' i x = e i x) ∧
      ∃ (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M),
        IsProductEnd G f e' (fun x => τ x - 2) R j ∧ ∀ p, j p = Φ (p.1 + 2, p.2) := by
  obtain ⟨e', R, he', ht1, hpos', heq, hR, hR', hturn⟩ := h.exists_frame isOpen_Ioi
    (convex_Ioi 0) he ht hf ht' hpos (C := Ici 1) (Ici_subset_Ioi.2 one_pos)
    (h.isClosed_image 1 one_pos) (l := fun t => Real.smoothTransition (t - 1))
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
    (fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (fun t _ ht => Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (not_le.1 ht).le))
    (c := 1) (mem_Ioi.2 one_pos)
  have h1 : ∀ {t : ℝ}, 0 < t → 0 < t + 2 := fun ht => add_pos ht two_pos
  have h2 := (h.comp_add isOpen_Ioi 2).mono (S' := Ioi 0) fun t ht => h1 ht
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := h2.exists_chart isOpen_Ioi
  refine ⟨e', he', ht1, hpos', heq, R, j, ⟨hj1, ?_, hj4, hj5, hR, hR', fun p i hp => ?_,
    fun p hp => ?_, fun g t y ht0 => ?_⟩, hj3⟩
  · rw [hj2]
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      show 0 < τ (Φ (p.1 + 2, p.2)) - 2
      rw [hτ _ (h1 hp), add_sub_cancel_right]
      exact hp
    · have hx' : 2 < τ x := sub_pos.1 hx
      obtain ⟨p, hp, rfl⟩ := hτ' x (two_pos.trans hx')
      rw [hτ p hp] at hx'
      exact ⟨(p.1 - 2, p.2), sub_pos.2 hx', by simp⟩
  · rw [hj3, ← hturn (p.1 + 2, p.2) (h1 hp) (Real.smoothTransition.one_of_one_le (by linarith)) i,
      show ⇑j = fun p => Φ (p.1 + 2, p.2) from funext hj3,
      (h.hasMFDerivAt_comp_add isOpen_Ioi 2 (h1 hp)).mfderiv]
    exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (p.1 + 2, p.2)) (Fin.cases rfl (fun _ => rfl) i)
  · rw [hj3, hτ _ (h1 hp), add_sub_cancel_right]
  · rw [hj3, hj3]
    exact h.smul g _ _ (h1 ht0)

end FurtherProofs.PropertyP
