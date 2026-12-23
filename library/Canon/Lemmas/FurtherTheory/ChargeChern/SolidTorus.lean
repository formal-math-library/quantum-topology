/-
Vector fields replaced inside a solid torus of a manifold with boundary.
-/
import Canon.EulerStructure.ChargeChernClass
import Canon.Lemmas.EulerStructure.LocalCoordinates

/-!
# Fields on a solid torus

A solid torus about a knot in the interior of a manifold is given by its coordinates.  A vector
field is replaced on it by a moving family of fields, written in the coordinates, as soon as the
two agree on the boundary torus.

## Main results

* `FurtherTheory.IsEulerChernClass.IsSolidTorus.exists_replace`: a field replaced in the torus.
* `FurtherTheory.IsEulerChernClass.IsSolidTorus.exists_homologous`: a homologous field with given
  coordinates in the torus.
-/

open scoped Manifold ContDiff Topology
open Set Metric SmoothEulerStructure

noncomputable section

namespace FurtherTheory.IsEulerChernClass.IsSolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {V : ℝ × ℂ → M}
  {G : ∀ x : M, TangentSpace I x}

/-- The coordinates are smooth. -/
theorem contMDiff (hV : IsSolidTorus I V) : ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ V :=
  hV.1.contMDiff

/-- The coordinates are continuous. -/
theorem continuous (hV : IsSolidTorus I V) : Continuous V :=
  hV.contMDiff.continuous

/-- The coordinates have the period `2π` along the knot. -/
theorem apply_add (hV : IsSolidTorus I V) (t : ℝ) (w : ℂ) : V (t + 2 * Real.pi, w) = V (t, w) :=
  (hV.2 _ _).2 ⟨rfl, 1, by simp⟩

/-- The solid torus lies in the interior. -/
theorem notMem_boundary (hV : IsSolidTorus I V) (p : ℝ × ℂ) : V p ∉ I.boundary M :=
  notMem_boundary_of_isLocalDiffeomorph hV.1 p

/-- The differential of the coordinates is injective. -/
theorem mfderiv_injective (hV : IsSolidTorus I V) (p : ℝ × ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p) :=
  (isInvertible_mfderiv_of_isLocalDiffeomorph hV.1 p).injective

/-- The differential has the period `2π` along the knot. -/
theorem mfderiv_apply_eq (hV : IsSolidTorus I V) {p q : ℝ × ℂ} (h : V p = V q) (a : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p a : E) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) I V q a := by
  obtain ⟨h2, k, hk⟩ := (hV.2 p q).1 h
  obtain rfl : p = q + (k * (2 * Real.pi), 0) := Prod.ext (by simp; linarith) (by simp [h2])
  have hτ : V ∘ (fun r : ℝ × ℂ => r + ((k * (2 * Real.pi) : ℝ), 0)) = V := funext fun r =>
    (hV.2 _ _).2 ⟨by simp, k, by simp⟩
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
      (fun r : ℝ × ℂ => r + ((k * (2 * Real.pi) : ℝ), 0)) q
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) :=
    ((hasFDerivAt_id q).add_const _).hasMFDerivAt
  have h1 := ((hV.contMDiff (q + ((k * (2 * Real.pi) : ℝ), 0))).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp q hd
  rw [hτ] at h1
  rw [h1.mfderiv]
  rfl

/-- The solid torus is the image of a compact set. -/
theorem mem_image (hV : IsSolidTorus I V) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    V p ∈ V '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1) := by
  have h2 := Real.two_pi_pos
  refine ⟨(p.1 - ⌊p.1 / (2 * Real.pi)⌋ * (2 * Real.pi), p.2), ⟨⟨?_, ?_⟩,
    mem_closedBall_zero_iff.2 hp⟩, (hV.2 _ _).2 ⟨rfl, -⌊p.1 / (2 * Real.pi)⌋, by push_cast; ring⟩⟩
  · have := Int.floor_le (p.1 / (2 * Real.pi))
    rw [le_div_iff₀ h2] at this
    simpa using this
  · have := Int.lt_floor_add_one (p.1 / (2 * Real.pi))
    rw [div_lt_iff₀ h2] at this
    simp only
    linarith

/-- The vectors with periodic coordinates are the same at all coordinates of a point. -/
theorem mfderiv_apply_eq_of_periodic (hV : IsSolidTorus I V) {g : ℝ × ℂ → ℝ × ℂ}
    (hper : ∀ t w, g (t + 2 * Real.pi, w) = g (t, w)) {p q : ℝ × ℂ} (h : V p = V q) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g p) : E) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V q (g q) := by
  obtain ⟨h2, k, hk⟩ := (hV.2 p q).1 h
  have h3 : g p = g q := by
    rw [show p = (q.1 + k * (2 * Real.pi), q.2) from Prod.ext (by simp; linarith) h2]
    exact Function.Periodic.int_mul (f := fun t => g (t, q.2)) (fun t => hper t q.2) k q.1
  rw [h3]
  exact hV.mfderiv_apply_eq h _

variable [T2Space M]

/-- The solid torus is closed. -/
theorem isClosed_image (hV : IsSolidTorus I V) : IsClosed (V '' {p | ‖p.2‖ ≤ 1}) := by
  rw [show V '' {p | ‖p.2‖ ≤ 1} = V '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1) from
    subset_antisymm (image_subset_iff.2 fun p hp => hV.mem_image hp)
      (image_mono fun p hp => mem_closedBall_zero_iff.1 hp.2)]
  exact ((isCompact_Icc.prod (isCompact_closedBall 0 1)).image hV.continuous).isClosed

variable [IsManifold I ∞ M]

/-- **A field replaced inside a solid torus.**  A moving family `g` of coordinates which on the
boundary torus is the given field gives a moving field. -/
theorem exists_replace (hV : IsSolidTorus I V)
    (hG : Continuous fun x => (⟨x, G x⟩ : TangentBundle I M)) {g : ℝ × ℝ × ℂ → ℝ × ℂ}
    (hg : Continuous g) (hper : ∀ s t w, g (s, t + 2 * Real.pi, w) = g (s, t, w))
    (hedge : ∀ s p, ‖p.2‖ = 1 → mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (s, p)) = G (V p)) :
    ∃ F : ℝ → ∀ x : M, TangentSpace I x,
      Continuous (fun q : ℝ × M => (⟨q.2, F q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ s p, ‖p.2‖ ≤ 1 → F s (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (s, p))) ∧
      ∀ s x, (∀ p, ‖p.2‖ ≤ 1 → V p ≠ x) → F s x = G x :=
  exists_replace_of_isLocalDiffeomorph hV.1 (fun p q h => congrArg norm ((hV.2 p q).1 h).1)
    hV.isClosed_image hG hg
    (fun s _ _ h => hV.mfderiv_apply_eq_of_periodic (g := fun p => g (s, p)) (hper s) h) hedge

/-- A relative vector field is homologous to the field with the last coordinates of a moving family
on a solid torus, when the family starts at the field and is fixed on the boundary torus. -/
theorem exists_homologous (hV : IsSolidTorus I V) (hG : IsRelativeVectorField I G)
    {g : ℝ × ℝ × ℂ → ℝ × ℂ} (hg : Continuous g)
    (hper : ∀ s t w, g (s, t + 2 * Real.pi, w) = g (s, t, w))
    (hedge : ∀ s p, ‖p.2‖ = 1 → mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (s, p)) = G (V p))
    (hzero : ∀ p, ‖p.2‖ ≤ 1 → mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (0, p)) = G (V p))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, ‖p.2‖ ≤ 1 → g (s, p) ≠ 0) :
    ∃ G' : ∀ x : M, TangentSpace I x, IsRelativeVectorField I G' ∧ Homologous I G G' ∧
      (∀ p, ‖p.2‖ ≤ 1 → G' (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (1, p))) ∧
      ∀ x, (∀ p, ‖p.2‖ ≤ 1 → V p ≠ x) → G' x = G x :=
  exists_homologous_of_isLocalDiffeomorph hV.1 (fun p q h => congrArg norm ((hV.2 p q).1 h).1)
    hV.isClosed_image hG hg
    (fun s _ _ h => hV.mfderiv_apply_eq_of_periodic (g := fun p => g (s, p)) (hper s) h) hedge
    hzero hne

end FurtherTheory.IsEulerChernClass.IsSolidTorus
