/-
The trace of a tube with its corner straightened is the 0-trace with a smooth corner.
-/
import Canon.Lemmas.Kirby.DualHandles.CollarTrace
import Canon.Lemmas.Kirby.SmoothTwoHandlebody.Model
import Canon.Lemmas.Kirby.TraceHomeomorph
import Canon.Lemmas.Kirby.ZeroTrace.ThinAttach

/-!
# The straightened corner is smooth

The ball with handles attached along a tube, the corners straightened in collar coordinates, is also
the ball with thinner handles, attached along a thinner tube with smoothly rounded corners.

## Main results

* `Kirby.exists_isSmoothTwoHandlebodyData_roundedGluing`: this holds for the handles of any link.
* `Kirby.isSmoothZeroTrace_roundedGluing`: for a knot and framing zero it is the 0-trace.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

open HandleRounding DualHandles

variable {n : ℕ} [NeZero n] {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube K)

variable {T} in
/-- The ball meets a thin handle only in its attaching region. -/
theorem norm_eq_one_of_radialBall_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall 0 1)
    {i : Fin n} {q : ℂ × ℂ} (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (h : radialBall T p = thinHandle T i (handlePoint q)) : ‖q.1‖ = 1 := by
  have hx := handlePoint_mem_nearPiece hq
  have hx1 : ‖zPart (handlePoint q)‖ < 1 := lt_trans hx.2 (by norm_num)
  refine (handlePoint_mem_ring_iff (mem_closedBall_zero_iff.1 hq.1)
    (mem_closedBall_zero_iff.1 hq.2)).1 ?_
  obtain ⟨-, h1⟩ := mem_ballSide_of_radialBall_eq T hp h
  rw [val_toRegion_thinCoord hx, norm_thinCoord_fst, norm_thinCoord_snd hx1, ← mul_assoc,
    show (2 / 3 * (3 / 2) : ℝ) = 1 by norm_num, one_mul, ← le_sub_iff_add_le,
    div_le_iff₀' (one_sub_norm_zPart_sq_pos hx1)] at h1
  rcases h1 with h1 | h1
  · exact (mem_ring_iff_of_half_le (by linarith)).2 (mem_closedBall_zero_iff.1 hx.1)
  · exact h1

/-- The ball and the thin handles cover the rounded trace. -/
theorem exists_radialBall_or_thinHandle (z : (roundedGluing T).Space) :
    (∃ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, radialBall T p = z) ∨
      ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        thinHandle T i (handlePoint q) = z := by
  obtain ⟨⟨i, q⟩ | p, rfl⟩ := (roundedGluing T).surjective_proj z
  · by_cases h : (q : ℂ × ℂ) ∈ ballSide
    · exact Or.inl (exists_radialBall_eq T i h)
    · have h' := not_or.1 fun h' => h ⟨q.2, h'⟩
      exact Or.inr ⟨i, (exists_thinHandle_handlePoint_iff T i).2
        ⟨(not_le.1 h'.1).le, by linarith [not_le.1 h'.2]⟩⟩
  · refine Or.inl ⟨p, p.2.1, (radialBall_eq_inr T p.2).trans ?_⟩
    exact congrArg _ (Subtype.ext (val_toBallRegion T p.2))

/-- **The ball with handles, their corners straightened in collar coordinates, is the ball with
smoothly rounded handles** along a tube with the same framings. -/
theorem exists_isSmoothTwoHandlebodyData_roundedGluing
    {o : Manifold.Orientation (𝓡∂ 4) (roundedGluing T).Space}
    (ho : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt o (roundedBall T) p) :
    ∃ φ : Trace (attachingMap (thinTube T)) ≃ₜ (roundedGluing T).Space,
      IsSmoothTwoHandlebodyData o (thinTube T) φ (radialBall T) (thinHandle T) := by
  have := t2Space_roundedGluing T
  have hglue : ∀ i (a : Circle) (b : closedBall (0 : ℂ) 1),
      radialBall T (attachingMap (thinTube T) i (a, b)) = thinHandle T i (handlePoint (a, b)) :=
    fun i a b => by
      have hb := mem_closedBall_zero_iff.1 b.2
      rw [attachingMap, radialBall_thinTube T i _ hb, Circle.exp_arg,
        handlePoint_eq_lowPoint a.norm_coe hb]
  obtain ⟨φ, hφ, hφ'⟩ := Trace.exists_homeomorph (attachingMap (thinTube T)) (g := radialBall T)
    (η := fun i q => thinHandle T i (handlePoint q))
    (fun p hp => (isLocalDiffeomorphWithinAt_radialBall T hp).1.continuousWithinAt)
    (fun i q hq => (isLocalDiffeomorphWithinAt_thinHandle T i
      (handlePoint_mem_nearPiece hq)).1.continuousWithinAt.comp (continuousOn_handlePoint q hq)
        fun q' hq' => (handlePoint_mem_nearPiece hq').1)
    hglue (injOn_radialBall T)
    (fun i j q hq q' hq' h =>
      let ⟨h1, h2⟩ := thinHandle_inj T (handlePoint_mem_nearPiece hq)
        (handlePoint_mem_nearPiece hq') h
      ⟨h1, injOn_handlePoint hq hq' h2⟩)
    (fun p hp i q hq => norm_eq_one_of_radialBall_eq hp hq) (exists_radialBall_or_thinHandle T)
  exact ⟨φ, isSmoothTwoHandlebodyData_iff.2 ⟨hφ, hφ',
    fun p hp => isLocalDiffeomorphWithinAt_radialBall T hp,
    fun i q hq => (eventually_mem_nearPiece (handlePoint_mem_nearPiece hq)).mono fun p hp =>
      ⟨isLocalDiffeomorphWithinAt_thinHandle T i hp, map_thinHandle T i hp⟩,
    preservesAt_radialBall T ho⟩⟩

/-- **The trace of a tube of framing zero with its corner straightened is the 0-trace.** -/
theorem isSmoothZeroTrace_roundedGluing
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = 0)
    {o : Manifold.Orientation (𝓡∂ 4) (roundedGluing T).Space}
    (ho : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt o (roundedBall T) p) :
    IsSmoothZeroTrace K (roundedGluing T).Space o :=
  let ⟨φ, h⟩ := exists_isSmoothTwoHandlebodyData_roundedGluing T ho
  ⟨inferInstance, thinTube T, (sphereLinkingNumber_corePair_thinTube T 0).trans hT, φ,
    radialBall T, thinHandle T 0, isSmoothTwoHandlebodyData_fin_one.1 h⟩

end Kirby

end
