/-
Recognising the trace of surgery from maps of the ball and of the handles.
-/
import Canon.Lemmas.Kirby.TraceBoundary

/-!
# Recognising the trace of surgery

A Hausdorff space is the trace of given attaching maps as soon as the ball and the handles map
onto it continuously and these maps identify what the trace does.

## Main results

* `Kirby.Trace.exists_homeomorph`: maps of the ball and of the handles that agree exactly on the
  attaching regions and together cover a Hausdorff space identify it with the trace.
-/

open Metric Set

namespace Kirby.Trace

/-- **Recognising the trace.** Let `g` be a continuous map of the closed ball and `η i` continuous
maps of the handles into a Hausdorff space, which agree along the attaching maps `t i` and together
cover the space.  If `g` is injective, the `η i` are jointly injective, and a point of a handle is
identified with one of the ball only in the attaching region, then `g` and the `η i` are the maps of
the ball and of the handles after a homeomorphism of the trace. -/
theorem exists_homeomorph {m : ℕ}
    (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {W : Type*} [TopologicalSpace W] [T2Space W] {g : EuclideanSpace ℝ (Fin 4) → W}
    {η : Fin m → ℂ × ℂ → W} (hg : ContinuousOn g (closedBall 0 1))
    (hη : ∀ i, ContinuousOn (η i) (closedBall 0 1 ×ˢ closedBall 0 1))
    (hglue : ∀ i (a : Circle) (b : closedBall (0 : ℂ) 1), g (t i (a, b)) = η i (a, b))
    (hgi : InjOn g (closedBall 0 1))
    (hηi : ∀ i j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      ∀ q' ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q = η j q' → i = j ∧ q = q')
    (hmix : ∀ p ∈ closedBall 0 1, ∀ i, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      g p = η i q → ‖q.1‖ = 1)
    (hsurj : ∀ z, (∃ p ∈ closedBall 0 1, g p = z) ∨
      ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q = z) :
    ∃ φ : Trace t ≃ₜ W, (∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, g p = φ (ball t p)) ∧
      ∀ i (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1), η i (q.1, q.2) = φ (handle t i q) := by
  have hmem : ∀ q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1,
      ((q.1 : ℂ), (q.2 : ℂ)) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun q =>
    ⟨q.1.2, q.2.2⟩
  let f : Trace t → W := Quot.lift
    (Sum.elim (fun p => g p) fun q => η q.1 ((q.2.1 : ℂ), (q.2.2 : ℂ))) fun x y hxy => by
      obtain ⟨i, a, b, rfl, rfl⟩ := hxy
      exact hglue i a b
  have hfc : Continuous f := by
    refine (isQuotientMap_mk t).continuous_iff.2 (Continuous.sumElim
      (hg.comp_continuous continuous_subtype_val fun p => p.2) ?_)
    exact continuous_prod_of_discrete_left.2 fun i => (hη i).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) hmem
  have hbh : ∀ p i q, f (ball t p) = f (handle t i q) → ball t p = handle t i q := fun p i q e => by
    have h1 := hmix p p.2 i _ (hmem q) e
    refine (ball_eq_handle_iff_exists t).2 ⟨h1, hgi p.2 (sphere_subset_closedBall (t i _).2) ?_⟩
    exact e.trans (hglue i ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩ q.2).symm
  have hfi : Function.Injective f := by
    intro x y e
    rcases exists_ball_or_handle t x with ⟨p, rfl⟩ | ⟨i, q, rfl⟩ <;>
      rcases exists_ball_or_handle t y with ⟨p', rfl⟩ | ⟨j, q', rfl⟩
    · exact congrArg _ (Subtype.ext (hgi p.2 p'.2 e))
    · exact hbh p j q' e
    · exact (hbh p' i q e.symm).symm
    · obtain ⟨rfl, e'⟩ := hηi i j _ (hmem q) _ (hmem q') e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
      exact congrArg _ (Prod.ext (Subtype.ext e1) (Subtype.ext e2))
  have hfs : Function.Surjective f := fun z => by
    rcases hsurj z with ⟨p, hp, e⟩ | ⟨i, q, hq, e⟩
    · exact ⟨ball t ⟨p, hp⟩, e⟩
    · exact ⟨handle t i (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), e⟩
  have : CompactSpace (Trace t) := ⟨by
    rw [← (surjective_mk t).range_eq]
    exact isCompact_range (continuous_mk t)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hfc,
    fun p => rfl, fun i q => rfl⟩

end Kirby.Trace
