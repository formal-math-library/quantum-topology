/-
Mixed Bing–Whitehead sequences as defining sequences.
-/
import Canon.Lemmas.Links3.BingWhitehead.EllipticModel
import Canon.Lemmas.Links3.BingWhitehead.Sequence

/-!
# Mixed Bing–Whitehead sequences are defining sequences

The ramified doubles of `TopologicalFour` and those of `Published3.BingWhitehead` are the same pairs
of sets up to homeomorphism.  So the mixed Bing–Whitehead sequences of `TopologicalFour` in a
Hausdorff space are the defining sequences that begin with a solid torus.
-/

open Set Metric Topology

namespace Published3.BingWhitehead

variable {X : Type*} [TopologicalSpace X]

/-- The mixed Bing–Whitehead sequences of `TopologicalFour` are the defining sequences that begin
with a solid torus.  There the word lists the Whitehead stages and here the Bing stages. -/
theorem isMixedBingWhitehead_iff [T2Space X] {k : ℕ → Bool} {M : ℕ → Set X} :
    TopologicalFour.IsMixedBingWhitehead (fun n => !k n) M ↔ IsDefiningSequence k M ∧
      ∃ f : Circle × closedBall (0 : ℂ) 1 → X, IsEmbedding f ∧ range f = M 0 := by
  have h1 {e : Circle × closedBall (0 : ℂ) 1 → X} (he : IsEmbedding e) {N : Set X}
      {D : Set (Circle × closedBall (0 : ℂ) 1)} : range e ∩ N = e '' D ↔ e ⁻¹' N = D := by
    rw [← image_preimage_eq_range_inter, he.injective.image_injective.eq_iff]
  have step (b : Bool) (C N : Set X) :
      (if !b then TopologicalFour.IsWhiteheadDouble C (C ∩ N)
        else TopologicalFour.IsBingDouble C (C ∩ N)) ↔
      ∃ e : Circle × closedBall (0 : ℂ) 1 → X, IsClosedEmbedding e ∧ range e = C ∧
        IsStandardDouble b (e ⁻¹' N) := by
    cases b
    · simp only [Bool.not_false, if_true, isWhiteheadDouble_iff]
      constructor
      · rintro ⟨n, σ, e, hn, he, rfl, h⟩
        exact ⟨e, he.continuous.isClosedEmbedding he.injective, rfl, n, σ, hn, (h1 he).1 h⟩
      · rintro ⟨e, he, rfl, n, σ, hn, h⟩
        exact ⟨n, σ, e, hn, he.isEmbedding, rfl, (h1 he.isEmbedding).2 h⟩
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, isBingDouble_iff]
      constructor
      · rintro ⟨n, e, hn, he, rfl, h⟩
        exact ⟨e, he.continuous.isClosedEmbedding he.injective, rfl, n, hn, (h1 he).1 h⟩
      · rintro ⟨e, he, rfl, n, hn, h⟩
        exact ⟨n, e, hn, he.isEmbedding, rfl, (h1 he.isEmbedding).2 h⟩
  constructor
  · rintro ⟨⟨f, hf, h0⟩, h2, h3⟩
    refine ⟨⟨?_, h2, fun n x hx => (step _ _ _).1 (h3 n x hx)⟩, f, hf, h0⟩
    have := preconnectedSpace_solidTorus
    refine (finite_singleton (M 0)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (h0 ▸ isPreconnected_range hf.continuous).connectedComponentIn hx
  · rintro ⟨⟨-, h2, h3⟩, h0⟩
    exact ⟨h0, h2, fun n x hx => (step _ _ _).2 (h3 n x hx)⟩

end Published3.BingWhitehead
