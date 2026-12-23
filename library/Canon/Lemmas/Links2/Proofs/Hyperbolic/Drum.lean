import Canon.Geometry.Hyperbolic.IdealPolyhedron
import Canon.Lemmas.Links2.Proofs.Hyperbolic.ConvexHull
import Canon.Published2.Hyperbolic.Drum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Regular hyperbolic drums

`UpperHalfSpace.regularDrum k` is the hull of `2 k` numbered points at infinity, the powers of
`exp (2 π i / k)` and their images under a dilation.  The official drum is the hull of the `k`-th
roots of unity and their images.  The two agree for every positive `k`.

## Main results

* `regularDrumHeight_eq`: the heights agree.
* `range_regularDrumVertex_eq_iff`: the vertices agree exactly for `k ≠ 0`.
* `image_regularDrum`: the drums agree for `k ≠ 0`.
-/

open Set

noncomputable section

namespace Published2.Links.Drum

/-- **The heights of the drums are equal.** -/
theorem regularDrumHeight_eq (k : ℕ) :
    UpperHalfSpace.regularDrumHeight k = Published2.Hyperbolic.regularDrumHeight k := rfl

/-- **The vertices of the drums agree** exactly when there are some. -/
theorem range_regularDrumVertex_eq_iff (k : ℕ) :
    range (fun i : Fin 2 × Fin k => UpperHalfSpace.regularDrumVertex k i.1 i.2) =
      Published2.Hyperbolic.regularDrumVertices k ↔ k ≠ 0 := by
  constructor
  · rintro h rfl
    obtain ⟨i, -⟩ : (1 : ℂ) ∈ range fun i : Fin 2 × Fin 0 =>
        UpperHalfSpace.regularDrumVertex 0 i.1 i.2 := h ▸ Or.inl (pow_zero _)
    exact i.2.elim0
  · intro hk
    have hζ := Complex.isPrimitiveRoot_exp k hk
    have h0 : ∀ j : Fin k, UpperHalfSpace.regularDrumVertex k 0 j =
        Complex.exp (2 * Real.pi * Complex.I / k) ^ (j : ℕ) := fun j => by
      simp [UpperHalfSpace.regularDrumVertex]
    have h1 : ∀ j : Fin k, UpperHalfSpace.regularDrumVertex k 1 j =
        Real.exp (Published2.Hyperbolic.regularDrumHeight k) *
          Complex.exp (2 * Real.pi * Complex.I / k) ^ (j : ℕ) := fun j => by
      simp [UpperHalfSpace.regularDrumVertex, regularDrumHeight_eq]
    have hr : ∀ j : Fin k, (Complex.exp (2 * Real.pi * Complex.I / k) ^ (j : ℕ)) ^ k = 1 :=
      fun j => by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
    have : NeZero k := ⟨hk⟩
    ext z
    constructor
    · rintro ⟨⟨l, j⟩, rfl⟩
      fin_cases l
      exacts [Or.inl ((congrArg (· ^ k) (h0 j)).trans (hr j)), Or.inr ⟨_, hr j, (h1 j).symm⟩]
    · rintro (hz | ⟨w, hw, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
        exact ⟨(0, ⟨j, hj⟩), h0 _⟩
      · obtain ⟨j, hj, rfl⟩ := hζ.eq_pow_of_pow_eq_one hw
        exact ⟨(1, ⟨j, hj⟩), h1 _⟩

/-- **The drums agree** for every positive number of vertices of a face. -/
theorem image_regularDrum {k : ℕ} (hk : k ≠ 0) :
    HyperbolicHull.toPair '' UpperHalfSpace.regularDrum k =
      Published2.Hyperbolic.regularDrum k := by
  have h := HyperbolicHull.image_hyperbolicHull fun i : Fin 2 × Fin k =>
    Sum.inr (UpperHalfSpace.regularDrumVertex k i.1 i.2 : OnePoint ℂ)
  refine h.trans (congrArg Published2.Hyperbolic.hull ?_)
  rw [← (range_regularDrumVertex_eq_iff k).2 hk, ← range_comp]
  rfl

end Published2.Links.Drum
