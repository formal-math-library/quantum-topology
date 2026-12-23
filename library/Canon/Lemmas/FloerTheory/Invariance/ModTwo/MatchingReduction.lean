/-
Cancelling a matching survives a change of coefficients.
-/
import Canon.Lemmas.FloerTheory.Invariance.SourceCancellation

/-!
# Change of coefficients in the cancellation of a matching

A chain map over a ring with a matching of units whose steps make no cycle keeps these
properties when the coefficients are mapped to another ring, since units go to units and no new
steps appear.  So one matching over the integers gives the isomorphisms of homology over the
integers and over the field with two elements (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Sections 7 and 9).

## Main results

* `FloerTheory.ModTwo.convolve_map`: convolutions commute with a change of coefficients.
* `FloerTheory.ModTwo.blockCoeff_mapped`: so do the blocks of a matching.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open scoped Polynomial

noncomputable section

namespace FloerTheory.ModTwo

variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')

/-- The coefficients in the other ring. -/
abbrev mapped {A B : Type*} (c : A → B → ℤ → R) : A → B → ℤ → R' := fun x y n => φ (c x y n)

/-- **Convolutions commute with a change of coefficients.** -/
theorem convolve_map {A B C : Type*} [Finite B] (a : A → B → ℤ → R) (b : B → C → ℤ → R) :
    convolve (mapped φ a) (mapped φ b) = mapped φ (convolve a b) := by
  have := Fintype.ofFinite B
  funext x z n
  simp [convolve, mapped, finsum_eq_sum_of_fintype, map_sum]

/-- Finite support is kept. -/
theorem hasFiniteSupport_mapped {A B : Type*} {c : A → B → ℤ → R} (h : HasFiniteSupport c) :
    HasFiniteSupport (mapped φ c) where
  neg x y n hn := by simp [mapped, h.neg x y n hn]
  finite x y := (h.finite x y).subset fun n hn h0 => hn (by simp [mapped, h0])

/-- Vanishing in negative multiplicities is kept. -/
theorem mapped_neg {A B : Type*} {c : A → B → ℤ → R} (h : ∀ x y n, n < 0 → c x y n = 0) :
    ∀ x y n, n < 0 → mapped φ c x y n = 0 :=
  fun x y n hn => by simp [mapped, h x y n hn]

/-- A commutation rule is kept. -/
theorem convolve_mapped_comm {A B B' C : Type*} [Finite B] [Finite B'] {a : A → B → ℤ → R}
    {b : B → C → ℤ → R} {a' : A → B' → ℤ → R} {b' : B' → C → ℤ → R}
    (h : convolve a b = convolve a' b') :
    convolve (mapped φ a) (mapped φ b) = convolve (mapped φ a') (mapped φ b') := by
  rw [convolve_map, convolve_map, h]

/-- A square that vanishes keeps vanishing. -/
theorem convolve_mapped_self {A : Type*} [Finite A] {c : A → A → ℤ → R}
    (h : convolve c c = 0) : convolve (mapped φ c) (mapped φ c) = 0 := by
  rw [convolve_map, h]
  funext x y n
  simp [mapped]

variable {G G' Q : Type*} {c' : G' → G' → ℤ → R}

/-- The block of a matching in the other ring is the image of the block. -/
theorem blockCoeff_mapped {B : Type*} (f : G → G' → ℤ → R) (h : B ⊕ Q ≃ G') (a : G ⊕ Q) (b : B)
    (n : ℤ) : blockCoeff (mapped φ f) (mapped φ c') h a b n = φ (blockCoeff f c' h a b n) := by
  rcases a with x | q <;> rfl

end FloerTheory.ModTwo

end
