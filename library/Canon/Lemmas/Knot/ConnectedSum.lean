/-
First properties of the connected sum of knots: invariance under isotopy, commutativity, and
compatibility with reversal and with mirror images.
-/
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Knot.SumPosition
import Canon.Lemmas.Knot.StandardSymmetries

/-!
# Properties of the connected sum relation

The relation `Knot.IsConnectedSum K₁ K₂ K` is defined through representatives in sum position.
This file proves the properties that only need rigid motions of such representatives.

## Main results

* `Knot.IsConnectedSum.of_isSumPosition`: knots in sum position are in the relation.
* `Knot.IsConnectedSum.congr`: the relation only depends on the three isotopy classes.
* `Knot.IsConnectedSum.comm`: the two summands may be exchanged.
* `Knot.IsConnectedSum.reverse`, `Knot.IsConnectedSum.mirror`: reversing all three knots, or
  passing to their mirror images, preserves the relation.
* `Knot.IsPrime.congr`, `Knot.IsIteratedConnectedSum.congr`: primeness and iterated sums are
  invariant under isotopy.
* `Knot.isPrime_reverse_iff`, `Knot.isPrime_mirror_iff`: a knot is prime exactly when its reverse
  is, and exactly when its mirror image is.
-/

open scoped Manifold

namespace Knot

/-- Three knots that are in sum position are in the connected sum relation. -/
theorem IsConnectedSum.of_isSumPosition
    {k₁ k₂ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) : IsConnectedSum k₁ k₂ k :=
  ⟨k₁, k₂, k, Link.IsotopicB.refl k₁, Link.IsotopicB.refl k₂, Link.IsotopicB.refl k, h⟩

/-- The connected sum relation is invariant under isotopy of each of the three knots. -/
theorem IsConnectedSum.congr
    {K₁ K₂ K K₁' K₂' K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) (h₁ : K₁.IsotopicB K₁') (h₂ : K₂.IsotopicB K₂')
    (h₃ : K.IsotopicB K') : IsConnectedSum K₁' K₂' K' := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i₃, hs⟩ := h
  exact ⟨k₁, k₂, k, i₁.trans h₁, i₂.trans h₂, i₃.trans h₃, hs⟩

/-- The connected sum relation only depends on the isotopy classes of the three knots. -/
theorem isConnectedSum_congr
    {K₁ K₂ K K₁' K₂' K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : K₁.IsotopicB K₁') (h₂ : K₂.IsotopicB K₂') (h₃ : K.IsotopicB K') :
    IsConnectedSum K₁ K₂ K ↔ IsConnectedSum K₁' K₂' K' :=
  ⟨fun h => h.congr h₁ h₂ h₃, fun h => h.congr h₁.symm h₂.symm h₃.symm⟩

/-- The connected sum is commutative: a connected sum of `K₁` and `K₂` is also a connected sum
of `K₂` and `K₁`.  A half turn about the `z`-axis exchanges the two sides of the plane `x = 0`,
and a shift of the parameter by `π` puts the caps back in place. -/
theorem IsConnectedSum.comm
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) : IsConnectedSum K₂ K₁ K := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i₃, hs⟩ := h
  exact ⟨k₂.swapSides, k₁.swapSides, k.swapSides, k₂.isotopic_swapSides.trans i₂,
    k₁.isotopic_swapSides.trans i₁, k.isotopic_swapSides.trans i₃, hs.swap⟩

/-- Exchanging the summands does not change the connected sum relation. -/
theorem isConnectedSum_comm
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsConnectedSum K₁ K₂ K ↔ IsConnectedSum K₂ K₁ K :=
  ⟨IsConnectedSum.comm, IsConnectedSum.comm⟩

/-- Reversing the orientations of both summands reverses the orientation of the sum.  The
reversed knots are put back in sum position by a half turn about the `x`-axis. -/
theorem IsConnectedSum.reverse
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) : IsConnectedSum K₁.reverse K₂.reverse K.reverse := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i₃, hs⟩ := h
  exact ⟨k₁.reverse.mapEquiv (rotX Real.pi), k₂.reverse.mapEquiv (rotX Real.pi),
    k.reverse.mapEquiv (rotX Real.pi),
    (k₁.reverse.isotopic_mapEquiv_rotX Real.pi).symm.trans i₁.reverse,
    (k₂.reverse.isotopic_mapEquiv_rotX Real.pi).symm.trans i₂.reverse,
    (k.reverse.isotopic_mapEquiv_rotX Real.pi).symm.trans i₃.reverse, hs.reverse⟩

/-- The mirror image of a connected sum is a connected sum of the mirror images. -/
theorem IsConnectedSum.mirror
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) : IsConnectedSum K₁.mirror K₂.mirror K.mirror := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i₃, hs⟩ := h
  exact ⟨k₁.mirror, k₂.mirror, k.mirror, i₁.map _ _ _ _, i₂.map _ _ _ _, i₃.map _ _ _ _,
    hs.mirror⟩

/-- Reversing all three knots does not change the connected sum relation. -/
theorem isConnectedSum_reverse_iff
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsConnectedSum K₁.reverse K₂.reverse K.reverse ↔ IsConnectedSum K₁ K₂ K := by
  refine ⟨fun h => ?_, IsConnectedSum.reverse⟩
  have h' := h.reverse
  rwa [Link.reverse_reverse, Link.reverse_reverse, Link.reverse_reverse] at h'

/-- The mirror image of the mirror image of a link in `ℝ³` is the link. -/
theorem Link.mirror_mirror {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.mirror.mirror = L := by
  ext i t j
  fin_cases j
  · rfl
  · rfl
  · show -(-(L i t 2)) = L i t 2
    exact neg_neg _

/-- The round unknot is its own mirror image. -/
theorem mirror_unknot_eq : unknot.mirror = unknot := by
  ext i t j
  fin_cases j
  · rfl
  · rfl
  · show -(0 : ℝ) = 0
    exact neg_zero

/-- Passing to the mirror images of all three knots does not change the connected sum
relation. -/
theorem isConnectedSum_mirror_iff
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsConnectedSum K₁.mirror K₂.mirror K.mirror ↔ IsConnectedSum K₁ K₂ K := by
  refine ⟨fun h => ?_, IsConnectedSum.mirror⟩
  have h' := h.mirror
  rwa [Link.mirror_mirror, Link.mirror_mirror, Link.mirror_mirror] at h'

/-- Primeness is invariant under isotopy. -/
theorem IsPrime.congr
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsPrime K) (hK : K.IsotopicB K') : IsPrime K' := fun K₁ K₂ hs =>
  h K₁ K₂ (hs.congr (Link.IsotopicB.refl K₁) (Link.IsotopicB.refl K₂) hK.symm)

/-- Isotopic knots are prime together. -/
theorem isPrime_congr
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsotopicB K') : IsPrime K ↔ IsPrime K' :=
  ⟨fun h => h.congr hK, fun h => h.congr hK.symm⟩

/-- The reverse of a prime knot is prime. -/
theorem IsPrime.reverse
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsPrime K) : IsPrime K.reverse := by
  intro K₁ K₂ hs
  have key : ∀ J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      J.reverse.IsotopicB unknot → J.IsotopicB unknot := by
    intro J hJ
    have h' := hJ.reverse.trans unknot_isotopic_reverse.symm
    rwa [Link.reverse_reverse] at h'
  have hs' := hs.reverse
  rw [Link.reverse_reverse] at hs'
  exact (h _ _ hs').imp (key K₁) (key K₂)

/-- A knot is prime exactly when its reverse is. -/
theorem isPrime_reverse_iff
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsPrime K.reverse ↔ IsPrime K := by
  refine ⟨fun h => ?_, IsPrime.reverse⟩
  have h' := h.reverse
  rwa [Link.reverse_reverse] at h'

/-- The mirror image of a prime knot is prime. -/
theorem IsPrime.mirror
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsPrime K) : IsPrime K.mirror := by
  intro K₁ K₂ hs
  have key : ∀ J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      J.mirror.IsotopicB unknot → J.IsotopicB unknot := by
    intro J hJ
    have h' : J.mirror.mirror.IsotopicB unknot.mirror := hJ.map _ _ _ _
    rwa [Link.mirror_mirror, mirror_unknot_eq] at h'
  have hs' := hs.mirror
  rw [Link.mirror_mirror] at hs'
  exact (h _ _ hs').imp (key K₁) (key K₂)

/-- A knot is prime exactly when its mirror image is. -/
theorem isPrime_mirror_iff
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsPrime K.mirror ↔ IsPrime K := by
  refine ⟨fun h => ?_, IsPrime.mirror⟩
  have h' := h.mirror
  rwa [Link.mirror_mirror] at h'

/-- A knot is prime exactly when it is not a connected sum of two nontrivial knots. -/
theorem isPrime_iff_not_exists
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsPrime K ↔ ¬∃ K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ¬K₁.IsotopicB unknot ∧ ¬K₂.IsotopicB unknot ∧ IsConnectedSum K₁ K₂ K := by
  constructor
  · rintro h ⟨K₁, K₂, h₁, h₂, hs⟩
    exact (h K₁ K₂ hs).elim h₁ h₂
  · intro h K₁ K₂ hs
    by_contra hc
    exact h ⟨K₁, K₂, fun h₁ => hc (Or.inl h₁), fun h₂ => hc (Or.inr h₂), hs⟩

/-- The connected sum of no knots is the trivial knot. -/
theorem isIteratedConnectedSum_nil
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsIteratedConnectedSum [] K ↔ K.IsotopicB unknot := Iff.rfl

/-- The connected sum of one knot is that knot, up to isotopy. -/
theorem isIteratedConnectedSum_singleton
    {P K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsIteratedConnectedSum [P] K ↔ K.IsotopicB P := Iff.rfl

/-- The connected sum of a list with at least two entries: split off the first entry. -/
theorem isIteratedConnectedSum_cons_cons
    {P Q K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)} :
    IsIteratedConnectedSum (P :: Q :: Ps) K ↔
      ∃ K', IsIteratedConnectedSum (Q :: Ps) K' ∧ IsConnectedSum P K' K := Iff.rfl

/-- The connected sum of a list of two knots is their connected sum. -/
theorem isIteratedConnectedSum_pair
    {P Q K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsIteratedConnectedSum [P, Q] K ↔ IsConnectedSum P Q K := by
  rw [isIteratedConnectedSum_cons_cons]
  constructor
  · rintro ⟨K', hK', hs⟩
    exact hs.congr (Link.IsotopicB.refl P) hK' (Link.IsotopicB.refl K)
  · intro hs
    exact ⟨Q, Link.IsotopicB.refl Q, hs⟩

/-- Being a connected sum of the knots of a list is invariant under isotopy of the sum. -/
theorem IsIteratedConnectedSum.congr
    {Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsIteratedConnectedSum Ps K) (hK : K.IsotopicB K') : IsIteratedConnectedSum Ps K' := by
  match Ps, h with
  | [], h => exact hK.symm.trans h
  | [P], h => exact hK.symm.trans h
  | P :: Q :: Ps, ⟨K'', h'', hs⟩ =>
    exact ⟨K'', h'', hs.congr (Link.IsotopicB.refl P) (Link.IsotopicB.refl K'') hK⟩

/-- Isotopic knots are connected sums of the same lists of knots. -/
theorem isIteratedConnectedSum_congr
    {Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsotopicB K') : IsIteratedConnectedSum Ps K ↔ IsIteratedConnectedSum Ps K' :=
  ⟨fun h => h.congr hK, fun h => h.congr hK.symm⟩

/-- Being a connected sum of the knots of a list is invariant under isotopy of the summands:
each entry of the list may be replaced by an isotopic knot. -/
theorem IsIteratedConnectedSum.congr_list
    {Ps Qs : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsIteratedConnectedSum Ps K) (hPQ : List.Forall₂ Link.IsotopicB Ps Qs) :
    IsIteratedConnectedSum Qs K := by
  induction hPQ generalizing K with
  | nil => exact h
  | @cons P Q Ps Qs hPQ hrest ih =>
    cases hrest with
    | nil => exact Link.IsotopicB.trans h hPQ
    | @cons P' Q' Ps' Qs' hPQ' hrest' =>
      obtain ⟨K', hK', hs⟩ := h
      exact ⟨K', ih hK', hs.congr hPQ (Link.IsotopicB.refl K') (Link.IsotopicB.refl K)⟩

end Knot
