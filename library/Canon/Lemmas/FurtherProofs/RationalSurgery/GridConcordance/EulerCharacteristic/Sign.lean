/-
The Euler characteristic of the hat grid homology of a knot, with its sign.
-/
import Canon.Lemmas.Grid.BraidWordParity
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Canon.Lemmas.Grid.HatTauExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.Grid.ConwayBraidWord
import Canon.Lemmas.FurtherProofs.RationalSurgery.Grid.StateSumAlexander
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.SymmetrizedAlexanderKnot

/-!
# The Euler characteristic of hat grid homology is the normalised Alexander polynomial

For a grid diagram of a knot the braid read off the columns closes up to one component, so the
number of its strands minus one and its exponent sum have the same parity.  Hence the graded
Euler characteristic of the hat version of grid homology is the normalised Alexander polynomial
of the complement of the knot itself, with no sign left over.

## Main results

* `GridConcordance.gradedEulerChar_gridHomology_eq_normalizedAlexander`: the identity.
-/

open scoped Manifold
open LaurentPolynomial

namespace FurtherProofs.RationalSurgery.GridConcordance

open FurtherProofs.RationalSurgery
open _root_.Grid

variable {n : ℕ} {G : Diagram n}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The normalised Alexander polynomial of the complement of a knot is the Burau form of the
Alexander polynomial of the braid of any grid diagram of the knot. -/
theorem normalizedAlexander_eq_alexander_braidWord (hG : G.Presents K) (hn : 0 < n)
    [NeZero G.braidStrands] {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) :
    Δ = Burau.alexander
      (Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord)) := by
  have hD := G.isDiagramOfSphere_closureDiagram_braidWord hG
  have h1 := LinkPoly.symmetrizedAlexander_eq_mapDomain_of_isDiagramOfSphere hD hΔ
  rw [LinkPoly.symmetrizedAlexander, G.conway_eq_conwayPolynomial_braidWord K hG _ _ hD] at h1
  obtain ⟨start, L, hL, -⟩ := hG
  have hev := G.even_braidStrands_sub_exponentSum_sub L start hL (G.braidStrands_pos hn)
  rw [Nat.cast_one, sub_self, sub_zero] at hev
  rw [Burau.aeval_conwayPolynomial_of_even _ hev] at h1
  exact (AddMonoidAlgebra.mapDomain_injective
    (mul_right_injective₀ (two_ne_zero (α := ℤ))) h1).symm

/-- **The Euler characteristic of hat grid homology.**  Let `G` present the knot `K`, let `i` be a
column and let `Δ` be the normalised Alexander polynomial of the complement of `K`.  Over a
Noetherian domain, with signs that can serve over it, the sum of `(-1) ^ d * t ^ s` times the rank
of the hat grid homology of Maslov grading `d` and Alexander grading `s` is `Δ`. -/
theorem gradedEulerChar_gridHomology_eq_normalizedAlexander (hG : G.Presents K) (i : Fin n)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ)
    (k : Type*) [CommRing k] [IsDomain k] [IsNoetherianRing k]
    {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    Module.gradedEulerChar k (fun d s : ℤ => G.gridHomology k S {i} d fun _ => (s : ℚ)) = Δ := by
  have hn : 0 < n := i.pos
  have hm : 0 < G.braidStrands := G.braidStrands_pos hn
  have : NeZero G.braidStrands := ⟨hm.ne'⟩
  have hA := G.gradedEulerChar_gridHomology_singleton_mul hG.comp_eq i k hS
  have hP := G.mapDomain_stateSum hn
  have hcard : Fintype.card G.Component = 1 := hG.card_eq
  rw [hcard] at hP
  have hdelta := normalizedAlexander_eq_alexander_braidWord hG hn hΔ
  obtain ⟨start, L, hL, -⟩ := hG
  have hev := G.even_braidStrands_sub_exponentSum_sub L start hL hm
  rw [Nat.cast_one, sub_self, sub_zero] at hev
  set β : Braid.BraidGroup G.braidStrands :=
    Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord)
  set χ : ℤ[T;T⁻¹] :=
    Module.gradedEulerChar k fun d s : ℤ => G.gridHomology k S {i} d fun _ => (s : ℚ)
  set D2 : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
    AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ)) with hD2
  have hD2T : ∀ a : ℤ, D2 (T a) = T (2 * a) := fun a => AddMonoidAlgebra.mapDomain_single
  set w : ℤ[T;T⁻¹] := T 1 - T (-1) with hw
  have hw0 : w ≠ 0 := by
    intro h
    have h1 : (T 1 : ℤ[T;T⁻¹]) = T (-1) := sub_eq_zero.1 h
    have h2 : (1 : ℤ) = -1 := (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℤ))).1 h1
    omega
  have hfac : D2 (1 - T (-1)) = T (-1) * w := by
    rw [map_sub, map_one, hD2T, hw, mul_sub, ← T_add, ← T_add]
    norm_num
  apply AddMonoidAlgebra.mapDomain_injective (mul_right_injective₀ (two_ne_zero (α := ℤ)))
  change D2 χ = D2 Δ
  apply mul_right_cancel₀ (pow_ne_zero (n - 1)
    (mul_ne_zero ((LaurentPolynomial.isUnit_T (R := ℤ) (-1)).ne_zero) hw0))
  have hL2 : D2 χ * (T (-1) * w) ^ (n - 1) = D2 G.stateSum := by
    rw [← hfac, ← map_pow, ← map_mul, hA]
  rw [hL2, hdelta, Burau.alexander_eq, map_mul, hD2T]
  refine hP.trans ?_
  change _ * _ * _ * D2 _ = _
  rw [mul_pow, T_pow]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one, Nat.cast_sub hn]
  obtain ⟨q, hq⟩ := hev
  rw [hq, show (q + q) / 2 = q by omega]
  have he : (1 : ℤ) - n + G.braidStrands - 1 -
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum G.braidStrands β) =
      2 * q + (((n : ℤ) - 1) * -1) := by omega
  rw [he, T_add]
  ring

end FurtherProofs.RationalSurgery.GridConcordance
