/-
The graded Euler characteristic of the hat grid homology of a knot.
-/
import Canon.Lemmas.Grid.ConwayBraidWord
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Canon.Lemmas.Grid.StateSumAlexander

/-!
# The Euler characteristic of hat grid homology

Over a Noetherian domain, the graded Euler characteristic of the hat grid homology of a grid
diagram of a knot is, up to sign, the symmetrised Alexander polynomial of the knot.

## Main results

* `Grid.Diagram.exists_mapDomain_gradedEulerChar_eq_symmetrizedAlexander`.
-/

open scoped Manifold

open LaurentPolynomial

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- Over a Noetherian domain `k`, with signs that can serve over `k`: for a grid diagram `G` of a
knot `K` and a column `i`, the graded Euler characteristic of the hat version of grid homology,
with its exponents doubled, is, up to sign, the symmetrised Alexander polynomial of every
oriented diagram of `K`. -/
theorem exists_mapDomain_gradedEulerChar_eq_symmetrizedAlexander
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (G : Diagram n) (hG : G.Presents K) (i : Fin n) (D : _root_.Diagram.PD) (o : D.Orientation)
    (hD : D.IsDiagramOfSphere o K) (k : Type*) [CommRing k] [IsDomain k] [IsNoetherianRing k]
    {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    ∃ ε : ℤˣ, AddMonoidAlgebra.mapDomain (fun s : ℤ => 2 * s)
        (Module.gradedEulerChar k fun d s : ℤ => G.gridHomology k S {i} d fun _ => (s : ℚ)) =
      (ε : ℤ) • LinkPoly.symmetrizedAlexander D o := by
  have hcard : Fintype.card G.Component = 1 := hG.card_eq
  have hcomp : ∀ a b, G.comp a = G.comp b := fun a b =>
    (Fintype.card_le_one_iff_subsingleton.1 hcard.le).elim _ _
  have hn : 0 < n := i.pos
  have hm : 0 < G.braidStrands := G.braidStrands_pos hn
  have : NeZero G.braidStrands := ⟨hm.ne'⟩
  set β : Braid.BraidGroup G.braidStrands :=
    Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord) with hβ
  set E : ℤ := Multiplicative.toAdd (Braid.BraidGroup.exponentSum G.braidStrands β) with hE
  set χ : ℤ[T;T⁻¹] :=
    Module.gradedEulerChar k fun d s : ℤ => G.gridHomology k S {i} d fun _ => (s : ℚ) with hχ
  let two : ℤ →+ ℤ := AddMonoidHom.mulLeft 2
  set D2 : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] := AddMonoidAlgebra.mapDomainRingHom ℤ two with hD2
  have hD2T : ∀ a : ℤ, D2 (T a) = T (2 * a) := fun a =>
    AddMonoidAlgebra.mapDomain_single
  set w : ℤ[T;T⁻¹] := T 1 - T (-1) with hw
  have hw0 : w ≠ 0 := by
    intro h
    have h1 : (T 1 : ℤ[T;T⁻¹]) = T (-1) := sub_eq_zero.1 h
    have h2 : (1 : ℤ) = -1 := (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℤ))).1 h1
    omega
  -- the Euler characteristic and the state sum
  have hA := G.gradedEulerChar_gridHomology_singleton_mul hcomp i k hS
  have hP2 := G.mapDomain_stateSum hn
  rw [hcard] at hP2
  have h1 : D2 χ * (T (-1) * w) ^ (n - 1) =
      T ((G.braidStrands : ℤ) - n - E) * w ^ (n - 1) *
        D2 (Burau.alex Burau.tUnit 1 β) := by
    have h2 : D2 (χ * (1 - T (-1)) ^ (n - 1)) = D2 G.stateSum := congrArg D2 hA
    rw [map_mul, map_pow, map_sub, map_one, hD2T] at h2
    have h3 : (1 - T (2 * -1) : ℤ[T;T⁻¹]) = T (-1) * w := by
      rw [hw, mul_sub, ← T_add, ← T_add]
      norm_num
    rw [h3] at h2
    rw [h2]
    change AddMonoidAlgebra.mapDomain (fun s : ℤ => 2 * s) G.stateSum = _
    rw [hP2]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one]
    congr 3
    ring
  have h4 : D2 χ * T (-1) ^ (n - 1) =
      T ((G.braidStrands : ℤ) - n - E) * D2 (Burau.alex Burau.tUnit 1 β) := by
    apply mul_right_cancel₀ (pow_ne_zero (n - 1) hw0)
    rw [mul_assoc, ← mul_pow, h1]
    ring
  have h5 : D2 χ = T ((G.braidStrands : ℤ) - 1 - E) * D2 (Burau.alex Burau.tUnit 1 β) := by
    have h6 : (T (-1) : ℤ[T;T⁻¹]) ^ (n - 1) * T ((n : ℤ) - 1) = 1 := by
      rw [T_pow, ← T_add, Nat.cast_sub hn]
      simp
    calc D2 χ = D2 χ * T (-1) ^ (n - 1) * T ((n : ℤ) - 1) := by rw [mul_assoc, h6, mul_one]
      _ = T ((G.braidStrands : ℤ) - 1 - E) * D2 (Burau.alex Burau.tUnit 1 β) := by
        rw [h4, mul_right_comm, ← T_add]
        congr 2
        ring
  -- the symmetrised Alexander polynomial
  have hsym : LinkPoly.symmetrizedAlexander D o =
      (if Even (((G.braidStrands - 1 : ℕ) : ℤ) - E) then 1 else -T 1) *
        D2 (Burau.alexander β) := by
    rw [LinkPoly.symmetrizedAlexander, G.conway_eq_conwayPolynomial_braidWord K hG D o hD]
    exact Burau.aeval_conwayPolynomial β
  rw [Burau.alexander_eq β, map_mul, hD2T, ← hE, Nat.cast_sub hm, Nat.cast_one] at hsym
  change ∃ ε : ℤˣ, D2 χ = (ε : ℤ) • LinkPoly.symmetrizedAlexander D o
  by_cases hev : Even ((G.braidStrands : ℤ) - 1 - E)
  · refine ⟨1, ?_⟩
    rw [hsym, if_pos hev, one_mul, Units.val_one, one_smul, h5]
    obtain ⟨q, hq⟩ := hev
    rw [hq]
    congr 2
    omega
  · refine ⟨-1, ?_⟩
    rw [hsym, if_neg hev, Units.val_neg, Units.val_one, neg_one_smul, h5, neg_mul, neg_neg,
      ← mul_assoc, ← T_add]
    obtain ⟨q, hq⟩ := Int.not_even_iff_odd.1 hev
    rw [hq]
    congr 2
    omega

end Diagram

end Grid
