import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.StrictFibre
import Mathlib.RingTheory.Ideal.GoingDown

/-!
# Strict localisations of affine lines

The affine line over a strictly local scheme has a strict localisation at the closed point of the
zero section. It contains the zero section, and a point at which the coordinate of the line does not
vanish, whereas all functions vanish that come from the closed point of the base.

## Main results

* `exists_strictLine`
* `exists_isPrime_strictLine`
-/

universe u

open Polynomial IsLocalRing StatementNotions StatementNotions.EtaleCohomology
open ComparisonTheorems.GeometricCanonicalBasis

namespace FurtherNotions.WebsterWilliamson

variable (B : Type u) [CommRing B] [IsLocalRing B]

/-- A strict localisation of the affine line and the zero section. -/
theorem exists_strictLine [HasEtaleSections B] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra B[X] C) (q : C →+* B),
      IsStrictLocalization B[X] C ∧ (∀ p, q (algebraMap B[X] C p) = p.coeff 0) ∧
        ∀ c, q c = 0 → algebraMap B[X] C X ∣ c := by
  obtain ⟨C, _, _, hC, h⟩ := exists_isStrictLocalization
    ((maximalIdeal B).comap (constantCoeff : B[X] →+* B))
  have := hC.isLocalRing
  have := weaklyEtale_of_ind_etaleAlgebras hC.ind_etaleAlgebras
  let : Algebra B[X] B := (constantCoeff : B[X] →+* B).toAlgebra
  obtain ⟨q, hq⟩ := exists_algHom_of_surjective (A := B[X]) (K := B) (B := C)
    (fun b ↦ ⟨.C b, coeff_C_zero⟩) fun p hp ↦ not_not.1 ((h p).1 hp)
  refine ⟨C, inferInstance, inferInstance, q, hC, q.commutes, fun c hc ↦ ?_⟩
  have hI : (RingHom.ker (algebraMap B[X] B)).map (algebraMap B[X] C) ≤
      .span {algebraMap B[X] C X} := Ideal.map_le_iff_le_comap.2 fun p hp ↦
    Ideal.mem_span_singleton.2 (map_dvd (algebraMap B[X] C) (X_dvd_iff.2 hp))
  exact Ideal.mem_span_singleton.1 (hI (hq c hc))

variable {B}

/-- A point of the strict localisation over the closed point of the base at which the coordinate of
the line does not vanish. -/
theorem exists_isPrime_strictLine {C : Type u} [CommRing C] [Algebra B[X] C] [IsLocalRing C]
    [Module.Flat B[X] C] (h : ∀ b : B, IsUnit (algebraMap B[X] C (.C b)) → IsUnit b) :
    ∃ Q : Ideal C, Q.IsPrime ∧ algebraMap B[X] C X ∉ Q ∧
      ∀ b : B, ¬ IsUnit b → algebraMap B[X] C (.C b) ∈ Q := by
  obtain ⟨Q, -, hQ, hQ'⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (p := (maximalIdeal B).map (Polynomial.C : B →+* B[X])) (q := (maximalIdeal C).under B[X])
    (maximalIdeal C) (Ideal.map_le_iff_le_comap.2 fun b hb hb' ↦ hb (h b hb'))
  refine ⟨Q, hQ, fun hX ↦ ?_, fun b hb ↦ ?_⟩
  · have := Ideal.mem_map_C_iff.1 (hQ'.over.ge hX) 1
    simp at this
  · exact hQ'.over.le (Ideal.mem_map_of_mem _ hb)

end FurtherNotions.WebsterWilliamson
