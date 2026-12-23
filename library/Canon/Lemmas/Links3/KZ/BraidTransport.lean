import Canon.Lemmas.KZ.LoopHolonomyEnveloping
import Canon.Lemmas.StrandChord.Chords

/-!
# The transport of the Knizhnik–Zamolodchikov form with chord diagrams as coefficients

* `Published3.BraidIntegral.opChord`: the chords in the opposite algebra.
* `Published3.BraidIntegral.unop_coeff_pathTransport`: along a piecewise smooth path the transport
  is the series of the iterated integrals, the later chords on the left.
-/

open StrandChord KZ MulOpposite

namespace Published3.BraidIntegral

variable {n : ℕ}

/-- The chord between two strands in the opposite of the algebra of chord diagrams, zero for equal
strands. -/
noncomputable def opChord (n : ℕ) (i j : Fin n) : (ChordAlgebra ℂ (Fin n))ᵐᵒᵖ :=
  if i = j then 0 else op (ChordAlgebra.of ℂ (Fin n) (Diagram.chord i j))

/-- The chords make the form flat. -/
theorem isAlgFlat_opChord (n : ℕ) :
    FlatTransport.IsAlgFlat pairForm (fun p : Fin n × Fin n => opChord n p.1 p.2)
      (distinctTuples n) := by
  refine isAlgFlat_pairForm (fun i j => ?_) (fun i j k l hij hkl h1 h2 h3 h4 => ?_)
    fun i j k hij hik hjk => ?_
  · rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [opChord, opChord, if_neg h, if_neg h.symm, Diagram.chord_comm h]
  · rw [opChord, opChord, if_neg hij, if_neg hkl, ← op_mul, ← op_mul,
      ChordAlgebra.of_chord_mul_comm hij hkl h1 h2 h3 h4]
  · rw [opChord, opChord, opChord, if_neg hij, if_neg hik, if_neg hjk, ← op_add, ← op_mul, ← op_mul,
      ChordAlgebra.of_chord_mul_add hij hik hjk]

/-- **The transport as a series of iterated integrals.** Along a piecewise smooth path the later
chords stand on the left. -/
theorem unop_coeff_pathTransport {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (hγ : IsPiecewiseSmooth (pathPoints γ) 0 1) (m : ℕ) :
    unop (PowerSeries.coeff m (pathTransport (opChord n) γ)) =
      ∑ P : Fin m → {p : Fin n × Fin n // p.1 < p.2},
        iteratedIntegral m (fun j => pullbackCoeff n (pathPoints γ) (P j)) 0 1 •
          (List.ofFn fun j =>
            ChordAlgebra.of ℂ (Fin n) (Diagram.chord (P j).1.1 (P j).1.2)).reverse.prod := by
  obtain ⟨N, τ, hτ, h0, h1, h⟩ := hγ
  have hc : FlatTransport.IsCurve (pathPoints γ) 0 1 := by
    have := FlatTransport.isCurve_of_contDiffOn_pieces (c := pathPoints γ)
      (τ := fun i => τ ⟨min i N, by omega⟩)
      (fun i j hij => hτ (Fin.mk_le_mk.2 (min_le_min_right N hij))) (N := N)
      (continuous_pathPoints γ).continuousOn fun i hi => ?_
    · have h1' : τ ⟨N, N.lt_succ_self⟩ = 1 := h1
      simpa [h0, h1'] using this
    · have h' := h ⟨i, hi⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at h'
      simp only [Nat.min_eq_left hi.le, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
      exact h'.of_le (WithTop.coe_le_coe.2 le_top)
  rw [coeff_pathTransport_eq_sum (isAlgFlat_opChord n) (fun i => if_pos rfl) (fun i j => ?_) γ hc m,
    Finset.unop_sum]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [unop_smul, iteratedIntegral_pullbackCoeff, unop_list_prod, List.map_ofFn]
    refine congrArg (fun l : List _ => _ • l.reverse.prod) (congrArg List.ofFn (funext fun j => ?_))
    simp [opChord, (P j).2.ne]
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [opChord, opChord, if_neg hij, if_neg hij.symm, Diagram.chord_comm hij]

end Published3.BraidIntegral
