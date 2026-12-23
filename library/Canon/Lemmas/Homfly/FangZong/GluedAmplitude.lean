/-
The amplitudes at the two fixed points summed over the edges between them.
-/
import Canon.Lemmas.Homfly.FangZong.EdgeSum
import Canon.Lemmas.Homfly.FangZong.Pairing
import Canon.Lemmas.Homfly.FangZong.VertexSides
import Canon.Lemmas.TopologicalVertex.HopfLink

/-!
# The amplitudes glued over the edges

At `p₀` the discs are parts of the leg of framing `P / Q` and at both fixed points the edges are
parts of the leg of framing `-P / (P+Q)`.  Summed over the numbered edges with the factor
`(-1)^k / k` of an edge of degree `k`, the product of the two amplitudes is the pairing along the
edge, so the framed function of the discs at `p_k = (1 - q^k) / ς(k)` times the factor without
discs.

## Main results

* `TopologicalVertex.Continuation.amplitude_eq_shiftedPairing`: the amplitude without a third leg.
* `GromovWitten.TorusKnotBrane.markingAmplitude_first`,
  `GromovWitten.TorusKnotBrane.markingAmplitude_second`: the amplitudes of the markings.
* `GromovWitten.TorusKnotBrane.sum_edges_amplitude_eq`: **the sum over the edges**.
-/

noncomputable section

open Finset MvPolynomial SymmetricFunction Homfly.TorusKnot

namespace TopologicalVertex.Continuation

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The power sums at `q^ρ`. -/
theorem pointValues_bot {k : ℕ} (hk : 0 < k) :
    (pointValues ⊥ k : LaurentSeries K) = (varsigma (k : K))⁻¹ :=
  (couplingExpansion_shiftedPowerSum ⊥ hk).symm.trans (couplingExpansion_shiftedPowerSum_bot hk)

/-- Framing fixes the empty product. -/
theorem framing_powerProduct_zero (x : K) :
    framing x (powerProduct (0 : Multiset ℕ)) = (1 : MvPolynomial ℕ (LaurentSeries K)) := by
  have hp : (1 : MvPolynomial ℕ (LaurentSeries K)) = schurPower ⊥ := by
    simp [schurPower, schur_empty]
  rw [show (powerProduct 0 : MvPolynomial ℕ (LaurentSeries K)) = 1 by simp [powerProduct], hp,
    framing_schurPower, kappa_empty]
  simp [halfPow_zero]

/-- **The amplitude without a third leg** is a pairing of the first two. -/
theorem amplitude_eq_shiftedPairing (f : Fin 3 → K) (A B : Multiset ℕ) :
    amplitude f A B 0 = HahnSeries.C (legSign A) *
      shiftedPairing (pointValues ⊥) (pointValues ⊥) (framing (-(1 + f 0)) (powerProduct A))
        (framing (f 1) (powerProduct B)) := by
  have ht : (⊥ : YoungDiagram).transpose = ⊥ :=
    SetLike.ext fun c => by simp [YoungDiagram.mem_transpose]
  have h1 : framing (f 2) (powerProduct (0 : Multiset ℕ)) =
      schurPowerBasis (L := LaurentSeries K) ⊥ := by
    rw [framing_powerProduct_zero, schurPowerBasis_apply]
    simp [schurPower, schur_empty]
  rw [amplitude_eq_sum_shiftedPairing, h1, Module.Basis.repr_self,
    Finsupp.sum_single_index (by simp), ht, kappa_empty]
  simp [halfPow_zero, schur_empty, specializePowerSum]

/-- A map of the rationals carries the amplitude of markings along. -/
theorem map_markingAmplitude (f : Fin 3 → ℚ) (L : Multiset (Fin 3 × ℕ)) :
    laurentMap (algebraMap ℚ K) (markingAmplitude f L) =
      markingAmplitude (fun i => algebraMap ℚ K (f i)) L :=
  HahnSeries.ext (funext fun n => by
    change algebraMap ℚ K ((markingAmplitude f L).coeff n) = _
    rw [markingAmplitude, markingAmplitude, coeff_amplitude_eq_aeval, coeff_amplitude_eq_aeval,
      MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
    simp [Function.comp_def, Algebra.algebraMap_self])

end TopologicalVertex.Continuation

namespace GromovWitten.TorusKnotBrane

open TopologicalVertex.Continuation

variable {P Q n : ℕ}

/-- The parts of the discs. -/
def discParts (Q : ℕ) (μ : Fin n → ℕ) : Multiset ℕ :=
  univ.val.map fun j => Q * μ j

/-- The framed function of the discs. -/
def discFunction (P Q : ℕ) (μ : Fin n → ℕ) : MvPolynomial ℕ (LaurentSeries ℂ) :=
  framing ((P : ℂ) / Q) (powerProduct (discParts Q μ))

/-- The framing of the edges. -/
def edgeFraming (P Q : ℕ) : ℂ :=
  -(P : ℂ) / ((P : ℂ) + Q)

variable {e : ℕ}

/-- **The amplitude at `p₀`.** -/
theorem markingAmplitude_first (hP : 0 < P) (hQ : 0 < Q) (μ : Fin n → ℕ) (d : Fin e → ℕ) :
    laurentMap (algebraMap ℚ ℂ)
        (markingAmplitude (framings P Q 0) (univ.val.map (firstMarking Q ∘ Sum.map μ d))) =
      HahnSeries.C (legSign (discParts Q μ)) *
        shiftedPairing (pointValues ⊥) (pointValues ⊥) (discFunction P Q μ)
          (framing (edgeFraming P Q) (powerProduct (univ.val.map d))) := by
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have hS : ((P : ℂ) + Q) ≠ 0 := by exact_mod_cast (show P + Q ≠ 0 by omega)
  rw [map_markingAmplitude, markingAmplitude, amplitude_rotate, amplitude_rotate,
    show legParts (univ.val.map (firstMarking Q ∘ Sum.map μ d)) 1 = 0 by
      simp [legParts, firstMarking, ← univ_disjSum_univ, Multiset.disjSum, Multiset.filter_map,
        Function.comp_def, -Fin.univ_val_map],
    show legParts (univ.val.map (firstMarking Q ∘ Sum.map μ d)) 2 = discParts Q μ by
      simp [legParts, discParts, firstMarking, ← univ_disjSum_univ, Multiset.disjSum,
        Multiset.filter_map, Function.comp_def, -Fin.univ_val_map],
    show legParts (univ.val.map (firstMarking Q ∘ Sum.map μ d)) 0 = univ.val.map d by
      simp [legParts, firstMarking, ← univ_disjSum_univ, Multiset.disjSum, Multiset.filter_map,
        Function.comp_def, -Fin.univ_val_map],
    amplitude_eq_shiftedPairing, discFunction]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show -(1 + algebraMap ℚ ℂ (framings P Q 0 2)) = (P : ℂ) / Q by
      simp [framings, tangentWeights]; field_simp; ring,
    show algebraMap ℚ ℂ (framings P Q 0 0) = edgeFraming P Q by
      simp [framings, tangentWeights, edgeFraming]
      rw [← neg_add_rev, neg_div, div_neg]]

/-- **The amplitude at `p₁`.** -/
theorem markingAmplitude_second (hP : 0 < P) (hQ : 0 < Q) (d : Fin e → ℕ) :
    laurentMap (algebraMap ℚ ℂ)
        (markingAmplitude (framings P Q 1) (univ.val.map (secondMarking ∘ d))) =
      HahnSeries.C (legSign (univ.val.map d)) *
        eval (fun j => pointValues ⊥ (j + 1))
          (framing (edgeFraming P Q) (powerProduct (univ.val.map d))) := by
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have hS : ((P : ℂ) + Q) ≠ 0 := by exact_mod_cast (show P + Q ≠ 0 by omega)
  rw [map_markingAmplitude, markingAmplitude,
    show legParts (univ.val.map (secondMarking ∘ d)) 1 = 0 by
      simp [legParts, secondMarking, Multiset.filter_map, Function.comp_def, -Fin.univ_val_map],
    show legParts (univ.val.map (secondMarking ∘ d)) 2 = 0 by
      simp [legParts, secondMarking, Multiset.filter_map, Function.comp_def, -Fin.univ_val_map],
    show legParts (univ.val.map (secondMarking ∘ d)) 0 = univ.val.map d by
      simp [legParts, secondMarking, Multiset.filter_map, Function.comp_def, -Fin.univ_val_map],
    amplitude_eq_shiftedPairing]
  rw [framing_powerProduct_zero, shiftedPairing_comm, Homfly.TorusKnot.shiftedPairing_one]
  rw [show -(1 + algebraMap ℚ ℂ (framings P Q 1 0)) = edgeFraming P Q by
    simp [framings, tangentWeights, edgeFraming]; field_simp; ring]

/-- The weight of the degrees of edges as a cycle type. -/
theorem prod_inv_factorial_mul_prod_pow {N J : ℕ} (hJ : J ≤ N) {ν : ℕ →₀ ℕ}
    (hν : ν ∈ cycleTypes J) :
    algebraMap ℚ (LaurentSeries ℂ) (∏ k : Fin N, ((ν k).factorial : ℚ)⁻¹) *
        ∏ k : Fin N, (HahnSeries.C (-1 / (((k : ℕ) + 1 : ℕ) : ℂ)) : LaurentSeries ℂ) ^ ν k =
      (-1) ^ Finsupp.degree ν * (cycleTypeCentralizer ν : LaurentSeries ℂ)⁻¹ := by
  have hsub : ν.support ⊆ range N := fun j hj => by
    have h3 := Finsupp.weight_apply partWeight ν
    rw [mem_cycleTypes.1 hν] at h3
    have h4 : ν j • partWeight j ≤ J := by
      rw [h3, Finsupp.sum]
      exact single_le_sum (f := fun i => ν i • partWeight i) (fun _ _ => Nat.zero_le _) hj
    have h5 : partWeight j ≤ ν j • partWeight j :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hj))
    rw [mem_range]
    simp only [partWeight] at h4 h5
    omega
  have hq : algebraMap ℚ (LaurentSeries ℂ) = HahnSeries.C.comp (algebraMap ℚ ℂ) :=
    RingHom.ext_rat _ _
  have hz : (cycleTypeCentralizer ν : LaurentSeries ℂ) =
      HahnSeries.C (cycleTypeCentralizer ν : ℂ) := (map_natCast _ _).symm
  rw [hq, RingHom.comp_apply, hz, ← map_inv₀, show (-1 : LaurentSeries ℂ) ^ Finsupp.degree ν =
    HahnSeries.C ((-1 : ℂ) ^ Finsupp.degree ν) by rw [map_pow, map_neg, map_one]]
  simp only [← map_pow, ← map_prod, ← map_mul]
  refine congrArg HahnSeries.C ?_
  rw [cycleTypeCentralizer, Finsupp.degree_apply, ← prod_pow_eq_pow_sum, Finsupp.prod,
    Nat.cast_prod, ← prod_inv_distrib, ← prod_mul_distrib, map_prod, ← prod_mul_distrib,
    prod_subset hsub (fun j _ hj => by simp [Finsupp.notMem_support_iff.1 hj]),
    ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun k _ => ?_
  rw [map_inv₀, map_natCast, div_pow]
  push_cast
  ring

/-- **The sum over the edges** of total degree `J`. -/
theorem sum_edges_amplitude_eq (hP : 0 < P) (hQ : 0 < Q) (μ : Fin n → ℕ) {N J : ℕ}
    (hJ : J ≤ N) :
    ∑ e ∈ range (J + 1), algebraMap ℚ (LaurentSeries ℂ) (e.factorial : ℚ)⁻¹ *
        ∑ d : Fin e → Fin N with ∑ x, ((d x : ℕ) + 1) = J,
          HahnSeries.C (∏ x, (-1 : ℂ) ^ ((d x : ℕ) + 1) / (((d x : ℕ) + 1 : ℕ) : ℂ)) *
            laurentMap (algebraMap ℚ ℂ)
              (markingAmplitude (framings P Q 0)
                  (univ.val.map (firstMarking Q ∘ Sum.map μ fun x => (d x : ℕ) + 1)) *
                markingAmplitude (framings P Q 1)
                  (univ.val.map (secondMarking ∘ fun x => (d x : ℕ) + 1))) =
      HahnSeries.C (legSign (discParts Q μ)) * PowerSeries.coeff J
        (PowerSeries.mk (fun m => completeOfPowerSum
            (fun k => -(pointValues ⊥ k * pointValues ⊥ k : LaurentSeries ℂ)) m) *
          eval₂ PowerSeries.C
            (fun j => PowerSeries.C (pointValues ⊥ (j + 1)) * (1 - PowerSeries.X ^ (j + 1)))
            (discFunction P Q μ)) := by
  classical
  rw [← mk_sum_legAmplitude_mul_shiftedPairing (edgeFraming P Q), PowerSeries.coeff_mk, mul_sum]
  set Φ : (ℕ →₀ ℕ) → LaurentSeries ℂ := fun ν => HahnSeries.C (legSign (discParts Q μ)) *
    (GopakumarVafa.legAmplitude (edgeFraming P Q) (pointValues ⊥) ν *
      shiftedPairing (pointValues ⊥) (pointValues ⊥) (discFunction P Q μ)
        (framing (edgeFraming P Q) (monomial ν 1))) with hΦ
  refine Eq.trans ?_ ((sum_tuples_eq_sum_cycleTypes (N := N)
    (fun k => HahnSeries.C (-1 / (((k : ℕ) + 1 : ℕ) : ℂ))) Φ hJ).trans
      (sum_congr rfl fun ν hν => ?_))
  · refine sum_congr rfl fun e _ => congrArg _ (sum_congr rfl fun d _ => ?_)
    have hmon : (powerProduct (univ.val.map fun x => (d x : ℕ) + 1) :
        MvPolynomial ℕ (LaurentSeries ℂ)) = monomial (tupleType d) 1 := by
      rw [powerProduct_eq_monomial, tupleType, sum_eq_multiset_sum, Multiset.map_map]
      simp
    have hsign : (∏ x, (-1 : ℂ) ^ ((d x : ℕ) + 1) / (((d x : ℕ) + 1 : ℕ) : ℂ)) *
        legSign (univ.val.map fun x => (d x : ℕ) + 1) =
          ∏ x, (-1 : ℂ) / (((d x : ℕ) + 1 : ℕ) : ℂ) := by
      rw [legSign, Multiset.map_map, ← prod_eq_multiset_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun x _ => ?_
      have h1 : ((-1 : ℂ) ^ (d x : ℕ)) * (-1) ^ (d x : ℕ) = 1 := by rw [← mul_pow]; norm_num
      rw [Function.comp_apply, Nat.add_sub_cancel, pow_succ]
      linear_combination (-(1 : ℂ) / (((d x : ℕ) + 1 : ℕ) : ℂ)) * h1
    rw [map_mul, markingAmplitude_first hP hQ, markingAmplitude_second hP hQ, hmon,
      ← map_prod HahnSeries.C, ← hsign, map_mul, hΦ]
    simp only [GopakumarVafa.legAmplitude]
    ring
  · rw [prod_inv_factorial_mul_prod_pow hJ hν, hΦ]
    ring

end GromovWitten.TorusKnotBrane

end
