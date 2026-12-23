/-
The parts of low degree of the Kontsevich integrals of knots that differ in slabs cancel.
-/
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.ChordDiagram.Order
import Canon.Lemmas.Kontsevich.Integrand
import Canon.Lemmas.Vassiliev.Cube

/-!
# Cancellation of the Kontsevich integral over slabs

A family of `2 ^ k` knots with one height function, which differ from one another only inside
`k` horizontal slabs with pairwise disjoint ranges of heights, the `l`-th coordinate of the index
deciding the knot in the `l`-th slab: the alternating sum of the Kontsevich integrals of the
family has no term of degree less than `k`. This is the analytic half of the fact that the
coefficients of the Kontsevich integral are Vassiliev invariants.

## Main results

* `Kontsevich.sum_term_eq_zero_of_slabs`: the cancellation.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram MeasureTheory

/-- **Cancellation over slabs.**  Let `M ε` be knots in `ℝ³` indexed by the sequences `ε` of
`k` truth values, all with the same height function, and let `slab l` be `k` pairwise disjoint
sets of heights such that exchanging `ε l` changes neither the complex coordinate of `M ε` nor
its derivative at the points whose height is outside `slab l`. If the Kontsevich integrals of
the knots `M ε` converge, then for `m < k` the alternating sum over `ε` of their parts of degree
`m` vanishes: among `m` levels some slab holds none, and exchanging its truth value does not
change the integrand. -/
theorem sum_term_eq_zero_of_slabs {k : ℕ}
    (M : (Fin k → Bool) →
      Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (slab : Fin k → Set ℝ) (hh : ∀ ε ε', (M ε).height = (M ε').height)
    (hdisj : ∀ l l', l ≠ l' → Disjoint (slab l) (slab l'))
    (hdep : ∀ (l : Fin k) (ε : Fin k → Bool) (s : ℝ), (M ε).height 0 s ∉ slab l →
      integral.planar (M (Vassiliev.Cube.flip l ε)) 0 s = integral.planar (M ε) 0 s ∧
        deriv (integral.planar (M (Vassiliev.Cube.flip l ε)) 0) s =
          deriv (integral.planar (M ε) 0) s)
    (hconv : ∀ ε, integral.IsConvergent (M ε)) {m : ℕ} (hm : m < k) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      integral.term (M ε) m = 0 := by
  classical
  -- the integrands cancel at every sequence of levels
  have hpt : ∀ (D : OnCircles 1) (τ : Fin m → ℝ), ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ Vassiliev.Cube.numFalse ε • integral.integrand (M ε) m D τ = 0 := by
    intro D τ
    obtain ⟨l, hl⟩ : ∃ l, ∀ j, τ j ∉ slab l := by
      by_contra hcon
      simp only [not_exists, not_forall, not_not] at hcon
      choose f hf using hcon
      have hinj : Function.Injective f := by
        intro l l' hll
        by_contra hne
        exact Set.disjoint_left.1 (hdisj l l' hne) (hf l) (hll ▸ hf l')
      have h := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at h
      omega
    have hflip : ∀ ε, integral.integrand (M (Vassiliev.Cube.flip l ε)) m D τ =
        integral.integrand (M ε) m D τ := by
      intro ε
      have hs : ∀ p, integral.sign (M (Vassiliev.Cube.flip l ε)) p = integral.sign (M ε) p :=
        fun p => integral.sign_congr (hh _ _) p
      unfold integral.integrand
      rw [integral.pairings_congr (hh (Vassiliev.Cube.flip l ε) ε)]
      refine finsum_mem_congr rfl fun P hP => ?_
      unfold integral.weight
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hs, hs]
      congr 1
      obtain ⟨-, -, h1, h2, -⟩ := hP.1 j
      have e1 : (P j).1.1 = 0 := Subsingleton.elim _ _
      have e2 : (P j).2.1 = 0 := Subsingleton.elim _ _
      rw [e1] at h1
      rw [e2] at h2
      have hA := hdep l ε (P j).1.2 (by rw [h1]; exact hl j)
      have hB := hdep l ε (P j).2.2 (by rw [h2]; exact hl j)
      unfold integral.chordForm integral.slope
      rw [e1, e2, hA.1, hA.2, hB.1, hB.2, hh (Vassiliev.Cube.flip l ε) ε]
    have h := Vassiliev.Cube.sum_flip (fun ε => integral.integrand (M ε) m D τ) l
    simp only [hflip] at h
    exact self_eq_neg.1 h
  -- the coefficients of the diagrams without isolated chord cancel
  have hcoef : ∀ D : OnCircles 1, ¬ D.HasIsolatedChord → ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ Vassiliev.Cube.numFalse ε • integral.coefficient (M ε) m D = 0 := by
    intro D hD
    have hlev : ∀ ε, integral.levels (M ε) m = integral.levels (M fun _ => true) m := fun ε =>
      integral.levels_congr (hh ε _) m
    have hint : ∀ ε, IntegrableOn (integral.integrand (M ε) m D)
        (integral.levels (M fun _ => true) m) := fun ε => hlev ε ▸ hconv ε m D hD
    have h1 : ∀ ε : Fin k → Bool,
        (-1 : ℤ) ^ Vassiliev.Cube.numFalse ε • integral.coefficient (M ε) m D =
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
            ∫ τ in integral.levels (M fun _ => true) m,
              (((-1 : ℤ) ^ Vassiliev.Cube.numFalse ε : ℤ) : ℂ) *
                integral.integrand (M ε) m D τ := by
      intro ε
      rw [integral.coefficient_eq, hlev ε, zsmul_eq_mul, MeasureTheory.integral_const_mul]
      ring
    simp only [h1]
    rw [← Finset.mul_sum, ← integral_finsetSum (f := fun (ε : Fin k → Bool) τ =>
      (((-1 : ℤ) ^ Vassiliev.Cube.numFalse ε : ℤ) : ℂ) * integral.integrand (M ε) m D τ) _
      fun ε _ => (hint ε).integrable.const_mul _]
    have h0 : ∀ τ : Fin m → ℝ, ∑ ε : Fin k → Bool,
        (((-1 : ℤ) ^ Vassiliev.Cube.numFalse ε : ℤ) : ℂ) * integral.integrand (M ε) m D τ = 0 := by
      intro τ
      have h := hpt D τ
      simp only [zsmul_eq_mul] at h
      exact h
    simp only [h0]
    simp
  -- the terms
  have hterm : ∀ ε, integral.term (M ε) m = ∑ D ∈ (OnCircles.finite_order 1 m).toFinset,
      integral.coefficient (M ε) m D • ReducedSpace.of ℂ D := fun ε =>
    finsum_mem_eq_finite_toFinset_sum _ _
  show ∑ ε : Fin k → Bool, (-1 : ℤ) ^ Vassiliev.Cube.numFalse ε • integral.term (M ε) m = 0
  simp only [hterm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun D _ => ?_
  by_cases hD : D.HasIsolatedChord
  · simp [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD]
  · have h2 : ∀ ε : Fin k → Bool, (-1 : ℤ) ^ Vassiliev.Cube.numFalse ε •
        integral.coefficient (M ε) m D • ReducedSpace.of ℂ D =
          ((-1 : ℤ) ^ Vassiliev.Cube.numFalse ε • integral.coefficient (M ε) m D) •
            ReducedSpace.of ℂ D := fun ε => (smul_assoc _ _ _).symm
    simp only [h2]
    rw [← Finset.sum_smul, hcoef D hD, zero_smul]

end Kontsevich
