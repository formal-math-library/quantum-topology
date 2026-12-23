import Canon.Aarhus.Proofs.GaussWick
import Canon.Lemmas.Links2.Proofs.Jacobi.ColourPairing

/-!
# Wick sums and the pairing with dual struts

The proofs join all legs of a graph in pairs, in all possible ways; a pair of legs of the colours
`a` and `b` weighs `B a b`, and a circle without vertices counts as a scalar `δ`. The official
pairing `Jacobi.strutPairing A` glues the legs through struts weighted by `-A` and drops the
circles. For `A = -B` and `δ = 0` these are the same sums.

* `Published2.Links.WickSum.wick_eq_strutPairing`: the comparison for coloured open diagrams.
* `Published2.Links.WickSum.wick_eq_glueThroughStruts`: the comparison for graphs some of whose
  components have no legs.
-/

noncomputable section

open Jacobi Jacobi.GaussianParts Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace Published2.Links.WickSum

variable {K : Type} [Field K] [CharZero K] {p : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
  (φ : LeggedSpace K Empty →ₗ[K] M) (B : Matrix (Colour p) (Colour p) K)

/-- Bijections of the legs with the ends of struts, in the two senses. -/
def endsEquiv (L : Type) (m : ℕ) : (Fin m × Bool ≃ L) ≃ (L ≃ Fin m × Fin 2) where
  toFun e := e.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv.symm)
  invFun e := (e.trans ((Equiv.refl _).prodCongr finTwoEquiv)).symm
  left_inv e := Equiv.ext fun x => by simp [Prod.map]
  right_inv e := Equiv.ext fun x => by simp [Prod.map]

/-- **Wick sums**, for graphs with any components. -/
theorem wick_eq_glueThroughStruts {L : Type} [Fintype L] [DecidableEq L] (c : L → Colour p)
    (u : Space K L) :
    wick φ 0 B c (Space.legged K L u) =
      φ (Space.legged K Empty (glueThroughStruts (-B) c u)) := by
  classical
  rw [glueThroughStruts]
  set m := Fintype.card L / 2
  rw [wick, LinearMap.sum_apply, Finset.sum_eq_single m]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, wickTerm_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply]
    rw [map_smul, map_smul, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine (Finset.sum_equiv (endsEquiv L m) (fun _ => by simp) fun e _ => ?_).symm
    set σ := LegPairing.congr (endsEquiv L m e).symm (LeggedGraph.strutPairing m)
    have : IsEmpty {l // σ.1 l = l} := ⟨fun l => σ.2.2 l.1 l.2⟩
    have hσ : strutLegPairs e = ⟨σ.1, fun l => σ.2.1 l⟩ := Subtype.ext (funext fun l => by
      obtain ⟨x, rfl⟩ := (endsEquiv L m e).symm.surjective l
      refine Eq.trans ?_ (LegPairing.congr_apply ..).symm
      change e (flipEnds (e.symm (e (x.1, finTwoEquiv x.2)))) =
        e (x.1, finTwoEquiv (Equiv.swap 0 1 x.2))
      rw [e.symm_apply_apply]
      exact congrArg (fun b => e (x.1, b))
        ((by decide : ∀ k : Fin 2, (!finTwoEquiv k) = finTwoEquiv (Equiv.swap 0 1 k)) x.2))
    rw [ColourPairing.joinLegsCls_legged, ← closeUp_strutLegPairs, hσ, closeUp_of_ne, map_smul,
      map_smul, smul_smul, smul_smul]
    refine congrArg (· • _) ?_
    have hprod : ∏ j, (-B) (c (e (j, false))) (c (e (j, true))) =
        (-1) ^ m * ∏ j, B (c (e (j, false))) (c (e (j, true))) := by
      simp [Finset.prod_neg]
    have hc : (-2 : K)⁻¹ ^ m / m.factorial * (-1) ^ m = gaussCoeff K m := by
      rw [gaussCoeff, map_div₀, map_one, map_mul, map_natCast, map_pow, map_ofNat,
        show (-2 : K)⁻¹ = (-1) * 2⁻¹ by ring, mul_pow, inv_pow]
      field_simp
      simp [← pow_mul]
    rw [hprod, ← mul_assoc, hc]
    rfl
  · intro j _ hj
    by_cases h2 : Fintype.card L = 2 * j
    · exact absurd (by omega) hj
    · rw [wickTerm_eq_zero _ _ _ h2, smul_zero, LinearMap.zero_apply]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_self _ _))) h

/-- **Wick sums and the pairing with dual struts**: for every coloured open diagram `D` and every
linear map `φ`, the Wick sum of the proofs for the weights `B`, in which a circle counts zero, is
`φ` of the official pairing for the matrix `-B`. -/
theorem wick_eq_strutPairing (D : TangleDiagram (Colour p)) :
    wick φ 0 B D.site (Space.legged K D.L (D.graph.cls K)) =
      φ (Space.legged K Empty (Jacobi.strutPairing (-B) (TangleSpace.of K (colourKinds p) D))) := by
  rw [wick_eq_glueThroughStruts, Jacobi.strutPairing, TangleSpace.lift_of]

end Published2.Links.WickSum
