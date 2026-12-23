/-
The symmetrically coloured invariants of the right-handed trefoil.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilMinimal
import Canon.Lemmas.Homfly.SymmetricColoured.ValueFormula
import Canon.Lemmas.QuantumInvariant.RightTrefoilValue

/-!
# The values of the right-handed trefoil

The right-handed trefoil with framing `3` is the closure of the cube of the generator on two
strands.  For `sl_(m + 1)` and the colour `S^r` a change of framing by `-3` multiplies the state sum
of that word by `v ^ (-3 (r ^ 2 + r m))` in all, which is `a ^ (-3 r) v ^ (-3 r (r - 1))` at
`a = v ^ (m + 1)`.  So by interpolation the unreduced invariants are `Homfly.SymColour.trefoilSeq`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.isLinkValue_eq_writhe_mul_colouredSum`: the state sum of a word of any writhe;
* `Homfly.SymColour.isSatelliteValue_rightTrefoil`: the values;
* `Homfly.SymColour.eq_trefoilSeq`: the invariants of the trefoil.
-/

noncomputable section

open MvPolynomial QuantumGroup QuantumInvariant Finset
open scoped Manifold

namespace Homfly.SymColour

/-- The Casimir exponent of `S^r` of `sl_(m + 1)`. -/
theorem scaledCasimir_symmetric (m r : ℕ) :
    IsKnotValue.scaledCasimir (CartanDatum.typeA m)
        (fun i : Fin m => if (i : ℕ) = 0 then (r : ℤ) else 0) =
      (m : ℤ) * r * r + m * (m + 1) * r := by
  set c : Fin (m + 1) → ℤ := Pi.single 0 (r : ℤ) with hc
  have hw : CartanDatum.typeAWeight m c = fun i : Fin m => if (i : ℕ) = 0 then (r : ℤ) else 0 := by
    funext i
    rw [CartanDatum.typeAWeight_apply, hc, Pi.single_apply, Pi.single_apply,
      if_neg (Fin.succ_ne_zero i), sub_zero]
    exact if_congr (by simp [Fin.ext_iff]) rfl rfl
  rw [IsKnotValue.scaledCasimir, ← hw, CartanDatum.scaledWeightForm_typeAWeight_casimir]
  simp only [hc, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, Fin.val_zero,
    Nat.cast_zero, mul_zero, sub_zero]
  ring

/-- **The state sum of a word of any writhe.**  The link value of a knot coloured by `S^r` and
presented by a word is `s ^ (- r ^ 2 writhe)` times `colouredSum`. -/
theorem isLinkValue_eq_writhe_mul_colouredSum
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {k : ℕ}
    {w : List (Fin (k - 1) × Bool)} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hfc : Braid.IsFramedClosure w L e)
    (hcyc : ∀ i j : Fin k, (Braid.strandPerm w).SameCycle i j)
    {m : ℕ} {r : ℕ} {K : Type*} [Field K] [CharZero K] {s : Kˣ} {y : K}
    (hy : IsLinkValue (CartanDatum.typeA m) s L (fun _ i => if (i : ℕ) = 0 then (r : ℤ) else 0) y) :
    y = ((s ^ (-((r : ℤ) ^ 2) * wordWrithe w) : Kˣ) : K) *
      colouredSum (s ^ (CartanDatum.typeA m).index)
        ((s ^ (CartanDatum.typeA m).index) ^ ((m + 1 : ℕ) : ℤ)) r w := by
  obtain ⟨hs, -, -, -, -, -, -, -, -, -, w₀, hw₀, -⟩ := id hy
  have : Nonempty (Mono m r) := ⟨Mono.top m r⟩
  have hρ := isHighestWeightSum_symRep (m := m) (n := r) s (not_isOfFinOrder_index s hs)
  rw [isLinkValue_eq_wordTrace hfc hcyc hy (symRep m r s) hρ hw₀]
  set d : Kˣ := s ^ (-((r : ℤ) ^ 2) * wordWrithe w) with hd
  have hq := pow_index_pow_ne_one _ s (CartanDatum.isFiniteType_typeA m) hs
  obtain ⟨hE, hF, hK, -⟩ :=
    isBraiding_braiding (CartanDatum.typeA m) s hq (symRep m r s) _ hρ w₀ hw₀
  have hcomm : ∀ x, Commute (((d⁻¹ : Kˣ) : K) •
      IsLinkValue.wordOp (braiding (CartanDatum.typeA m) s (symRep m r s) (symRep m r s) w₀) w)
      (tensorPowRep (CartanDatum.typeA m) s (symRep m r s) k x) := fun x =>
    ((isIntertwiner_wordOp hE hF hK w).commute_tensorPowRep x).smul_left _
  have h := trace_twoRho_mul_eq_colouredSum two_ne_zero hs
    (iSup_weightVectors_tensorPowRep (hρ.iSup_weightVectors_eq_top hq) k) hcomm (n := r) w
    (fun c hc => by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_weightProj_mul_wordOp_symRep hs hw₀ w hc, ← mul_assoc, ← hd, Units.inv_mul, one_mul])
    (fun μ hμ => exists_content_of_singularVectors_ne_bot hs μ hμ)
  rw [← h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul,
    wordTrace, ← tensorPowRep_K]

/-- **The satellite values of the right-handed trefoil.** -/
theorem isSatelliteValue_rightTrefoil {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : L'.toLink = Knot.rightTrefoil) (hsl : L'.IsSelfLinkingNumber 0) {r : ℕ} {y : AQField}
    (hy : IsSatelliteValue 1 AQField.a⁻¹ AQField.q L' (symmetricColour r) y) :
    y = trefoilSeq AQField.a AQField.q r := by
  have hv := zpow_ne_one_of_independent independent_AQField
  rw [← colouredSum_trefoil hv (shiftBrc_ne_zero independent_AQField (-1)) (0 : Fin (2 - 1))]
  refine eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero with ht
  have ht0 := QuantumInvariant.not_isOfFinOrder_of_transcendental t transcendental_t.1
  obtain ⟨y₀, hy₀⟩ := QuantumInvariant.exists_isLinkValue (CartanDatum.typeA B) t
    (CartanDatum.isFiniteType_typeA B) ht0 ⟨Knot.rightTrefoil.toSphere, fun _ => 0⟩ _
    (fun _ => isDominant_rows (symmetricColour r) B)
  have hspec := specialises_linkValue hL hsl hy
    ((colLen_symmetricColour r).trans (by omega)) rfl hy₀
  refine ⟨_, _, y₀, ?_, ?_, hspec, ?_⟩
  · rw [Units.val_pow_eq_pow_val]
    exact transcendental_t.2.pow B.succ_pos
  · simp only [Int.natAbs_natCast]
    omega
  · rw [weight_symmetricColour] at hy₀
    have h3 := hy₀.of_framing fun _ => 3
    have hy' := isLinkValue_eq_writhe_mul_colouredSum Braid.isFramedClosure_rightTrefoil
      (by decide) h3
    have hwr : wordWrithe ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) = 3 := by
      decide
    rw [Fin.prod_univ_one, scaledCasimir_symmetric, hwr, ← zpow_mul] at hy'
    have hidx : (CartanDatum.typeA B).index = ((B : ℤ) + 1) := CartanDatum.index_typeA B
    rw [hidx] at hy'
    set u : (RatFunc ℚ)ˣ := t ^ (B + 1) with hu
    have hu' : t ^ ((B : ℤ) + 1) = u := by rw [hu, ← zpow_natCast]; push_cast; rfl
    rw [hu'] at hy'
    have hy₀' : y₀ = ((u ^ (((B + 1 : ℕ) : ℤ) * (-3 * r) + -3 * r * (r - 1)) : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) * colouredSum u (u ^ ((B + 1 : ℕ) : ℤ)) r
          ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) := by
      refine mul_left_cancel₀ (Units.ne_zero
        (t ^ (((B : ℤ) * r * r + B * (B + 1) * r) * ((3 : ℤ) - 0)))) (hy'.trans ?_)
      simp only [← mul_assoc, ← Units.val_mul, ← hu', ← zpow_mul, ← zpow_add]
      congr 3
      push_cast
      ring
    rw [hy₀']
    exact (specialises_zpow_mul _ _ _ _).mul (specialises_colouredSum (specialises_q _ _)
      (specialises_a _ _) (fun h => ht0 (h.of_pow B.succ_ne_zero)) r _)

/-- **The invariants of the right-handed trefoil.** -/
theorem eq_trefoilSeq {P : ℕ → AQField} (hP : IsSymmetricColouredHomfly Knot.rightTrefoil P) :
    P = trefoilSeq AQField.a AQField.q := by
  funext r
  obtain ⟨L', hL, hsl, hy⟩ := hP r
  exact isSatelliteValue_rightTrefoil hL (hsl 0 L' rfl rfl) hy

/-- The right-handed trefoil has exactly one sequence of symmetrically coloured invariants. -/
theorem existsUnique_isSymmetricColouredHomfly_rightTrefoil :
    ∃! P, IsSymmetricColouredHomfly Knot.rightTrefoil P := by
  obtain ⟨P, hP⟩ := exists_isSymmetricColouredHomfly Knot.rightTrefoil
  exact ⟨P, hP, fun P' hP' => (eq_trefoilSeq hP').trans (eq_trefoilSeq hP).symm⟩

end Homfly.SymColour

end
