/-
The symmetrically coloured invariants of the left-handed trefoil.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilValue
import Canon.Lemmas.QuantumInvariant.UnknotValue

/-!
# The values of the left-handed trefoil

The left-handed trefoil with framing `-3` is the closure of the inverse cube of the generator on
two strands, so its unreduced invariants are `a ^ (3 r) q ^ (3 r (r - 1))` times the coloured sum
of that word.  In colour one the inverse generator is computed on the four states.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.eq_leftTrefoil_colouredSum`: the invariants as coloured sums;
* `Homfly.SymColour.colouredSum_inv_cube_one`: the coloured sum in colour one.
-/

noncomputable section

open MvPolynomial QuantumGroup QuantumInvariant Finset
open scoped Manifold

namespace Homfly.SymColour

/-- **The invariants of the left-handed trefoil as coloured sums.** -/
theorem eq_leftTrefoil_colouredSum {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly Knot.leftTrefoil P) (r : ℕ) :
    P r = ((AQField.a ^ (3 * (r : ℤ)) * AQField.q ^ (3 * (r : ℤ) * ((r : ℤ) - 1)) : AQFieldˣ) :
        AQField) *
      colouredSum AQField.q AQField.a r
        ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) := by
  obtain ⟨L', hL, hsl, hy⟩ := hP r
  refine eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero with ht
  have ht0 := QuantumInvariant.not_isOfFinOrder_of_transcendental t transcendental_t.1
  obtain ⟨y₀, hy₀⟩ := QuantumInvariant.exists_isLinkValue (CartanDatum.typeA B) t
    (CartanDatum.isFiniteType_typeA B) ht0 ⟨Knot.leftTrefoil.toSphere, fun _ => 0⟩ _
    (fun _ => isDominant_rows (symmetricColour r) B)
  have hspec := specialises_linkValue hL (hsl 0 L' rfl rfl) hy
    ((colLen_symmetricColour r).trans (by omega)) rfl hy₀
  refine ⟨_, _, y₀, ?_, ?_, hspec, ?_⟩
  · rw [Units.val_pow_eq_pow_val]
    exact transcendental_t.2.pow B.succ_pos
  · simp only [Int.natAbs_natCast]
    omega
  · rw [weight_symmetricColour] at hy₀
    have h3 := hy₀.of_framing fun _ => -3
    have hy' := isLinkValue_eq_writhe_mul_colouredSum Braid.isFramedClosure_leftTrefoil
      (by decide) h3
    have hwr : wordWrithe ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) =
        -3 := by
      decide
    rw [Fin.prod_univ_one, scaledCasimir_symmetric, hwr, ← zpow_mul] at hy'
    have hidx : (CartanDatum.typeA B).index = ((B : ℤ) + 1) := CartanDatum.index_typeA B
    rw [hidx] at hy'
    set u : (RatFunc ℚ)ˣ := t ^ (B + 1) with hu
    have hu' : t ^ ((B : ℤ) + 1) = u := by rw [hu, ← zpow_natCast]; push_cast; rfl
    rw [hu'] at hy'
    have hy₀' : y₀ = ((u ^ (((B + 1 : ℕ) : ℤ) * (3 * r) + 3 * r * (r - 1)) : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) * colouredSum u (u ^ ((B + 1 : ℕ) : ℤ)) r
          ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) := by
      refine mul_left_cancel₀ (Units.ne_zero
        (t ^ (((B : ℤ) * r * r + B * (B + 1) * r) * ((-3 : ℤ) - 0)))) (hy'.trans ?_)
      simp only [← mul_assoc, ← Units.val_mul, ← hu', ← zpow_mul, ← zpow_add]
      congr 3
      push_cast
      ring
    rw [hy₀']
    exact (specialises_zpow_mul _ _ _ _).mul (specialises_colouredSum (specialises_q _ _)
      (specialises_a _ _) (fun h => ht0 (h.of_pow B.succ_ne_zero)) r _)

variable {K : Type*} [Field K] {v : Kˣ}

private theorem support_twoMono_zero : (twoMono 1 0).support ⊆ {0} := by
  intro c hc
  rw [Finsupp.mem_support_iff, twoMono_apply] at hc
  rw [Finset.mem_singleton]
  split_ifs at hc <;> omega

/-- The inverse braiding at a highest first monomial. -/
private theorem symBraidInv_zero (a : ℕ →₀ ℕ) :
    symBraidInv v (twoMono 1 0) a =
      Finsupp.single (a, twoMono 1 0) ((v ^ (-(a 0 : ℤ)) : Kˣ) : K) := by
  rw [symBraidInv, if_pos support_twoMono_zero]
  simp [twoMono_apply]

/-- The inverse braiding at the pair of colours `(1, 0)`. -/
private theorem symBraidInv_one (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1) :
    symBraidInv v (twoMono 1 1) (twoMono 1 0) =
      Finsupp.single (twoMono 1 0, twoMono 1 1) 1 +
        Finsupp.single (twoMono 1 1, twoMono 1 0) (((v⁻¹ : Kˣ) : K) - v) := by
  have hq : qInt v 1 = 1 := by
    rw [qInt, zpow_one, zpow_neg_one, div_self]
    intro h
    exact hv 2 two_ne_zero (by
      rw [zpow_two]
      nth_rw 2 [Units.ext (sub_eq_zero.1 h)]
      exact mul_inv_cancel v)
  have hsupp : (twoMono 1 1).support = {1} := by
    ext c
    rw [Finsupp.mem_support_iff, twoMono_apply, Finset.mem_singleton]
    split_ifs <;> omega
  have hlast : lastStep (twoMono 1 1) = 0 := by simp [lastStep, hsupp]
  have hraise : raiseMono 0 (twoMono 1 1) = twoMono 1 0 := by
    ext c
    simp [raiseMono, twoMono_apply, Finsupp.single_apply]
    split_ifs <;> omega
  rw [symBraidInv, if_neg (by simp [hsupp])]
  simp only [hlast, hraise, symBraidInv_zero, lowerMono_twoMono zero_lt_one]
  simp [lowerPair, Finsupp.linearCombination_single, twoMono_apply, rootDegree, hq,
    lowerMono_twoMono zero_lt_one, smul_add, smul_sub, Finsupp.smul_single, -Finsupp.single_mul]
  abel

private theorem symSite_false (p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) :
    symSite v ((0 : Fin (2 - 1)), false) (Finsupp.single (stateOf p) 1) =
      Finsupp.mapDomain stateOf (symBraidInv v p.1 p.2) := by
  rw [symSite, Finsupp.linearCombination_single, one_smul, if_neg (by simp)]
  simp only [stateOf, siteLeft, siteRight]
  congr 1
  funext x
  funext j
  fin_cases j <;> simp [stateOf]

/-- **The inverse cube in colour one.** -/
theorem colouredSum_inv_cube_one {a : Kˣ} (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1)
    (hS : shiftBrc a v (-1) ≠ 0) :
    colouredSum v a 1 ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) =
      ((v ^ (-3 : ℤ) : Kˣ) : K) *
          (QHolonomic.brc v 3 * torusFactor a v 3 * torusFactor a v 0 / shiftBrc a v (-1)) -
        ((v ^ (3 : ℤ) : Kˣ) : K) *
          (QHolonomic.brc v 1 * torusFactor a v 2 * torusFactor a v 1 / shiftBrc a v (-1)) := by
  classical
  set w : List (Fin (2 - 1) × Bool) := [(0, false), (0, false), (0, false)] with hw
  set d : K := ((v⁻¹ : Kˣ) : K) - v with hd
  have key : ∀ i j : ℕ, symSite v ((0 : Fin (2 - 1)), false)
      (Finsupp.single (stateOf (twoMono 1 i, twoMono 1 j)) (1 : K)) =
        Finsupp.mapDomain stateOf (symBraidInv v (twoMono 1 i) (twoMono 1 j)) :=
    fun i j => symSite_false _
  have h00 : symSite v ((0 : Fin (2 - 1)), false)
      (Finsupp.single (stateOf (twoMono 1 0, twoMono 1 0)) (1 : K)) =
        ((v⁻¹ : Kˣ) : K) • Finsupp.single (stateOf (twoMono 1 0, twoMono 1 0)) (1 : K) := by
    rw [key, symBraidInv_zero, Finsupp.mapDomain_single]
    simp [twoMono_apply, Finsupp.smul_single]
  have h01 : symSite v ((0 : Fin (2 - 1)), false)
      (Finsupp.single (stateOf (twoMono 1 0, twoMono 1 1)) (1 : K)) =
        Finsupp.single (stateOf (twoMono 1 1, twoMono 1 0)) (1 : K) := by
    rw [key, symBraidInv_zero, Finsupp.mapDomain_single]
    simp [twoMono_apply]
  have h10 : symSite v ((0 : Fin (2 - 1)), false)
      (Finsupp.single (stateOf (twoMono 1 1, twoMono 1 0)) (1 : K)) =
        Finsupp.single (stateOf (twoMono 1 0, twoMono 1 1)) (1 : K) +
          d • Finsupp.single (stateOf (twoMono 1 1, twoMono 1 0)) (1 : K) := by
    rw [key, symBraidInv_one hv, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hne : stateOf (twoMono 1 0, twoMono 1 1) ≠ stateOf (twoMono 1 1, twoMono 1 0) := fun h =>
    zero_ne_one (twoMono_injective (Prod.ext_iff.1 (stateOf_injective h)).1)
  have hW0 : weightTraceInt v 1 w ![((2 * 1 - 0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] =
      ((v ^ (-3 : ℤ) : Kˣ) : K) := by
    rw [weightTraceInt, if_pos (by intro j; fin_cases j <;> simp), weightTrace,
      contentStates_two (Nat.zero_le _), sum_image fun _ _ _ _ h => twoPair_injective 0
        (stateOf_injective h), Fin.sum_univ_one]
    simp only [twoPair, hw, symWord, LinearMap.comp_apply, LinearMap.id_apply, Fin.val_zero,
      Nat.sub_zero, h00, map_smul, smul_smul, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have hW1 : weightTraceInt v 1 w ![((2 * 1 - 1 : ℕ) : ℤ), ((1 : ℕ) : ℤ)] =
      ((v ^ (-3 : ℤ) : Kˣ) : K) - ((v ^ (3 : ℤ) : Kˣ) : K) := by
    rw [weightTraceInt, if_pos (by intro j; fin_cases j <;> simp), weightTrace,
      contentStates_two le_rfl, sum_image fun _ _ _ _ h => twoPair_injective 1
        (stateOf_injective h), Fin.sum_univ_two]
    simp only [twoPair, hw, symWord, LinearMap.comp_apply, LinearMap.id_apply, Fin.val_zero,
      Fin.val_one, Nat.sub_zero, Nat.sub_self, h01, h10, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
      Finsupp.single_eq_of_ne hne.symm, smul_eq_mul]
    simp only [hd, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
    have := v.ne_zero
    field_simp
    ring
  rw [colouredSum, rowVectors_two, sum_image (fun x _ y _ h => by simpa using congrFun h 1),
    Finset.sum_range_succ, Finset.sum_range_one]
  rw [colourDim_two hv hS, colourDim_two hv hS, alternatingTrace, alternatingTrace]
  have hu : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, sum_pair (by decide), sum_pair (by decide)]
  have e00 : (fun c : Fin 2 => (extendRows ![2 * 1 - 0, 0] c : ℤ) +
      ((1 : Equiv.Perm (Fin 2)) c : ℕ) - (c : ℕ)) = ![((2 * 1 - 0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] := by
    funext c; fin_cases c <;> simp [extendRows]
  have e10 : (fun c : Fin 2 => (extendRows ![2 * 1 - 1, 1] c : ℤ) +
      ((1 : Equiv.Perm (Fin 2)) c : ℕ) - (c : ℕ)) = ![((2 * 1 - 1 : ℕ) : ℤ), ((1 : ℕ) : ℤ)] := by
    funext c; fin_cases c <;> simp [extendRows]
  have e11 : (fun c : Fin 2 => (extendRows ![2 * 1 - 1, 1] c : ℤ) +
      ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) c : ℕ) - (c : ℕ)) =
      ![((2 * 1 - 0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] := by
    funext c; fin_cases c <;> simp [extendRows]
  have z01 : weightTraceInt v 1 w (fun c : Fin 2 => (extendRows ![2 * 1 - 0, 0] c : ℤ) +
      ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) c : ℕ) - (c : ℕ)) = 0 := by
    rw [weightTraceInt, if_neg fun h => by simpa [extendRows] using h 1]
  rw [e00, e10, e11, z01, hW0, hW1, Equiv.Perm.sign_swap (by decide)]
  simp [extendRows]
  ring

end Homfly.SymColour

end
