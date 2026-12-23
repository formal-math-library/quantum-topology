import Canon.Lemmas.Honeycomb.ClosedLinks

/-!
# The low orders of the perturbation theory of the honeycomb model

The perturbation `V` of the honeycomb model about its `z`-links is a sum of link operators, and
each link operator excites, or relaxes, the two `z`-links at its ends, which stand in neighbouring
rows of the lattice. So a link operator anticommutes with the product `P` of `σᶻ` over the spins
of the odd rows, which commutes with the Green function and acts on the ground states by a sign:
the terms `Υ† V (G₀′ V)ⁿ Υ` with an even number `n` of Green functions, of odd order in `V`,
vanish on every periodic lattice. In particular the first-order term `Υ† V Υ` and the third-order
term `Υ† V G₀′ V G₀′ V Υ` of the self-energy vanish.

Two link operators bring a ground state back to a ground state only if they are equal, on a torus
with `L ≥ 2`, and the second-order term `Υ† V G₀′ V Υ` is the constant
`-N (J_x² + J_y²) / (4 |J_z|)`, where `N = 2 L²` is the number of `z`-links. With the Green
function taken at any energy `E` in place of the ground state energy `E₀`, the second-order term
is the constant `N (J_x² + J_y²) / (E - E₀ - 4 |J_z|)`.
-/

namespace Honeycomb

open Quantum

variable (L : ℕ) [NeZero L]

/-! ## The perturbation as a sum of link operators -/

omit [NeZero L] in
/-- The coefficient of a link operator in the perturbation: `-J_x` for an `x`-link and `-J_y` for
a `y`-link. -/
noncomputable def linkCoeff (Jx Jy : ℝ) (ℓ : Bool × (ZMod L × ZMod (2 * L))) : ℂ :=
  -((if ℓ.1 then Jx else Jy : ℝ) : ℂ)

/-- The perturbation is the sum of the link operators with their coefficients. -/
theorem hamiltonian_eq_sum_linkOp (Jx Jy : ℝ) :
    hamiltonian L Jx Jy 0 =
      ∑ ℓ : Bool × (ZMod L × ZMod (2 * L)), linkCoeff L Jx Jy ℓ • linkOp L ℓ := by
  refine ContinuousLinearMap.ext fun v => ?_
  unfold hamiltonian
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, linkCoeff, linkOp, if_true,
    Bool.false_eq_true, if_false, _root_.add_apply, _root_.sub_apply, _root_.neg_apply,
    smul_apply, sum_apply, zero_smul, sub_zero, neg_smul, Complex.coe_smul,
    Finset.sum_neg_distrib, ← Finset.smul_sum]
  abel

/-! ## Elements that anticommute with a factor -/

section Ring

variable {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]

/-- An element that commutes with `x` up to the sign `-1` and commutes with `z` anticommutes with
every multiple of `x * z`. -/
theorem anticomm_smul_mul [SMulCommClass ℂ R R] {p x z : R} (hx : p * x = (-1 : ℂ) • (x * p))
    (hz : p * z = z * p) (c : ℂ) : p * (c • (x * z)) = -(c • (x * z) * p) := by
  rw [mul_smul_comm, ← mul_assoc, hx, smul_mul_assoc, mul_assoc, hz, ← mul_assoc, neg_one_smul,
    smul_neg, smul_mul_assoc]

/-- An element that commutes with `g` and anticommutes with `v` commutes with the powers of
`g * v` up to the sign `(-1)ⁿ`. -/
theorem anticomm_mul_pow {p g v : R} (hg : p * g = g * p) (hv : p * v = -(v * p)) (n : ℕ) :
    p * (g * v) ^ n = (-1 : ℂ) ^ n • ((g * v) ^ n * p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc _ p, ← mul_assoc p, hg, mul_assoc g,
      hv, mul_neg, mul_neg, smul_neg, pow_succ, mul_neg_one, neg_smul, ← mul_assoc, ← mul_assoc,
      ← mul_assoc]

/-- Conjugation by an involution that commutes with `g` and anticommutes with `v` changes the
sign of `v (g v)^(2k)`. -/
theorem conj_mul_pow_eq_neg {p g v : R} (hp : p * p = 1) (hg : p * g = g * p)
    (hv : p * v = -(v * p)) (k : ℕ) :
    p * (v * (g * v) ^ (2 * k)) * p = -(v * (g * v) ^ (2 * k)) := by
  rw [← mul_assoc, hv, neg_mul, neg_mul, mul_assoc, mul_assoc, ← mul_assoc p,
    anticomm_mul_pow hg hv, pow_mul, neg_one_sq, one_pow, one_smul, mul_assoc, hp, mul_one]

end Ring

/-! ## The sign of the rows -/

/-- The bit pattern of the spins of the `z`-links in the odd rows. The row of a `z`-link is its
second coordinate, an integer modulo `2 L`, which has a parity. -/
def rowParity : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2 :=
  fun e => ZMod.castHom (dvd_mul_right 2 L) (ZMod 2) e.1.2

omit [NeZero L] in
/-- The step of a link goes to the next row. -/
theorem linkStep_snd (b : Bool) : (linkStep L b).2 = 1 := by
  cases b <;> rfl

/-- A link has one end in an odd row and one end in an even row. -/
theorem rowParity_dotProduct_linkFlip (ℓ : Bool × (ZMod L × ZMod (2 * L))) :
    rowParity L ⬝ᵥ linkFlip L ℓ = 1 := by
  rw [linkFlip, dotProduct_add, dotProduct_single_one, dotProduct_single_one]
  simp only [rowParity, Prod.snd_add, linkStep_snd, map_add, map_one]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The sign string of the odd rows anticommutes with every link operator. -/
theorem pauliZString_rowParity_mul_linkOp (ℓ : Bool × (ZMod L × ZMod (2 * L))) :
    pauliZString (rowParity L) * linkOp L ℓ = -(linkOp L ℓ * pauliZString (rowParity L)) := by
  rw [linkOp_eq, pauliString]
  refine anticomm_smul_mul ?_ (commute_pauliZString (rowParity L) (linkSigns L ℓ)).eq _
  rw [pauliZString_mul_pauliXString, rowParity_dotProduct_linkFlip, if_neg one_ne_zero]

/-- The sign string of the odd rows anticommutes with the perturbation. -/
theorem pauliZString_rowParity_mul_hamiltonian (Jx Jy : ℝ) :
    pauliZString (rowParity L) * hamiltonian L Jx Jy 0 =
      -(hamiltonian L Jx Jy 0 * pauliZString (rowParity L)) := by
  rw [hamiltonian_eq_sum_linkOp, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [mul_smul_comm, pauliZString_rowParity_mul_linkOp, smul_neg, smul_mul_assoc]

/-- A sign string commutes with the Green function. -/
theorem pauliZString_mul_excitedGreen (b : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)
    (Jz E : ℝ) :
    pauliZString b * excitedGreen L Jz E = excitedGreen L Jz E * pauliZString b := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliZString_apply, excitedGreen, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec_diagonal]
  ring

/-- The mod 2 dot product of the odd rows with a ground state does not depend on the state. -/
theorem rowParity_dotProduct_doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2) :
    rowParity L ⬝ᵥ doubled L Jz m = rowParity L ⬝ᵥ doubled L Jz 0 := by
  have h : ∀ m' : ZMod L × ZMod (2 * L) → ZMod 2, rowParity L ⬝ᵥ doubled L Jz m' =
      ∑ j : ZMod L × ZMod (2 * L),
        ZMod.castHom (dvd_mul_right 2 L) (ZMod 2) j.2 * (if 0 < Jz then 0 else 1) := by
    intro m'
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := congrFun (pairSum_doubled L Jz m') j
    rw [pairSum] at hj
    rw [Fin.sum_univ_two, ← hj]
    simp only [rowParity, mul_add]
  rw [h, h]

/-- The sign by which the sign string of the odd rows acts on the ground states. -/
noncomputable def rowSign (Jz : ℝ) : ℂ :=
  if rowParity L ⬝ᵥ doubled L Jz 0 = 0 then 1 else -1

/-- The sign of the odd rows on the ground states squares to `1`. -/
theorem rowSign_mul_self (Jz : ℝ) : rowSign L Jz * rowSign L Jz = 1 := by
  unfold rowSign
  split_ifs <;> simp

/-- The sign string of the odd rows acts on the ground states by a sign. -/
theorem pauliZString_rowParity_embedding (Jz : ℝ)
    (v : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) :
    pauliZString (rowParity L) (embedding L Jz v) = rowSign L Jz • embedding L Jz v := by
  have h : (pauliZString (rowParity L)).comp (embedding L Jz) =
      rowSign L Jz • embedding L Jz := by
    refine ext_single fun m => ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, embedding_single, pauliZString_apply_single,
      rowParity_dotProduct_doubled, rowSign]
  exact DFunLike.congr_fun h v

/-- The adjoint of the embedding after the sign string of the odd rows is the adjoint of the
embedding, up to the same sign. -/
theorem adjoint_embedding_pauliZString_rowParity (Jz : ℝ)
    (w : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)) :
    ContinuousLinearMap.adjoint (embedding L Jz) (pauliZString (rowParity L) w) =
      rowSign L Jz • ContinuousLinearMap.adjoint (embedding L Jz) w := by
  ext m
  rw [adjoint_embedding_apply, pauliZString_apply, rowParity_dotProduct_doubled, PiLp.smul_apply,
    adjoint_embedding_apply, rowSign, smul_eq_mul]

/-! ## The odd orders -/

/-- The terms of odd order of the perturbation theory vanish: `Υ† V (G₀′ V)^(2k) Υ = 0`. -/
theorem adjoint_comp_oddOrder (Jx Jy Jz : ℝ) (k : ℕ) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 *
          (excitedGreen L Jz (groundEnergy L Jz) * hamiltonian L Jx Jy 0) ^ (2 * k)).comp
            (embedding L Jz)) = 0 := by
  have hPA := conj_mul_pow_eq_neg (pauliZString_mul_self (rowParity L))
    (pauliZString_mul_excitedGreen L (rowParity L) Jz (groundEnergy L Jz))
    (pauliZString_rowParity_mul_hamiltonian L Jx Jy) k
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := congrArg (fun T : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) =>
      ContinuousLinearMap.adjoint (embedding L Jz) (T (embedding L Jz v))) hPA
  simp only [mul_apply_eq_comp, pauliZString_rowParity_embedding,
    adjoint_embedding_pauliZString_rowParity, map_smul, smul_smul, rowSign_mul_self, one_smul,
    _root_.neg_apply, map_neg] at h1
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mul_apply_eq_comp,
    _root_.zero_apply]
  generalize ContinuousLinearMap.adjoint (embedding L Jz) _ = a at h1 ⊢
  have h2 : (2 : ℂ) • a = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h1
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The first-order term of the perturbation theory of the honeycomb model with dominant `J_z`
vanishes: `Υ† V Υ = 0`. -/
theorem adjoint_comp_firstOrder (Jx Jy Jz : ℝ) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0).comp (embedding L Jz)) = 0 := by
  simpa only [mul_zero, pow_zero, mul_one] using adjoint_comp_oddOrder L Jx Jy Jz 0

/-- The third-order term of the perturbation theory of the honeycomb model with dominant `J_z`
vanishes: `Υ† V G₀′ V G₀′ V Υ = 0`. -/
theorem adjoint_comp_thirdOrder (Jx Jy Jz : ℝ) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0).comp (embedding L Jz)) = 0 := by
  have h := adjoint_comp_oddOrder L Jx Jy Jz 1
  simp only [mul_one, pow_succ, pow_zero, one_mul, mul_assoc] at h ⊢
  exact h

/-! ## The second order -/

omit [NeZero L] in
/-- Two links with the same `z`-links at their ends are equal, for `L ≥ 2`. -/
theorem eq_of_linkDefect_add_eq_zero (hL : 2 ≤ L) {ℓ ℓ' : Bool × (ZMod L × ZMod (2 * L))}
    (h : linkDefect L ℓ + linkDefect L ℓ' = 0) : ℓ = ℓ' := by
  have : NeZero L := ⟨by omega⟩
  have h11 : (1 : ZMod L) ≠ 0 := zmod_one_ne_zero hL
  have h12 : (1 : ZMod (2 * L)) + 1 ≠ 0 := zmod_one_add_one_ne_zero (by omega)
  obtain ⟨b, u⟩ := ℓ
  obtain ⟨b', u'⟩ := ℓ'
  simp only [linkDefect, ← add_assoc] at h
  rcases paired_of_four_single_eq_zero h with ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h1 (add_linkStep_ne L u b)
  · subst h1
    have h3 := congrArg Prod.fst (add_left_cancel h2)
    cases b <;> cases b' <;> simp [linkStep] at h3 ⊢ <;> simp_all
  · exfalso
    rw [h1, add_assoc] at h2
    have h3 := congrArg Prod.snd (add_eq_left.mp h2)
    have h4 : ∀ b : Bool, (linkStep L b).2 = 1 := fun b => by cases b <;> simp [linkStep]
    rw [Prod.snd_add, h4, h4] at h3
    exact h12 h3

variable {L} in
/-- On a multiple of a Pauli string on the ground states, the Green function at an energy `E` acts
by its value on the `z`-links that the flips excite. -/
theorem IsString.excitedGreen_energy_comp {Jz : ℝ}
    {B : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)}
    {e : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2} (h : IsString L Jz B e) (E : ℝ) :
    (excitedGreen L Jz E).comp B =
      (if 2 * |Jz| * (weight L (pairSum L e) : ℝ) = 0 then (0 : ℂ)
        else ((E - (groundEnergy L Jz + 2 * |Jz| * weight L (pairSum L e)) : ℝ) : ℂ)⁻¹) • B := by
  obtain ⟨k, z, rfl⟩ := h
  refine ext_single fun m => ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, embedding_single, pauliString_single,
    smul_single, excitedGreen_single, mainEnergy_doubled_add, add_eq_left]

/-- The value of the Green function at the energy `E` on the states with two excited `z`-links:
`(E - E₀ - 4 |J_z|)⁻¹`, and `0` for `J_z = 0`. -/
theorem adjoint_comp_linkOp_green_energy_linkOp (hL : 2 ≤ L) (Jz E : ℝ)
    (ℓ ℓ' : Bool × (ZMod L × ZMod (2 * L))) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((linkOp L ℓ * excitedGreen L Jz E * linkOp L ℓ').comp (embedding L Jz)) =
      if ℓ = ℓ' then
        (if Jz = 0 then (0 : ℂ) else ((E - groundEnergy L Jz - 4 * |Jz| : ℝ) : ℂ)⁻¹) • 1
      else 0 := by
  have g1 := ((isString_embedding L Jz).linkOp_comp ℓ').excitedGreen_energy_comp E
  have hw : weight L (linkDefect L ℓ') = 2 :=
    weight_single_add_single L (add_linkStep_ne L ℓ'.2 ℓ'.1)
  have hval : (if 2 * |Jz| * ((2 : ℕ) : ℝ) = 0 then (0 : ℂ)
      else ((E - (groundEnergy L Jz + 2 * |Jz| * ((2 : ℕ) : ℝ)) : ℝ) : ℂ)⁻¹) =
      if Jz = 0 then (0 : ℂ) else ((E - groundEnergy L Jz - 4 * |Jz| : ℝ) : ℂ)⁻¹ := by
    by_cases hJ : Jz = 0
    · simp [hJ]
    · have h2 : 2 * |Jz| * ((2 : ℕ) : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hJ)) (by norm_num)
      rw [if_neg h2, if_neg hJ]
      congr 2
      push_cast
      ring
  simp only [pairSum_linkFlip, add_zero, hw, hval] at g1
  refine ContinuousLinearMap.ext fun v => ?_
  have g1' := DFunLike.congr_fun g1 v
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at g1'
  simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, g1', map_smul]
  by_cases h : ℓ = ℓ'
  · subst h
    have h2 := DFunLike.congr_fun (linkOp_mul_self L ℓ) (embedding L Jz v)
    rw [mul_apply_eq_comp, one_apply_eq_self] at h2
    have h3 := DFunLike.congr_fun (adjoint_embedding_comp_embedding L Jz) v
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h3
    rw [h2, h3, if_pos rfl, smul_apply, one_apply_eq_self]
  · rw [adjoint_linkOp_linkOp_eq_zero L Jz (fun h0 => h (eq_of_linkDefect_add_eq_zero L hL h0)) v,
      smul_zero, if_neg h, _root_.zero_apply]

/-- The second-order term of the self-energy at an energy `E` is the constant
`N (J_x² + J_y²) / (E - E₀ - 4 |J_z|)`, `N = 2 L²`, on a lattice with `L ≥ 2`. -/
theorem adjoint_comp_secondOrder_energy (hL : 2 ≤ L) (Jx Jy Jz E : ℝ) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 * excitedGreen L Jz E * hamiltonian L Jx Jy 0).comp
          (embedding L Jz)) =
      (((2 * (L : ℝ) ^ 2 * (Jx ^ 2 + Jy ^ 2) : ℝ) : ℂ) *
        if Jz = 0 then (0 : ℂ) else ((E - groundEnergy L Jz - 4 * |Jz| : ℝ) : ℂ)⁻¹) • 1 := by
  rw [hamiltonian_eq_sum_linkOp]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    adjoint_comp_linkOp_green_energy_linkOp L hL]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Fintype.sum_prod_type, Fintype.sum_bool, linkCoeff, Bool.false_eq_true, if_false,
    Finset.sum_const, Finset.card_univ, ZMod.card, smul_smul]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [_root_.add_apply, smul_apply, one_apply_eq_self, ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

/-- The second-order term of the perturbation theory of the honeycomb model with dominant `J_z`
is the constant `-N (J_x² + J_y²) / (4 |J_z|)`, where `N = 2 L²` is the number of `z`-links, for
`L ≥ 2`: `Υ† V G₀′ V Υ = -N (J_x² + J_y²) / (4 |J_z|)`. -/
theorem adjoint_comp_secondOrder (hL : 2 ≤ L) (Jx Jy Jz : ℝ) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0).comp (embedding L Jz)) =
      (-(2 * (L : ℝ) ^ 2 * ((Jx ^ 2 + Jy ^ 2) / (4 * |Jz|)))) • 1 := by
  have hval : (if Jz = 0 then (0 : ℂ)
      else ((groundEnergy L Jz - groundEnergy L Jz - 4 * |Jz| : ℝ) : ℂ)⁻¹) =
      ((-(4 * |Jz|)⁻¹ : ℝ) : ℂ) := by
    by_cases hJ : Jz = 0
    · simp [hJ]
    · rw [if_neg hJ, sub_self, zero_sub, ← Complex.ofReal_inv, inv_neg]
  rw [adjoint_comp_secondOrder_energy L hL, hval, ← Complex.ofReal_mul]
  have hr : 2 * (L : ℝ) ^ 2 * (Jx ^ 2 + Jy ^ 2) * -(4 * |Jz|)⁻¹ =
      -(2 * (L : ℝ) ^ 2 * ((Jx ^ 2 + Jy ^ 2) / (4 * |Jz|))) := by
    ring
  rw [hr]
  exact Complex.coe_smul (-(2 * (L : ℝ) ^ 2 * ((Jx ^ 2 + Jy ^ 2) / (4 * |Jz|))))
    (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2))

end Honeycomb
