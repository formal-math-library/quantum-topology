import Canon.Lemmas.FurtherTheory.Webster.PolynomialStrands
import Canon.Lemmas.KLR.OneBlackStrand
import Canon.Lemmas.FurtherNotions.WebsterAdjoint.TwoBlackStrands

/-!
# Independence of the diagrams with two black strands

Webster's algebra for `𝔰𝔩₂`, two red strands of weight `2` and two black strands acts on quotients
of the polynomials in two variables, where a polynomial is zero when the residues of its multiples
are. This action separates the diagrams in the normal forms of
`FurtherNotions.WebsterTwoTwo.Diagrams`.

## Main definitions

* `FurtherNotions.WebsterTwoTwo.residue`: the residue of a polynomial.
* `FurtherNotions.WebsterTwoTwo.vanishing`: the polynomials that are zero in the quotient.

## Main results

* `FurtherNotions.WebsterTwoTwo.isIndependent_blockDiagrams`: the diagrams are independent.
-/

universe v

namespace FurtherNotions.WebsterTwoTwo

open MvPolynomial

section Residue

variable {k : Type v} [Field k]

/-- The coefficient of `X 0 ^ a * X 1 ^ b`. -/
noncomputable def co (a b : ℕ) : MvPolynomial ℕ k →ₗ[k] k :=
  lcoeff k (Finsupp.single 0 a + Finsupp.single 1 b)

/-- A factor `X 0` lowers the first exponent of a coefficient by one. -/
theorem co_X_zero_mul (a b : ℕ) (f : MvPolynomial ℕ k) : co (a + 1) b (X 0 * f) = co a b f := by
  change coeff _ _ = coeff _ _
  rw [add_comm a, Finsupp.single_add, add_assoc, coeff_X_mul]

/-- A factor `X 1` lowers the second exponent of a coefficient by one. -/
theorem co_X_one_mul (a b : ℕ) (f : MvPolynomial ℕ k) : co a (b + 1) (X 1 * f) = co a b f := by
  change coeff _ _ = coeff _ _
  rw [add_comm b, Finsupp.single_add, add_left_comm, coeff_X_mul]

/-- A multiple of `X 0` has no monomial without `X 0`. -/
theorem co_zero_X_zero_mul (b : ℕ) (f : MvPolynomial ℕ k) : co 0 b (X 0 * f) = 0 := by
  classical
  change coeff _ _ = _
  rw [coeff_X_mul', if_neg]
  simp

/-- A multiple of `X 1` has no monomial without `X 1`. -/
theorem co_X_one_mul_zero (a : ℕ) (f : MvPolynomial ℕ k) : co a 0 (X 1 * f) = 0 := by
  classical
  change coeff _ _ = _
  rw [coeff_X_mul', if_neg]
  simp

/-- The coefficients of the polynomial `1`. -/
theorem co_one (a b : ℕ) : co a b (1 : MvPolynomial ℕ k) = if a = 0 ∧ b = 0 then 1 else 0 := by
  classical
  change coeff (Finsupp.single 0 a + Finsupp.single 1 b) (1 : MvPolynomial ℕ k) = _
  rw [coeff_one]
  congr 1
  simp [eq_comm]

/-- The coefficients of the first variable. -/
theorem co_X_zero (a b : ℕ) :
    co a b (X 0 : MvPolynomial ℕ k) = if a = 1 ∧ b = 0 then 1 else 0 := by
  rw [← mul_one (X 0)]
  rcases a with _ | a
  · rw [co_zero_X_zero_mul, if_neg (by omega)]
  · rw [co_X_zero_mul, co_one]
    simp

/-- The coefficients of the second variable. -/
theorem co_X_one (a b : ℕ) :
    co a b (X 1 : MvPolynomial ℕ k) = if a = 0 ∧ b = 1 then 1 else 0 := by
  rw [← mul_one (X 1)]
  rcases b with _ | b
  · rw [co_X_one_mul_zero, if_neg (by omega)]
  · rw [co_X_one_mul, co_one]
    simp

/-- Exchanging the two variables exchanges the exponents of a coefficient. -/
theorem co_rename_swap (a b : ℕ) (f : MvPolynomial ℕ k) :
    co a b (rename (Equiv.swap 0 1) f) = co b a f := by
  change coeff _ _ = coeff _ _
  rw [← coeff_rename_mapDomain _ (Equiv.swap 0 1).injective f, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, Equiv.swap_apply_left,
    Equiv.swap_apply_right, add_comm]

/-- The value on the top class of the flags in a space of dimension four that end in a plane. -/
noncomputable def residue : MvPolynomial ℕ k →ₗ[k] k := co 3 2 - co 2 3

/-- A polynomial that is symmetric in the two variables has residue zero. -/
theorem residue_eq_zero {f : MvPolynomial ℕ k} (hf : rename (Equiv.swap 0 1) f = f) :
    residue f = 0 := by
  have h := co_rename_swap 3 2 f
  rw [hf] at h
  exact sub_eq_zero.2 h

/-- A combination of `1`, `X 0`, `X 1` and `X 0 * X 1` has zero coefficients when, up to a multiple
of `X 1 * X 1`, the residues of its multiples by `X 0 * X 0` vanish. -/
theorem eq_zero_of_residue {α β γ δ : k} {p : MvPolynomial ℕ k}
    (h : ∀ g, residue (X 0 * (X 0 * (g * (α • 1 + β • X 0 + γ • X 1 + δ • (X 0 * X 1) -
      X 1 * (X 1 * p))))) = 0) : α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
  have h1 := h (X 0 * (X 1 * X 1))
  have h2 := h (X 0 * X 1)
  have h3 := h (X 1 * X 1)
  have h4 := h (X 0 + X 1)
  simp [residue, mul_assoc, add_mul, mul_add, mul_sub, co_X_zero_mul, co_X_one_mul,
    co_zero_X_zero_mul, co_X_one_mul_zero, co_X_zero, co_X_one] at h1 h2 h3 h4
  exact ⟨h1, by rwa [h2, sub_zero] at h3, h2, h4⟩

/-- A combination of `X 1 * X 1` and `X 0 * (X 1 * X 1)` has zero coefficients when the residues of
its multiples by `X 0 * X 0` vanish. -/
theorem eq_zero_of_residue_sq {α β : k}
    (h : ∀ g : MvPolynomial ℕ k,
      residue (X 0 * (X 0 * (g * (α • (X 1 * X 1) + β • (X 0 * (X 1 * X 1)))))) = 0) :
    α = 0 ∧ β = 0 := by
  have h1 := h (X 0)
  have h2 := h 1
  simp [residue, mul_add, co_X_zero_mul, co_X_one_mul, co_zero_X_zero_mul,
    co_X_one] at h1 h2
  exact ⟨h1, h2⟩

end Residue

section Vanishing

open KLR FurtherTheory.Webster
open KLRAlgebra (lo hi)

attribute [local instance] cutFintype

variable {k : Type v} [Field k] {ν : Multiset (Fin 1)}

/-- Two dots on every black strand for each red strand on its right. -/
noncomputable def weight (κ : Cut 2 ν) : MvPolynomial ℕ k :=
  ∏ m, ∏ a ∈ Finset.range (κ m), (X a * X a)

/-- The polynomials that vanish in the cohomology of the flags that belong to an arrangement. -/
noncomputable def vanishing (κ : Cut 2 ν) : Submodule k (MvPolynomial ℕ k) where
  carrier := {g | ∀ h, residue (weight κ * (h * g)) = 0}
  zero_mem' h := by simp
  add_mem' hf hg h := by rw [mul_add, mul_add, map_add, hf, hg, add_zero]
  smul_mem' r g hg h := by rw [mul_smul_comm, mul_smul_comm, map_smul, hg, smul_zero]

/-- The multiples of a polynomial that vanishes vanish. -/
theorem mul_mem_vanishing {κ : Cut 2 ν} {g : MvPolynomial ℕ k} (hg : g ∈ vanishing κ)
    (p : MvPolynomial ℕ k) : p * g ∈ vanishing κ := fun h => by
  rw [← mul_assoc h]
  exact hg _

/-- When a black strand passes a red one, the weight gets two more dots on it. -/
theorem weight_step {s t : StendhalTriple ends ν} {m : Fin 2} (h : s.Step m t) :
    (weight t.kappa : MvPolynomial ℕ k) =
      X (s.kappa m : ℕ) * X (s.kappa m : ℕ) * weight s.kappa := by
  rw [weight, weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ m), h.kappa_eq, Finset.prod_range_succ_comm,
    mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun m' hm' => by rw [h.kappa_eq_of_ne (Finset.ne_of_mem_erase hm')]

/-- The weight is symmetric in the two variables when no red strand separates the black ones. -/
theorem rename_weight (hν : Multiset.card ν = 2) {κ : Cut 2 ν} (h : ∀ m, (κ m : ℕ) ≠ 1) :
    rename (Equiv.swap 0 1) (weight κ : MvPolynomial ℕ k) = weight κ := by
  rw [weight, map_prod]
  refine Finset.prod_congr rfl fun m _ => ?_
  have h1 : (κ m : ℕ) = 0 ∨ (κ m : ℕ) = 2 := by
    have := (κ m).isLt
    have := h m
    omega
  rcases h1 with h1 | h1
  · rw [h1, Finset.prod_range_zero, map_one]
  · rw [h1, Finset.prod_range_succ, Finset.prod_range_one, map_mul, map_mul, map_mul, rename_X,
      rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

/-- At an arrangement with a black strand on the left of both red ones every polynomial vanishes. -/
theorem mem_vanishing_of_isViolated {s : StendhalTriple ends ν} (hs : s.IsViolated)
    (g : MvPolynomial ℕ k) : g ∈ vanishing s.kappa := fun p => by
  obtain ⟨a, ha⟩ := hs
  have h : ∀ m, ∃ r : MvPolynomial ℕ k,
      ∏ b ∈ Finset.range (s.kappa m), (X b * X b) = X 0 * X 0 * r := fun m =>
    Finset.dvd_prod_of_mem (fun b : ℕ => (X b * X b : MvPolynomial ℕ k))
      (Finset.mem_range.2 (Nat.zero_lt_of_lt (ha m)))
  obtain ⟨r₀, h₀⟩ := h 0
  obtain ⟨r₁, h₁⟩ := h 1
  rw [weight, Fin.prod_univ_two, h₀, h₁, show X 0 * X 0 * r₀ * (X 0 * X 0 * r₁) * (p * g) =
    X 0 * (X 0 * (X 0 * (X 0 * (r₀ * r₁ * p * g)))) by ring]
  simp only [residue, LinearMap.sub_apply, co_X_zero_mul, co_zero_X_zero_mul, sub_zero]

/-- A crossing keeps the polynomials that vanish. -/
theorem polCross_mem_vanishing (hν : Multiset.card ν = 2) {κ : Cut 2 ν} (h : ∀ m, (κ m : ℕ) ≠ 1)
    {g : MvPolynomial ℕ k} (hg : g ∈ vanishing κ) : polCross k 0 g ∈ vanishing κ := fun p => by
  have hw := rename_weight (k := k) hν h
  set p' := rename (Equiv.swap 0 1) p
  have hp : rename (Equiv.swap 0 1) p' = p := by
    rw [rename_rename, ← Equiv.coe_trans, Equiv.swap_swap]
    exact rename_id_apply p
  have h1 := Soergel.demazure_mul Nat.zero_ne_one p' g
  rw [hp, ← sub_eq_iff_eq_add'] at h1
  change residue (weight κ * (p * Soergel.demazure 0 1 g)) = 0
  rw [← h1, mul_sub, map_sub, hg, sub_zero]
  exact residue_eq_zero (by rw [map_mul, hw, Soergel.rename_swap_demazure Nat.zero_ne_one])

variable (k) in
/-- The matrices that keep the polynomials that vanish. -/
noncomputable def stable (ν : Multiset (Fin 1)) :
    Subalgebra k (Matrix (Cut 2 ν) (Cut 2 ν) (PolOp k)) where
  carrier := {M | ∀ κ κ', ∀ g ∈ vanishing κ', M κ κ' g ∈ vanishing κ}
  mul_mem' {M N} hM hN κ κ' g hg := by
    rw [Matrix.mul_apply, LinearMap.sum_apply]
    exact sum_mem fun c _ => hM κ c _ (hN c κ' g hg)
  add_mem' {M N} hM hN κ κ' g hg := add_mem (hM κ κ' g hg) (hN κ κ' g hg)
  algebraMap_mem' r κ κ' g hg := by
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs with h
    · subst h
      exact Submodule.smul_mem _ r hg
    · exact zero_mem _

/-- A matrix with one entry is stable when the entry keeps the polynomials that vanish. -/
theorem single_mem_stable {κ κ' : Cut 2 ν} {D : PolOp k}
    (h : ∀ g ∈ vanishing κ', D g ∈ vanishing κ) : Matrix.single κ κ' D ∈ stable k ν :=
  fun c c' g hg => by
    rw [Matrix.single_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      exact h g hg
    · exact zero_mem _

variable (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)

/-- The diagrams keep the polynomials that vanish. -/
theorem cutRep_mem_stable (hν : Multiset.card ν = 2) (z : StendhalAlgebra Q ends ν) :
    cutRep Q ends (fun _ => False) z ∈ stable k ν := by
  refine StendhalAlgebra.mem_of_generators Q ends
    ((stable k ν).comap (cutRep Q ends fun _ => False)) (fun s => ?_) (fun a s => ?_)
    (fun a s h => ?_) (fun m s t h => ?_) (fun m s t h => ?_) z
  · rw [Subalgebra.mem_comap, cutRep_idem]
    exact single_mem_stable fun g hg => hg
  · rw [Subalgebra.mem_comap, cutRep_dot]
    exact single_mem_stable fun g hg => mul_mem_vanishing hg _
  · have ha : (a : ℕ) = 0 := by omega
    rw [Subalgebra.mem_comap, cutRep_cross, ha]
    refine single_mem_stable fun g hg => polCross_mem_vanishing hν (fun m => ?_) hg
    have h1 : (s.kappa m : ℕ) ≠ a + 1 := h m
    omega
  · rw [Subalgebra.mem_comap, cutRep_up]
    refine single_mem_stable fun g hg p => ?_
    have h1 := hg (X (s.kappa m : ℕ) * X (s.kappa m : ℕ) * p)
    rw [if_neg not_false, pow_zero, Module.End.one_apply, weight_step h, ← h1]
    exact congrArg residue (by ring)
  · rw [Subalgebra.mem_comap, cutRep_down]
    refine single_mem_stable fun g hg p => ?_
    have h1 := hg p
    have h2 : ends m 0 = 2 := by fin_cases m <;> rfl
    rw [weight_step h] at h1
    rw [if_neg not_false, polDot_pow_apply, h2, ← h1]
    exact congrArg residue (by ring)

/-- A diagram that vanishes sends every polynomial to one that vanishes. -/
theorem cutRep_mem_vanishing (hν : Multiset.card ν = 2) {z : StendhalAlgebra Q ends ν}
    (hz : TensorProductAlgebra.mk Q ends z = 0) (κ κ' : Cut 2 ν) (g : MvPolynomial ℕ k) :
    cutRep Q ends (fun _ => False) z κ κ' g ∈ vanishing κ := by
  let J : TwoSidedIdeal (StendhalAlgebra Q ends ν) := TwoSidedIdeal.mk'
    {z | ∀ κ κ' g, cutRep Q ends (fun _ => False) z κ κ' g ∈ vanishing κ}
    (fun κ κ' g => by rw [map_zero]; exact zero_mem _)
    (fun {z z'} hz hz' κ κ' g => by rw [map_add]; exact add_mem (hz κ κ' g) (hz' κ κ' g))
    (fun {z} hz κ κ' g => by rw [map_neg]; exact neg_mem (hz κ κ' g))
    (fun {z z'} hz κ κ' g => by
      rw [map_mul, Matrix.mul_apply, LinearMap.sum_apply]
      exact sum_mem fun c _ => cutRep_mem_stable Q hν z κ c _ (hz c κ' g))
    (fun {z z'} hz κ κ' g => by
      rw [map_mul, Matrix.mul_apply, LinearMap.sum_apply]
      exact sum_mem fun c _ => hz κ c _)
  have hJ : z ∈ J := TensorProductAlgebra.mem_of_mk_eq_zero Q ends J (fun s hs => ?_) hz
  · exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 hJ κ κ' g
  · refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 fun κ κ' g => ?_
    rw [cutRep_idem, Matrix.single_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      exact mem_vanishing_of_isViolated hs g
    · exact zero_mem _

/-- With one black strand between the red ones, the weight is two dots on the first black strand. -/
theorem weight_place_one (hν : Multiset.card ν = 2) :
    (weight (place hν 1).kappa : MvPolynomial ℕ k) = X 0 * X 0 := by
  rw [weight, Fin.prod_univ_two, place_kappa_zero, place_kappa_one, Finset.prod_range_zero, one_mul]
  exact Finset.prod_range_one _

/-- The first black strand moves between the red ones after a crossing, before violated diagrams
are killed. -/
noncomputable def gStendhal (hν : Multiset.card ν = 2) : StendhalAlgebra Q ends ν :=
  StendhalAlgebra.up Q ends (step_place hν (i := 0) (j := 1) rfl) *
    StendhalAlgebra.cross Q ends (crossIndex hν) (place hν 0) (adjacent_place hν (by decide) _)

/-- The diagram `gStendhal` acts by the divided difference, from the place `0` to the place `1`. -/
theorem cutRep_gStendhal (hν : Multiset.card ν = 2) :
    cutRep Q ends (fun _ => False) (gStendhal Q hν) =
      Matrix.single (place hν 1).kappa (place hν 0).kappa (polCross k 0) := by
  rw [gStendhal, map_mul, cutRep_up, cutRep_cross, Matrix.single_mul_single_same, if_neg not_false,
    pow_zero, one_mul]
  rfl

/-- The class of `gStendhal` is the diagram `g` of the generators and relations. -/
theorem mk_gStendhal (hν : Multiset.card ν = 2) :
    TensorProductAlgebra.mk Q ends (gStendhal Q hν) = (blockDiagrams hν Q).g := map_mul _ _ _

/-- In the quotient, the sum of the dots over all places acts on a diagram that ends in the place
`1` by the dot there. -/
theorem sum_mul_mk (hν : Multiset.card ν = 2) (b : Fin (Multiset.card ν))
    {z : StendhalAlgebra Q ends ν} (hz : StendhalAlgebra.idem Q ends (place hν 1) * z = z) :
    (∑ j, dotPlace hν Q b j) * TensorProductAlgebra.mk Q ends z =
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.dot Q ends b (place hν 1) * z) :=
  (sum_mul_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (dotPlace_mul_idem hν Q b)
    (by rw [← TensorProductAlgebra.mk_idem, ← map_mul, hz])).trans (map_mul _ _ _).symm

/-- The diagram `gStendhal` ends in the place `1`. -/
theorem idem_mul_gStendhal (hν : Multiset.card ν = 2) :
    StendhalAlgebra.idem Q ends (place hν 1) * gStendhal Q hν = gStendhal Q hν := by
  rw [gStendhal, ← mul_assoc, StendhalAlgebra.idem_mul_up]

/-- A dot at the place `1` ends there, whatever comes before it. -/
theorem idem_mul_dot_mul (hν : Multiset.card ν = 2) (b : Fin (Multiset.card ν))
    (z : StendhalAlgebra Q ends ν) : StendhalAlgebra.idem Q ends (place hν 1) *
      (StendhalAlgebra.dot Q ends b (place hν 1) * z) =
        StendhalAlgebra.dot Q ends b (place hν 1) * z := by
  rw [← mul_assoc, StendhalAlgebra.idem_mul_dot]

/-- What the multiple of a diagram by a dot does to a polynomial. -/
theorem cutRep_dot_mul_apply (hν : Multiset.card ν = 2) (b : Fin (Multiset.card ν))
    (z : StendhalAlgebra Q ends ν) (κ : Cut 2 ν) (g : MvPolynomial ℕ k) :
    cutRep Q ends (fun _ => False) (StendhalAlgebra.dot Q ends b (place hν 1) * z)
      (place hν 1).kappa κ g =
        X (b : ℕ) * cutRep Q ends (fun _ => False) z (place hν 1).kappa κ g := by
  rw [map_mul, cutRep_dot, Matrix.single_mul_apply_same]
  rfl

/-- What a diagram does to a polynomial when its last step takes a black strand out. -/
theorem cutRep_down_mul_apply (hν : Multiset.card ν = 2)
    (h : (place hν 1).Step 1 (place hν 2)) (z : StendhalAlgebra Q ends ν) (κ : Cut 2 ν)
    (g : MvPolynomial ℕ k) : cutRep Q ends (fun _ => False) (StendhalAlgebra.down Q ends h * z)
      (place hν 1).kappa κ g =
        X 1 * (X 1 * cutRep Q ends (fun _ => False) z (place hν 2).kappa κ g) := by
  rw [map_mul, cutRep_down, Matrix.single_mul_apply_same, Module.End.mul_apply, if_neg not_false,
    polDot_pow_apply, ← mul_assoc, ← pow_two]
  rfl

/-- The diagram `gStendhal` takes the first variable to `1`. -/
theorem cutRep_gStendhal_apply (hν : Multiset.card ν = 2) :
    cutRep Q ends (fun _ => False) (gStendhal Q hν) (place hν 1).kappa (place hν 0).kappa (X 0) =
      1 := by
  rw [cutRep_gStendhal, Matrix.single_apply_same]
  exact Soergel.demazure_X_left Nat.zero_ne_one

/-- **There are no relations between the generating diagrams but the listed ones.** -/
theorem isIndependent_blockDiagrams (hν : Multiset.card ν = 2) :
    (blockDiagrams hν Q).IsIndependent where
  one α β γ δ m h := by
    obtain ⟨m, rfl⟩ := TensorProductAlgebra.mk_surjective Q ends m
    rw [← mk_gStendhal] at h
    have e1 := sum_mul_mk Q hν (lo (crossIndex hν)) (idem_mul_gStendhal Q hν)
    have e2 := sum_mul_mk Q hν (hi (crossIndex hν)) (idem_mul_gStendhal Q hν)
    have e3 := sum_mul_mk Q hν (lo (crossIndex hν)) (idem_mul_dot_mul Q hν (hi (crossIndex hν))
      (gStendhal Q hν))
    have h1 : TensorProductAlgebra.mk Q ends (α • gStendhal Q hν +
        β • (StendhalAlgebra.dot Q ends (lo (crossIndex hν)) (place hν 1) * gStendhal Q hν) +
        γ • (StendhalAlgebra.dot Q ends (hi (crossIndex hν)) (place hν 1) * gStendhal Q hν) +
        δ • (StendhalAlgebra.dot Q ends (lo (crossIndex hν)) (place hν 1) *
          (StendhalAlgebra.dot Q ends (hi (crossIndex hν)) (place hν 1) * gStendhal Q hν)) -
        StendhalAlgebra.down Q ends (step_place hν (i := 1) (j := 2) rfl) * m) = 0 := by
      rw [map_sub, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, ← e1, ← e3,
        ← e2, sub_eq_zero, map_mul]
      exact h
    refine eq_zero_of_residue (p := cutRep Q ends (fun _ => False) m (place hν 2).kappa
      (place hν 0).kappa (X 0)) fun p => ?_
    have h2 := cutRep_mem_vanishing Q hν h1 (place hν 1).kappa (place hν 0).kappa (X 0) p
    simp only [map_sub, map_add, map_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, cutRep_dot_mul_apply,
      cutRep_down_mul_apply, cutRep_gStendhal_apply, mul_one, weight_place_one] at h2
    rwa [mul_assoc] at h2
  two α β h := by
    rw [← mk_gStendhal] at h
    have e1 := sum_mul_mk Q hν (hi (crossIndex hν)) (idem_mul_gStendhal Q hν)
    have e2 := sum_mul_mk Q hν (hi (crossIndex hν)) (idem_mul_dot_mul Q hν (hi (crossIndex hν))
      (gStendhal Q hν))
    have e3 := sum_mul_mk Q hν (lo (crossIndex hν)) (idem_mul_dot_mul Q hν (hi (crossIndex hν))
      (StendhalAlgebra.dot Q ends (hi (crossIndex hν)) (place hν 1) * gStendhal Q hν))
    have h1 : TensorProductAlgebra.mk Q ends (
        α • (StendhalAlgebra.dot Q ends (hi (crossIndex hν)) (place hν 1) *
          (StendhalAlgebra.dot Q ends (hi (crossIndex hν)) (place hν 1) * gStendhal Q hν)) +
        β • (StendhalAlgebra.dot Q ends (lo (crossIndex hν)) (place hν 1) *
          (StendhalAlgebra.dot Q ends (hi (crossIndex hν)) (place hν 1) *
            (StendhalAlgebra.dot Q ends (hi (crossIndex hν)) (place hν 1) * gStendhal Q hν)))) =
        0 := by
      rw [map_add, map_smul, map_smul, ← e3, ← e2, ← e1]
      exact h
    refine eq_zero_of_residue_sq fun p => ?_
    have h2 := cutRep_mem_vanishing Q hν h1 (place hν 1).kappa (place hν 0).kappa (X 0) p
    simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, cutRep_dot_mul_apply, cutRep_gStendhal_apply, mul_one,
      weight_place_one] at h2
    rwa [mul_assoc] at h2

end Vanishing

end FurtherNotions.WebsterTwoTwo
