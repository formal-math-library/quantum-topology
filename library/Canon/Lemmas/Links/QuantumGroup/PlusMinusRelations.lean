/-
The two embeddings of Lusztig's algebra `f` in the quantum group: relations with the generators.
-/
import Canon.Lemmas.Links.QuantumGroup.PlusMinus
import Canon.Lemmas.QuantumGroup.CommutatorDer
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.WeightGrading

/-!
# Relations between `x⁺`, `x⁻` and the generators of the quantum group

Let `f` be Lusztig's algebra of a Cartan datum, over the field of rational functions in `q`, and
`U` the quantum group at the parameter `v`, equal to `q` or to `q⁻¹`.

* `minusHom_smul`: on a module over both `U` and `f` in which `F_i` acts as `θ_i`, `x⁻` acts as `x`.
* `K_mul_plusHom`, `K_mul_minusHom`: `K_μ x⁺ = v^⟨μ, ν⟩ x⁺ K_μ` and `K_μ x⁻ = v^(-⟨μ, ν⟩) x⁻ K_μ`
  for `x` of degree `ν`.
* `plusHom_mul_F_sub`, `minusHom_mul_E_sub`: for `v = q⁻¹`, the commutators
  `x⁺ F_i - F_i x⁺ = (r_i(x)⁺ K_i - K_i⁻¹ (_i r(x))⁺) / (v_i - v_i⁻¹)` and
  `x⁻ E_i - E_i x⁻ = (r_i(x)⁻ K_i⁻¹ - K_i (_i r(x))⁻) / (v_i - v_i⁻¹)`.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

section General

variable {v : (RatFunc ℚ)ˣ} (hv : v = genericParameter ℚ ∨ v = (genericParameter ℚ)⁻¹)
  (R : LatticeDatum C Λ)

/-- On a module over both the quantum group and `f` in which `F_i` acts as `θ_i`, the element `x⁻`
acts as `x`. -/
theorem minusHom_smul {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
    [Module (Uq (RatFunc ℚ) v R) V] [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) v R) V]
    [Module (LusztigAlgebraB C) V] [IsScalarTower (RatFunc ℚ) (LusztigAlgebraB C) V]
    (h : ∀ i (y : V), Uq.F (RatFunc ℚ) v R i • y = LusztigAlgebraB.theta C i • y)
    (x : LusztigAlgebraB C) (y : V) : minusHom hv R x • y = x • y := by
  have h1 : (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) V).comp (minusHom hv R) =
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) V :=
    lusztigAlgebra_algHom_ext fun i => LinearMap.ext fun y => by
      rw [AlgHom.comp_apply, minusHom_theta]
      exact h i y
  exact LinearMap.congr_fun (AlgHom.congr_fun h1 x) y

/-- The map `x ↦ x⁺` evaluates a noncommutative polynomial in the `θ_i` at the `E_i`. -/
theorem plusHom_mk (a : FreeAlgebra (RatFunc ℚ) I) :
    plusHom hv R (LusztigAlgebraB.mk C a) =
      FreeAlgebra.lift (RatFunc ℚ) (Uq.E (RatFunc ℚ) v R) a :=
  rfl

/-- The map `x ↦ x⁻` evaluates a noncommutative polynomial in the `θ_i` at the `F_i`. -/
theorem minusHom_mk (a : FreeAlgebra (RatFunc ℚ) I) :
    minusHom hv R (LusztigAlgebraB.mk C a) =
      FreeAlgebra.lift (RatFunc ℚ) (Uq.F (RatFunc ℚ) v R) a :=
  rfl

/-- The map `x ↦ x⁺` on a monomial. -/
theorem plusHom_word (w : List I) :
    plusHom hv R (LusztigAlgebraB.mk C (LusztigFree.word w)) =
      (w.map (Uq.E (RatFunc ℚ) v R)).prod := by
  induction w with
  | nil => rw [LusztigFree.word_nil, map_one, map_one, List.map_nil, List.prod_nil]
  | cons i w ih =>
    rw [LusztigFree.word_cons, map_mul, map_mul, ih, LusztigAlgebraB.mk_ι, plusHom_theta,
      List.map_cons, List.prod_cons]

/-- The map `x ↦ x⁻` on a monomial. -/
theorem minusHom_word (w : List I) :
    minusHom hv R (LusztigAlgebraB.mk C (LusztigFree.word w)) =
      (w.map (Uq.F (RatFunc ℚ) v R)).prod := by
  induction w with
  | nil => rw [LusztigFree.word_nil, map_one, map_one, List.map_nil, List.prod_nil]
  | cons i w ih =>
    rw [LusztigFree.word_cons, map_mul, map_mul, ih, LusztigAlgebraB.mk_ι, minusHom_theta,
      List.map_cons, List.prod_cons]

/-- The pairing `⟨μ, ν⟩ = ∑ ν_i ⟨μ, α_i⟩` of an element of `Λ` with a degree `ν` of `f`. -/
def degreePairing (μ : Λ) (ν : I →₀ ℕ) : ℤ :=
  ν.sum fun i n => (n : ℤ) * R.pairing i μ

theorem degreePairing_weight_cons (μ : Λ) (i : I) (w : List I) :
    degreePairing R μ (LusztigFree.weight (i :: w)) =
      R.pairing i μ + degreePairing R μ (LusztigFree.weight w) := by
  classical
  rw [degreePairing, degreePairing, LusztigFree.weight_cons, Finsupp.sum_add_index'
    (fun j => by simp) (fun j a b => by push_cast; ring), Finsupp.sum_single_index (by simp)]
  simp

/-- `K_μ x⁺ = v^⟨μ, ν⟩ x⁺ K_μ` for `x` of degree `ν`. -/
theorem K_mul_plusHom (μ : Λ) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) :
    Uq.K (RatFunc ℚ) v R μ * plusHom hv R x =
      ((v ^ degreePairing R μ ν : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (plusHom hv R x * Uq.K (RatFunc ℚ) v R μ) := by
  refine Submodule.span_induction (p := fun x _ => Uq.K (RatFunc ℚ) v R μ * plusHom hv R x =
      ((v ^ degreePairing R μ ν : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (plusHom hv R x * Uq.K (RatFunc ℚ) v R μ)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, rfl, rfl⟩
    rw [plusHom_word]
    clear hx
    induction w with
    | nil => simp [degreePairing, LusztigFree.weight_nil]
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc, Uq.K_mul_E, smul_mul_assoc, mul_assoc, ih,
        mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add, ← mul_assoc,
        degreePairing_weight_cons]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, mul_add, ha, hb, add_mul, smul_add]
  · intro c a _ ha
    rw [map_smul, mul_smul_comm, ha, smul_mul_assoc, smul_comm]

/-- `K_μ x⁻ = v^(-⟨μ, ν⟩) x⁻ K_μ` for `x` of degree `ν`. -/
theorem K_mul_minusHom (μ : Λ) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) :
    Uq.K (RatFunc ℚ) v R μ * minusHom hv R x =
      ((v ^ (-degreePairing R μ ν) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (minusHom hv R x * Uq.K (RatFunc ℚ) v R μ) := by
  refine Submodule.span_induction (p := fun x _ => Uq.K (RatFunc ℚ) v R μ * minusHom hv R x =
      ((v ^ (-degreePairing R μ ν) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (minusHom hv R x * Uq.K (RatFunc ℚ) v R μ)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, rfl, rfl⟩
    rw [minusHom_word]
    clear hx
    induction w with
    | nil => simp [degreePairing, LusztigFree.weight_nil]
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc, Uq.K_mul_F, smul_mul_assoc, mul_assoc, ih,
        mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add, ← mul_assoc,
        degreePairing_weight_cons, neg_add]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, mul_add, ha, hb, add_mul, smul_add]
  · intro c a _ ha
    rw [map_smul, mul_smul_comm, ha, smul_mul_assoc, smul_comm]

end General

section Commutator

variable (R : LatticeDatum C Λ)

/-- Lusztig's parameter `v`, the inverse of the variable `q` of the field `ℚ(q)`. -/
noncomputable abbrev lusztigParameter : (RatFunc ℚ)ˣ :=
  (genericParameter ℚ)⁻¹

/-- The pairing of `μ = K_i` with a degree is that of the Cartan datum. -/
theorem degreePairing_root (i : I) (ν : I →₀ ℕ) :
    degreePairing R (R.root i) ν = ν.sum fun j n => (n : ℤ) * C.pairing i j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  show (ν j : ℤ) * R.pairing j (R.root i) = (ν j : ℤ) * C.pairing i j
  rw [R.pairing_root]
  rfl

/-- The powers of Lusztig's parameter, in terms of the variable. -/
theorem val_lusztigParameter_zpow (n : ℤ) :
    ((lusztigParameter ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ (-n) := by
  rw [inv_zpow', Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The commutator of `x⁺` with `F_i` at Lusztig's parameter:
`x⁺ F_i - F_i x⁺ = (r_i(x)⁺ K_i - K_i⁻¹ (_i r(x))⁺) / (v_i - v_i⁻¹)`. -/
theorem plusHom_mul_F_sub (i : I) (x : LusztigAlgebraB C) :
    plusHom (Or.inr rfl) R x * Uq.F (RatFunc ℚ) lusztigParameter R i -
        Uq.F (RatFunc ℚ) lusztigParameter R i * plusHom (Or.inr rfl) R x =
      (((lusztigParameter ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((lusztigParameter ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
        (plusHom (Or.inr rfl) R (LusztigAlgebraB.derRight C i x) *
            Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) -
          Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) *
            plusHom (Or.inr rfl) R (LusztigAlgebraB.der C i x)) := by
  classical
  induction x using LusztigAlgebraB.induction_on with
  | h P =>
  rw [LusztigAlgebraB.der_mk, LusztigAlgebraB.derRight_mk]
  induction P using LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil => simp [LusztigFree.word_nil]
    | cons j w ih =>
      have hK : Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) *
          plusHom (Or.inr rfl) R (LusztigAlgebraB.mk C (LusztigFree.word w)) =
          plusHom (Or.inr rfl) R (LusztigAlgebraB.mk C (LusztigFree.twist C i
            (LusztigFree.word w))) * Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) := by
        rw [K_mul_plusHom (Or.inr rfl) R (R.root i)
          (Submodule.subset_span ⟨w, rfl, rfl⟩), LusztigFree.twist_word, map_smul, map_smul,
          smul_mul_assoc, val_lusztigParameter_zpow, degreePairing_root]
      have hE : Uq.E (RatFunc ℚ) lusztigParameter R j *
          Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) =
          ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) •
            (Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) *
              Uq.E (RatFunc ℚ) lusztigParameter R j) := by
        rw [Uq.K_mul_E, smul_smul, val_lusztigParameter_zpow, ← zpow_add₀ RatFunc.X_ne_zero,
          map_neg, R.pairing_root]
        have h0 : -C.pairing i j + - -((C.d i : ℤ) * C.cartan i j) = 0 := by
          rw [CartanDatum.pairing]; ring
        rw [h0, zpow_zero, one_smul]
      have hcomm : ∀ A B : Uq (RatFunc ℚ) lusztigParameter R,
          Uq.E (RatFunc ℚ) lusztigParameter R j * A * B -
            B * (Uq.E (RatFunc ℚ) lusztigParameter R j * A) =
          Uq.E (RatFunc ℚ) lusztigParameter R j * (A * B - B * A) +
            (Uq.E (RatFunc ℚ) lusztigParameter R j * B -
              B * Uq.E (RatFunc ℚ) lusztigParameter R j) * A := by
        intro A B
        noncomm_ring
      rw [LusztigFree.word_cons, LusztigFree.der_ι_mul, LusztigFree.derRight_ι_mul]
      simp only [map_add, map_smul, map_mul, LusztigAlgebraB.mk_ι, plusHom_theta]
      rw [hcomm, ih]
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, if_pos rfl, Uq.E_mul_F_sub, smul_mul_assoc, mul_smul_comm, ← smul_add]
        congr 1
        rw [sub_mul, hK, mul_sub, ← mul_assoc, ← mul_assoc, hE, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm, mul_assoc (Uq.K _ _ _ _)]
        abel
      · rw [if_neg hj, if_neg hj, Uq.E_mul_F_comm hj, sub_self, zero_mul, add_zero, map_zero,
          map_zero, zero_add, zero_add, mul_smul_comm]
        congr 1
        rw [mul_sub, ← mul_assoc, ← mul_assoc, hE, smul_mul_assoc, mul_smul_comm, mul_assoc
          (Uq.K _ _ _ _)]
  | hadd x y hx hy =>
    simp only [map_add, add_mul, mul_add]
    rw [add_sub_add_comm, hx, hy, ← smul_add]
    congr 1
    abel
  | hsmul a x hx =>
    simp only [map_smul, smul_mul_assoc, mul_smul_comm]
    rw [← smul_sub, hx, ← smul_sub, smul_comm]

/-- The commutator of `x⁻` with `E_i` at Lusztig's parameter:
`x⁻ E_i - E_i x⁻ = (r_i(x)⁻ K_i⁻¹ - K_i (_i r(x))⁻) / (v_i - v_i⁻¹)`. -/
theorem minusHom_mul_E_sub (i : I) (x : LusztigAlgebraB C) :
    minusHom (Or.inr rfl) R x * Uq.E (RatFunc ℚ) lusztigParameter R i -
        Uq.E (RatFunc ℚ) lusztigParameter R i * minusHom (Or.inr rfl) R x =
      (((lusztigParameter ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((lusztigParameter ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
        (minusHom (Or.inr rfl) R (LusztigAlgebraB.derRight C i x) *
            Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) -
          Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) *
            minusHom (Or.inr rfl) R (LusztigAlgebraB.der C i x)) := by
  classical
  induction x using LusztigAlgebraB.induction_on with
  | h P =>
  rw [LusztigAlgebraB.der_mk, LusztigAlgebraB.derRight_mk]
  induction P using LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil => simp [LusztigFree.word_nil]
    | cons j w ih =>
      have hK : Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) *
          minusHom (Or.inr rfl) R (LusztigAlgebraB.mk C (LusztigFree.word w)) =
          minusHom (Or.inr rfl) R (LusztigAlgebraB.mk C (LusztigFree.twist C i
            (LusztigFree.word w))) * Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) := by
        have h0 : degreePairing R (-R.root i) (LusztigFree.weight w) =
            -degreePairing R (R.root i) (LusztigFree.weight w) := by
          simp [degreePairing, Finsupp.sum, map_neg]
        rw [K_mul_minusHom (Or.inr rfl) R (-R.root i)
          (Submodule.subset_span ⟨w, rfl, rfl⟩), LusztigFree.twist_word, map_smul, map_smul,
          smul_mul_assoc, h0, neg_neg, val_lusztigParameter_zpow, degreePairing_root]
      have hE : Uq.F (RatFunc ℚ) lusztigParameter R j *
          Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) =
          ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) •
            (Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) *
              Uq.F (RatFunc ℚ) lusztigParameter R j) := by
        rw [Uq.K_mul_F, smul_smul, val_lusztigParameter_zpow, ← zpow_add₀ RatFunc.X_ne_zero,
          R.pairing_root]
        have h0 : -C.pairing i j + - -((C.d i : ℤ) * C.cartan i j) = 0 := by
          rw [CartanDatum.pairing]; ring
        rw [h0, zpow_zero, one_smul]
      have hcomm : ∀ A B : Uq (RatFunc ℚ) lusztigParameter R,
          Uq.F (RatFunc ℚ) lusztigParameter R j * A * B -
            B * (Uq.F (RatFunc ℚ) lusztigParameter R j * A) =
          Uq.F (RatFunc ℚ) lusztigParameter R j * (A * B - B * A) +
            (Uq.F (RatFunc ℚ) lusztigParameter R j * B -
              B * Uq.F (RatFunc ℚ) lusztigParameter R j) * A := by
        intro A B
        noncomm_ring
      rw [LusztigFree.word_cons, LusztigFree.der_ι_mul, LusztigFree.derRight_ι_mul]
      simp only [map_add, map_smul, map_mul, LusztigAlgebraB.mk_ι, minusHom_theta]
      rw [hcomm, ih]
      by_cases hj : j = i
      · subst hj
        have hFE : Uq.F (RatFunc ℚ) lusztigParameter R j * Uq.E (RatFunc ℚ) lusztigParameter R j -
            Uq.E (RatFunc ℚ) lusztigParameter R j * Uq.F (RatFunc ℚ) lusztigParameter R j =
            (((lusztigParameter ^ C.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
                ((lusztigParameter ^ C.d j)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
              (Uq.K (RatFunc ℚ) lusztigParameter R (-R.root j) -
                Uq.K (RatFunc ℚ) lusztigParameter R (R.root j)) := by
          rw [← neg_sub, Uq.E_mul_F_sub, ← smul_neg, neg_sub]
        rw [if_pos rfl, if_pos rfl, hFE, smul_mul_assoc, mul_smul_comm, ← smul_add]
        congr 1
        rw [sub_mul, hK, mul_sub, ← mul_assoc, ← mul_assoc, hE, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm, mul_assoc (Uq.K _ _ _ _)]
        abel
      · rw [if_neg hj, if_neg hj, ← Uq.E_mul_F_comm (Ne.symm hj), sub_self, zero_mul, add_zero,
          map_zero, map_zero, zero_add, zero_add, mul_smul_comm]
        congr 1
        rw [mul_sub, ← mul_assoc, ← mul_assoc, hE, smul_mul_assoc, mul_smul_comm, mul_assoc
          (Uq.K _ _ _ _)]
  | hadd x y hx hy =>
    simp only [map_add, add_mul, mul_add]
    rw [add_sub_add_comm, hx, hy, ← smul_add]
    congr 1
    abel
  | hsmul a x hx =>
    simp only [map_smul, smul_mul_assoc, mul_smul_comm]
    rw [← smul_sub, hx, ← smul_sub, smul_comm]

end Commutator

end Published.QuantumGroup
