import Canon.Lemmas.Checks.Soergel.DoubledLetter
import Canon.Lemmas.FurtherTheorems.TriplyGraded.TripleIterated
import Canon.Lemmas.Soergel.Cartan.Tensor
import Canon.FurtherTheorems.TriplyGraded
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The triply graded homology of one crossing

The Rouquier complexes of a simple reflection and of its inverse over the polynomial ring in one
variable have one-dimensional triply graded homology. The calculation uses the models
`Soergel.BimoduleComplex.CFm` and `Soergel.BimoduleComplex.CFp` of these complexes.

## Main results

* `FurtherTheorems.TriplyGraded.nonempty_tripleHomology_generator` and
  `FurtherTheorems.TriplyGraded.subsingleton_tripleHomology_generator`: the generator of the braid
  group on two strands.
* `FurtherTheorems.TriplyGraded.nonempty_tripleHomology_inverse` and
  `FurtherTheorems.TriplyGraded.subsingleton_tripleHomology_inverse`: its inverse.
-/

open Soergel Soergel.BimoduleComplex MvPolynomial

noncomputable section

namespace FurtherTheorems.TriplyGraded

variable {k : Type} [Field k]

section OneVariable

/-- The subsets of a set with one element. -/
theorem eq_empty_or_eq_singleton_zero : ∀ J : Finset (Fin 1), J = ∅ ∨ J = {0} := by decide

variable (M : BimoduleComplex k 1)

/-- The difference of the two actions of the variable. -/
def actionDiff : M.carrier →ₗ[k] M.carrier := M.xl 0 - M.xr 0

/-- The Koszul chain with the given coefficients at the empty set and at the set `{0}`. -/
def chain (u v : M.carrier) : Finset (Fin 1) → M.carrier := fun J => if J = ∅ then u else v

variable {M}

/-- Every Koszul chain is given by two coefficients. -/
theorem chain_eq (f : Finset (Fin 1) → M.carrier) : chain M (f ∅) (f {0}) = f := by
  funext J
  obtain rfl | rfl := eq_empty_or_eq_singleton_zero J <;> simp [chain]

/-- The coefficients of a Koszul chain are unique. -/
theorem chain_inj {u v u' v' : M.carrier} : chain M u v = chain M u' v' ↔ u = u' ∧ v = v' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · simpa [chain] using congrFun h ∅
  · simpa [chain] using congrFun h {0}

/-- The Koszul differential in terms of the coefficients. -/
theorem hochschildDiff_chain (u v : M.carrier) :
    M.hochschildDiff (chain M u v) = chain M (actionDiff M v) 0 := by
  funext J
  obtain rfl | rfl := eq_empty_or_eq_singleton_zero J
  · simp [hochschildDiff, koszulDiff, chain, actionDiff]
  · have h : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide
    simp [hochschildDiff, koszulDiff, chain, h]

/-- The differential of the complex in terms of the coefficients. -/
theorem vert_chain (u v : M.carrier) : M.vert (chain M u v) = chain M (M.d u) (M.d v) := by
  funext J
  change M.d (chain M u v J) = _
  unfold chain
  split_ifs <;> rfl

/-- The degrees of a Koszul chain in terms of the coefficients. -/
theorem chain_mem_koszulChains {i p b : ℤ} {u v : M.carrier} :
    chain M u v ∈ M.koszulChains i p b ↔
      ((i = 0 → u ∈ M.piece p b) ∧ (i ≠ 0 → u = 0)) ∧
        ((i = 1 → v ∈ M.piece p b) ∧ (i ≠ 1 → v = 0)) := by
  rw [mem_koszulChains]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h J => ?_⟩
  · simpa [chain, eq_comm] using h ∅
  · simpa [chain, eq_comm] using h {0}
  · obtain rfl | rfl := eq_empty_or_eq_singleton_zero J
    · simpa [chain, eq_comm] using h.1
    · simpa [chain, eq_comm] using h.2

variable {p b : ℤ} {u v : M.carrier}

/-- The chain with zero coefficients is zero. -/
theorem chain_zero : chain M 0 0 = 0 := funext fun _ => ite_self _

/-- The cycles of Hochschild degree `0`. -/
theorem mem_iterCycles_zero :
    chain M u v ∈ iterCycles M.hochschildDiff M.vert (M.koszulChains 0 p b) ↔
      v = 0 ∧ u ∈ M.piece p b ∧ ∃ y, actionDiff M y = M.d u := by
  rw [mem_iterCycles, chain_mem_koszulChains]
  constructor
  · rintro ⟨⟨⟨hu, -⟩, -, hv⟩, -, y, hy⟩
    rw [← chain_eq y, hochschildDiff_chain, vert_chain, chain_inj] at hy
    exact ⟨hv zero_ne_one, hu rfl, _, hy.1⟩
  · rintro ⟨rfl, hu, y, hy⟩
    refine ⟨by simp [hu], ?_, chain M 0 y, ?_⟩
    · rw [hochschildDiff_chain, map_zero, chain_zero]
    · rw [hochschildDiff_chain, vert_chain, hy, map_zero]

/-- The boundaries of Hochschild degree `0`. -/
theorem mem_iterBoundaries_zero :
    chain M u v ∈ iterBoundaries M.hochschildDiff M.vert (M.koszulChains 0 p (b - 1))
      (M.koszulChains 0 p b) ↔
        v = 0 ∧ u ∈ M.piece p b ∧ ∃ y, ∃ w ∈ M.piece p (b - 1), actionDiff M y + M.d w = u := by
  have hadd (u v u' v' : M.carrier) : chain M u v + chain M u' v' = chain M (u + u') (v + v') := by
    funext J
    change chain M u v J + chain M u' v' J = _
    unfold chain
    split_ifs <;> rfl
  rw [mem_iterBoundaries]
  constructor
  · rintro ⟨y, w, hy, hw, -, h⟩
    rw [← chain_eq w, chain_mem_koszulChains] at hw
    rw [← chain_eq y, hochschildDiff_chain, chain_mem_koszulChains] at hy
    rw [← chain_eq y, ← chain_eq w, hochschildDiff_chain, vert_chain, hadd, chain_inj, zero_add,
      hw.2.2 zero_ne_one, map_zero] at h
    have hd := M.d_mem _ _ _ (hw.1.1 rfl)
    rw [sub_add_cancel] at hd
    exact ⟨h.2, h.1 ▸ add_mem (hy.1.1 rfl) hd, _, _, hw.1.1 rfl, h.1.symm⟩
  · rintro ⟨rfl, hu, y, w, hw, rfl⟩
    have hd := M.d_mem _ _ _ hw
    rw [sub_add_cancel] at hd
    refine ⟨chain M 0 y, chain M w 0, ?_, ?_, ?_, ?_⟩
    · rw [hochschildDiff_chain, chain_mem_koszulChains]
      have h := sub_mem hu hd
      rw [add_sub_cancel_right] at h
      simp [h]
    · rw [chain_mem_koszulChains]
      simp [hw]
    · rw [hochschildDiff_chain, map_zero, chain_zero]
    · rw [hochschildDiff_chain, vert_chain, hadd, map_zero, add_zero]

/-- The cycles of Hochschild degree `1`. -/
theorem mem_iterCycles_one :
    chain M u v ∈ iterCycles M.hochschildDiff M.vert (M.koszulChains 1 p b) ↔
      u = 0 ∧ v ∈ M.piece p b ∧ actionDiff M v = 0 ∧ M.d v = 0 := by
  rw [mem_iterCycles, chain_mem_koszulChains, hochschildDiff_chain, ← chain_zero, chain_inj]
  constructor
  · rintro ⟨⟨⟨-, hu⟩, hv, -⟩, h0, y, hy⟩
    rw [← chain_eq y, hochschildDiff_chain, vert_chain, chain_inj] at hy
    exact ⟨hu one_ne_zero, hv rfl, h0.1, hy.2.symm⟩
  · rintro ⟨rfl, hv, h0, hd⟩
    refine ⟨by simp [hv], ⟨h0, rfl⟩, 0, ?_⟩
    rw [map_zero, vert_chain, hd, map_zero, chain_zero]

/-- The boundaries of Hochschild degree `1`. -/
theorem mem_iterBoundaries_one :
    chain M u v ∈ iterBoundaries M.hochschildDiff M.vert (M.koszulChains 1 p (b - 1))
      (M.koszulChains 1 p b) ↔
        u = 0 ∧ ∃ w ∈ M.piece p (b - 1), actionDiff M w = 0 ∧ M.d w = v := by
  rw [mem_iterBoundaries]
  constructor
  · rintro ⟨y, w, hy, hw, h0, h⟩
    rw [← chain_eq w, chain_mem_koszulChains] at hw
    rw [← chain_eq w, hochschildDiff_chain, ← chain_zero, chain_inj] at h0
    have hy0 : M.hochschildDiff y = 0 := by
      rw [← chain_eq y, hochschildDiff_chain, chain_mem_koszulChains] at hy
      rw [← chain_eq y, hochschildDiff_chain, hy.1.2 one_ne_zero, chain_zero]
    rw [hy0, zero_add, ← chain_eq w, vert_chain, hw.1.2 one_ne_zero, map_zero, chain_inj] at h
    exact ⟨h.1, _, hw.2.1 rfl, h0.1, h.2.symm⟩
  · rintro ⟨rfl, w, hw, h0, rfl⟩
    refine ⟨0, chain M 0 w, by simp, ?_, ?_, ?_⟩
    · rw [chain_mem_koszulChains]
      simp [hw]
    · rw [hochschildDiff_chain, h0, chain_zero]
    · rw [map_zero, zero_add, vert_chain, map_zero]

/-- There are Koszul chains only in the Hochschild degrees `0` and `1`. -/
theorem iterCycles_eq_bot {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    iterCycles M.hochschildDiff M.vert (M.koszulChains i p b) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
  have h := (mem_iterCycles.1 hz).1
  rw [← chain_eq z, chain_mem_koszulChains] at h
  rw [← chain_eq z, h.1.2 h0, h.2.2 h1, chain_zero]

end OneVariable

/-- A quotient is a line when a linear form takes the value `1` and vanishes exactly at the elements
that are divided out. -/
theorem nonempty_quotient_equiv_field {V : Type*} [AddCommGroup V] [Module k V]
    {Z B : Submodule k V} (φ : V →ₗ[k] k) {v : V} (hv : v ∈ Z) (h1 : φ v = 1)
    (h : ∀ z ∈ Z, z ∈ B ↔ φ z = 0) : Nonempty ((↥Z ⧸ B.submoduleOf Z) ≃ₗ[k] k) :=
  ⟨(Submodule.quotEquivOfEq (B.submoduleOf Z) (φ.domRestrict Z).ker
    (Submodule.ext fun z => h z z.2)).trans ((φ.domRestrict Z).quotKerEquivOfSurjective fun c =>
      ⟨c • ⟨v, hv⟩, by simp [h1]⟩)⟩

/-- A quotient is zero when everything is divided out. -/
theorem subsingleton_quotient {V : Type*} [AddCommGroup V] [Module k V] {Z B : Submodule k V}
    (h : Z ≤ B) : Subsingleton (↥Z ⧸ B.submoduleOf Z) :=
  Submodule.Quotient.subsingleton_iff.2 (Submodule.submoduleOf_eq_top.2 h)

/-- A homogeneous polynomial in one variable without constant term is a multiple of the variable. -/
theorem exists_X_mul_eq {a : ℤ} {f : MvPolynomial (Fin 1) k} (hf : f ∈ polyPiece k 1 a)
    (h0 : constantCoeff f = 0) : ∃ g ∈ polyPiece k 1 (a - 2), X 0 * g = f := by
  have h : f ∈ Ideal.span (X '' ({0} : Set (Fin 1))) := by
    rw [mem_ideal_span_X_image]
    intro m hm
    refine ⟨0, rfl, fun h => ?_⟩
    obtain rfl : m = 0 := Finsupp.ext fun i => Subsingleton.elim i 0 ▸ h
    exact mem_support_iff.1 hm h0
  rw [Set.image_singleton, Ideal.mem_span_singleton] at h
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, Checks.DoubledLetter.mem_of_mul_mem (X_mem_polyPiece k 1 0) (X_ne_zero 0) hf, rfl⟩

section Crossing

variable (A : QuantumGroup.CartanDatum (Fin 1))

variable (k) in
/-- The model of the complex `R(-1) → B_s`. -/
abbrev negativeModel : BimoduleComplex k 1 := CFm A 0 (regular k 1)

namespace negativeModel

variable {A}

/-- The component in `R(-1)`. -/
def p0 : (negativeModel k A).carrier →ₗ[k] MvPolynomial (Fin 1) k := CFm.p0 A 0

/-- The coefficient of `1 ⊗ 1` in `B_s`. -/
def p1 : (negativeModel k A).carrier →ₗ[k] MvPolynomial (Fin 1) k := CFm.p1 A 0

/-- The coefficient of `α ⊗ 1` in `B_s`. -/
def p2 : (negativeModel k A).carrier →ₗ[k] MvPolynomial (Fin 1) k := CFm.p2 A 0

/-- The element with given components. -/
def mk (r f g : MvPolynomial (Fin 1) k) : (negativeModel k A).carrier := (r, f, g)

section

variable (r f g : MvPolynomial (Fin 1) k)

@[simp] theorem p0_mk : p0 (mk r f g : (negativeModel k A).carrier) = r := rfl

@[simp] theorem p1_mk : p1 (mk r f g : (negativeModel k A).carrier) = f := rfl

@[simp] theorem p2_mk : p2 (mk r f g : (negativeModel k A).carrier) = g := rfl

end

variable {m m' : (negativeModel k A).carrier}

/-- Elements with the same components are equal. -/
theorem ext (h0 : p0 m = p0 m') (h1 : p1 m = p1 m') (h2 : p2 m = p2 m') : m = m' :=
  CFm.ext A 0 h0 h1 h2

/-- The degrees of an element in terms of its components. -/
theorem mem_piece {p b : ℤ} : m ∈ (negativeModel k A).piece p b ↔
    p0 m ∈ (if b = -1 then polyPiece k 1 (p - 1) else ⊥) ∧
      p1 m ∈ (if b = 0 then polyPiece k 1 (p + 1) else ⊥) ∧
        p2 m ∈ (if b = 0 then polyPiece k 1 (p - 1) else ⊥) := by
  refine (CFm.mem_piece_iff A 0 p b m).trans ?_
  change p0 m ∈ (if b - -1 = 0 then polyPiece k 1 (p - 1) else ⊥) ∧ _ ↔ _
  simp only [sub_eq_zero]
  rfl

@[simp] theorem p0_d : p0 ((negativeModel k A).d m) = 0 := (CFm.p0_d A 0 m).trans neg_zero

@[simp] theorem p1_d : p1 ((negativeModel k A).d m) = X 0 * p0 m :=
  (CFm.p1_d A 0 m).trans (add_zero _)

@[simp] theorem p2_d : p2 ((negativeModel k A).d m) = p0 m := (CFm.p2_d A 0 m).trans (add_zero _)

@[simp] theorem p0_actionDiff : p0 (actionDiff _ m) = 0 := by
  change X 0 * p0 m - X 0 * p0 m = 0
  rw [sub_self]

variable [CharZero k]

@[simp] theorem p1_actionDiff : p1 (actionDiff _ m) = X 0 * (X 0 * p2 m - p1 m) := by
  change (X 0 * p1 m + halfCartan k A 0 0 • (-(X 0 * p1 m) + X 0 * (X 0 * p2 m))) - X 0 * p1 m = _
  rw [halfCartan_self, one_smul]
  ring

@[simp] theorem p2_actionDiff : p2 (actionDiff _ m) = p1 m - X 0 * p2 m := by
  change (X 0 * p2 m + halfCartan k A 0 0 • (p1 m - X 0 * p2 m)) - X 0 * p2 m = _
  rw [halfCartan_self, one_smul]
  ring

/-- In Hochschild degree `0` a cycle is a boundary if and only if its coefficient of `1 ⊗ 1` has no
constant term. -/
theorem mem_iterBoundaries_iff {p b : ℤ} {z : Finset (Fin 1) → (negativeModel k A).carrier}
    (hz : z ∈ iterCycles (negativeModel k A).hochschildDiff (negativeModel k A).vert
      ((negativeModel k A).koszulChains 0 p b)) :
    z ∈ iterBoundaries (negativeModel k A).hochschildDiff (negativeModel k A).vert
      ((negativeModel k A).koszulChains 0 p (b - 1)) ((negativeModel k A).koszulChains 0 p b) ↔
        constantCoeff (p1 (z ∅)) = 0 := by
  have h2 : (2 : MvPolynomial (Fin 1) k) ≠ 0 := two_ne_zero
  rw [← chain_eq z, mem_iterCycles_zero] at hz
  obtain ⟨hv, hu, y, hy⟩ := hz
  set u := z ∅ with hu'
  have h0 : p0 u = 0 := by
    have e1 := congrArg p1 hy
    have e2 := congrArg p2 hy
    rw [p1_actionDiff, p1_d] at e1
    rw [p2_actionDiff, p2_d] at e2
    have e3 : 2 * (X 0 * p0 u) = 0 := by linear_combination -e1 - X 0 * e2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left h2)).resolve_left (X_ne_zero 0)
  rw [← chain_eq z, mem_iterBoundaries_zero, ← hu']
  constructor
  · rintro ⟨-, -, y, w, -, h⟩
    simp [← h]
  · intro hc
    refine ⟨hv, hu, ?_⟩
    obtain ⟨g, hg, hgu⟩ : ∃ g ∈ (if b = 0 then polyPiece k 1 (p - 1) else ⊥), X 0 * g = p1 u := by
      have h1 := (mem_piece.1 hu).2.1
      split_ifs at h1 ⊢
      · obtain ⟨g, hg, hgu⟩ := exists_X_mul_eq h1 hc
        exact ⟨g, by convert hg using 2; ring, hgu⟩
      · exact ⟨0, rfl, by rw [mul_zero, (Submodule.mem_bot k).1 h1]⟩
    have hC : C (2 : k)⁻¹ * 2 = (1 : MvPolynomial (Fin 1) k) := by
      rw [← map_ofNat C, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1]
    refine ⟨mk 0 ((2 : k)⁻¹ • (p2 u - g)) 0, mk ((2 : k)⁻¹ • (p2 u + g)) 0 0, mem_piece.2 ?_,
      ext ?_ ?_ ?_⟩
    · have h1 := (mem_piece.1 hu).2.2
      by_cases hb : b = 0
      · subst hb
        simp only [if_true] at h1 hg
        simpa using Submodule.smul_mem _ _ (add_mem h1 hg)
      · simp only [if_neg hb, Submodule.mem_bot] at h1 hg
        simp [h1, hg]
    · simp [h0]
    · rw [map_add, p1_actionDiff, p1_d, p0_mk, p1_mk, p2_mk, ← hgu, smul_eq_C_mul, smul_eq_C_mul]
      linear_combination X 0 * g * hC
    · rw [map_add, p2_actionDiff, p2_d, p0_mk, p1_mk, p2_mk, smul_eq_C_mul, smul_eq_C_mul]
      linear_combination p2 u * hC

/-- In Hochschild degree `1` every cycle is a boundary. -/
theorem iterCycles_one_le (p b : ℤ) :
    iterCycles (negativeModel k A).hochschildDiff (negativeModel k A).vert
      ((negativeModel k A).koszulChains 1 p b) ≤
        iterBoundaries (negativeModel k A).hochschildDiff (negativeModel k A).vert
          ((negativeModel k A).koszulChains 1 p (b - 1))
            ((negativeModel k A).koszulChains 1 p b) := by
  intro z hz
  rw [← chain_eq z, mem_iterCycles_one] at hz
  obtain ⟨hu, hv, h0, hd⟩ := hz
  set v := z {0} with hv'
  have e0 := congrArg p2 hd
  have e1 := congrArg p2 h0
  rw [p2_d, map_zero] at e0
  rw [p2_actionDiff, map_zero, sub_eq_zero] at e1
  rw [← chain_eq z, mem_iterBoundaries_one, ← hv']
  refine ⟨hu, mk (p2 v) 0 0, mem_piece.2 ?_, ext ?_ ?_ ?_, ext ?_ ?_ ?_⟩
  · simpa using (mem_piece.1 hv).2.2
  all_goals simp [e0, e1]

end negativeModel

open negativeModel in
/-- The triply graded homology of the complex `R(-1) → B_s` is a line in Hochschild degree `0`,
polynomial degree `-1` and cohomological degree `0`. -/
theorem nonempty_tripleHomology_negativeModel [CharZero k] :
    Nonempty (tripleHomology (negativeModel k A) 0 (-1) 0 ≃ₗ[k] k) := by
  obtain ⟨e⟩ := nonempty_iterHomology_linearEquiv_tripleHomology (negativeModel k A) 0 (-1) 0
  have hv : chain _ (mk 0 1 0) 0 ∈ iterCycles (negativeModel k A).hochschildDiff
      (negativeModel k A).vert ((negativeModel k A).koszulChains 0 (-1) 0) := by
    refine mem_iterCycles_zero.2 ⟨rfl, mem_piece.2 ?_, 0, ext ?_ ?_ ?_⟩
    · simpa using one_mem_polyPiece k 1
    all_goals simp
  let φ : (Finset (Fin 1) → (negativeModel k A).carrier) →ₗ[k] k :=
    lcoeff k 0 ∘ₗ p1 ∘ₗ LinearMap.proj ∅
  obtain ⟨e'⟩ := nonempty_quotient_equiv_field φ hv coeff_zero_one
    fun z hz => mem_iterBoundaries_iff hz
  exact ⟨e.symm.trans e'⟩

open negativeModel in
/-- The triply graded homology of the complex `R(-1) → B_s` is zero in all other degrees. -/
theorem subsingleton_tripleHomology_negativeModel [CharZero k] {i p b : ℤ}
    (h : ¬ (i = 0 ∧ p = -1 ∧ b = 0)) : Subsingleton (tripleHomology (negativeModel k A) i p b) := by
  obtain ⟨e⟩ := nonempty_iterHomology_linearEquiv_tripleHomology (negativeModel k A) i p b
  refine (e.symm.toEquiv.subsingleton_congr).2 (subsingleton_quotient ?_)
  by_cases h1 : i = 1
  · subst h1
    exact iterCycles_one_le p b
  by_cases h0 : i = 0
  · subst h0
    intro z hz
    rw [mem_iterBoundaries_iff hz]
    have hz' := hz
    rw [← chain_eq z, mem_iterCycles_zero] at hz'
    have h2 := (mem_piece.1 hz'.2.1).2.1
    split_ifs at h2 with hb
    · have h3 : p + 1 ≠ 0 := fun h3 => h ⟨rfl, by omega, hb⟩
      by_contra h4
      exact h3 ((mem_polyPiece_iff k 1).1 h2 0 h4).symm
    · rw [(Submodule.mem_bot k).1 h2, map_zero]
  · rw [iterCycles_eq_bot h0 h1]
    exact bot_le

variable (k) in
/-- The model of the complex `B_s → R(1)`. -/
abbrev positiveModel : BimoduleComplex k 1 := CFp A 0 (regular k 1)

namespace positiveModel

variable {A}

/-- The coefficient of `1 ⊗ 1` in `B_s`. -/
def p0 : (positiveModel k A).carrier →ₗ[k] MvPolynomial (Fin 1) k := CFp.p0 A 0

/-- The coefficient of `α ⊗ 1` in `B_s`. -/
def p1 : (positiveModel k A).carrier →ₗ[k] MvPolynomial (Fin 1) k := CFp.p1 A 0

/-- The component in `R(1)`. -/
def p2 : (positiveModel k A).carrier →ₗ[k] MvPolynomial (Fin 1) k := CFp.p2 A 0

/-- The element with given components. -/
def mk (f g r : MvPolynomial (Fin 1) k) : (positiveModel k A).carrier := ((f, g), r)

section

variable (f g r : MvPolynomial (Fin 1) k)

@[simp] theorem p0_mk : p0 (mk f g r : (positiveModel k A).carrier) = f := rfl

@[simp] theorem p1_mk : p1 (mk f g r : (positiveModel k A).carrier) = g := rfl

@[simp] theorem p2_mk : p2 (mk f g r : (positiveModel k A).carrier) = r := rfl

end

variable {m m' : (positiveModel k A).carrier}

/-- Elements with the same components are equal. -/
theorem ext (h0 : p0 m = p0 m') (h1 : p1 m = p1 m') (h2 : p2 m = p2 m') : m = m' :=
  CFp.ext A 0 h0 h1 h2

/-- The degrees of an element in terms of its components. -/
theorem mem_piece {p b : ℤ} : m ∈ (positiveModel k A).piece p b ↔
    p0 m ∈ (if b = 0 then polyPiece k 1 (p + 1) else ⊥) ∧
      p1 m ∈ (if b = 0 then polyPiece k 1 (p - 1) else ⊥) ∧
        p2 m ∈ (if b = 1 then polyPiece k 1 (p + 1) else ⊥) := by
  refine (CFp.mem_piece_iff A 0 p b m).trans ?_
  change _ ∧ _ ∧ p2 m ∈ (if b - 1 = 0 then polyPiece k 1 (p - -1) else ⊥) ↔ _
  simp only [sub_eq_zero, sub_neg_eq_add]
  rfl

@[simp] theorem p0_d : p0 ((positiveModel k A).d m) = 0 := CFp.p0_d A 0 m

@[simp] theorem p1_d : p1 ((positiveModel k A).d m) = 0 := CFp.p1_d A 0 m

@[simp] theorem p2_d : p2 ((positiveModel k A).d m) = p0 m + X 0 * p1 m :=
  (CFp.p2_d A 0 m).trans (sub_zero _)

@[simp] theorem p2_actionDiff : p2 (actionDiff _ m) = 0 := by
  change X 0 * p2 m - X 0 * p2 m = 0
  rw [sub_self]

variable [CharZero k]

@[simp] theorem p0_actionDiff : p0 (actionDiff _ m) = X 0 * (X 0 * p1 m - p0 m) := by
  change (X 0 * p0 m + halfCartan k A 0 0 • (-(X 0 * p0 m) + X 0 * (X 0 * p1 m))) - X 0 * p0 m = _
  rw [halfCartan_self, one_smul]
  ring

@[simp] theorem p1_actionDiff : p1 (actionDiff _ m) = p0 m - X 0 * p1 m := by
  change (X 0 * p1 m + halfCartan k A 0 0 • (p0 m - X 0 * p1 m)) - X 0 * p1 m = _
  rw [halfCartan_self, one_smul]
  ring

/-- In Hochschild degree `0` every cycle is a boundary. -/
theorem iterCycles_zero_le (p b : ℤ) :
    iterCycles (positiveModel k A).hochschildDiff (positiveModel k A).vert
      ((positiveModel k A).koszulChains 0 p b) ≤
        iterBoundaries (positiveModel k A).hochschildDiff (positiveModel k A).vert
          ((positiveModel k A).koszulChains 0 p (b - 1))
            ((positiveModel k A).koszulChains 0 p b) := by
  intro z hz
  rw [← chain_eq z, mem_iterCycles_zero] at hz
  obtain ⟨hv, hu, y, hy⟩ := hz
  set u := z ∅ with hu'
  have e := congrArg p2 hy
  rw [p2_d, p2_actionDiff] at e
  rw [← chain_eq z, mem_iterBoundaries_zero, ← hu']
  refine ⟨hv, hu, mk (p1 u) 0 0, mk (p2 u) 0 0, mem_piece.2 ?_, ext ?_ ?_ ?_⟩
  · simpa [sub_eq_zero] using (mem_piece.1 hu).2.2
  · rw [map_add, p0_actionDiff, p0_d, p0_mk, p1_mk]
    linear_combination e
  · simp
  · simp

/-- In Hochschild degree `1` a cycle is a boundary if and only if its component in `R(1)` has no
constant term. -/
theorem mem_iterBoundaries_iff {p b : ℤ} {z : Finset (Fin 1) → (positiveModel k A).carrier}
    (hz : z ∈ iterCycles (positiveModel k A).hochschildDiff (positiveModel k A).vert
      ((positiveModel k A).koszulChains 1 p b)) :
    z ∈ iterBoundaries (positiveModel k A).hochschildDiff (positiveModel k A).vert
      ((positiveModel k A).koszulChains 1 p (b - 1)) ((positiveModel k A).koszulChains 1 p b) ↔
        constantCoeff (p2 (z {0})) = 0 := by
  have h2 : (2 : MvPolynomial (Fin 1) k) ≠ 0 := two_ne_zero
  rw [← chain_eq z, mem_iterCycles_one] at hz
  obtain ⟨hu, hv, h0, hd⟩ := hz
  set v := z {0} with hv'
  have e0 := congrArg p1 h0
  have e1 := congrArg p2 hd
  rw [p1_actionDiff, map_zero] at e0
  rw [p2_d, map_zero] at e1
  have e2 : 2 * (X 0 * p1 v) = 0 := by linear_combination e1 - e0
  have e3 : p1 v = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left h2)).resolve_left
    (X_ne_zero 0)
  have e4 : p0 v = 0 := by simpa [e3] using e1
  rw [← chain_eq z, mem_iterBoundaries_one, ← hv']
  constructor
  · rintro ⟨-, w, -, hw, h⟩
    have e := congrArg p1 hw
    rw [p1_actionDiff, map_zero, sub_eq_zero] at e
    simp [← h, e]
  · intro hc
    obtain ⟨g, hg, hgv⟩ : ∃ g ∈ (if b = 1 then polyPiece k 1 (p - 1) else ⊥), X 0 * g = p2 v := by
      have h1 := (mem_piece.1 hv).2.2
      split_ifs at h1 ⊢
      · obtain ⟨g, hg, hgv⟩ := exists_X_mul_eq h1 hc
        exact ⟨g, by convert hg using 2; ring, hgv⟩
      · exact ⟨0, rfl, by rw [mul_zero, (Submodule.mem_bot k).1 h1]⟩
    have hC : C (2 : k)⁻¹ * 2 = (1 : MvPolynomial (Fin 1) k) := by
      rw [← map_ofNat C, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1]
    refine ⟨hu, mk (X 0 * ((2 : k)⁻¹ • g)) ((2 : k)⁻¹ • g) 0, mem_piece.2 ?_, ext ?_ ?_ ?_,
      ext ?_ ?_ ?_⟩
    · by_cases hb : b = 1
      · subst hb
        rw [if_pos rfl] at hg
        have h3 := X_mul_mem_polyPiece k 1 0 _ _ hg
        rw [show p - 1 + 2 = p + 1 by ring] at h3
        simpa using ⟨h3, hg⟩
      · rw [if_neg hb, Submodule.mem_bot] at hg
        simp [hg]
    · simp
    · simp
    · simp
    · simp [e4]
    · simp [e3]
    · rw [p2_d, p0_mk, p1_mk, ← hgv, smul_eq_C_mul]
      linear_combination X 0 * g * hC

end positiveModel

open positiveModel in
/-- The triply graded homology of the complex `B_s → R(1)` is a line in Hochschild degree `1`,
polynomial degree `-1` and cohomological degree `1`. -/
theorem nonempty_tripleHomology_positiveModel [CharZero k] :
    Nonempty (tripleHomology (positiveModel k A) 1 (-1) 1 ≃ₗ[k] k) := by
  obtain ⟨e⟩ := nonempty_iterHomology_linearEquiv_tripleHomology (positiveModel k A) 1 (-1) 1
  have hv : chain _ 0 (mk 0 0 1) ∈ iterCycles (positiveModel k A).hochschildDiff
      (positiveModel k A).vert ((positiveModel k A).koszulChains 1 (-1) 1) := by
    refine mem_iterCycles_one.2 ⟨rfl, mem_piece.2 ?_, ext ?_ ?_ ?_, ext ?_ ?_ ?_⟩
    · simpa using one_mem_polyPiece k 1
    all_goals simp
  let φ : (Finset (Fin 1) → (positiveModel k A).carrier) →ₗ[k] k :=
    lcoeff k 0 ∘ₗ p2 ∘ₗ LinearMap.proj {0}
  obtain ⟨e'⟩ := nonempty_quotient_equiv_field φ hv coeff_zero_one
    fun z hz => mem_iterBoundaries_iff hz
  exact ⟨e.symm.trans e'⟩

open positiveModel in
/-- The triply graded homology of the complex `B_s → R(1)` is zero in all other degrees. -/
theorem subsingleton_tripleHomology_positiveModel [CharZero k] {i p b : ℤ}
    (h : ¬ (i = 1 ∧ p = -1 ∧ b = 1)) : Subsingleton (tripleHomology (positiveModel k A) i p b) := by
  obtain ⟨e⟩ := nonempty_iterHomology_linearEquiv_tripleHomology (positiveModel k A) i p b
  refine (e.symm.toEquiv.subsingleton_congr).2 (subsingleton_quotient ?_)
  by_cases h0 : i = 0
  · subst h0
    exact iterCycles_zero_le p b
  by_cases h1 : i = 1
  · subst h1
    intro z hz
    rw [mem_iterBoundaries_iff hz]
    have hz' := hz
    rw [← chain_eq z, mem_iterCycles_one] at hz'
    have h2 := (mem_piece.1 hz'.2.1).2.2
    split_ifs at h2 with hb
    · have h3 : p + 1 ≠ 0 := fun h3 => h ⟨rfl, by omega, hb⟩
      by_contra h4
      exact h3 ((mem_polyPiece_iff k 1).1 h2 0 h4).symm
    · rw [(Submodule.mem_bot k).1 h2, map_zero]
  · rw [iterCycles_eq_bot h0 h1]
    exact bot_le

end Crossing

section Word

open QuantumGroup

/-- The triply graded homology of the generator on two strands is a line in the degrees `0`, `0`,
`0`. -/
theorem nonempty_tripleHomology_generator :
    Nonempty (tripleHomology (rouquierComplex 2 [(0, true)]) 0 0 0 ≃ₗ[ℚ] ℚ) := by
  have h : rouquierComplex 2 [(0, true)] =
      ((cartanNegative ℚ ((CartanDatum.typeA 1).rootRealization ℚ) 0).tensor
        (regular ℚ 1)).shift 1 0 := rfl
  obtain ⟨e⟩ := tripleHomology_equiv_of_homotopyEquivalent ((cartanNegative_tensor ℚ
    (CartanDatum.typeA 1) 0 (regular ℚ 1)).shift 1 0).homotopyEquivalent 0 0 0
  obtain ⟨e'⟩ := nonempty_tripleHomology_shift (negativeModel ℚ (CartanDatum.typeA 1)) 1 0 0 0
  obtain ⟨e''⟩ := nonempty_tripleHomology_negativeModel (k := ℚ) (CartanDatum.typeA 1)
  rw [h]
  exact ⟨(e.trans e').trans e''⟩

/-- The triply graded homology of the generator on two strands is zero in all other degrees. -/
theorem subsingleton_tripleHomology_generator {i q b : ℤ} (hd : ¬ (i = 0 ∧ q = 0 ∧ b = 0)) :
    Subsingleton (tripleHomology (rouquierComplex 2 [(0, true)]) i q b) := by
  have h : rouquierComplex 2 [(0, true)] =
      ((cartanNegative ℚ ((CartanDatum.typeA 1).rootRealization ℚ) 0).tensor
        (regular ℚ 1)).shift 1 0 := rfl
  obtain ⟨e⟩ := tripleHomology_equiv_of_homotopyEquivalent ((cartanNegative_tensor ℚ
    (CartanDatum.typeA 1) 0 (regular ℚ 1)).shift 1 0).homotopyEquivalent i q b
  obtain ⟨e'⟩ := nonempty_tripleHomology_shift (negativeModel ℚ (CartanDatum.typeA 1)) 1 i q b
  rw [h]
  exact ((e.trans e').toEquiv.subsingleton_congr).2
    (subsingleton_tripleHomology_negativeModel (k := ℚ) (CartanDatum.typeA 1) (by omega))

/-- The triply graded homology of the inverse of the generator on two strands is a line in
Hochschild degree `1`, polynomial degree `-2` and cohomological degree `1`. -/
theorem nonempty_tripleHomology_inverse :
    Nonempty (tripleHomology (rouquierComplex 2 [(0, false)]) 1 (-2) 1 ≃ₗ[ℚ] ℚ) := by
  have h : rouquierComplex 2 [(0, false)] =
      ((cartanPositive ℚ ((CartanDatum.typeA 1).rootRealization ℚ) 0).tensor
        (regular ℚ 1)).shift (-1) 0 := rfl
  obtain ⟨e⟩ := tripleHomology_equiv_of_homotopyEquivalent ((cartanPositive_tensor ℚ
    (CartanDatum.typeA 1) 0 (regular ℚ 1)).shift (-1) 0).homotopyEquivalent 1 (-2) 1
  obtain ⟨e'⟩ :=
    nonempty_tripleHomology_shift (positiveModel ℚ (CartanDatum.typeA 1)) (-1) 1 (-2) 1
  obtain ⟨e''⟩ := nonempty_tripleHomology_positiveModel (k := ℚ) (CartanDatum.typeA 1)
  rw [h]
  exact ⟨(e.trans e').trans e''⟩

/-- The triply graded homology of the inverse of the generator on two strands is zero in all other
degrees. -/
theorem subsingleton_tripleHomology_inverse {i q b : ℤ} (hd : ¬ (i = 1 ∧ q = -2 ∧ b = 1)) :
    Subsingleton (tripleHomology (rouquierComplex 2 [(0, false)]) i q b) := by
  have h : rouquierComplex 2 [(0, false)] =
      ((cartanPositive ℚ ((CartanDatum.typeA 1).rootRealization ℚ) 0).tensor
        (regular ℚ 1)).shift (-1) 0 := rfl
  obtain ⟨e⟩ := tripleHomology_equiv_of_homotopyEquivalent ((cartanPositive_tensor ℚ
    (CartanDatum.typeA 1) 0 (regular ℚ 1)).shift (-1) 0).homotopyEquivalent i q b
  obtain ⟨e'⟩ := nonempty_tripleHomology_shift (positiveModel ℚ (CartanDatum.typeA 1)) (-1) i q b
  rw [h]
  exact ((e.trans e').toEquiv.subsingleton_congr).2
    (subsingleton_tripleHomology_positiveModel (k := ℚ) (CartanDatum.typeA 1) (by omega))

end Word

end FurtherTheorems.TriplyGraded
