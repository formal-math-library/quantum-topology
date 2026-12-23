/-
A character of one black strand among red strands of positive weights.
-/
import Canon.Lemmas.KhovanovStudies.WebsterDerived.MinimalCovers
import Canon.Lemmas.KLR.StrandAdditionFlip

/-!
# The character of a position of the black strand

For one black strand among red strands of positive weights and a position `p` other than the
leftmost, the constant term of the diagonal entry at `p` in the polynomial representation is
multiplicative, since the weights of the positions differ. It is a character of the block that is
`1` on the idempotent of `p` and `0` on every other generating diagram and in degrees other than
`0`.

## Main definitions

* `KhovanovStudies.WebsterCapBeside.positionCharacter`: the character.
-/

universe u

noncomputable section

namespace KhovanovStudies.WebsterCapBeside

open KLR KLR.CupCap QuantumGroup FoamCat.Webster Polynomial
open StendhalTriple (onePos)
open KLR.StendhalAlgebra (RedPos redWeight polyRep)
open KLR.TensorProductAlgebra (idem lamSum oneBasis)

attribute [local instance] KLR.StendhalAlgebra.redPosFintype

variable {I : Type u} {k : Type u} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) {n : ℕ}
  (lam : Fin n → I → ℕ) (i : I)

/-- Two positions with the same weight are the same, for positive weights. -/
theorem eq_of_redWeight_eq (hlam : ∀ m, 1 ≤ lam m i) {a b : RedPos n i}
    (h : redWeight lam i a = redWeight lam i b) : a = b := by
  let s : StendhalTriple lam ({i} : Multiset I) := ⟨(onePos lam i 0).seq, a⟩
  let t : StendhalTriple lam ({i} : Multiset I) := ⟨(onePos lam i 0).seq, b⟩
  change redWeight lam i s.kappa = redWeight lam i t.kappa at h
  rw [StendhalAlgebra.redWeight_kappa, StendhalAlgebra.redWeight_kappa] at h
  have hpos : s.pos = t.pos := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (WebsterDerived.lamSum_lt_lamSum i hlam hlt t.pos_le).ne h
    · exact (WebsterDerived.lamSum_lt_lamSum i hlam hlt s.pos_le).ne' h
  show s.kappa = t.kappa
  rw [s.eq_onePos, t.eq_onePos, hpos]

/-- A polynomial that a smaller power of `X` times itself must make up has no constant term. -/
theorem coeff_zero_eq_zero_of_dvd {f : k[X]} {a b : ℕ} (hab : a < b)
    (h : X ^ b ∣ f * X ^ a) : f.coeff 0 = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  rw [show a + d + 1 = (d + 1) + a by omega, pow_add] at h
  have h' := (mul_dvd_mul_iff_right (pow_ne_zero a (X_ne_zero (R := k)))).1 h
  exact X_dvd_iff.1 ((dvd_pow_self X d.succ_ne_zero).trans h')

variable (p : ℕ) (hlam : ∀ m, 1 ≤ lam m i)

/-- The constant term of the diagonal entry at `p`. -/
def positionValue : StendhalAlgebra Q lam ({i} : Multiset I) →ₐ[k] k where
  toFun x := (polyRep Q lam i x (onePos lam i p).kappa (onePos lam i p).kappa).coeff 0
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    rw [map_mul, Matrix.mul_apply, finsetSum_coeff,
      Finset.sum_eq_single (onePos lam i p).kappa (fun a _ ha => ?_)
        (fun h => absurd (Finset.mem_univ _) h), mul_coeff_zero]
    have hx := StendhalAlgebra.polyRep_mem_weightSubalgebra Q lam i x (onePos lam i p).kappa a
    have hy := StendhalAlgebra.polyRep_mem_weightSubalgebra Q lam i y a (onePos lam i p).kappa
    rw [mul_coeff_zero]
    rcases Nat.lt_or_gt_of_ne (fun h => ha (eq_of_redWeight_eq lam i hlam h)) with h | h
    · exact mul_eq_zero_of_left (coeff_zero_eq_zero_of_dvd h hx) _
    · exact mul_eq_zero_of_right _ (coeff_zero_eq_zero_of_dvd h hy)
  commutes' r := by simp [Matrix.algebraMap_matrix_apply]

variable {p} (hp : p ≤ n)

include hp in
/-- The position of a triple is read from where its red strands are. -/
theorem kappa_eq_iff {s : StendhalTriple lam ({i} : Multiset I)} :
    s.kappa = (onePos lam i p).kappa ↔ s.pos = p := by
  refine ⟨fun h => ?_, fun h => by rw [s.eq_onePos, h]⟩
  rw [← StendhalTriple.pos_onePos (lam := lam) (i := i) hp]
  simp only [StendhalTriple.pos, h]

variable (hp0 : p ≠ 0)

/-- **The character of the position `p`.** -/
def positionCharacter : TensorProductAlgebra Q lam ({i} : Multiset I) →ₐ[k] k :=
  TensorProductAlgebra.lift Q lam (positionValue Q lam i p hlam) fun s hs => by
    show (polyRep Q lam i (StendhalAlgebra.idem Q lam s) _ _).coeff 0 = 0
    rw [StendhalAlgebra.polyRep_idem, Matrix.single_apply, if_neg, coeff_zero]
    intro h
    exact hp0 (((kappa_eq_iff lam i hp).1 h.1).symm.trans (s.isViolated_iff_pos.1 hs))

/-- Its value is that of the constant term. -/
theorem positionCharacter_mk (x : StendhalAlgebra Q lam ({i} : Multiset I)) :
    positionCharacter Q lam i hlam hp hp0 (TensorProductAlgebra.mk Q lam x) =
      (polyRep Q lam i x (onePos lam i p).kappa (onePos lam i p).kappa).coeff 0 :=
  TensorProductAlgebra.lift_mk _ _ _ _ _

/-- It is `1` on the idempotent of `p` and `0` on the others. -/
theorem positionCharacter_idem (s : StendhalTriple lam ({i} : Multiset I)) :
    positionCharacter Q lam i hlam hp hp0 (idem Q lam s) = if s.pos = p then 1 else 0 := by
  refine (positionCharacter_mk Q lam i hlam hp hp0 _).trans ?_
  rw [StendhalAlgebra.polyRep_idem, Matrix.single_apply]
  by_cases h : s.pos = p
  · rw [if_pos h, if_pos ⟨(kappa_eq_iff lam i hp).2 h, (kappa_eq_iff lam i hp).2 h⟩, coeff_one_zero]
  · rw [if_neg h, if_neg fun h' => h ((kappa_eq_iff lam i hp).1 h'.1), coeff_zero]

/-- It kills the dots. -/
theorem positionCharacter_dot (b : Fin (Multiset.card ({i} : Multiset I)))
    (s : StendhalTriple lam ({i} : Multiset I)) :
    positionCharacter Q lam i hlam hp hp0
      (TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam b s)) = 0 := by
  rw [positionCharacter_mk, StendhalAlgebra.polyRep_dot, Matrix.single_apply]
  split_ifs <;> simp

/-- It kills the crossings of the black strand with the red ones. -/
theorem positionCharacter_upDown {m : Fin n} {s t : StendhalTriple lam ({i} : Multiset I)}
    (h : s.Step m t) :
    positionCharacter Q lam i hlam hp hp0
        (TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h)) = 0 ∧
      positionCharacter Q lam i hlam hp hp0
        (TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h)) = 0 := by
  have hne : ¬(s.kappa = (onePos lam i p).kappa ∧ t.kappa = (onePos lam i p).kappa) := fun h' => by
    have h1 := (kappa_eq_iff lam i hp).1 h'.1
    have h2 := (kappa_eq_iff lam i hp).1 h'.2
    have := h.pos_eq
    omega
  constructor
  · rw [positionCharacter_mk, StendhalAlgebra.polyRep_up, Matrix.single_apply,
      if_neg fun h' => hne ⟨h'.2, h'.1⟩, coeff_zero]
  · rw [positionCharacter_mk, StendhalAlgebra.polyRep_down, Matrix.single_apply,
      if_neg hne, coeff_zero]

/-- It does not see the reflection. -/
theorem positionCharacter_flip (x : TensorProductAlgebra Q lam ({i} : Multiset I)) :
    positionCharacter Q lam i hlam hp hp0 (TensorProductAlgebra.flip Q lam x) =
      positionCharacter Q lam i hlam hp hp0 x := by
  let χ := positionCharacter Q lam i hlam hp hp0
  let ψ : TensorProductAlgebra Q lam ({i} : Multiset I) →ₐ[k] k :=
    (AlgEquiv.toOpposite k k).symm.toAlgHom.comp
      ((AlgHom.op χ).comp (TensorProductAlgebra.flipHom Q lam))
  have hψ : ∀ y, ψ y = χ (TensorProductAlgebra.flip Q lam y) := fun y => rfl
  obtain ⟨y, rfl⟩ := TensorProductAlgebra.mk_surjective Q lam x
  refine StendhalAlgebra.mem_of_generators Q lam
    (AlgHom.equalizer (ψ.comp (TensorProductAlgebra.mk Q lam))
      (χ.comp (TensorProductAlgebra.mk Q lam))) (fun s => ?_) (fun a s => ?_)
    (fun a _ _ => (KLRAlgebra.not_fin_singleton i a).elim) (fun m s t h => ?_)
    (fun m s t h => ?_) y
  · show ψ (idem Q lam s) = χ (idem Q lam s)
    rw [hψ, TensorProductAlgebra.flip_idem]
  · show ψ (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ a s)) =
      χ (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ a s))
    rw [hψ, TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_dot]
  · show ψ (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)) =
      χ (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h))
    rw [hψ, TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_up]
    exact (positionCharacter_upDown Q lam i hlam hp hp0 h).2.trans
      (positionCharacter_upDown Q lam i hlam hp hp0 h).1.symm
  · show ψ (TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h)) =
      χ (TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h))
    rw [hψ, TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_down]
    exact (positionCharacter_upDown Q lam i hlam hp hp0 h).1.trans
      (positionCharacter_upDown Q lam i hlam hp hp0 h).2.symm

variable {C : CartanDatum I} {D : ℕ} [Fact (IsParameterPolynomials C Q)]

/-- It is zero in the degrees other than `0`. -/
theorem positionCharacter_of_mem_grading {d : ℤ} (hd : d ≠ 0)
    {x : TensorProductAlgebra Q lam ({i} : Multiset I)}
    (hx : x ∈ grading C Q D lam ({i} : Multiset I) d) :
    positionCharacter Q lam i hlam hp hp0 x = 0 := by
  let χ := positionCharacter Q lam i hlam hp hp0
  suffices h : x ∈ LinearMap.ker χ.toLinearMap from h
  refine Submodule.span_le.2 ?_ (WebsterDerived.mem_span_oneFamily_of_mem_grading i hx)
  rintro _ ⟨q, r, hq, hr, a, rfl, hdeg⟩
  show χ (oneBasis Q lam i q r a) = 0
  by_cases ha : (a : ℕ) = 0
  · have hqr : q ≠ r := fun h => hd (by rw [hdeg, ha, h]; simp)
    have hfix := TensorProductAlgebra.idem_mul_oneBasis_mul_idem Q lam i hq hr hq hr a
    rw [if_pos ⟨rfl, rfl⟩] at hfix
    rw [← hfix, map_mul, map_mul]
    show positionCharacter Q lam i hlam hp hp0 _ * _ *
      positionCharacter Q lam i hlam hp hp0 _ = 0
    rw [positionCharacter_idem, positionCharacter_idem, StendhalTriple.pos_onePos hq,
      StendhalTriple.pos_onePos hr]
    by_cases h : q = p
    · rw [if_neg (fun h' => hqr (h.trans h'.symm)), zero_mul, zero_mul]
    · rw [if_neg h, mul_zero]
  · show χ (TensorProductAlgebra.mk Q lam
      (StendhalAlgebra.dotAt Q lam i r ^ (a : ℕ) * StendhalAlgebra.path Q lam i q r)) = 0
    rw [map_mul, map_mul, map_pow, map_pow]
    refine mul_eq_zero_of_left ?_ _
    show (positionCharacter Q lam i hlam hp hp0 _) ^ (a : ℕ) = 0
    rw [StendhalAlgebra.dotAt, positionCharacter_dot, zero_pow ha]

end KhovanovStudies.WebsterCapBeside

end
