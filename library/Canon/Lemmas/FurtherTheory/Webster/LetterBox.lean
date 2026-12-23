import Canon.KLR.CupCap
import Canon.Lemmas.FurtherTheory.Webster.MiddleNonzero
import Canon.Lemmas.FurtherTheory.Webster.TruncatedNilHecke
import Canon.Lemmas.KLR.StendhalJuxtaposition

/-!
# The box of a word of one letter

For a word of one letter `i` and a weight `λ` with `n = λ_i` the black strands of the block of `L_λ`
are `n` strands of one colour, and the box is `τ_{w_0} x_1^{n-1} ⋯ x_{n-1}`, drawn between the red
strands. The weight of the left red strand makes a diagram between two copies of `τ_{w_0}` a
multiple of `τ_{w_0}`.

## Main definitions

* `FurtherTheory.Webster.letterHom`: the diagrams of the nilHecke ring between the red strands.
* `FurtherTheory.Webster.letterLong`: the crossing `τ_{w_0}` of all strands.

## Main results

* `FurtherTheory.Webster.boxIdem_letter`: the box.
* `FurtherTheory.Webster.exists_letterLong_mul_eq_smul`: the line of the multiples of `τ_{w_0}`.
* `FurtherTheory.Webster.letterLong_ne_zero`: it is not zero.
-/

universe u v

open QuantumGroup KLR KLR.CupCap
open KLRAlgebra (longCross stairDots)
open KLR.StendhalAlgebra.ofTensorKLR (segStart splitTriples mem_splitTriples isBlock_splitTriples
  exists_mem_splitTriples)

namespace FurtherTheory.Webster

variable {I : Type u}

/-- A block of all strands between the red ones draws the diagrams of the nilHecke ring. -/
theorem blockHom_eq_middleHom {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
    {lam : Fin 2 → I → ℕ} {N ν : Multiset I} {i : I} (hN : ∀ x ∈ N, x = i)
    {t : StendhalTriple lam N} (h0 : (t.kappa 0 : ℕ) = 0) (h1 : (t.kappa 1 : ℕ) = Multiset.card N)
    (h : ν = N) {S : Finset (StendhalTriple lam N)} {p : ℕ} (hp : p = 0)
    (hS : StendhalAlgebra.IsBlock lam ν S p) (hS' : S = {t}) (x : KLRAlgebra Q ν) :
    StendhalAlgebra.blockHom Q hS x = middleHom Q hN h0 h1 (KLRAlgebra.congr Q h x) := by
  subst h hp hS'
  rfl

variable (C : CartanDatum I) {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ)
  (i : I) (lam mu : I → ℕ)

/-- The labels of the box. -/
theorem content_letter : content C [i] lam = lam i • {i} := by
  refine (Fin.sum_univ_three _).trans ?_
  show (0 : Multiset I) + (lam i • {i} + 0) + 0 = _
  simp

/-- All labels of the box are the one letter. -/
theorem eq_of_mem_content : ∀ x ∈ content C [i] lam, x = i := by
  rw [content_letter]
  exact fun x hx => Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 hx).2

/-- The labels of the box are equal. -/
theorem eq_of_mem_content_of_mem_content :
    ∀ x ∈ content C [i] lam, ∀ y ∈ content C [i] lam, x = y := fun x hx y hy =>
  (eq_of_mem_content C i lam x hx).trans (eq_of_mem_content C i lam y hy).symm

/-- The number of the black strands. -/
theorem card_content_letter : Multiset.card (content C [i] lam) = lam i := by
  rw [content_letter, Multiset.card_nsmul, Multiset.card_singleton, mul_one]

/-- The triple with all black strands between the red ones. -/
noncomputable def middleTriple : StendhalTriple ![lam, mu] (content C [i] lam) :=
  ⟨(KLRAlgebra.Seq.nonempty _).some,
    ⟨![0, Fin.last _], fun p q h => by fin_cases p <;> fin_cases q <;> simp at h ⊢⟩⟩

/-- No strand is on the left of the first red strand. -/
theorem middleTriple_kappa_zero : ((middleTriple C i lam mu).kappa 0 : ℕ) = 0 := rfl

/-- All strands are on the left of the second red strand. -/
theorem middleTriple_kappa_one :
    ((middleTriple C i lam mu).kappa 1 : ℕ) = Multiset.card (content C [i] lam) := rfl

/-- It is the only such triple. -/
theorem eq_middleTriple {s : StendhalTriple ![lam, mu] (content C [i] lam)}
    (h0 : (s.kappa 0 : ℕ) = 0) (h1 : (s.kappa 1 : ℕ) = Multiset.card (content C [i] lam)) :
    s = middleTriple C i lam mu := by
  refine StendhalTriple.ext (seq_eq_of_forall_eq (eq_of_mem_content C i lam) _ _)
    (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  fin_cases m
  · exact h0
  · exact h1

/-- The diagrams of the nilHecke ring between the red strands. -/
noncomputable def letterHom : KLRAlgebra Q (content C [i] lam) →ₙₐ[k] Block C Q [i] lam mu :=
  (TensorProductAlgebra.mk Q _).toNonUnitalAlgHom.comp (middleHom Q (eq_of_mem_content C i lam)
    (middleTriple_kappa_zero C i lam mu) (middleTriple_kappa_one C i lam mu))

/-- The straight diagram. -/
theorem letterHom_one :
    letterHom C Q i lam mu 1 = TensorProductAlgebra.idem Q _ (middleTriple C i lam mu) :=
  congrArg (TensorProductAlgebra.mk Q _) (middleHom_one Q (eq_of_mem_content C i lam)
    (middleTriple_kappa_zero C i lam mu) (middleTriple_kappa_one C i lam mu))

/-- These diagrams are reflected like those of the nilHecke ring. -/
theorem flip_letterHom (x : KLRAlgebra Q (content C [i] lam)) :
    TensorProductAlgebra.flip Q _ (letterHom C Q i lam mu x) =
      letterHom C Q i lam mu (KLRAlgebra.psi Q _ x) :=
  (TensorProductAlgebra.flip_mk Q _ _).trans
    (congrArg (TensorProductAlgebra.mk Q _) (flip_middleHom Q (eq_of_mem_content C i lam)
      (middleTriple_kappa_zero C i lam mu) (middleTriple_kappa_one C i lam mu) x))

/-- They have the degrees of the nilHecke ring. -/
theorem letterHom_mem_grading {n : ℤ} {x : KLRAlgebra Q (content C [i] lam)}
    (hx : x ∈ KLRAlgebra.grading (form C D) Q _ n) :
    letterHom C Q i lam mu x ∈
      TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q _ _ n :=
  TensorProductAlgebra.mk_mem_grading Q _ _ _
    (StendhalAlgebra.blockHom_mem_grading Q _ _ _ (fact_form_self C D).out _ hx)

/-- The crossing of all strands, between the red ones. -/
noncomputable def letterLong : Block C Q [i] lam mu := letterHom C Q i lam mu (longCross Q _)

/-- The dots `x_1^{n-1} ⋯ x_{n-1}` on the strands between the red ones. -/
noncomputable def letterStair : Block C Q [i] lam mu := letterHom C Q i lam mu (stairDots Q _)

/-- The degree of the dots, with degrees in units of `1 / D`. -/
theorem sum_range_mul_form : (∑ j ∈ Finset.range (Multiset.card (content C [i] lam)), (j : ℤ)) *
    form C D i i = 2 * (D * boxShift C [i] lam) := by
  have h : boxShift C [i] lam = C.d i * (lam i).choose 2 := Nat.add_zero _
  rw [← Nat.cast_sum, Finset.sum_range_id, ← Nat.choose_two_right, card_content_letter,
    (fact_form_self C D).out, symmetrizer, h]
  push_cast
  ring

/-- The crossing of all strands has the degree of twice the generator of `L_λ`. -/
theorem letterLong_mem_grading : letterLong C Q i lam mu ∈ TensorProductAlgebra.grading (form C D)
    (symmetrizer C D) Q ![lam, mu] (content C [i] lam) (-(2 * (D * boxShift C [i] lam))) := by
  rw [← sum_range_mul_form]
  exact letterHom_mem_grading C Q D i lam mu
    (KLRAlgebra.longCross_mem_grading Q (form C D) (eq_of_mem_content C i lam))

/-- The dots have the opposite degree. -/
theorem letterStair_mem_grading : letterStair C Q i lam mu ∈ TensorProductAlgebra.grading (form C D)
    (symmetrizer C D) Q ![lam, mu] (content C [i] lam) (2 * (D * boxShift C [i] lam)) := by
  rw [← sum_range_mul_form]
  exact letterHom_mem_grading C Q D i lam mu
    (KLRAlgebra.stairDots_mem_grading Q (form C D) (eq_of_mem_content C i lam))

/-- The crossing of all strands is its reflection. -/
theorem flip_letterLong :
    TensorProductAlgebra.flip Q _ (letterLong C Q i lam mu) = letterLong C Q i lam mu := by
  rw [letterLong, flip_letterHom,
    KLRAlgebra.psi_longCross Q (eq_of_mem_content_of_mem_content C i lam)]

/-- The dots are their reflection. -/
theorem flip_letterStair :
    TensorProductAlgebra.flip Q _ (letterStair C Q i lam mu) = letterStair C Q i lam mu := by
  rw [letterStair, flip_letterHom, KLRAlgebra.psi_stairDots]

/-- The triple at the bottom of the crossing. -/
theorem letterLong_mul_idem : letterLong C Q i lam mu *
    TensorProductAlgebra.idem Q _ (middleTriple C i lam mu) = letterLong C Q i lam mu := by
  rw [← letterHom_one, letterLong, ← map_mul, mul_one]

/-- The triple at the top of the crossing. -/
theorem idem_mul_letterLong : TensorProductAlgebra.idem Q _ (middleTriple C i lam mu) *
    letterLong C Q i lam mu = letterLong C Q i lam mu := by
  rw [← letterHom_one, letterLong, ← map_mul, one_mul]

/-- Between two copies of the crossing all diagrams pass through this triple. -/
theorem letterLong_mul_mul_letterLong (a : Block C Q [i] lam mu) :
    letterLong C Q i lam mu * a * letterLong C Q i lam mu =
      letterLong C Q i lam mu * (TensorProductAlgebra.idem Q _ (middleTriple C i lam mu) * a *
        TensorProductAlgebra.idem Q _ (middleTriple C i lam mu)) * letterLong C Q i lam mu := by
  rw [← mul_assoc, ← mul_assoc, letterLong_mul_idem, mul_assoc (letterLong C Q i lam mu * a),
    idem_mul_letterLong]

/-- **The box of one letter** is the reflected idempotent of the nilHecke ring, between the red
strands. -/
theorem boxIdem_letter :
    boxIdem C Q [i] lam mu = letterLong C Q i lam mu * letterStair C Q i lam mu := by
  let b := StendhalAlgebra.dividedIdem.block (extremalSequence C [i] fun j => (lam j : ℤ))
    (redPlaces C [i] lam)
  let ν : Fin 3 → Multiset I := fun j => KLRAlgebra.divContent (b j)
  have hν : ν 1 = content C [i] lam := by
    rw [content_letter]
    exact add_zero _
  have hx : (fun j => KLRAlgebra.dividedSeqIdem Q (b j)) =
      Pi.mulSingle (M := fun j => KLRAlgebra Q (ν j)) (1 : Fin 3)
        (stairDots Q (ν 1) * longCross Q (ν 1)) := by
    funext j
    fin_cases j
    · exact (Pi.mulSingle_eq_of_ne (M := fun j => KLRAlgebra Q (ν j)) (i := (1 : Fin 3))
        (i' := (0 : Fin 3)) (by decide) _).symm
    · refine (KLRAlgebra.dividedSeqIdem_singleton Q _).trans (Eq.trans ?_
        (Pi.mulSingle_eq_same (M := fun j => KLRAlgebra Q (ν j)) (1 : Fin 3) _).symm)
      rw [KLRAlgebra.nilIdem, map_mul, KLRAlgebra.congr_stairDots, KLRAlgebra.congr_longCross]
      rfl
    · exact (Pi.mulSingle_eq_of_ne (M := fun j => KLRAlgebra Q (ν j)) (i := (1 : Fin 3))
        (i' := (2 : Fin 3)) (by decide) _).symm
  have hs1 : segStart ν 1 = 0 := by
    rw [segStart, show Finset.Iio (1 : Fin 3) = {0} by decide, Finset.sum_singleton]
    rfl
  have hs2 : segStart ν 2 = Multiset.card (content C [i] lam) := by
    rw [segStart, show Finset.Iio (2 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide), hν]
    exact zero_add _
  have huniq : ∀ s ∈ splitTriples ![lam, mu] ν, s = middleTriple C i lam mu := fun s hs =>
    eq_middleTriple C i lam mu (((mem_splitTriples.1 hs).1 0).trans hs1)
      (((mem_splitTriples.1 hs).1 1).trans hs2)
  have hD : StendhalAlgebra.dividedIdem Q ![lam, mu] (extremalSequence C [i] fun j => (lam j : ℤ))
      (redPlaces C [i] lam) = middleHom Q (eq_of_mem_content C i lam)
        (middleTriple_kappa_zero C i lam mu) (middleTriple_kappa_one C i lam mu)
          (stairDots Q _ * longCross Q _) := by
    change StendhalAlgebra.ofTensorKLR Q ![lam, mu] ν
      (PiTensorProduct.tprod k fun j => KLRAlgebra.dividedSeqIdem Q (b j)) = _
    rw [hx, StendhalAlgebra.ofTensorKLR_mulSingle]
    refine (blockHom_eq_middleHom Q (eq_of_mem_content C i lam) (middleTriple_kappa_zero C i lam mu)
      (middleTriple_kappa_one C i lam mu) hν hs1 (isBlock_splitTriples ![lam, mu] ν 1)
        (Finset.eq_singleton_iff_unique_mem.2 ⟨?_, huniq⟩) _).trans ?_
    · obtain ⟨s, hs, -⟩ := exists_mem_splitTriples ![lam, mu] ν fun j =>
        (KLRAlgebra.Seq.nonempty (ν j)).some
      exact huniq s hs ▸ hs
    · rw [map_mul (KLRAlgebra.congr Q hν), KLRAlgebra.congr_stairDots, KLRAlgebra.congr_longCross]
  refine (congrArg (fun x : StendhalAlgebra Q ![lam, mu] (content C [i] lam) =>
    TensorProductAlgebra.flip Q _ (TensorProductAlgebra.mk Q _ x)) hD).trans ?_
  refine (flip_letterHom C Q i lam mu _).trans ?_
  rw [KLRAlgebra.psi_mul, map_mul, KLRAlgebra.psi_stairDots,
    KLRAlgebra.psi_longCross Q (eq_of_mem_content_of_mem_content C i lam)]
  rfl

/-- The relation of the crossing of all strands with the dots. -/
theorem letterLong_mul_letterStair_mul_letterLong :
    letterLong C Q i lam mu * letterStair C Q i lam mu * letterLong C Q i lam mu =
      letterLong C Q i lam mu := by
  rw [letterLong, letterStair, ← map_mul, ← map_mul,
    KLRAlgebra.longCross_mul_stairDots_mul_longCross Q (eq_of_mem_content_of_mem_content C i lam)]

variable [Fact (IsParameterPolynomials C Q)]

/-- **The line of the multiples of the crossing of all strands**: all diagrams between two of its
copies are in it. -/
theorem exists_letterLong_mul_eq_smul (a : Block C Q [i] lam mu) :
    ∃ r : k, letterLong C Q i lam mu * a * letterLong C Q i lam mu =
      r • letterLong C Q i lam mu := by
  obtain ⟨y, hy⟩ := exists_idem_mul_mul_idem_eq Q (eq_of_mem_content C i lam)
    (middleTriple_kappa_zero C i lam mu) (middleTriple_kappa_one C i lam mu) a
  have hpos : 0 < C.pairing i i := by
    have := C.d_pos i
    rw [CartanPairing.pairing_self C i]
    omega
  obtain ⟨r, hr⟩ := exists_map_longCross_mul_eq_smul Q (eq_of_mem_content C i lam) C.pairing hpos
    (letterHom C Q i lam mu) (fun h => mk_middleHom_dotAt_pow_eq_zero Q (eq_of_mem_content C i lam)
      (middleTriple_kappa_zero C i lam mu) (middleTriple_kappa_one C i lam mu)
        (card_content_letter C i lam).ge h) y
  refine ⟨r, (letterLong_mul_mul_letterLong C Q i lam mu a).trans ?_⟩
  rw [hy]
  refine Eq.trans ?_ hr
  rw [map_mul, map_mul]
  rfl

omit [Fact (IsParameterPolynomials C Q)] in
/-- The straight diagram between the red strands is a sum of diagrams through the crossing of all
strands. The coefficients are polynomials in the dots, dual to each other, and their degrees are
those of the quantum factorial. -/
theorem exists_letterLong_dual_bases :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (u v : ι → Block C Q [i] lam mu) (e : ι → ℕ),
      (∀ j l, letterLong C Q i lam mu * v j * u l * letterLong C Q i lam mu =
        if j = l then letterLong C Q i lam mu else 0) ∧
      ∑ j, u j * letterLong C Q i lam mu * v j =
        TensorProductAlgebra.idem Q _ (middleTriple C i lam mu) ∧
      (∀ j, u j ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q _ _
        (e j * form C D i i)) ∧
      ∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range (lam i), ∑ s ∈ Finset.range (j + 1), q ^ s := by
  obtain ⟨ι, _, _, u, v, e, ho, hs, hu, -, he⟩ := (KLRAlgebra.isNilHecke Q
    (eq_of_mem_content_of_mem_content C i lam)).exists_dual_bases
      (fun d : ℤ => (KLRAlgebra.grading (form C D) Q _ d).toAddSubgroup) (form C D i i)
      (KLRAlgebra.one_mem_grading (form C D) Q _)
      (fun _ _ _ _ hy hz => KLRAlgebra.mul_mem_grading (form C D) Q _ hy hz)
      (fun b hb => by
        rw [KLRAlgebra.dotAt_of_lt Q hb]
        exact KLRAlgebra.dotSum_mem_grading_of_forall_eq Q (form C D) (eq_of_mem_content C i lam) _)
      (n := Multiset.card (content C [i] lam)) le_rfl
  rw [← KLRAlgebra.longCross_eq] at ho hs
  refine ⟨ι, inferInstance, inferInstance, fun j => letterHom C Q i lam mu (u j),
    fun j => letterHom C Q i lam mu (v j), e, fun j l => ?_, ?_, fun j =>
      letterHom_mem_grading C Q D i lam mu (hu j), ?_⟩
  · rw [letterLong, ← map_mul, ← map_mul, ← map_mul, ho]
    split_ifs
    · rfl
    · exact map_zero _
  · simp only [letterLong, ← map_mul]
    rw [← map_sum, hs, letterHom_one]
  · rwa [card_content_letter] at he

omit [Fact (IsParameterPolynomials C Q)] in
/-- **The crossing of all strands is not zero** if the weight of the second red strand is large. -/
theorem letterLong_ne_zero (h : lam i ≤ mu i) : letterLong C Q i lam mu ≠ 0 := fun h0 => by
  obtain ⟨ι, _, _, u, v, e, -, hs, -⟩ := exists_letterLong_dual_bases C Q 0 i lam mu
  refine idem_middle_ne_zero Q (eq_of_mem_content C i lam) (middleTriple C i lam mu)
    (middleTriple_kappa_zero C i lam mu) (middleTriple_kappa_one C i lam mu) (fun m => ?_)
      (hs.symm.trans ?_)
  · rw [card_content_letter]
    fin_cases m
    · exact le_rfl
    · exact h
  · simp [h0]

end FurtherTheory.Webster
