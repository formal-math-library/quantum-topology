/-
Every 1-morphism of the 2-category of Khovanov and Lauda for one colour is a retract of a
finite direct sum of shifted products of two divided powers.
-/
import Canon.KacMoody.DividedPower
import Canon.Lemmas.Bicategory.ShiftedSumRetract
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# Words in one colour are retracts of sums of products of two divided powers

Lauda's description of the indecomposable 1-morphisms of the 2-category for `sl₂` rests on the
fact that every 1-morphism is a direct summand of a finite direct sum of shifts of the
1-morphisms `E^{(a)} F^{(b)} 1_n` (or of the `F^{(b)} E^{(a)} 1_n`). This file proves it for the
2-category `U` of Khovanov and Lauda with one colour, over any commutative ring and for any
root datum, in the language of `CategoryTheory.IsSumRetract`: the identity of the object is a
finite sum of composites through the shifted products of two divided powers.

* `KacMoody.isSumOfShifts_divIdem`: in every graded 2-category presented with the generators
  `KacMoody.Gen` whose relations contain the common ones, the 1-morphism `E_ŵ 1_λ` of the plain
  sequence of a signed sequence with divided powers `w` is a finite direct sum of shifts of
  the divided-power 1-morphism `E_w 1_λ`: each block of `n` equal letters is a sum of `n!`
  shifts of the divided power (`KacMoody.exists_factor_of_isNilHecke`), and the decompositions
  of the blocks compose horizontally.
* `KacMoody.U.isSumRetract_shiftObj_swap_iff`: if all the shifts of the word `u v` are retracts
  of sums of members of a family, then all the shifts of `u E_i F_i v` are if and only if all
  the shifts of `u F_i E_i v` are, because one of `E_i F_i 1_λ` and `F_i E_i 1_λ` is the sum of
  the other and of shifts of `1_λ` (`KacMoody.U.exists_retracts_E_F`,
  `KacMoody.U.exists_retracts_F_E`).
* `KacMoody.U.isSumRetract_divObj`: for one colour `i` and the two signs `ε₁ ≠ ε₂`, every
  object of the completed category of shifted 1-morphisms from `λ` to `μ` is a retract of a
  finite direct sum of the `E_{ε₁ i}^{(a)} E_{ε₂ i}^{(b)} 1_λ {s}`. The proof is an induction
  on the length of a word: the exchanges of neighbouring letters carry it to the word with the
  letters `(ε₁, i)` first, which is a sum of shifts of the product of two divided powers.
-/

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KLRAlgebra

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}

section Presented

variable {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0)
  (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)

include hR hQ0 hα in
/-- In a 2-category whose relations contain the common ones and are homogeneous, `E_i^n 1_λ`
is a finite direct sum of shifts of the image of the idempotent `e_{+i,n}`. -/
theorem isSumOfShifts_divIdem_single_up (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    Grading.IsSumOfShifts (divHom [(1, i, n)] lam mu hw : (PresentedBicategory.mk lam :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk mu) (KacMoody.divIdem [(1, i, n)] lam mu hw) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  have hf : (divHom [(1, i, n)] lam mu hw : (PresentedBicategory.mk lam :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk mu).1 = [] ++ List.replicate n (1, i) ++ [] :=
    divHom_single_val i n lam mu hw
  obtain ⟨κ, _, _, e, proj, incl, h₁, h₂, hp, hi, -⟩ := exists_factor_of_isNilHecke _
    (isNilHecke_blockUp _ i [] [] n Q hR (hQ0 i) hf) (2 * (C.d i : ℤ))
    (fun r hr => blockDot_mem_grading_deg C exDeg hα hRh _ 1 i [] [] n hf hr)
    (nilStair_blockDot_mem_grading_deg C exDeg hα hRh _ 1 i [] [] n hf)
    (nilLong_blockCross_mem_grading_deg C exDeg hα hRh _ 1 i [] [] n hf)
  rw [← divIdem_single_up i n lam mu hw] at h₁
  exact Grading.IsSumOfShifts.of_orthogonal _ proj incl hp hi h₁ h₂

include hR hQ0 hα in
/-- In a 2-category whose relations contain the common ones and are homogeneous, `F_i^n 1_λ`
is a finite direct sum of shifts of the image of the idempotent `e_{-i,n}`. -/
theorem isSumOfShifts_divIdem_single_down (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    Grading.IsSumOfShifts (divHom [(-1, i, n)] lam mu hw : (PresentedBicategory.mk lam :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk mu) (KacMoody.divIdem [(-1, i, n)] lam mu hw) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  set f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
    (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    divHom [(-1, i, n)] lam mu hw with hfdef
  have hf : f.1 = [] ++ List.replicate n (-1, i) ++ [] := divHom_single_down_val i n lam mu hw
  have hLc := nilLong_blockCross_mem_grading_deg C exDeg hα hRh f (-1) i [] [] n hf
  have hL : ((nilLong (fun r => -blockCross f (-1) i [] [] n r) n : End f) : f ⟶ f) ∈
      Grading.deg f f ((n.choose 2 : ℕ) * -(2 * (C.d i : ℤ))) := by
    rw [nilLong_neg]
    rcases neg_one_pow_eq_or (End f) (n.choose 2) with h1 | h1
    · rw [h1, one_mul]
      exact hLc
    · rw [h1, neg_one_mul]
      exact (Grading.deg f f _).neg_mem hLc
  obtain ⟨κ, _, _, e, proj, incl, h₁, h₂, hp, hi, -⟩ := exists_factor_of_isNilHecke f
    (isNilHecke_divHom_down i n lam mu hw Q hR hQ0) (2 * (C.d i : ℤ))
    (fun r hr => blockDot_mem_grading_deg C exDeg hα hRh f (-1) i [] [] n hf hr)
    (nilStair_blockDot_mem_grading_deg C exDeg hα hRh f (-1) i [] [] n hf) hL
  rw [← divIdem_single_down i n lam mu hw] at h₁
  exact Grading.IsSumOfShifts.of_orthogonal _ proj incl hp hi h₁ h₂

include hR hQ0 hα in
/-- In a 2-category whose relations contain the common ones and are homogeneous, the
1-morphism `E_ŵ 1_λ` of the plain sequence of a signed sequence with divided powers `w` is a
finite direct sum of shifts of the image of the idempotent `e_w`, the divided-power 1-morphism
`E_w 1_λ`. -/
theorem isSumOfShifts_divIdem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    Grading.IsSumOfShifts (divHom w lam mu hw : (PresentedBicategory.mk lam :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk mu) (KacMoody.divIdem w lam mu hw) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  induction w generalizing mu with
  | nil =>
    rw [divIdem_eq_id_of_le_one [] (by simp) lam mu hw]
    exact Grading.IsSumOfShifts.id _
  | cons s w ih =>
    obtain ⟨ε, i, n⟩ := s
    have hw' : lam + QuantumGroup.Udot.wtDiv α w = lam + QuantumGroup.Udot.wtDiv α w := rfl
    have hs : lam + QuantumGroup.Udot.wtDiv α w + QuantumGroup.Udot.wtDiv α [(ε, i, n)] = mu := by
      rw [← hw]
      simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil]
      abel
    have h1 : Grading.IsSumOfShifts (divHom [(ε, i, n)] (lam + QuantumGroup.Udot.wtDiv α w) mu
        hs : (PresentedBicategory.mk (lam + QuantumGroup.Udot.wtDiv α w) :
          PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
            PresentedBicategory.mk mu) (KacMoody.divIdem [(ε, i, n)] _ mu hs) := by
      obtain rfl | rfl := Int.units_eq_one_or ε
      · exact isSumOfShifts_divIdem_single_up Q hR hQ0 C exDeg hα hRh i n _ mu hs
      · exact isSumOfShifts_divIdem_single_down Q hR hQ0 C exDeg hα hRh i n _ mu hs
    exact Grading.IsSumOfShifts.of_eq (divHom_append [(ε, i, n)] w lam _ mu hw' hs hw)
      (divIdem_append [(ε, i, n)] w lam _ mu hw' hs hw) ((ih _ hw').hcomp h1)

end Presented

/-- A property of lists that is preserved by the exchange of two distinct neighbouring entries
only depends on the list up to permutation. -/
theorem perm_prop_iff_of_swap {L : Type*} (P : List L → Prop)
    (hswap : ∀ (u v : List L) (l₁ l₂ : L), l₁ ≠ l₂ →
      P (u ++ l₁ :: l₂ :: v) → P (u ++ l₂ :: l₁ :: v))
    {w₁ w₂ : List L} (hperm : w₁.Perm w₂) : P w₁ ↔ P w₂ := by
  classical
  suffices H : ∀ u : List L, P (u ++ w₁) ↔ P (u ++ w₂) by simpa using H []
  induction hperm with
  | nil => exact fun _ => Iff.rfl
  | cons x _ ih =>
    intro u
    simpa using ih (u ++ [x])
  | swap x y l =>
    intro u
    by_cases hxy : x = y
    · subst hxy
      exact Iff.rfl
    · exact ⟨hswap u l y x (Ne.symm hxy), hswap u l x y hxy⟩
  | trans _ _ ih₁ ih₂ => exact fun u => (ih₁ u).trans (ih₂ u)

/-- A word in the two letters `(ε₁, i)` and `(ε₂, i)` of one colour is a permutation of the word
with the letters `(ε₁, i)` first. -/
theorem perm_replicate_append_replicate [Subsingleton I] [DecidableEq I] (i : I) (ε₁ ε₂ : ℤˣ)
    (hε : ε₁ ≠ ε₂) (w : List (Letter I)) :
    w.Perm (List.replicate (w.count (ε₁, i)) (ε₁, i) ++
      List.replicate (w.count (ε₂, i)) (ε₂, i)) := by
  rw [List.perm_iff_count]
  rintro ⟨e, j⟩
  obtain rfl : j = i := Subsingleton.elim _ _
  rw [List.count_append, List.count_replicate, List.count_replicate]
  have he : e = ε₁ ∨ e = ε₂ := by
    rcases Int.units_eq_one_or e with rfl | rfl <;>
      rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> simp_all
  rcases he with rfl | rfl
  · simp [Ne.symm hε]
  · simp [hε]

namespace U

open Idempotents

variable (k) (α) (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U` with its grading, the 1-morphism `E_ŵ 1_λ` of the plain sequence of a signed sequence
with divided powers `w` is a finite direct sum of shifts of the image of the idempotent `e_w`,
the divided-power 1-morphism `E_w 1_λ`. -/
theorem isSumOfShifts_divIdem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := grading k α h Q c C hα hQ0 hQ
    Grading.IsSumOfShifts (word k α h Q c w lam mu hw) (divIdem k α h Q c w lam mu hw) :=
  KacMoody.isSumOfShifts_divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) Q
    (fun _ _ _ => Set.subset_union_left) hQ0 C (leftDeg C h) hα _ w lam mu hw

/-- In `U`, every shift of the 1-morphism `E_ŵ 1_λ` of the plain sequence of a signed sequence
with divided powers `w` is a retract of a finite direct sum of shifts of the divided-power
1-morphism `E_w 1_λ`. -/
theorem isSumRetract_divObj_word (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (t : ℤ) :
    letI := grading k α h Q c C hα hQ0 hQ
    IsSumRetract (fun s : ℤ => divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s)
      (Shifted.shiftObj (word k α h Q c w lam mu hw) t) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  refine ((isSumOfShifts_divIdem k α h Q c C hα hQ0 hQ w lam mu hw).isSumRetract
    (divIdem_comp_self k α h Q c hQ0 w lam mu hw)
    (divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw) t).mono fun s => ?_
  have h2 : IsSumRetract (fun s : ℤ => divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s)
      (Shifted.idemObj (word k α h Q c w lam mu hw) (divShift C w + (s - divShift C w))
        (divIdem k α h Q c w lam mu hw) (divIdem_comp_self k α h Q c hQ0 w lam mu hw)
        (divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)) :=
    IsSumRetract.of_mem (fun s : ℤ => divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s)
      (s - divShift C w)
  rwa [add_sub_cancel] at h2

/-- In `U`, let `x` and `y` be 1-morphisms into and out of the weight `λ`. If all the shifts of
`x ≫ y` are retracts of finite sums of members of a family, then all the shifts of
`x ≫ E_i F_i 1_λ ≫ y` are such retracts if and only if all the shifts of
`x ≫ F_i E_i 1_λ ≫ y` are: one of `E_i F_i 1_λ` and `F_i E_i 1_λ` is the sum of the other and
of shifts of `1_λ`. -/
theorem isSumRetract_shiftObj_E_F_iff (i : I) (lam : X) {a' b' : U k α h Q c}
    (x : a' ⟶ obj k α h Q c lam) (y : obj k α h Q c lam ⟶ b') {ι : Type*}
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ Y : ι → Karoubi (Mat_ ((Shifted.mk a' : Shifted (U k α h Q c)) ⟶ Shifted.mk b')),
      (∀ t, IsSumRetract Y (Shifted.shiftObj (x ≫ word k α h Q c [] lam lam h0 ≫ y) t)) →
      ((∀ t, IsSumRetract Y (Shifted.shiftObj
          (x ≫ word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1 ≫ y) t)) ↔
        ∀ t, IsSumRetract Y (Shifted.shiftObj
          (x ≫ word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2 ≫ y) t)) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro Y hu
  obtain ⟨d, hd | hd⟩ := (h i lam).eq_nat_or_neg
  · obtain ⟨σ, ψ, p, q, d1, d2, d3, d4, r1, r2, -⟩ :=
      exists_retracts_E_F k α h c Q C hα hQ0 hQ i lam d hd h1 h2 h0
    exact Shifted.isSumRetract_shiftObj_iff_of_retracts x y
      (fun t : Fin d => (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))) σ ψ p q d1 d2 d3 d4 r1 r2 hu
  · obtain ⟨σ, ψ, p, q, d1, d2, d3, d4, r1, r2, -⟩ :=
      exists_retracts_F_E k α h c Q C hα hQ0 hQ i lam d hd h1 h2 h0
    exact (Shifted.isSumRetract_shiftObj_iff_of_retracts x y
      (fun t : Fin d => (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))) σ ψ p q d1 d2 d3 d4 r1 r2
      hu).symm

/-- In `U`, let `u` and `v` be words such that all the shifts of the 1-morphism of `u v` from
`λ` to `μ` are retracts of finite sums of members of a family. Then all the shifts of the
1-morphism of `u E_i F_i v` are such retracts if and only if all the shifts of the 1-morphism
of `u F_i E_i v` are. -/
theorem isSumRetract_shiftObj_swap_iff (i : I) (lam mu : X) (u v : List (Letter I))
    {ι : Type*} :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ Y : ι → Karoubi (Mat_ ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu))),
      (∀ (hw : wordAct (act α) (u ++ v) lam = mu) (t : ℤ), IsSumRetract Y (Shifted.shiftObj
        (homMk (u ++ v) hw : obj k α h Q c lam ⟶ obj k α h Q c mu) t)) →
      ((∀ (hw : wordAct (act α) (u ++ (1, i) :: (-1, i) :: v) lam = mu) (t : ℤ),
          IsSumRetract Y (Shifted.shiftObj (homMk (u ++ (1, i) :: (-1, i) :: v) hw :
            obj k α h Q c lam ⟶ obj k α h Q c mu) t)) ↔
        ∀ (hw : wordAct (act α) (u ++ (-1, i) :: (1, i) :: v) lam = mu) (t : ℤ),
          IsSumRetract Y (Shifted.shiftObj (homMk (u ++ (-1, i) :: (1, i) :: v) hw :
            obj k α h Q c lam ⟶ obj k α h Q c mu) t)) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro Y huv
  have hEF : wordAct (act α) (u ++ (1, i) :: (-1, i) :: v) lam =
      wordAct (act α) u (wordAct (act α) v lam) := by
    rw [wordAct_append]
    simp [wordAct_cons, act]
  have hFE : wordAct (act α) (u ++ (-1, i) :: (1, i) :: v) lam =
      wordAct (act α) u (wordAct (act α) v lam) := by
    rw [wordAct_append]
    simp [wordAct_cons, act]
  by_cases hmu : wordAct (act α) u (wordAct (act α) v lam) = mu
  · subst hmu
    have hF : ∀ (F : obj k α h Q c lam ⟶
        obj k α h Q c (wordAct (act α) u (wordAct (act α) v lam))) (w : List (Letter I)),
        F.1 = w → ((∀ (hw : wordAct (act α) w lam = wordAct (act α) u (wordAct (act α) v lam))
          (t : ℤ), IsSumRetract Y (Shifted.shiftObj (homMk w hw : obj k α h Q c lam ⟶
            obj k α h Q c (wordAct (act α) u (wordAct (act α) v lam))) t)) ↔
          ∀ t, IsSumRetract Y (Shifted.shiftObj F t)) := by
      intro F w hFw
      subst hFw
      exact ⟨fun H t => H F.2 t, fun H _ t => H t⟩
    have h1 : wordAct (act α) v lam +
        QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = wordAct (act α) v lam := by
      simp [QuantumGroup.Udot.wtDiv]
    have h2 : wordAct (act α) v lam +
        QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = wordAct (act α) v lam := by
      simp [QuantumGroup.Udot.wtDiv]
    have h0 : wordAct (act α) v lam + QuantumGroup.Udot.wtDiv α [] = wordAct (act α) v lam := by
      simp [QuantumGroup.Udot.wtDiv]
    let x : obj k α h Q c lam ⟶ obj k α h Q c (wordAct (act α) v lam) := homMk v rfl
    let y : obj k α h Q c (wordAct (act α) v lam) ⟶
      obj k α h Q c (wordAct (act α) u (wordAct (act α) v lam)) := homMk u rfl
    have e1 : (x ≫ word k α h Q c [(1, i, 1), (-1, i, 1)] _ _ h1 ≫ y).1 =
        u ++ (1, i) :: (-1, i) :: v := by
      change (u ++ plainWord [(1, i, 1), (-1, i, 1)]) ++ v = _
      simp [plainWord]
    have e2 : (x ≫ word k α h Q c [(-1, i, 1), (1, i, 1)] _ _ h2 ≫ y).1 =
        u ++ (-1, i) :: (1, i) :: v := by
      change (u ++ plainWord [(-1, i, 1), (1, i, 1)]) ++ v = _
      simp [plainWord]
    have e0 : (x ≫ word k α h Q c [] _ _ h0 ≫ y).1 = u ++ v := by
      change (u ++ plainWord []) ++ v = _
      simp [plainWord]
    rw [hF _ _ e1, hF _ _ e2]
    exact isSumRetract_shiftObj_E_F_iff k α h Q c C hα hQ0 hQ i _ x y h1 h2 h0 Y
      ((hF _ _ e0).1 huv)
  · exact ⟨fun _ hw => absurd (hFE ▸ hw) hmu, fun _ hw => absurd (hEF ▸ hw) hmu⟩

/-- In `U` for one colour `i`, let `ε₁ ≠ ε₂` be the two signs. Every shift of every 1-morphism
from `λ` to `μ` is a retract of a finite direct sum of the shifted products of two divided
powers `E_{ε₁ i}^{(a)} E_{ε₂ i}^{(b)} 1_λ {s}` from `λ` to `μ`. -/
theorem isSumRetract_shiftObj_word [Subsingleton I] (i : I) (ε₁ ε₂ : ℤˣ) (hε : ε₁ ≠ ε₂)
    (lam mu : X) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ (f : obj k α h Q c lam ⟶ obj k α h Q c mu) (t : ℤ),
      IsSumRetract (fun p : {p : ℕ × ℕ × ℤ //
          lam + QuantumGroup.Udot.wtDiv α [(ε₁, i, p.1), (ε₂, i, p.2.1)] = mu} =>
        divPowObj k α h Q c C hα hQ0 hQ [(ε₁, i, p.1.1), (ε₂, i, p.1.2.1)] lam mu p.2 p.1.2.2)
        (Shifted.shiftObj f t) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  classical
  have key : ∀ (ℓ : ℕ) (w : List (Letter I)), w.length = ℓ →
      ∀ (hw : wordAct (act α) w lam = mu) (t : ℤ),
        IsSumRetract (fun p : {p : ℕ × ℕ × ℤ //
            lam + QuantumGroup.Udot.wtDiv α [(ε₁, i, p.1), (ε₂, i, p.2.1)] = mu} =>
          divPowObj k α h Q c C hα hQ0 hQ [(ε₁, i, p.1.1), (ε₂, i, p.1.2.1)] lam mu p.2 p.1.2.2)
          (Shifted.shiftObj (homMk w hw : obj k α h Q c lam ⟶ obj k α h Q c mu) t) := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih =>
      intro w hwℓ
      refine (perm_prop_iff_of_swap (fun w' : List (Letter I) => w'.length = ℓ →
        ∀ (hw : wordAct (act α) w' lam = mu) (t : ℤ),
          IsSumRetract (fun p : {p : ℕ × ℕ × ℤ //
              lam + QuantumGroup.Udot.wtDiv α [(ε₁, i, p.1), (ε₂, i, p.2.1)] = mu} =>
            divPowObj k α h Q c C hα hQ0 hQ [(ε₁, i, p.1.1), (ε₂, i, p.1.2.1)] lam mu p.2 p.1.2.2)
            (Shifted.shiftObj (homMk w' hw : obj k α h Q c lam ⟶ obj k α h Q c mu) t)) ?_
        (perm_replicate_append_replicate i ε₁ ε₂ hε w)).2 ?_ hwℓ
      · -- the exchange of two neighbouring letters
        rintro u v ⟨e₁, j₁⟩ ⟨e₂, j₂⟩ hne H hlen
        obtain rfl : j₁ = i := Subsingleton.elim _ _
        obtain rfl : j₂ = j₁ := Subsingleton.elim _ _
        have hlen' : (u ++ v).length < ℓ := by
          simp only [List.length_append, List.length_cons] at hlen ⊢
          omega
        have huv := ih _ hlen' (u ++ v) rfl
        have hswap := isSumRetract_shiftObj_swap_iff k α h Q c C hα hQ0 hQ j₂ lam mu u v _ huv
        rcases Int.units_eq_one_or e₁ with rfl | rfl <;>
          rcases Int.units_eq_one_or e₂ with rfl | rfl
        · exact absurd rfl hne
        · exact hswap.1 (H (by simpa using hlen))
        · exact hswap.2 (H (by simpa using hlen))
        · exact absurd rfl hne
      · -- the word with the letters `(ε₁, i)` first
        intro _ hw t
        have hw' : lam + QuantumGroup.Udot.wtDiv α
            [(ε₁, i, w.count (ε₁, i)), (ε₂, i, w.count (ε₂, i))] = mu := by
          rw [← wordAct_plainWord]
          simpa [plainWord] using hw
        have hword : (homMk (List.replicate (w.count (ε₁, i)) (ε₁, i) ++
            List.replicate (w.count (ε₂, i)) (ε₂, i)) hw :
              obj k α h Q c lam ⟶ obj k α h Q c mu) =
            word k α h Q c [(ε₁, i, w.count (ε₁, i)), (ε₂, i, w.count (ε₂, i))] lam mu hw' := by
          refine Subtype.ext ?_
          change List.replicate (w.count (ε₁, i)) (ε₁, i) ++
            List.replicate (w.count (ε₂, i)) (ε₂, i) =
              plainWord [(ε₁, i, w.count (ε₁, i)), (ε₂, i, w.count (ε₂, i))]
          simp [plainWord]
        rw [hword]
        exact (isSumRetract_divObj_word k α h Q c C hα hQ0 hQ _ lam mu hw' t).mono fun s =>
          IsSumRetract.of_mem (fun p : {p : ℕ × ℕ × ℤ //
              lam + QuantumGroup.Udot.wtDiv α [(ε₁, i, p.1), (ε₂, i, p.2.1)] = mu} =>
            divPowObj k α h Q c C hα hQ0 hQ [(ε₁, i, p.1.1), (ε₂, i, p.1.2.1)] lam mu p.2 p.1.2.2)
            ⟨(w.count (ε₁, i), w.count (ε₂, i), s), hw'⟩
  intro f t
  exact key f.1.length f.1 rfl f.2 t

/-- In `U` for one colour `i`, let `ε₁ ≠ ε₂` be the two signs. Every object of the category of
shifted 1-morphisms from `λ` to `μ`, completed by formal finite direct sums and images of
idempotents, is a retract of a finite direct sum of the shifted products of two divided powers
`E_{ε₁ i}^{(a)} E_{ε₂ i}^{(b)} 1_λ {s}` from `λ` to `μ`: for `ε₁ = 1` the
`E_i^{(a)} F_i^{(b)} 1_λ {s}`, and for `ε₁ = -1` the `F_i^{(a)} E_i^{(b)} 1_λ {s}`. -/
theorem isSumRetract_divObj [Subsingleton I] (i : I) (ε₁ ε₂ : ℤˣ) (hε : ε₁ ≠ ε₂)
    (lam mu : X) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ P : Karoubi (Mat_ ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu))),
      IsSumRetract (fun p : {p : ℕ × ℕ × ℤ //
          lam + QuantumGroup.Udot.wtDiv α [(ε₁, i, p.1), (ε₂, i, p.2.1)] = mu} =>
        divPowObj k α h Q c C hα hQ0 hQ [(ε₁, i, p.1.1), (ε₂, i, p.1.2.1)] lam mu p.2 p.1.2.2) P := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro P
  exact (Shifted.isSumRetract_shiftObj P).mono
    fun x : (obj k α h Q c lam ⟶ obj k α h Q c mu) × ℤ =>
      isSumRetract_shiftObj_word k α h Q c C hα hQ0 hQ i ε₁ ε₂ hε lam mu x.1 x.2

end U

end KacMoody
