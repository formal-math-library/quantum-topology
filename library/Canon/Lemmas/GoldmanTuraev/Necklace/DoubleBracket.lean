/-
The necklace bracket is induced by the double bracket of Kirillov, Kostant and Souriau.
-/
import Canon.Lemmas.GoldmanTuraev.Necklace.WordGradient
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The necklace bracket and the double bracket of Kirillov, Kostant and Souriau

A double bracket on an algebra `A` is a bilinear map `Π` from `A` to `A ⊗ A` which is a derivation
in both variables, and it induces the bracket `|a|, |b| ↦ |Π(a, b)' Π(a, b)''|` of classes modulo
commutators.  On the free algebra exactly one double bracket has the values
`Π(xᵢ, xⱼ) = δᵢⱼ (1 ⊗ xᵢ - xᵢ ⊗ 1)` on the letters, and the bracket it induces is the necklace
bracket.

## Main definitions and results

* `GoldmanTuraev.IsVanDenBerghBracket`: double brackets.
* `GoldmanTuraev.existsUnique_isVanDenBerghBracket`: the double bracket of Kirillov, Kostant and
  Souriau.
* `GoldmanTuraev.IsVanDenBerghBracket.necklaceBracket_eq`: it induces the necklace bracket of
  polynomials.
* `GoldmanTuraev.IsVanDenBerghBracket.necklaceBracket_apply`: the necklace bracket of series.
-/

open Finset
open scoped TensorProduct

noncomputable section

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K]

/-- A **double bracket** on an algebra `A`, as van den Bergh's: a bilinear map `Π` to `A ⊗ A` with
`Π(a, bc) = Π(a, b) c + b Π(a, c)` for the outer multiplications of `A ⊗ A` and
`Π(ab, c) = Π(a, c) * b + a * Π(b, c)` for the inner ones. -/
structure IsVanDenBerghBracket {A : Type*} [Ring A] [Algebra K A]
    (P : A →ₗ[K] A →ₗ[K] A ⊗[K] A) : Prop where
  mul_right (a b c : A) : P a (b * c) = P a b * 1 ⊗ₜ c + b ⊗ₜ 1 * P a c
  mul_left (a b c : A) : P (a * b) c = P a c * b ⊗ₜ 1 + 1 ⊗ₜ a * P b c

section Around

variable {A : Type*} [Ring A] [Algebra K A]

/-- A double bracket vanishes on the unit. -/
theorem IsVanDenBerghBracket.one {P : A →ₗ[K] A →ₗ[K] A ⊗[K] A} (h : IsVanDenBerghBracket P)
    (a : A) : P a 1 = 0 ∧ P 1 a = 0 := by
  have h1 := h.mul_right a 1 1
  have h2 := h.mul_left 1 1 a
  rw [mul_one, ← Algebra.TensorProduct.one_def, mul_one, one_mul] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- A double bracket vanishes on the scalars. -/
theorem IsVanDenBerghBracket.algebraMap {P : A →ₗ[K] A →ₗ[K] A ⊗[K] A}
    (h : IsVanDenBerghBracket P) (r : K) (a : A) :
    P a (algebraMap K A r) = 0 ∧ P (algebraMap K A r) a = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, LinearMap.smul_apply, (h.one a).1,
    (h.one a).2, smul_zero]
  exact ⟨rfl, rfl⟩

variable (A) in
/-- The factors of a tensor put around another: `s ⊗ s'` and `t` give `(1 ⊗ s) t (s' ⊗ 1)`. -/
private def around : A ⊗[K] A →ₗ[K] A ⊗[K] A →ₗ[K] A ⊗[K] A :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun s s' => LinearMap.mulLeft K ((1 : A) ⊗ₜ[K] s) ∘ₗ LinearMap.mulRight K (s' ⊗ₜ[K] (1 : A)))
    (fun s t s' => by ext; simp [TensorProduct.tmul_add, add_mul])
    (fun c s s' => by ext; simp [TensorProduct.tmul_smul])
    (fun s s' t' => by ext; simp [TensorProduct.add_tmul, mul_add])
    (fun c s s' => by ext; simp [TensorProduct.smul_tmul']))

private theorem around_tmul (s s' : A) (t : A ⊗[K] A) :
    around A (s ⊗ₜ s') t = (1 ⊗ₜ s) * (t * (s' ⊗ₜ 1)) := rfl

private theorem tmul_comm (a b : A) : (1 ⊗ₜ a * b ⊗ₜ 1 : A ⊗[K] A) = b ⊗ₜ 1 * 1 ⊗ₜ a := by simp

private theorem around_mul (s t : A ⊗[K] A) (c : A) :
    around A s (t * 1 ⊗ₜ c) = around A s t * 1 ⊗ₜ c := by
  induction s with
  | zero => simp
  | tmul s s' => simp only [around_tmul, mul_assoc, tmul_comm]
  | add x y hx hy => simp [hx, hy, add_mul]

private theorem mul_around (s t : A ⊗[K] A) (b : A) :
    around A s (b ⊗ₜ 1 * t) = b ⊗ₜ 1 * around A s t := by
  induction s with
  | zero => simp
  | tmul s s' => simp only [around_tmul, ← mul_assoc, tmul_comm]
  | add x y hx hy => simp [hx, hy, mul_add]

private theorem around_mul_left (s t : A ⊗[K] A) (a : A) :
    around A (a ⊗ₜ 1 * s) t = 1 ⊗ₜ a * around A s t := by
  induction s with
  | zero => simp
  | tmul s s' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, around_tmul, around_tmul,
      ← mul_assoc (1 ⊗ₜ a), Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy => simp [hx, hy, mul_add]

private theorem around_mul_right (s t : A ⊗[K] A) (b : A) :
    around A (s * 1 ⊗ₜ b) t = around A s t * b ⊗ₜ 1 := by
  induction s with
  | zero => simp
  | tmul s s' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, around_tmul, around_tmul, mul_assoc,
      mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy => simp [hx, hy, add_mul]

end Around

section Free

variable {X : Type*}

/-- Two double brackets of the free algebra with the same values on the letters are equal. -/
theorem IsVanDenBerghBracket.eq_of_letters {P Q : FreeAlgebra K X →ₗ[K] FreeAlgebra K X →ₗ[K]
    FreeAlgebra K X ⊗[K] FreeAlgebra K X} (hP : IsVanDenBerghBracket P)
    (hQ : IsVanDenBerghBracket Q)
    (h : ∀ i j, P (FreeAlgebra.ι K i) (FreeAlgebra.ι K j) =
      Q (FreeAlgebra.ι K i) (FreeAlgebra.ι K j)) : P = Q := by
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  induction a using FreeAlgebra.induction generalizing b with
  | grade0 r => rw [(hP.algebraMap r b).2, (hQ.algebraMap r b).2]
  | grade1 i =>
    induction b using FreeAlgebra.induction with
    | grade0 r => rw [(hP.algebraMap r _).1, (hQ.algebraMap r _).1]
    | grade1 j => exact h i j
    | mul b c hb hc => rw [hP.mul_right, hQ.mul_right, hb, hc]
    | add b c hb hc => rw [map_add, map_add, hb, hc]
  | mul a c ha hc => rw [hP.mul_left, hQ.mul_left, ha, hc]
  | add a c ha hc => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hc]

variable [DecidableEq X]

/-- The double derivation `∂ᵢ` of the free algebra sends the letter `xᵢ` to `1 ⊗ 1` and the other
letters to zero. -/
private theorem exists_partial (i : X) :
    ∃ d : FreeAlgebra K X →ₗ[K] FreeAlgebra K X ⊗[K] FreeAlgebra K X,
      (∀ a b, d (a * b) = d a * 1 ⊗ₜ b + a ⊗ₜ 1 * d b) ∧
        ∀ j, d (FreeAlgebra.ι K j) = if i = j then 1 else 0 := by
  let h : FreeAlgebra K X →ₐ[K] Matrix (Fin 2) (Fin 2) (FreeAlgebra K X ⊗[K] FreeAlgebra K X) :=
    FreeAlgebra.lift K fun j => !![FreeAlgebra.ι K j ⊗ₜ 1, if i = j then 1 else 0; 0,
      1 ⊗ₜ FreeAlgebra.ι K j]
  have hh : ∀ a, h a 1 0 = 0 ∧ h a 0 0 = a ⊗ₜ 1 ∧ h a 1 1 = 1 ⊗ₜ a := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes]
      simp [Matrix.algebraMap_matrix_apply, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_one_eq_one_tmul]
    | grade1 x => simp [h]
    | mul a b ha hb => simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    | add a b ha hb => simp [ha, hb, TensorProduct.add_tmul, TensorProduct.tmul_add]
  refine ⟨Matrix.entryLinearMap K _ 0 1 ∘ₗ h.toLinearMap, fun a b => ?_, fun j => ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hh]
    abel
  · simp [h]

/-- **The double bracket of Kirillov, Kostant and Souriau** on the free algebra exists and is
unique. -/
theorem existsUnique_isVanDenBerghBracket [Fintype X] :
    ∃! P : FreeAlgebra K X →ₗ[K] FreeAlgebra K X →ₗ[K] FreeAlgebra K X ⊗[K] FreeAlgebra K X,
      IsVanDenBerghBracket P ∧ ∀ i j, P (FreeAlgebra.ι K i) (FreeAlgebra.ι K j) =
        if i = j then 1 ⊗ₜ FreeAlgebra.ι K i - FreeAlgebra.ι K i ⊗ₜ 1 else 0 := by
  choose d hd hdι using exists_partial (K := K) (X := X)
  let φ (i : X) := LinearMap.mulLeft K (1 ⊗ₜ[K] FreeAlgebra.ι K i) ∘ₗ d i -
    LinearMap.mulRight K (FreeAlgebra.ι K i ⊗ₜ[K] 1) ∘ₗ d i
  have hφ : ∀ i a, φ i a = 1 ⊗ₜ FreeAlgebra.ι K i * d i a - d i a * FreeAlgebra.ι K i ⊗ₜ 1 :=
    fun _ _ => rfl
  have hφm : ∀ i a b, φ i (a * b) = φ i a * 1 ⊗ₜ b + a ⊗ₜ 1 * φ i b := fun i a b => by
    rw [hφ, hφ, hφ, hd, mul_add, add_mul, sub_mul, mul_sub, mul_assoc (d i a), tmul_comm]
    simp only [← mul_assoc, tmul_comm]
    abel
  refine existsUnique_of_exists_of_unique ⟨∑ i, (around (FreeAlgebra K X)).compl₁₂ (d i) (φ i),
    ⟨fun a b c => ?_, fun a b c => ?_⟩, fun i j => ?_⟩ fun P Q hP hQ =>
      hP.1.eq_of_letters hQ.1 fun i j => (hP.2 i j).trans (hQ.2 i j).symm
  · simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, hφm, map_add, around_mul, mul_around,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  · simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, hd, map_add, LinearMap.add_apply,
      around_mul_left, around_mul_right, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  · simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, hφ, hdι]
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [if_neg hk, map_zero, LinearMap.zero_apply])
      (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, Algebra.TensorProduct.one_def,
      around_tmul]
    split_ifs <;> simp [← Algebra.TensorProduct.one_def]

end Free

variable {n : ℕ}

/-- A noncommutative polynomial as a series. -/
abbrev polySeries : FreeAlgebra K (Fin n) →ₐ[K] Ass K (Fin n) := FreeAlgebra.lift K Ass.gen

variable {P : FreeAlgebra K (Fin n) →ₗ[K] FreeAlgebra K (Fin n) →ₗ[K]
  FreeAlgebra K (Fin n) ⊗[K] FreeAlgebra K (Fin n)}

/-- The double bracket of a word and a letter: one term for each occurrence of the letter. -/
private theorem IsVanDenBerghBracket.word_letter (hP : IsVanDenBerghBracket P)
    (h : ∀ i j, P (FreeAlgebra.ι K i) (FreeAlgebra.ι K j) =
      if i = j then 1 ⊗ₜ FreeAlgebra.ι K i - FreeAlgebra.ι K i ⊗ₜ 1 else 0) (j : Fin n) :
    ∀ w : List (Fin n), P (w.map (FreeAlgebra.ι K)).prod (FreeAlgebra.ι K j) =
      splitSum j w fun p q =>
        (q.map (FreeAlgebra.ι K)).prod ⊗ₜ ((p.map (FreeAlgebra.ι K)).prod * FreeAlgebra.ι K j) -
          (FreeAlgebra.ι K j * (q.map (FreeAlgebra.ι K)).prod) ⊗ₜ (p.map (FreeAlgebra.ι K)).prod
  | [] => (hP.one _).2
  | i :: w => by
    rw [List.map_cons, List.prod_cons, hP.mul_left, h, splitSum, hP.word_letter h j w, mul_splitSum]
    congr 1
    · split_ifs with e
      · subst e
        simp [sub_mul]
      · rw [zero_mul]
    · exact splitSum_congr j w fun p q => by simp [mul_sub, mul_assoc]

/-- The bracket of a polynomial with a letter is the commutator of the cyclic gradient with the
letter. -/
private theorem IsVanDenBerghBracket.lift_letter (hP : IsVanDenBerghBracket P)
    (h : ∀ i j, P (FreeAlgebra.ι K i) (FreeAlgebra.ι K j) =
      if i = j then 1 ⊗ₜ FreeAlgebra.ι K i - FreeAlgebra.ι K i ⊗ₜ 1 else 0) (j : Fin n)
    (a : FreeAlgebra K (Fin n)) :
    polySeries (LinearMap.mul' K _ (P a (FreeAlgebra.ι K j))) =
      cyclicGradient (Ass.cyclicClass (polySeries a)) j * Ass.gen j -
        Ass.gen j * cyclicGradient (Ass.cyclicClass (polySeries a)) j := by
  rw [cyclicGradient_cyclicClass]
  refine LinearMap.congr_fun (f := polySeries.toLinearMap ∘ₗ LinearMap.mul' K _ ∘ₗ
    P.flip (FreeAlgebra.ι K j)) (g := (LinearMap.mulRight K (Ass.gen j) -
      LinearMap.mulLeft K (Ass.gen j)) ∘ₗ forgetExtra ∘ₗ extraGradient j ∘ₗ
        polySeries.toLinearMap) ?_ a
  refine (FreeAlgebra.basisFreeMonoid K (Fin n)).ext fun w => ?_
  have hw : ∀ v : List (Fin n), polySeries (v.map (FreeAlgebra.ι K)).prod = word v := fun v => by
    simp [word, map_list_prod, Function.comp_def]
  have h1 := hP.word_letter h j w.toList
  have h2 := cyclicGradient_word (K := K) j w.toList
  rw [cyclicGradient_cyclicClass, ← hw] at h2
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply]
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.sub_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  rw [h1, h2, map_splitSum, map_splitSum, splitSum_mul, mul_splitSum, ← splitSum_sub]
  refine splitSum_congr j _ fun p q => ?_
  rw [map_sub, map_sub, LinearMap.mul'_apply, LinearMap.mul'_apply]
  simp only [map_mul, hw, word_append, FreeAlgebra.lift_ι_apply, mul_assoc]

/-- **The necklace bracket is the bracket induced by the double bracket** of Kirillov, Kostant and
Souriau: `{|a|, |b|} = |Π(a, b)' Π(a, b)''|` for noncommutative polynomials `a` and `b`. -/
theorem IsVanDenBerghBracket.necklaceBracket_eq (hP : IsVanDenBerghBracket P)
    (h : ∀ i j, P (FreeAlgebra.ι K i) (FreeAlgebra.ι K j) =
      if i = j then 1 ⊗ₜ FreeAlgebra.ι K i - FreeAlgebra.ι K i ⊗ₜ 1 else 0)
    (a b : FreeAlgebra K (Fin n)) :
    necklaceBracket (Ass.cyclicClass (polySeries a))
        (Ass.cyclicClass (polySeries b)) =
      Ass.cyclicClass (polySeries (LinearMap.mul' K _ (P a b))) := by
  have hm : ∀ t : FreeAlgebra K (Fin n) ⊗[K] FreeAlgebra K (Fin n), ∀ c,
      LinearMap.mul' K _ (t * 1 ⊗ₜ c) = LinearMap.mul' K _ t * c ∧
        LinearMap.mul' K _ (c ⊗ₜ 1 * t) = c * LinearMap.mul' K _ t := fun t c => by
    induction t with
    | zero => simp
    | tmul x y => simp [mul_assoc]
    | add x y hx hy => simp [add_mul, mul_add, hx, hy]
  suffices h0 : polySeries (LinearMap.mul' K _ (P a b)) +
      tupleDer (cyclicGradient (Ass.cyclicClass (polySeries a))) (polySeries b) = 0 by
    rw [necklaceBracket_cyclicClass, eq_comm, ← add_eq_zero_iff_eq_neg, ← map_add, h0, map_zero]
  induction b using FreeAlgebra.induction with
  | grade0 r =>
    rw [(hP.algebraMap r a).1, map_zero, map_zero, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      map_smul, tupleDer_one, smul_zero, add_zero]
  | grade1 j => rw [hP.lift_letter h, FreeAlgebra.lift_ι_apply, tupleDer_gen, sub_add_sub_cancel,
      sub_self]
  | mul b c hb hc =>
    rw [hP.mul_right, map_add, map_add, (hm _ _).1, (hm _ _).2, map_mul polySeries,
      map_mul polySeries, map_mul polySeries, tupleDer_mul, add_comm (polySeries b * _),
      add_add_add_comm, ← add_mul, ← mul_add, hb, hc, zero_mul, mul_zero, add_zero]
  | add b c hb hc =>
    rw [map_add, map_add, map_add, map_add, map_add, add_add_add_comm, hb, hc, add_zero]

/-- **The necklace bracket of series** is the continuous extension of the bracket induced by the
double bracket: the coefficient of a cyclic word `c` is that for polynomials with the same terms up
to the length of `c` plus one. -/
theorem IsVanDenBerghBracket.necklaceBracket_apply (hP : IsVanDenBerghBracket P)
    (h : ∀ i j, P (FreeAlgebra.ι K i) (FreeAlgebra.ι K j) =
      if i = j then 1 ⊗ₜ FreeAlgebra.ι K i - FreeAlgebra.ι K i ⊗ₜ 1 else 0)
    {f g : Ass K (Fin n)} {a b : FreeAlgebra K (Fin n)} {c : Cycle (Fin n)}
    (hf : ∀ w : List (Fin n), w.length ≤ c.length + 1 →
      Ass.coeff w f = Ass.coeff w (polySeries a))
    (hg : ∀ w : List (Fin n), w.length ≤ c.length + 1 →
      Ass.coeff w g = Ass.coeff w (polySeries b)) :
    necklaceBracket (Ass.cyclicClass f) (Ass.cyclicClass g) c =
      Ass.cyclicClass (polySeries (LinearMap.mul' K _ (P a b))) c := by
  have hc : ∀ {f g : Ass K (Fin n)} {u : Cycle (Fin n)}, (∀ w : List (Fin n),
      w.length ≤ c.length + 1 → Ass.coeff w f = Ass.coeff w g) → u.length ≤ c.length + 1 →
        Ass.cyclicClass f u = Ass.cyclicClass g u := fun h hu => by
    rw [Ass.cyclicClass_apply, Ass.cyclicClass_apply]
    refine sum_congr rfl fun w hw => h w (le_of_eq_of_le ?_ hu)
    rw [← Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw), Cycle.length_coe]
  rw [← hP.necklaceBracket_eq h, necklaceBracket, extendBracket, extendBracket]
  refine sum_congr rfl fun p hp => sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  rw [mem_range] at hp
  rw [mem_cyclicWords] at hu hv
  rw [hc hf (by omega), hc hg (by omega)]

end GoldmanTuraev

end
