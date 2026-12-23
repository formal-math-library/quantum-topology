import Canon.Lemmas.GarsideBaxter.Baxter.Monomial
import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalSimple
import Canon.Lemmas.GarsideBaxter.Baxter.RestrictCharacter
import Canon.Lemmas.GarsideBaxter.Baxter.SlTwoRelation
import Canon.Lemmas.GarsideBaxter.Borel.Finiteness
import Canon.Lemmas.GarsideBaxter.Baxter.TensorCharacter

/-!
# The q-characters in Baxter's relations

Suppose `χ_q(L^+_{i,a}) = [Ψ_{i,a}] χ_i` with `χ_i` independent of `a`. Multiplying the q-character
of a restricted type 1 module by enough of these clears the denominators of every monomial, so
both sides of Baxter's relation have the same q-character.

## Main statements

* `GarsideBaxter.Baxter.qCharacter_baxter`
-/

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace GarsideBaxter.Baxter

open GarsideBaxter.Borel (lClass lCharacterMul lCharacterGroup ofCharacter)

variable {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ}

/-- The product is additive in a first factor that is a combination of classes of ℓ-weights. -/
theorem lCharacterMul_sum_lClass {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (Ψ : ι → I → PowerSeries ℂ) (hΨ : ∀ m ∈ s, ∀ i, PowerSeries.constantCoeff (Ψ m i) ≠ 0)
    (d : (I → PowerSeries ℂ) → ℤ) :
    lCharacterMul (∑ m ∈ s, c m • lClass (Ψ m)) d =
      ∑ m ∈ s, c m • lCharacterMul (lClass (Ψ m)) d := by
  classical
  funext Φ
  rw [lCharacterMul_eq_finsum fun Θ hΘ => ?_, finsum_eq_sum_of_support_subset (s := s.image Ψ) _
    fun Θ hΘ => ?_]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [lCharacterMul_lClass (hΨ m hm), Finset.sum_eq_single (Ψ m)]
    · simp [Borel.lClass]
    · exact fun Θ _ hne => by simp [Borel.lClass, hne]
    · exact fun h => absurd (Finset.mem_image_of_mem Ψ hm) h
  · by_contra hne
    refine hΘ ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun m hm => by
      simp [Borel.lClass, show Θ ≠ Ψ m from fun h =>
        hne (Finset.mem_coe.2 (h ▸ Finset.mem_image_of_mem Ψ hm))], zero_mul]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hΘ
    obtain ⟨m, hm, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΘ
    obtain rfl : Θ = Ψ m := by simpa [Borel.lClass] using right_ne_zero_of_mul hm'
    exact hΨ m hm

variable [DecidableEq I]

omit [Fintype I] in
/-- A negative prefundamental ℓ-weight is rational. -/
theorem isRationalLWeight_prefundamentalLWeight_neg (i : I) (a : ℂˣ) :
    IsRationalLWeight (prefundamentalLWeight i a (-1)) := fun j => by
  refine ⟨?_, 1, if i = j then 1 - Polynomial.C (a : ℂ) * Polynomial.X else 1, ?_, ?_⟩
  · rw [prefundamentalLWeight_neg_apply]
    exact ((Units.map (PowerSeries.constantCoeff (R := ℂ)).toMonoidHom) _).ne_zero
  · split_ifs <;> simp
  · have h := congrFun (prefundamentalLWeight_mul_neg i a) j
    rw [Pi.mul_apply, prefundamentalLWeight_apply, Pi.one_apply] at h
    rw [Polynomial.coe_one, ← h, mul_comm]
    split_ifs <;> simp

variable (hfin : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hfin hind hq

/-- **Both sides of Baxter's relation have the same q-character.** -/
theorem qCharacter_baxter
    (hpre : ∀ (i : I) (a : ℂˣ) (M : ModuleCat.{0} (borel C q)), IsCategoryO C q M →
      IsSimpleOfLWeight C q M (prefundamentalLWeight i a 1) →
        Borel.qCharacter C q M =
            lCharacterMul (lClass (prefundamentalLWeight i a 1))
              (ofCharacter (Borel.character C q M)) ∧
          ∀ (b : ℂˣ) (M' : ModuleCat.{0} (borel C q)), IsCategoryO C q M' →
            IsSimpleOfLWeight C q M' (prefundamentalLWeight i b 1) →
              Borel.character C q M' = Borel.character C q M)
    (V : TypeOneModule C q) (S : Finset (I × ℂˣ)) (N : ℕ)
    (hS : ∀ x, x ∈ S ↔ ∃ m, (QuantumAffine.qCharacter C q V).coeff m ≠ 0 ∧ m x ≠ 0)
    (hN : ∀ m x, (QuantumAffine.qCharacter C q V).coeff m ≠ 0 → |m x| ≤ N)
    (L : I → ℂˣ → ModuleCat.{0} (borel C q))
    (hL : ∀ i a, IsSimpleOfLWeight C q (L i a) (prefundamentalLWeight i a 1))
    (one : (I → ℤ) → ModuleCat.{0} (borel C q))
    (hone : ∀ y, IsSimpleOfLWeight C q (one y) (constantLWeight (weightCharacter C q y)))
    (lhs : List (ModuleCat.{0} (borel C q))) (T₀ : ModuleCat.{0} (borel C q))
    (hlhs : lhs.Perm (QuantumAffine.Borel.restrict C q V :: S.toList.flatMap fun x =>
      List.replicate N (L x.1 (x.2 * (q ^ C.d x.1)⁻¹)) ++
        List.replicate N (L x.1 (x.2 * q ^ C.d x.1))))
    (hT₀ : QuantumAffine.Borel.IsTensorProduct C q lhs.get T₀)
    (rhs : (I × ℂˣ →₀ ℤ) → List (ModuleCat.{0} (borel C q)))
    (T : (I × ℂˣ →₀ ℤ) → ModuleCat.{0} (borel C q))
    (hrhs : ∀ m, (QuantumAffine.qCharacter C q V).coeff m ≠ 0 →
      (rhs m).Perm (one (fun i => ∑ x ∈ S, if x.1 = i then m x else 0) ::
        S.toList.flatMap fun x =>
          List.replicate ((N : ℤ) + m x).toNat (L x.1 (x.2 * (q ^ C.d x.1)⁻¹)) ++
            List.replicate ((N : ℤ) - m x).toNat (L x.1 (x.2 * q ^ C.d x.1))) ∧
      QuantumAffine.Borel.IsTensorProduct C q (rhs m).get (T m)) :
    IsCategoryO C q T₀ ∧
      (∀ m ∈ (QuantumAffine.qCharacter C q V).coeff.support, IsCategoryO C q (T m)) ∧
      Borel.qCharacter C q T₀ = ∑ m ∈ (QuantumAffine.qCharacter C q V).coeff.support,
        (QuantumAffine.qCharacter C q V).coeff m • Borel.qCharacter C q (T m) := by
  classical
  let := lCharacterCommMonoid hfin hq
  let P : Submonoid (I → PowerSeries ℂ) :=
    { carrier := {Ψ | IsRationalLWeight Ψ}
      mul_mem' := isRationalLWeight_mul
      one_mem' := isRationalLWeight_one }
  have hval : ∀ {A B : P}, lCharacterMul (lClass A.1) (lClass B.1) = lClass (A.1 * B.1) := by
    intro A B
    rw [lCharacterMul_lClass fun i => (A.2 i).1]
    funext Φ
    simp only [Borel.lClass]
    by_cases h : Φ = A.1 * B.1
    · rw [if_pos h, if_pos (by
        rw [h, ← mul_assoc, inv_mul_self_of_constantCoeff_ne_zero fun i => (A.2 i).1, one_mul])]
    · rw [if_neg h, if_neg fun h' => h (by
        rw [← h', ← mul_assoc, mul_comm A.1,
          inv_mul_self_of_constantCoeff_ne_zero fun i => (A.2 i).1, one_mul])]
  let ι : P →* lCharacterGroup C q :=
    { toFun := fun A => ⟨lClass A.1, lClass_mem A.2⟩
      map_one' := rfl
      map_mul' := fun A B => Subtype.ext hval.symm }
  let ψ : I → ℂˣ → P := fun i a =>
    ⟨prefundamentalLWeight i a 1, isRationalLWeight_prefundamentalLWeight i a⟩
  let f : ModuleCat.{0} (borel C q) → lCharacterGroup C q := fun M =>
    if h : IsCategoryO C q M then ⟨_, QChar.qCharacter_mem hfin hind hq h⟩ else 1
  have hf : ∀ {M : ModuleCat.{0} (borel C q)}, IsCategoryO C q M →
      (f M).1 = Borel.qCharacter C q M := fun h => by
    simp only [f, dif_pos h]
  have hO : ∀ {Ψ : I → PowerSeries ℂ} {M : ModuleCat.{0} (borel C q)},
      IsRationalLWeight Ψ → IsSimpleOfLWeight C q M Ψ → IsCategoryO C q M :=
    fun hΨ hM => Borel.IsSimpleOfLWeight.isCategoryO hfin hind hq hΨ hM
  have hLO : ∀ i a, IsCategoryO C q (L i a) := fun i a =>
    hO (isRationalLWeight_prefundamentalLWeight i a) (hL i a)
  have honeO : ∀ y, IsCategoryO C q (one y) := fun y =>
    hO (isRationalLWeight_constantLWeight _) (hone y)
  -- the character of `L^+_{i,a}`, common to all `a`
  let g : I → lCharacterGroup C q := fun i =>
    ι ⟨prefundamentalLWeight i 1 (-1), isRationalLWeight_prefundamentalLWeight_neg i 1⟩ *
      f (L i 1)
  have hLf : ∀ i a, f (L i a) = ι (ψ i a) * g i := by
    intro i a
    refine Subtype.ext ?_
    change (f (L i a)).1 = lCharacterMul (lClass (prefundamentalLWeight i a 1))
      (lCharacterMul (lClass (prefundamentalLWeight i 1 (-1))) (f (L i 1)).1)
    rw [hf (hLO i a), hf (hLO i 1), (hpre i a _ (hLO i a) (hL i a)).1,
      (hpre i 1 _ (hLO i 1) (hL i 1)).1,
      lCharacterMul_lClass_mul (fun j => (isRationalLWeight_prefundamentalLWeight_neg i 1 j).1)
        (constantCoeff_prefundamentalLWeight_ne_zero i · 1),
      mul_comm (prefundamentalLWeight i 1 (-1)), prefundamentalLWeight_mul_neg, lClass_one_mul,
      (hpre i 1 _ (hLO i 1) (hL i 1)).2 a _ (hLO i a) (hL i a)]
  let Q : (I × ℂˣ → ℕ) → (I × ℂˣ → ℕ) → P := fun u v =>
    ∏ x ∈ S, ψ x.1 (x.2 * (qPow C q x.1)⁻¹) ^ u x * ψ x.1 (x.2 * qPow C q x.1) ^ v x
  let G : lCharacterGroup C q := ∏ x ∈ S, g x.1 ^ (2 * N)
  have hcoeff : ∀ (A : P) i, PowerSeries.constantCoeff (A.1 i) ≠ 0 := fun A i => (A.2 i).1
  have hcollect : ∀ (a b z : lCharacterGroup C q) (u v : ℕ),
      (a * z) ^ u * (b * z) ^ v = a ^ u * b ^ v * z ^ (u + v) := fun a b z u v => by
    rw [mul_pow, mul_pow, pow_add, mul_mul_mul_comm]
  have hflat : ∀ u v : I × ℂˣ → ℕ, (∀ x ∈ S, u x + v x = 2 * N) →
      ((S.toList.flatMap fun x => List.replicate (u x) (L x.1 (x.2 * (q ^ C.d x.1)⁻¹)) ++
        List.replicate (v x) (L x.1 (x.2 * q ^ C.d x.1))).map f).prod = ι (Q u v) * G := by
    intro u v huv
    rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map,
      Finset.prod_map_toList, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    simp only [Function.comp_apply, List.map_append, List.map_replicate, List.prod_append,
      List.prod_replicate, hLf]
    rw [map_mul, map_pow, map_pow, ← huv x hx]
    exact hcollect _ _ _ _ _
  have hprod : ∀ (l : List (ModuleCat.{0} (borel C q))) (head : ModuleCat.{0} (borel C q))
      (u v : I × ℂˣ → ℕ) (T : ModuleCat.{0} (borel C q)), IsCategoryO C q head →
      l.Perm (head :: S.toList.flatMap fun x =>
        List.replicate (u x) (L x.1 (x.2 * (q ^ C.d x.1)⁻¹)) ++
          List.replicate (v x) (L x.1 (x.2 * q ^ C.d x.1))) →
      QuantumAffine.Borel.IsTensorProduct C q l.get T → (∀ x ∈ S, u x + v x = 2 * N) →
      IsCategoryO C q T ∧ Borel.qCharacter C q T =
        lCharacterMul (Borel.qCharacter C q head) (lCharacterMul (lClass (Q u v).1) G.1) := by
    intro l head u v T hhead hperm hT huv
    have hl : ∀ M ∈ l, IsCategoryO C q M := fun M hM => by
      rcases List.mem_cons.1 (hperm.mem_iff.1 hM) with rfl | hM'
      · exact hhead
      · obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 hM'
        rcases List.mem_append.1 hx with h | h <;> rw [List.eq_of_mem_replicate h] <;> exact hLO _ _
    refine ⟨isCategoryO_tensor hfin hind hq (fun r => hl _ (List.get_mem l r)) hT, ?_⟩
    rw [qCharacter_eq_prod hfin hind hq f l (fun M hM => ⟨hl M hM, hf (hl M hM)⟩) hT,
      (hperm.map f).prod_eq, List.map_cons, List.prod_cons, hflat u v huv, ← hf hhead]
    rfl
  have hphi : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q :=
    fun i m => Borel.phi_mem_borel hfin hind hq i m
  obtain ⟨hT₀O, hT₀χ⟩ := hprod lhs _ (fun _ => N) (fun _ => N) T₀ (isCategoryO_restrict V) hlhs
    hT₀ fun x _ => (two_mul N).symm
  have hterm : ∀ m ∈ (QuantumAffine.qCharacter C q V).coeff.support, IsCategoryO C q (T m) ∧
      Borel.qCharacter C q (T m) = lCharacterMul (lClass (monomialLWeight C q m))
        (lCharacterMul (lClass (Q (fun _ => N) fun _ => N).1) G.1) := by
    intro m hm
    rw [Finsupp.mem_support_iff] at hm
    obtain ⟨hperm, hTm⟩ := hrhs m hm
    obtain ⟨hTO, hTχ⟩ := hprod _ _ (fun x => ((N : ℤ) + m x).toNat)
      (fun x => ((N : ℤ) - m x).toNat) _ (honeO _) hperm hTm fun x _ => by
        have := abs_le.1 (hN m x hm)
        omega
    refine ⟨hTO, hTχ.trans ?_⟩
    rw [qCharacter_of_finrank_eq_one (finrank_eq_one_of_constant hfin hind hq (hone _)) (hone _).2,
      lCharacterMul_lClass_mul (constantCoeff_constantLWeight_ne_zero _) (hcoeff _),
      lCharacterMul_lClass_mul (constantCoeff_monomialLWeight_ne_zero C q m)
        (hcoeff _)]
    have hclear := monomialLWeight_mul_prod (C := C) (q := q) (m := m) (S := S) (N := N)
      (fun x hx => (hS x).2 ⟨m, hm, hx⟩) fun x => hN m x hm
    simp only [Q, ψ, Submonoid.coe_finsetProd, Submonoid.coe_mul, SubmonoidClass.coe_pow, hclear]
  refine ⟨hT₀O, fun m hm => (hterm m hm).1, ?_⟩
  rw [hT₀χ, qCharacter_restrict V hphi hfin hq,
    lCharacterMul_sum_lClass _ _ _ fun m _ => constantCoeff_monomialLWeight_ne_zero C q m]
  exact Finset.sum_congr rfl fun m hm => by rw [(hterm m hm).2]

end GarsideBaxter.Baxter
