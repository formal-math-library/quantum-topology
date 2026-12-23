/-
Weighted sums over the subsets of a facet are polynomial in its elementary functions.
-/
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate
import Mathlib.Algebra.BigOperators.Field

/-!
# Sums over the colourings of a digon

Let `R` be an algebra of functions on a set, over a field of characteristic zero, and `S` a family
of sets of `a + b` pigments with elementary functions in `R`.  A polynomial in the elementary
functions of a part `A` of size `a`, summed over these parts with the inverse of the product of
the differences, is in `R`: spread over the ordered parts it is a combination of products of
residue sums, and these are complete functions of `S`.

* `FoamCat.SymModel.completeOn_mem`, `FoamCat.SymModel.discriminant_mem`: complete functions and
  products of differences are polynomials in elementary functions.
* `FoamCat.SymModel.exists_eval_elemOn_sdiff`: so are the elementary functions of a difference.
* `FoamCat.SymModel.sum_powersetCard_mem`: the weighted sums.
-/

namespace FoamCat.SymModel

open Finset JacobiTrudi

variable {n : ℕ} {k K : Type*} [Field k] [Field K] [Algebra k K] {x : Fin n → K} {T : Type*}
  {R : Subalgebra k (T → K)} {S : T → Finset (Fin n)}

/-- The evaluation at a point of polynomials with coefficients in an algebra of functions. -/
noncomputable def pointEval (R : Subalgebra k (T → K)) (t : T) {σ : Type*} (y : σ → K) :
    MvPolynomial σ R →+* K :=
  MvPolynomial.eval₂Hom ((Pi.evalRingHom (fun _ => K) t).comp R.val.toRingHom) y

variable (he : ∀ j, (fun t => elemOn x (S t) j) ∈ R)
include he

/-- The complete functions are polynomials in the elementary functions. -/
theorem completeOn_mem (m : ℕ) : (fun t => completeOn x (S t) m) ∈ R := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [completeOn_zero]
      exact one_mem R
    have h : (fun t => completeOn x (S t) m) = -∑ r ∈ range m,
        (-1 : T → K) ^ (r + 1) * (fun t => elemOn x (S t) (r + 1)) *
          fun t => completeOn x (S t) (m - (r + 1)) := by
      funext t
      have h := sum_signedElemOn_mul_completeOn x (S t) m
      rw [if_neg hm.ne', sum_range_succ', signedElemOn_zero, one_mul, Nat.sub_zero,
        add_eq_zero_iff_eq_neg] at h
      rw [Pi.neg_apply, Finset.sum_apply, ← neg_eq_iff_eq_neg, ← h]
      refine sum_congr rfl fun r _ => ?_
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, elemOn, ← mul_assoc,
        ← mul_pow, neg_mul_neg, one_mul, one_pow]
    rw [h]
    refine neg_mem (sum_mem fun r hr => mul_mem (mul_mem (pow_mem (neg_mem (one_mem R)) _)
      (he _)) (ih _ ?_))
    rw [mem_range] at hr
    omega

/-- Residue sums are polynomials in the elementary functions. -/
theorem residueSum_mem (hx : Function.Injective x) {m : ℕ} (hm : ∀ t, (S t).card = m + 1) (d : ℕ) :
    (fun t => residueSum x (S t) d) ∈ R := by
  by_cases hd : m ≤ d
  · rw [show (fun t => residueSum x (S t) d) = fun t => completeOn x (S t) (d - m) from
      funext fun t => by
        rw [sum_pow_div_prod_erase x hx.injOn (card_pos.1 (by rw [hm t]; omega)),
          if_pos (by rw [hm t]; omega), hm t, Nat.add_sub_add_right]]
    exact completeOn_mem he _
  · rw [show (fun t => residueSum x (S t) d) = fun _ => 0 from funext fun t => by
      rw [sum_pow_div_prod_erase x hx.injOn (card_pos.1 (by rw [hm t]; omega)),
        if_neg (by rw [hm t]; omega)]]
    exact zero_mem R

/-- The elementary functions of a difference are polynomials in those of the part taken away. -/
theorem exists_eval_elemOn_sdiff (a j : ℕ) :
    ∃ P : MvPolynomial (Fin a) R, ∀ t, ∀ A ⊆ S t, A.card = a →
      pointEval R t (fun i : Fin a => elemOn x A (i + 1)) P = elemOn x (S t \ A) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    choose P hP using ih
    have hA : ∀ r, ∃ Q : MvPolynomial (Fin a) R, ∀ t, ∀ A : Finset (Fin n), A.card = a →
        pointEval R t (fun i : Fin a => elemOn x A (i + 1)) Q = elemOn x A r := fun r => by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact ⟨1, fun t A _ => by rw [map_one, elemOn_zero]⟩
      by_cases hra : r ≤ a
      · exact ⟨MvPolynomial.X ⟨r - 1, by omega⟩, fun t A _ => by
          simp [pointEval, Nat.sub_add_cancel hr]⟩
      · exact ⟨0, fun t A hA => by rw [map_zero, elemOn_eq_zero x A (by omega)]⟩
    choose Q hQ using hA
    refine ⟨MvPolynomial.C ⟨_, he j⟩ -
      ∑ l ∈ (range j).attach, Q (j - l.1) * P l.1 (mem_range.1 l.2), fun t A hAS hAc => ?_⟩
    have h := elemOn_union x (disjoint_sdiff (s := A) (t := S t)) j
    rw [union_sdiff_of_subset hAS, sum_range_succ, Nat.sub_self, elemOn_zero, one_mul] at h
    rw [map_sub, map_sum, Finset.sum_congr rfl fun l _ => show pointEval R t _
        (Q (j - l.1) * P l.1 (mem_range.1 l.2)) =
          elemOn x A (j - l.1) * elemOn x (S t \ A) l.1 by
        rw [map_mul, hQ _ t A hAc, hP _ _ t A hAS hAc],
      Finset.sum_attach (range j) fun l => elemOn x A (j - l) * elemOn x (S t \ A) l,
      show pointEval R t _ (MvPolynomial.C (⟨_, he j⟩ : R)) = elemOn x (S t) j by
        simp [pointEval], h, add_sub_cancel_left]

omit he in
/-- The product of the differences is a polynomial in the elementary functions. -/
theorem discriminant_mem {A B : T → Finset (Fin n)} {a b : ℕ} (hA : ∀ t, (A t).card = a)
    (hB : ∀ t, (B t).card = b) (heA : ∀ j, (fun t => elemOn x (A t) j) ∈ R)
    (heB : ∀ j, (fun t => elemOn x (B t) j) ∈ R) :
    (fun t => discriminant x (A t) (B t)) ∈ R := by
  have hext : ∀ {F : T → Finset (Fin n)}, (∀ j, (fun t => elemOn x (F t) j) ∈ R) →
      ∀ z : ℤ, (fun t => extend (elemOn x (F t)) z) ∈ R := fun hF z => by
    rcases lt_or_ge z 0 with hz | hz
    · simp only [extend_of_neg _ hz]
      exact zero_mem R
    · simp only [extend, if_pos hz]
      exact hF _
  have hjt : ∀ {F : T → Finset (Fin n)}, (∀ j, (fun t => elemOn x (F t) j) ∈ R) →
      ∀ {N : ℕ} (c : Fin N → ℕ), (fun t => jtDet (elemOn x (F t)) c) ∈ R := fun {F} hF N c => by
    rw [show (fun t => jtDet (elemOn x (F t)) c) = fun t =>
      ((Matrix.of fun i j : Fin N =>
        (⟨_, hext hF ((c i : ℤ) - i + j)⟩ : R)).det.1 t) from funext fun t => by
      rw [jtDet, show ((Matrix.of fun i j : Fin N =>
        (⟨_, hext hF ((c i : ℤ) - i + j)⟩ : R)).det.1 t) =
          ((Pi.evalRingHom (fun _ => K) t).comp R.val.toRingHom) (Matrix.of fun i j : Fin N =>
        (⟨_, hext hF ((c i : ℤ) - i + j)⟩ : R)).det from rfl, RingHom.map_det]
      rfl]
    exact SetLike.coe_mem _
  rw [show (fun t => discriminant x (A t) (B t)) = ∑ α ∈ boxPartitions a b,
      (-1 : T → K) ^ (a * b - ∑ i, (α i : ℕ)) *
        ((fun t => jtDet (elemOn x (A t)) (colLengths (fun i => (α i : ℕ)) b)) *
          fun t => jtDet (elemOn x (B t)) fun i : Fin a => b - (α i.rev : ℕ)) from
    funext fun t => by
      rw [← sum_boxPartitions_eq_discriminant x (hA t) (hB t), Finset.sum_apply]
      rfl]
  exact sum_mem fun α _ => mul_mem (pow_mem (neg_mem (one_mem R)) _) (mul_mem (hjt heA _) (hjt heB _))

omit he in
/-- The ordered lists of the elements of a set, each once. -/
theorem card_filter_image_eq {a : ℕ} {A : Finset (Fin n)} (hA : A.card = a) :
    (univ.filter fun g : Fin a → Fin n => univ.image g = A).card = a.factorial := by
  classical
  have e : Fin a ≃ A := A.equivFinOfCardEq hA |>.symm
  rw [show a.factorial = Fintype.card (Fin a ≃ A) by rw [Fintype.card_equiv e, Fintype.card_fin],
    ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun f _ i => (f i).1) (fun f _ => ?_) (fun f _ f' _ h => ?_)
    fun g hg => ?_
  · simp only [mem_filter, mem_univ, true_and]
    ext p
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (f i).2, fun hp => ⟨f.symm ⟨p, hp⟩, by simp⟩⟩
  · exact Equiv.ext fun i => Subtype.ext (congrFun h i)
  · simp only [mem_filter, mem_univ, true_and] at hg
    have hs : Function.Surjective fun i => (⟨g i, hg ▸ mem_image_of_mem g (mem_univ i)⟩ : A) :=
      fun p => by
        obtain ⟨i, -, hi⟩ := mem_image.1 (hg.symm ▸ p.2 : p.1 ∈ univ.image g)
        exact ⟨i, Subtype.ext hi⟩
    exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).2
      ⟨hs, by simp [hA]⟩), mem_univ _, rfl⟩

/-- **The weighted sum over the parts of a facet is polynomial.** -/
theorem sum_powersetCard_mem [CharZero k] (hx : Function.Injective x) {a b : ℕ}
    (hS : ∀ t, (S t).card = a + b) (P : MvPolynomial (Fin a) R) :
    (fun t => ∑ A ∈ (S t).powersetCard a,
      pointEval R t (fun i : Fin a => elemOn x A (i + 1)) P *
        (discriminant x (S t \ A) A)⁻¹) ∈ R := by
  classical
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [powersetCard_zero, sum_singleton, discriminant, sdiff_empty, prod_empty,
      prod_const_one, inv_one, mul_one]
    rw [show (fun t => pointEval R t (fun i : Fin 0 => elemOn x ∅ (i + 1)) P) =
      (P.coeff 0).1 from funext fun t => by
        rw [MvPolynomial.eq_C_of_isEmpty P]
        simp [pointEval]]
    exact (P.coeff 0).2
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set G : MvPolynomial (Fin a) R := MvPolynomial.aeval
      (fun i : Fin a => MvPolynomial.esymm (Fin a) R (i + 1)) P *
    ∏ i, ∏ l ∈ univ.erase i, (MvPolynomial.X i - MvPolynomial.X l) with hG
  set D : T → (Fin a → Fin n) → K := fun t g =>
    pointEval R t (x ∘ g) G / ∏ i, ∏ j ∈ (S t).erase (g i), (x (g i) - x j) with hD
  have hmem : (fun t => ∑ g ∈ Fintype.piFinset (fun _ : Fin a => S t), D t g) ∈ R := by
    rw [show (fun t => ∑ g ∈ Fintype.piFinset (fun _ : Fin a => S t), D t g) =
      ∑ d ∈ G.support, ((G.coeff d).1 * ∏ i, fun t => residueSum x (S t) (d i)) from
      funext fun t => by
        rw [Finset.sum_apply]
        simp only [hD, pointEval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
          Finset.sum_div]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [Pi.mul_apply, Finset.prod_apply]
        simp only [residueSum, prod_univ_sum, Finset.mul_sum, prod_div_distrib]
        refine sum_congr rfl fun g _ => ?_
        rw [mul_div_assoc]
        rfl]
    exact sum_mem fun d _ => mul_mem (G.coeff d).2
      (prod_mem fun i _ => residueSum_mem he hx (m := a + b - 1) (fun t => by rw [hS t]; omega) _)
  have key : ∀ t, ∑ g ∈ Fintype.piFinset (fun _ : Fin a => S t), D t g =
      ((-1 : K) ^ (a * b) * (a.factorial : K)) *
        ∑ A ∈ (S t).powersetCard a, pointEval R t (fun i : Fin a => elemOn x A (i + 1)) P *
          (discriminant x (S t \ A) A)⁻¹ := by
    intro t
    rw [← sum_filter_of_ne (p := Function.Injective) (fun g _ hne i l e => by
        by_contra hil
        refine hne ?_
        rw [hD]
        simp only [hG, map_mul, map_prod]
        rw [Finset.prod_eq_zero (mem_univ i) (Finset.prod_eq_zero
          (mem_erase.2 ⟨Ne.symm hil, mem_univ l⟩) (by simp [pointEval, e])), mul_zero, zero_div]),
      ← sum_fiberwise_of_maps_to (t := (S t).powersetCard a) (g := fun g => univ.image g)
        (fun g hg => by
          rw [mem_filter, Fintype.mem_piFinset] at hg
          rw [mem_powersetCard, card_image_of_injective _ hg.2, card_univ, Fintype.card_fin]
          exact ⟨image_subset_iff.2 fun i _ => hg.1 i, rfl⟩), Finset.mul_sum]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨hAS, hAc⟩ := mem_powersetCard.1 hA
    rw [show ((Fintype.piFinset fun _ : Fin a => S t).filter Function.Injective).filter
        (fun g => univ.image g = A) = univ.filter fun g : Fin a → Fin n => univ.image g = A from by
      ext g
      simp only [mem_filter, Fintype.mem_piFinset, mem_univ, true_and, and_iff_right_iff_imp]
      intro hg
      exact ⟨fun i => hAS (hg ▸ mem_image_of_mem g (mem_univ i)),
        by simpa [hg, hAc] using (card_image_iff (s := univ) (f := g)).1 (by simp [hg, hAc])⟩,
      sum_eq_card_nsmul (b := (-1 : K) ^ (a * b) *
        (pointEval R t (fun i : Fin a => elemOn x A (i + 1)) P *
          (discriminant x (S t \ A) A)⁻¹)), card_filter_image_eq hAc, nsmul_eq_mul]
    · ring
    intro g hg
    rw [mem_filter] at hg
    obtain ⟨-, rfl⟩ := hg
    have hinj : Function.Injective g := fun i l e =>
      (card_image_iff (s := univ) (f := g)).1 (by simp [hAc]) (mem_coe.2 (mem_univ i))
        (mem_coe.2 (mem_univ l)) e
    have hP : pointEval R t (x ∘ g) (MvPolynomial.aeval
        (fun i : Fin a => MvPolynomial.esymm (Fin a) R (i + 1)) P) =
        pointEval R t (fun i : Fin a => elemOn x (univ.image g) (i + 1)) P := by
      clear hmem hD D hG G
      induction P using MvPolynomial.induction_on with
      | C r => simp [pointEval]
      | add P Q hp hq => simp only [map_add, hp, hq]
      | mul_X P i hp =>
        simp only [map_mul, hp, MvPolynomial.aeval_X]
        congr 1
        rw [show pointEval R t (fun i : Fin a => elemOn x (univ.image g) (i + 1))
          (MvPolynomial.X i) = elemOn x (univ.image g) (i + 1) by simp [pointEval],
          elemOn_eq_sum_powersetCard, MvPolynomial.esymm, map_sum, ← Finset.esymm_map_val,
          image_val_of_injOn hinj.injOn, Multiset.map_map, Finset.esymm_map_val]
        exact sum_congr rfl fun s _ => by simp [pointEval]
    have hden : (∏ i, ∏ j ∈ (S t).erase (g i), (x (g i) - x j)) =
        (∏ i, ∏ l ∈ univ.erase i, (x (g i) - x (g l))) *
          discriminant x (univ.image g) (S t \ univ.image g) := by
      rw [discriminant, prod_image hinj.injOn, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← prod_image (f := fun j => x (g i) - x j) hinj.injOn,
        image_erase hinj, ← prod_union (disjoint_sdiff.mono_left (erase_subset _ _))]
      refine prod_congr ?_ fun _ _ => rfl
      ext j
      have := mem_image_of_mem g (mem_univ i)
      simp only [mem_union, mem_erase, mem_sdiff]
      constructor
      · rintro ⟨h₁, h₂⟩
        by_cases hj : j ∈ univ.image g
        · exact Or.inl ⟨h₁, hj⟩
        · exact Or.inr ⟨h₂, hj⟩
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · exact ⟨h₁, hAS h₂⟩
        · exact ⟨fun e => h₂ (e ▸ this), h₁⟩
    have hnum : ∏ i, ∏ l ∈ univ.erase i, (x (g i) - x (g l)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun l hl =>
        sub_ne_zero.2 fun e => (mem_erase.1 hl).1 (hinj (hx e)).symm
    rw [hD]
    simp only [hden, hG, map_mul, hP, map_prod, map_sub]
    rw [show (∏ i, ∏ l ∈ univ.erase i, (pointEval R t (x ∘ g) (MvPolynomial.X i) -
        pointEval R t (x ∘ g) (MvPolynomial.X l))) =
        ∏ i, ∏ l ∈ univ.erase i, (x (g i) - x (g l)) by simp [pointEval],
      discriminant_swap x (univ.image g), mul_inv, ← inv_pow, inv_neg, inv_one, hAc,
      show (S t \ univ.image g).card = b by rw [card_sdiff_of_subset hAS, hS t, hAc]; omega,
      ← mul_div_mul_right _ _ hnum]
    field_simp
    rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, mul_one]
  have hc : ((-1 : K) ^ (a * b) * (a.factorial : K)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simp)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a))
  rw [show (fun t => ∑ A ∈ (S t).powersetCard a,
      pointEval R t (fun i : Fin a => elemOn x A (i + 1)) P * (discriminant x (S t \ A) A)⁻¹) =
    algebraMap k (T → K) ((-1) ^ (a * b) * (a.factorial : k))⁻¹ *
      fun t => ∑ g ∈ Fintype.piFinset (fun _ : Fin a => S t), D t g from funext fun t => by
    rw [Pi.mul_apply, Pi.algebraMap_apply, key, ← mul_assoc, map_inv₀, map_mul, map_pow, map_neg,
      map_one, map_natCast, inv_mul_cancel₀ hc, one_mul]]
  exact mul_mem (algebraMap_mem R _) hmem

end FoamCat.SymModel
