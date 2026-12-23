/-
Functions on the colourings of a crossing with one top corner are polynomials of low degree.
-/
import Canon.Lemmas.FoamCategories.Comparison.CrossingColouring

/-!
# Polynomials of low degree at the colourings with one top corner

Fix the top left set `C` of a crossing and let `p` be the number of pigments of the lower rung
that `C` does not force.  Then every function on the possible lower rungs is a combination of
products of `b - t` variables among `1, e_1, …, e_p` of the lower rung.  So a map linear over the
ring of the corners that kills the rows and these products is zero.

## Main definitions

* `FoamCat.lowerVar`: `1` and the variables of the lower rung.

## Main results

* `FoamCat.exists_prod_sub_eq_sum`: the product of the roots that are not forced.
* `FoamCat.apply_eq_zero_of_low`: a map that kills the products is zero.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

open SymModel

variable {a b : ℕ}

/-- `1` and the variables of the lower rung. -/
def lowerVar (k : Type) [CommRing k] (t : CrossingState a b) :
    Option (Fin t.1) → MvPolynomial (crossingWeb a b t).Var k
  | none => 1
  | some i => X ⟨(Sum.inr (0 : Fin 4) : Fin 4 ⊕ Fin 4), i⟩

/-- A set is known from the elementary functions of its pigments. -/
theorem eq_of_elemOn_eq {n : ℕ} {K : Type*} [Field K] {x : Fin n → K} (hx : Function.Injective x)
    {S S' : Finset (Fin n)} (hcard : S'.card = S.card)
    (h : ∀ l, elemOn x S l = elemOn x S' l) : S = S' := by
  classical
  have hpoly : ∏ i ∈ S', (1 + Polynomial.C (x i) * Polynomial.X) =
      ∏ i ∈ S, (1 + Polynomial.C (x i) * Polynomial.X) := Polynomial.ext fun l => by
    rw [coeff_prod_one_add_pigments, coeff_prod_one_add_pigments, h]
  obtain ⟨g, -, hg, hgx⟩ := MarkedWeb.exists_pigments_of_roots hx (U := S) rfl
    (r := fun i => x (S'.orderEmbOfFin hcard i)) (by
      rw [← hpoly]
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S' hcard, Finset.prod_map]
      rfl)
  rw [← hg, ← Finset.map_orderEmbOfFin_univ S' hcard, Finset.map_eq_image]
  exact Finset.image_congr fun i _ => hx (hgx i)

/-- The roots of a set through its elementary functions. -/
theorem prod_sub_eq_sum {n : ℕ} {K : Type*} [Field K] (x : Fin n → K) (P : Finset (Fin n))
    {p : ℕ} (hP : P.card = p) (y : K) :
    ∏ z ∈ P, (y - x z) = ∑ l ∈ Finset.range (p + 1), (-1) ^ l * elemOn x P l * y ^ (p - l) := by
  classical
  have h := congrArg (Polynomial.eval y) (rootPoly_prod fun i => x (P.orderEmbOfFin hP i))
  rw [rootPoly, Polynomial.eval_finsetSum, Polynomial.eval_prod] at h
  have hprod : ∏ i, (1 + Polynomial.C (x (P.orderEmbOfFin hP i)) * Polynomial.X) =
      ∏ i ∈ P, (1 + Polynomial.C (x i) * Polynomial.X) := by
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ P hP, Finset.prod_map]
    rfl
  simp only [hprod, coeff_prod_one_add_pigments, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub] at h
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ P hP, Finset.prod_map]
  exact h.symm

/-- The elementary functions of the pigments outside a fixed part are combinations of those of
the whole. -/
theorem exists_elemOn_sdiff {n : ℕ} {K : Type*} [Field K] (x : Fin n → K) (J : Finset (Fin n))
    (i : ℕ) : ∃ c : ℕ → K, ∀ r, J ⊆ r →
      elemOn x (r \ J) i = ∑ l ∈ Finset.range (i + 1), c l * elemOn x r l := by
  classical
  induction J using Finset.induction_on generalizing i with
  | empty =>
    refine ⟨fun l => if l = i then 1 else 0, fun r _ => ?_⟩
    simp
  | insert z J hz ih =>
    induction i with
    | zero => exact ⟨fun _ => 1, fun r _ => by simp⟩
    | succ i ih' =>
      obtain ⟨c, hc⟩ := ih (i + 1)
      obtain ⟨c', hc'⟩ := ih'
      refine ⟨fun l => c l - if l ≤ i then x z * c' l else 0, fun r hr => ?_⟩
      have hzr : z ∈ r \ J := Finset.mem_sdiff.2 ⟨hr (Finset.mem_insert_self z J), hz⟩
      have hset : insert z (r \ insert z J) = r \ J := by
        rw [Finset.sdiff_insert, Finset.insert_erase hzr]
      have hins := elemOn_insert x (S := r \ insert z J) (i := z) (by simp) i
      rw [hset, hc r ((Finset.subset_insert z J).trans hr), hc' r hr] at hins
      rw [Finset.sum_range_succ (fun l => _ * elemOn x r l) (i + 1)]
      rw [Finset.sum_congr rfl fun l hl => by
        rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)), sub_mul, mul_assoc]]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, if_neg (by omega), sub_zero]
      rw [Finset.sum_range_succ (fun l => c l * elemOn x r l) (i + 1)] at hins
      linear_combination -hins

/-- The product of the roots outside a fixed part is a combination of the first elementary
functions of the whole. -/
theorem exists_prod_sub_eq_sum {n : ℕ} {K : Type*} [Field K] (x : Fin n → K) (J : Finset (Fin n))
    (p : ℕ) (y : K) : ∃ c : ℕ → K, ∀ r, J ⊆ r → (r \ J).card = p →
      ∏ z ∈ r \ J, (y - x z) = ∑ l ∈ Finset.range (p + 1), c l * elemOn x r l := by
  choose c hc using fun i => exists_elemOn_sdiff x J i
  refine ⟨fun l => ∑ i ∈ Finset.range (p + 1),
    if l ≤ i then (-1) ^ i * y ^ (p - i) * c i l else 0, fun r hr hcard => ?_⟩
  rw [prod_sub_eq_sum x _ hcard]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hsub : Finset.range (i + 1) ⊆ Finset.range (p + 1) :=
    Finset.range_subset_range.2 (by rw [Finset.mem_range] at hi; omega)
  rw [← Finset.sum_subset hsub fun l _ hl => by
    rw [if_neg (by rw [Finset.mem_range] at hl; omega), zero_mul]]
  rw [hc i r hr, mul_comm ((-1) ^ i) _, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
  ring

/-- The rows of a web over a larger ring. -/
theorem map_rowRight {B : Type} {col : B → ℕ} (W : MarkedWeb B col) {k A : Type} [CommRing k]
    [CommRing A] (φ : k →+* A) (i : Fin W.numRows) :
    MvPolynomial.map φ (W.rowRight k i) = W.rowRight A i := by
  simp only [MarkedWeb.rowRight, MarkedWeb.esymmUnion, map_sub, ← Polynomial.coeff_map,
    Polynomial.map_list_prod, List.map_map]
  congr 4 <;> funext s <;> simp [Polynomial.map_sum]

/-- The value at a colouring of `1` or a variable of the lower rung. -/
theorem aeval_colourPoint_map_lowerVar {k : Type} [Field k] {K : Type} [Field K] [Algebra k K]
    (x : Fin (a + b) → K) (t : CrossingState a b) (r C : Finset (Fin (a + b)))
    (o : Option (Fin t.1)) :
    aeval ((crossingWeb a b t).colourPoint x (crossingColour r C))
        (MvPolynomial.map (algebraMap k K) (lowerVar k t o)) =
      elemOn x r (o.elim 0 fun i => (i : ℕ) + 1) := by
  cases o with
  | none => simp [lowerVar]
  | some i =>
    rw [lowerVar, map_X, aeval_X]
    rfl

/-- **A map that kills the products of low degree is zero.**  Let a map of the ring of `Γ_t` to a
field, linear over the corners read at a colouring of the top left by `C`, kill the rows.  If it
kills the products of `b - t` factors among `1, e_1, …, e_p` of the lower rung, `p` the number of
pigments that `C` does not force, it is zero. -/
theorem apply_eq_zero_of_low {k : Type} [Field k] {K : Type} [Field K] [CharZero K]
    [Algebra k K] {x : Fin (a + b) → K} (hx : Function.Injective x) (t : CrossingState a b)
    {C : Finset (Fin (a + b))} (hC : C.card = b)
    (F : MvPolynomial (crossingWeb a b t).Var k →ₗ[k] K)
    (hF : ∀ q p, F ((crossingWeb a b t).boundaryInclusion k q * p) =
      aeval (fun v : Σ i, Fin (cornerColour a b i) =>
        elemOn x (crossingColour ∅ C (Sum.inl v.1)) ((v.2 : ℕ) + 1)) q * F p)
    (hI : ∀ p ∈ Ideal.span (Set.range ((crossingWeb a b t).rowRight k)), F p = 0)
    (hlow : ∀ r, IsCrossingColouring t r C → ∀ h : Fin (b - t.1) → Option (Fin t.1),
      (∀ y i, h y = some i → (i : ℕ) < (t.1 : ℕ) - (C \ leftPigments a b).card) →
        F (∏ y, lowerVar k t (h y)) = 0) :
    F = 0 := by
  classical
  let P := MvPolynomial (crossingWeb a b t).Var K
  let F' : P →ₗ[K] K :=
    (MvPolynomial.basisMonomials (crossingWeb a b t).Var K).constr K fun μ => F (monomial μ 1)
  have hmono : ∀ μ (c : K), F' (monomial μ c) = c * F (monomial μ 1) := fun μ c => by
    have hc : (monomial μ c : P) = c • MvPolynomial.basisMonomials _ K μ := by
      simp [MvPolynomial.coe_basisMonomials, smul_monomial]
    rw [hc, map_smul, smul_eq_mul]
    exact congrArg (c * ·) (Module.Basis.constr_basis _ K _ μ)
  have hmap : ∀ p, F' (MvPolynomial.map (algebraMap k K) p) = F p := fun p => by
    induction p using MvPolynomial.induction_on' with
    | monomial μ c =>
      have hc : (monomial μ c : MvPolynomial (crossingWeb a b t).Var k) = c • monomial μ 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [map_monomial, hmono, hc, map_smul, Algebra.smul_def]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  set pt : (crossingWeb a b t).Var → K :=
    (crossingWeb a b t).colourPoint x (crossingColour ∅ C)
  have hcorner : ∀ (v : (crossingWeb a b t).Var), (∃ i, v.1 = Sum.inl i) → ∀ u : P,
      F' (X v * u) = pt v * F' u := by
    rintro ⟨s, l⟩ ⟨i, rfl⟩ u
    induction u using MvPolynomial.induction_on' with
    | monomial μ c =>
      rw [X, monomial_mul, one_mul, hmono, hmono, ← mul_assoc, mul_comm (pt _) c, mul_assoc]
      congr 1
      have hb : monomial (Finsupp.single (⟨Sum.inl i, l⟩ : (crossingWeb a b t).Var) 1 + μ)
          (1 : k) =
          (crossingWeb a b t).boundaryInclusion k (X ⟨i, l⟩) * monomial μ 1 := by
        rw [MarkedWeb.boundaryInclusion, rename_X, X, monomial_mul, one_mul]
      rw [hb, hF, aeval_X]
      rfl
    | add u w hu hw => rw [mul_add, map_add, map_add, hu, hw, mul_add]
  have hsub : ∀ (v : (crossingWeb a b t).Var), (∃ i, v.1 = Sum.inl i) → ∀ (c : K) (u : P),
      F' ((X v - MvPolynomial.C c) * u) = (pt v - c) * F' u := fun v hv c u => by
    rw [sub_mul, map_sub, hcorner v hv, C_mul', map_smul, smul_eq_mul, sub_mul]
  -- the combinations of rows and bottom variables minus values are killed
  have hkill : ∀ f : P, (∀ r D, IsCrossingColouring t r D →
      aeval ((crossingWeb a b t).colourPoint x (crossingColour r D)) f = 0) →
        ∀ u, F' (f * u) = 0 := fun f hf => by
    have hmem := mem_span_rows_sources hx t hf
    clear hf
    induction hmem using Submodule.span_induction with
    | mem g hg =>
      intro u
      rcases hg with ⟨⟨s, l⟩, hs, rfl⟩ | ⟨i, rfl⟩
      · rcases (isSource_crossingWeb_iff t s).1 hs with rfl | rfl <;>
          rw [hsub _ ⟨_, rfl⟩] <;> exact mul_eq_zero_of_left (sub_eq_zero.2 rfl) _
      · induction u using MvPolynomial.induction_on' with
        | monomial μ c =>
          have hrow : ((crossingWeb a b t).rowRight K i * monomial μ c : P) =
              c • MvPolynomial.map (algebraMap k K)
                ((crossingWeb a b t).rowRight k i * monomial μ 1) := by
            rw [map_mul, map_rowRight, map_monomial, map_one, ← mul_smul_comm, smul_monomial,
              smul_eq_mul, mul_one]
          rw [hrow, map_smul, hmap, hI _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)),
            smul_zero]
        | add u w hu hw => rw [mul_add, map_add, hu, hw, add_zero]
    | zero => simp
    | add f g _ _ hf hg => intro u; rw [add_mul, map_add, hf, hg, add_zero]
    | smul c f _ hf => intro u; rw [smul_eq_mul, mul_comm c f, mul_assoc]; exact hf _
  -- a polynomial in the top left corner separates `C` from the other sets of its size
  set T := (Finset.univ.filter fun D : Finset (Fin (a + b)) => D.card = b).erase C
  have hsep : ∀ D : T, ∃ l : Fin b, elemOn x C ((l : ℕ) + 1) ≠ elemOn x D.1 ((l : ℕ) + 1) := by
    rintro ⟨D, hD⟩
    obtain ⟨hne, hD⟩ := Finset.mem_erase.1 hD
    by_contra hall
    push Not at hall
    refine hne (eq_of_elemOn_eq hx (S := C) (S' := D) ?_ fun l => ?_).symm
    · rw [(Finset.mem_filter.1 hD).2, hC]
    · rcases l with _ | l
      · simp
      · by_cases hl : l < b
        · exact hall ⟨l, hl⟩
        · rw [elemOn_eq_zero _ _ (by omega),
            elemOn_eq_zero _ _ (by rw [(Finset.mem_filter.1 hD).2]; omega)]
  choose sep hsep using hsep
  let topVar : Fin b → (crossingWeb a b t).Var := fun l =>
    ⟨(Sum.inl (2 : Fin 4) : Fin 4 ⊕ Fin 4), l⟩
  let factor : T → P := fun D =>
    X (topVar (sep D)) - MvPolynomial.C (elemOn x D.1 ((sep D : ℕ) + 1))
  have hq : ∀ (S : Finset T) (u : P),
      F' ((∏ D ∈ S, factor D) * u) =
        (∏ D ∈ S, (pt (topVar (sep D)) - elemOn x D.1 ((sep D : ℕ) + 1))) * F' u := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert D S hD ih =>
      intro u
      rw [Finset.prod_insert hD, Finset.prod_insert hD, mul_assoc, hsub _ ⟨_, rfl⟩, ih, mul_assoc]
  have hzero : ∀ f : P, (∀ r, IsCrossingColouring t r C →
      aeval ((crossingWeb a b t).colourPoint x (crossingColour r C)) f = 0) → F' f = 0 := by
    intro f hf
    have h0 := hkill ((∏ D, factor D) * f) (fun r D hD => ?_) 1
    · rw [mul_one, hq] at h0
      refine (mul_eq_zero.1 h0).resolve_left (Finset.prod_ne_zero_iff.2 fun D _ => ?_)
      exact sub_ne_zero.2 (hsep D)
    · rcases eq_or_ne D C with rfl | hne
      · rw [map_mul, hf r hD, mul_zero]
      · rw [map_mul, map_prod, Finset.prod_eq_zero (i := ⟨D, Finset.mem_erase.2
          ⟨hne, Finset.mem_filter.2 ⟨Finset.mem_univ D, hD.card_top⟩⟩⟩) (Finset.mem_univ _),
          zero_mul]
        rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
        rfl
  -- the products of low degree span the functions
  set J := C \ leftPigments a b with hJ
  set p := (t.1 : ℕ) - J.card with hp
  have hJr : ∀ r, IsCrossingColouring t r C → J ⊆ r ∧ (r \ J).card = p := fun r hr => by
    have : J ⊆ r := fun i hi => by
      obtain ⟨hiC, hiA⟩ := Finset.mem_sdiff.1 hi
      exact (Finset.mem_union.1 (hr.subset hiC)).resolve_left hiA
    exact ⟨this, by rw [Finset.card_sdiff_of_subset this, hr.card_lower]⟩
  choose coef hcoef using fun y : K => exists_prod_sub_eq_sum x J p y
  let lin : K → P := fun y => ∑ l : Fin (p + 1), MvPolynomial.C (coef y l) *
    MvPolynomial.map (algebraMap k K) (lowerVar k t
      (if h : 0 < (l : ℕ) then some ⟨(l : ℕ) - 1, by omega⟩ else none))
  have hlin : ∀ y r, IsCrossingColouring t r C →
      aeval ((crossingWeb a b t).colourPoint x (crossingColour r C)) (lin y) =
        ∏ z ∈ r \ J, (y - x z) := fun y r hr => by
    rw [hcoef y r (hJr r hr).1 (hJr r hr).2, ← Fin.sum_univ_eq_sum_range
      (fun l => coef y l * elemOn x r l) (p + 1), map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      aeval_colourPoint_map_lowerVar]
    congr 2
    split_ifs with h
    · simp only [Option.elim_some]
      omega
    · simp only [Option.elim_none]
      omega
  let delta : Finset (Fin (a + b)) → P := fun r₀ =>
    ∏ y ∈ (leftPigments a b)ᶜ \ r₀, lin (x y)
  have hdelta : ∀ r₀, IsCrossingColouring t r₀ C → F' (delta r₀) = 0 := fun r₀ hr₀ => by
    set Y := (leftPigments a b)ᶜ \ r₀
    have hY : Y.card = b - t.1 := by
      rw [Finset.card_sdiff_of_subset fun i hi => Finset.mem_compl.2 fun hA =>
        Finset.disjoint_left.1 hr₀.disjoint hA hi, card_compl_leftPigments, hr₀.card_lower]
    let e : Fin (b - t.1) → Fin (a + b) := Y.orderEmbOfFin hY
    have hd : delta r₀ = ∏ y, lin (x (e y)) := by
      change ∏ y ∈ Y, _ = _
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ Y hY, Finset.prod_map]
      rfl
    rw [hd, Fintype.prod_sum, map_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, C_mul', map_smul, hmap,
      hlow r₀ hr₀ _ fun y i hi => ?_, smul_zero]
    split_ifs at hi with h'
    cases hi
    have := (h y).isLt
    dsimp only
    omega
  refine LinearMap.ext fun f => ?_
  let R := Finset.univ.filter fun r : Finset (Fin (a + b)) => IsCrossingColouring t r C
  let val : Finset (Fin (a + b)) → P → K := fun r g =>
    aeval ((crossingWeb a b t).colourPoint x (crossingColour r C)) g
  let g := MvPolynomial.map (algebraMap k K) f -
    ∑ r₀ ∈ R, (val r₀ (MvPolynomial.map (algebraMap k K) f) / val r₀ (delta r₀)) • delta r₀
  have hg : F' g = F f := by
    rw [map_sub, hmap, map_sum, Finset.sum_eq_zero fun r₀ hr₀ => by
      rw [map_smul, hdelta r₀ (Finset.mem_filter.1 hr₀).2, smul_zero], sub_zero]
  rw [← hg, LinearMap.zero_apply]
  refine hzero g fun r hr => ?_
  have hval : ∀ r₀, val r (delta r₀) =
      ∏ y ∈ (leftPigments a b)ᶜ \ r₀, ∏ z ∈ r \ J, (x y - x z) := fun r₀ => by
    simp only [val, delta, map_prod]
    exact Finset.prod_congr rfl fun y _ => hlin _ r hr
  rw [map_sub, map_sum, Finset.sum_eq_single r]
  · rw [map_smul, smul_eq_mul, div_mul_cancel₀, sub_self]
    change val r (delta r) ≠ 0
    rw [hval]
    refine Finset.prod_ne_zero_iff.2 fun y hy => Finset.prod_ne_zero_iff.2 fun z hz => ?_
    exact sub_ne_zero.2 fun e =>
      (Finset.mem_sdiff.1 hy).2 ((hx e).symm ▸ (Finset.mem_sdiff.1 hz).1)
  · intro r₀ hr₀ hne
    obtain ⟨z, hz, hz₀⟩ : ∃ z, z ∈ r ∧ z ∉ r₀ := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_of_subset_of_card_le hall
        (by rw [(Finset.mem_filter.1 hr₀).2.card_lower, hr.card_lower])).symm
    rw [map_smul, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    change val r (delta r₀) = 0
    rw [hval]
    refine Finset.prod_eq_zero (i := z) (Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 fun hA =>
      Finset.disjoint_left.1 hr.disjoint hA hz, hz₀⟩)
      (Finset.prod_eq_zero (i := z) (Finset.mem_sdiff.2 ⟨hz, fun hzJ => ?_⟩) (sub_self _))
    exact hz₀ ((hJr r₀ (Finset.mem_filter.1 hr₀).2).1 hzJ)
  · intro hnot
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩) hnot

end FoamCat

end
