import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Classes
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Divided
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Exponents
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Form
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Gram

/-!
# The canonical basis and the traces of the rotation

An indecomposable piece of the unfolded datum that the rotation fixes has an isomorphism of finite
order onto its image, which is unique up to a sign. With suitable signs the traces of these twisted
pieces on the words of fibres are the pairings of the elements of the canonical basis with the
words: both families are almost orthonormal, and the monomials in divided powers are unitriangular
for both.

* `FurtherTheorems.CanonicalBasis.WeightBasis`: the elements of the canonical basis of a weight.
* `FurtherTheorems.CanonicalBasis.exists_equiv_twistedPiece`: they are the fixed pieces.
-/

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB QuantumGroup.PositivityRoute

/-- The coefficients of a Laurent polynomial times a series. -/
theorem coeff_ofFinsupp_mul (t : ℤ →₀ ℝ) (g : LaurentSeries ℝ) (n : ℤ) :
    (HahnSeries.ofFinsupp t * g).coeff n = t.sum fun m r => r * g.coeff (n - m) := by
  induction t using Finsupp.induction_linear with
  | zero => rw [map_zero, zero_mul, Finsupp.sum_zero_index, HahnSeries.coeff_zero]
  | add t t' h h' =>
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), ← h, ← h',
      ← HahnSeries.coeff_add, ← add_mul]
    rfl
  | single m r =>
    rw [Finsupp.sum_single_index (zero_mul _), ← HahnSeries.coeff_single_mul]
    congr 2

/-- The series of a power of `q`. -/
theorem realSeries_X_zpow (n : ℤ) : realSeries (RatFunc.X ^ n) = HahnSeries.single n 1 := by
  ext k
  rw [coeff_realSeries, algebraMap_X_zpow, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

/-- The coefficients of a sum of powers of `q` times a series. -/
theorem coeff_realSeries_sum_mul {ι : Type*} (F : Finset ι) (f : ι → ℤ) (g : LaurentSeries ℝ)
    (n : ℤ) : (realSeries (∑ k ∈ F, RatFunc.X ^ f k) * g).coeff n = ∑ k ∈ F, g.coeff (n - f k) := by
  rw [map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [realSeries_X_zpow, HahnSeries.coeff_single_mul, one_mul]

/-- A sum of powers of `q` that is `1` has one term. -/
theorem exists_eq_of_sum_eq_one {ι : Type*} {F : Finset ι} {f : ι → ℤ}
    (h : ∑ k ∈ F, (RatFunc.X : RatFunc ℚ) ^ f k = 1) :
    ∃ k ∈ F, f k = 0 ∧ ∀ k' ∈ F, k' = k := by
  have hc : ∀ n, ((F.filter fun k => n = f k).card : ℝ) = if n = 0 then 1 else 0 := fun n => by
    have h1 := congrArg (fun x => (realSeries x).coeff n) h
    simp only [map_sum, realSeries_X_zpow, HahnSeries.coeff_sum, HahnSeries.coeff_single, map_one,
      HahnSeries.coeff_one] at h1
    rw [← Finset.sum_boole]
    convert h1
  have h0 : ∀ k ∈ F, f k = 0 := fun k hk => by
    by_contra hne
    have h1 := hc (f k)
    rw [if_neg hne, Nat.cast_eq_zero, Finset.card_eq_zero] at h1
    exact Finset.notMem_empty k (h1 ▸ Finset.mem_filter.2 ⟨hk, rfl⟩)
  have h1 := hc 0
  rw [if_pos rfl, Nat.cast_eq_one, Finset.filter_true_of_mem fun k hk => (h0 k hk).symm,
    Finset.card_eq_one] at h1
  obtain ⟨k, rfl⟩ := h1
  exact ⟨k, Finset.mem_singleton_self k, h0 k (Finset.mem_singleton_self k), fun k' hk' =>
    Finset.mem_singleton.1 hk'⟩

open Classical in
/-- The canonical basis is orthonormal modulo `q`. -/
theorem coeff_form_canonicalBasis {I : Type*} {C : CartanDatum I} (b c : canonicalBasis C) :
    (∀ n < 0, (realSeries (form C b c)).coeff n = 0) ∧
      (realSeries (form C b c)).coeff 0 = if b = c then 1 else 0 := by
  obtain ⟨p, hp⟩ := (isCanonicalBasisUpToSign_canonicalBasis C).2.2.2 b b.2 c c.2
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [coeff_realSeries, hp, HahnSeries.coeff_add, PowerSeries.coeff_coe, if_pos hn, add_zero]
    split_ifs
    · rw [HahnSeries.coeff_one, if_neg hn.ne, Rat.cast_zero]
    · rw [HahnSeries.coeff_zero, Rat.cast_zero]
  · rw [coeff_realSeries, hp, HahnSeries.coeff_add, coeff_zero_ofPowerSeries_X_mul, add_zero]
    simp only [Subtype.ext_iff]
    split_ifs <;> simp

variable {I : Type} [LinearOrder I] [Fintype I] (C : CartanDatum I) {ν : I → ℕ}

/-- **The traces between words of fibres** are the coefficients of Lusztig's form on the words
below. -/
theorem trace_fibrePiece (w w' : Word ν) (N : ℤ) :
    (fibrePiece C w).twistTrace (fibrePiece C w') N = (realSeries (form C
      (mk C (LusztigFree.word w.1)) (mk C (LusztigFree.word w'.1)))).coeff N := by
  rw [coeff_realSeries, form_mk, ← trace_rotateHoms_eq_coeff]
  have hN : N + 0 - 0 = N := by ring
  have key : ∀ {V W : Submodule ℝ (Module.End ℝ (Pol (foldWeight C ν)))}, V = W →
      ∀ (f : V →ₗ[ℝ] V) (g : W →ₗ[ℝ] W), (∀ x hx hx', (f ⟨x, hx⟩).1 = (g ⟨x, hx'⟩).1) →
        LinearMap.trace ℝ V f = LinearMap.trace ℝ W g := by
    rintro V _ rfl f g h
    exact congrArg _ (LinearMap.ext fun x => Subtype.ext (h x.1 x.2 x.2))
  refine key ?_ _ _ fun _ _ _ => (mul_one _).trans (one_mul _)
  exact Submodule.ext fun f => ⟨fun hf => hN ▸ hf.1, fun hf => ⟨hN.symm ▸ hf, one_mul f, mul_one f⟩⟩

variable {J : Type} {P : J → Piece (foldHoms C ν)} {b : J → canonicalBasis (unfold C)}
  (hb : open Classical in ∀ (u : Word (foldWeight C ν)) (d : Decomposition
      (fun j => (P j).toSummand)
        ((operatorLaws (unfold C) (pairing_unfold_self C)).wordPiece u).toSummand) (j : J),
        (basis (unfold C)).coord (b j) (mk (unfold C) (LusztigFree.word u.1)) =
          ∑ k with d.index k = j, (RatFunc.X : RatFunc ℚ) ^ d.shift k)

open Classical in
include hb in
/-- The terms of a divided word of fibres are counted by the coefficients of the monomial in divided
powers. -/
theorem coord_monomial_eq_sum {l : List I} {s : List ℕ} {w : Word ν} (hw : w.1 = powerWord l s)
    {R : Piece (foldHoms C ν)}
    (d : Decomposition (fun _ : Unit => R.toSummand) (fibrePiece C w).toSummand)
    (hd : ∑ k, (RatFunc.X : RatFunc ℚ) ^ d.shift k = ((l.zip s).map fun p =>
      qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) p.2 ^ C.d p.1).prod)
    (e : Decomposition (fun j => (P j).toSummand) R.toSummand) (j : J) :
    (basis (unfold C)).coord (b j) (monomial (unfold C) (fibre C) l s) =
      ∑ k with e.index k = j, (RatFunc.X : RatFunc ℚ) ^ e.shift k := by
  have h1 := hb (foldWord C w) (d.bind fun _ => e) j
  have h2 : (foldWord C w).1 = foldList C (powerWord l s) := congrArg (foldList C) hw
  rw [h2, mk_word_foldList_powerWord, map_smul, smul_eq_mul] at h1
  refine mul_left_cancel₀ (prod_qFactorial_pow_ne_zero C _) (h1.trans ?_)
  rw [← hd, Finset.sum_mul, Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [mul_comm, ← zpow_add₀ RatFunc.X_ne_zero]

variable [Fintype J] (hP : IsBasicFamily fun j => (P j).toSummand)
  (hscalar : ∀ j, ∀ f ∈ (P j).homs (P j) 0, ∃ z : ℝ, f = z • (P j).idem)
  (hdec : ∀ Q : Piece (foldHoms C ν),
    Nonempty (Decomposition (fun j => (P j).toSummand) Q.toSummand))
  (hw : ∀ j, (b j : LusztigAlgebraB (unfold C)) ∈
    weightSpace (unfold C) (Finsupp.equivFunOnFinite.symm (foldWeight C ν)))

open Classical in
include hb hP hscalar hdec hw in
/-- **The traces for words of fibres.** -/
theorem exists_monomialTrace :
    ∃ R : {j // (wordTwist C ν).Fixes (P j)} → TwistedPiece (wordTwist C ν),
      (∀ j, (R j).toPiece = P j) ∧
      (∀ i j, (∀ N < 0, (R i).twistTrace (R j) N = 0) ∧
        (R i).twistTrace (R j) 0 = if i = j then 1 else 0) ∧
      ∀ (l : List I) (s : List ℕ) (w : Word ν), w.1 = powerWord l s →
        ∃ t : {j // (wordTwist C ν).Fixes (P j)} → ℤ →₀ ℝ,
          (∀ j : {j // (wordTwist C ν).Fixes (P j)},
            ((basis (unfold C)).coord (b j) (monomial (unfold C) (fibre C) l s) = 0 → t j = 0) ∧
            ((basis (unfold C)).coord (b j) (monomial (unfold C) (fibre C) l s) = 1 →
              t j = Finsupp.single 0 1 ∨ t j = Finsupp.single 0 (-1))) ∧
          ∀ (S : TwistedPiece (wordTwist C ν))
            (g : {j // (wordTwist C ν).Fixes (P j)} → LaurentSeries ℝ) (n : ℤ),
            ((∀ j n, (g j).coeff n = S.twistTrace (R j) n) → S.twistTrace (fibrePiece C w) n =
              (realSeries ((l.zip s).map fun p => qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ)
                RatFunc.X_ne_zero ^ C.d p.1) p.2).prod *
                  ∑ j, HahnSeries.ofFinsupp (t j) * g j).coeff n) ∧
            ((∀ j n, (g j).coeff n = (R j).twistTrace S n) → (fibrePiece C w).twistTrace S n =
              (realSeries ((l.zip s).map fun p => qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ)
                RatFunc.X_ne_zero ^ C.d p.1) p.2).prod *
                  ∑ j, HahnSeries.ofFinsupp ((t j).mapDomain Neg.neg) * g j).coeff n) := by
  obtain ⟨R, hR, hRR, htr⟩ := exists_twistedPiece (wordTwist C ν) hP hscalar
    (exists_iso_piece C hP hdec hw hb)
  refine ⟨R, hR, hRR, fun l s w hws => ?_⟩
  obtain ⟨Q, d, F, hd, hF, hQ⟩ := exists_dividedPiece C hws
  obtain ⟨e⟩ := hdec Q.toPiece
  obtain ⟨t, h0, h1, ht⟩ := htr Q e
  have hc := fun j => coord_monomial_eq_sum C hb hws d hd e j
  refine ⟨t, fun j => ⟨fun hj => h0 j fun k hk => ?_, fun hj => ?_⟩, fun S g n => ⟨fun hg => ?_,
    fun hg => ?_⟩⟩
  · rw [hc] at hj
    exact sum_X_zpow_ne_zero _ ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩ _ hj
  · rw [hc] at hj
    obtain ⟨k, hk, hk0, huniq⟩ := exists_eq_of_sum_eq_one hj
    exact h1 j k (Finset.mem_filter.1 hk).2 hk0 fun k' hk' =>
      huniq k' (Finset.mem_filter.2 ⟨Finset.mem_univ k', hk'⟩)
  · rw [← hF, coeff_realSeries_sum_mul, (hQ S n).1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(ht S _).1, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeff_ofFinsupp_mul, hg]
  · have hbar : ∀ x : RatFunc ℚ, ratFuncBar x = x →
        x = ∑ k ∈ F, (RatFunc.X : RatFunc ℚ) ^ d.shift k →
          x = ∑ k ∈ F, (RatFunc.X : RatFunc ℚ) ^ (-d.shift k) := fun x hx hx' => by
      rw [← hx, hx', map_sum]
      exact Finset.sum_congr rfl fun k _ => ratFuncBar_X_zpow _
    rw [hbar _ ?_ hF.symm, coeff_realSeries_sum_mul, (hQ S n).2]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [(ht S _).2, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_ofFinsupp_mul, Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
        (fun _ _ _ => add_mul _ _ _)]
      simp only [hg, sub_neg_eq_add]
    · rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun p _ => ratFuncBar_qFactorial _ _)

/-- The elements of the canonical basis of a weight. -/
abbrev WeightBasis {I : Type*} [Finite I] (C : CartanDatum I) (ν : I → ℕ) : Type _ :=
  {b : canonicalBasis C // (b : LusztigAlgebraB C) ∈
    weightSpace C (Finsupp.equivFunOnFinite.symm ν)}

open Classical in
include hb hP hscalar hdec hw in
/-- **The canonical basis consists of the traces of the fixed pieces.** -/
theorem exists_equiv_twistedPiece (hbinj : Function.Injective b) :
    ∃ e : WeightBasis C ν ≃ {j // (wordTwist C ν).Fixes (P j)},
      ∀ b, ∃ R : TwistedPiece (wordTwist C ν), R.toPiece = P (e b) ∧
        ∀ (w : Word ν) (n : ℤ), R.twistTrace (fibrePiece C w) n = (realSeries
          (form C (b.1 : LusztigAlgebraB C) (mk C (LusztigFree.word w.1)))).coeff n := by
  obtain ⟨R, hR, hRR, hmon⟩ := exists_monomialTrace C hb hP hscalar hdec hw
  set μ : I →₀ ℕ := Finsupp.equivFunOnFinite.symm ν with hμ
  set μ' : FoldVertex C →₀ ℕ := Finsupp.equivFunOnFinite.symm (foldWeight C ν) with hμ'
  set m := max μ.degree μ'.degree with hm
  set l := rounds I m with hl
  obtain ⟨str, hstr, hinj⟩ := exists_string C (w := fun i : I => [i]) (ρ := 1) (by simp) (by simp)
    (by simp) (by simp) (by simp) m
  obtain ⟨str', hstr', hinj'⟩ := exists_string (unfold C) (w := fibre C) (ρ := rotation C)
    (fun i h => (C.d_pos i).ne' (by simpa [fibre] using h)) (pairwise_fibre C)
    (map_rotation_fibre_perm C) (fun _ _ hx _ hy => exists_rotation_pow_eq C hx hy)
    (fun x => ⟨x.vertex, List.mem_ofFn.2 ⟨x.2, rfl⟩⟩) m
  have hA : ∀ b : {b : canonicalBasis C // (b : LusztigAlgebraB C) ∈ weightSpace C μ}, _ :=
    fun b => hstr b.1 (fun u => by simp) μ (le_max_left _ _) b.2
  have hB : ∀ j : {j // (wordTwist C ν).Fixes (P j)}, _ :=
    fun j => hstr' (b j) (isFixed_of_fixes C hP hdec hw hb j.2) μ' (le_max_right _ _) (hw j)
  let a : {b : canonicalBasis C // (b : LusztigAlgebraB C) ∈ weightSpace C μ} → Exponents l ν :=
    fun b => ⟨str b.1, (hA b).1, count_eq_of_coord_word_ne_zero b.2 (by
      rw [mk_word_powerWord, map_smul, (hA b).2.1, smul_eq_mul, mul_one]
      exact prod_qFactorial_ne_zero C _)⟩
  let a' : {j // (wordTwist C ν).Fixes (P j)} → Exponents l ν :=
    fun j => ⟨str' (b j), (hB j).1, fun i => by
      have h := count_eq_of_coord_word_ne_zero (hw j) (w := foldList C (powerWord l (str' (b j))))
        (by
          rw [mk_word_foldList_powerWord, map_smul, (hB j).2.1, smul_eq_mul, mul_one]
          exact prod_qFactorial_pow_ne_zero C _) ⟨i, ⟨0, C.d_pos i⟩⟩
      rwa [count_foldList] at h⟩
  have ha : Function.Injective a := fun b b' h => Subtype.ext (hinj _ _ (fun u => by simp)
    (fun u => by simp) μ (le_max_left _ _) b.2 b'.2 (congrArg Subtype.val h))
  have ha' : Function.Injective a' := fun j j' h => Subtype.ext (hbinj (hinj' _ _
    (isFixed_of_fixes C hP hdec hw hb j.2) (isFixed_of_fixes C hP hdec hw hb j'.2) μ'
      (le_max_right _ _) (hw j) (hw j') (congrArg Subtype.val h)))
  have := Finite.of_injective a ha
  have := Fintype.ofFinite {b : canonicalBasis C // (b : LusztigAlgebraB C) ∈ weightSpace C μ}
  let u : Exponents l ν → Word ν := fun s => ⟨powerWord l s.1, s.2.2⟩
  choose t ht ht' using fun s => hmon l s.1 (u s) rfl
  have hε : ∀ j, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ t (a' j) j = Finsupp.single 0 ε := fun j =>
    ((ht (a' j) j).2 (hB j).2.1).elim (fun h => ⟨1, Or.inl rfl, h⟩) fun h => ⟨-1, Or.inr rfl, h⟩
  choose ε hε hε' using hε
  have hεε : ∀ j, ε j * ε j = 1 := fun j => by rcases hε j with h | h <;> norm_num [h]
  have hεC : ∀ j, (HahnSeries.C (ε j) : LaurentSeries ℝ) * HahnSeries.C (ε j) = 1 := fun j => by
    rw [← map_mul, hεε, map_one]
  let N : {j // (wordTwist C ν).Fixes (P j)} → {j // (wordTwist C ν).Fixes (P j)} →
    LaurentSeries ℝ := fun j j' => HahnSeries.ofSuppBddBelow (fun n => (R j).twistTrace (R j') n)
      ⟨0, fun n hn => not_lt.1 fun h => hn ((hRR j j').1 n h)⟩
  let φ : Exponents l ν → LaurentSeries ℝ := fun s => realSeries ((l.zip s.1).map fun p =>
    qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d p.1) p.2).prod
  have hφ : ∀ s, φ s ≠ 0 := fun s h => prod_qFactorial_ne_zero C _
    (realSeries.injective (h.trans (map_zero _).symm))
  let c : Exponents l ν → {b : canonicalBasis C // (b : LusztigAlgebraB C) ∈ weightSpace C μ} →
    LaurentSeries ℝ := fun s b =>
      realSeries ((basis C).coord b.1 (monomial C (fun i => [i]) l s.1))
  have key : ∀ (x : LusztigAlgebraB C) (s : Exponents l ν),
      realSeries (form C x (mk C (LusztigFree.word (u s).1))) =
        φ s * ∑ b, c s b * realSeries (form C x b.1) := fun x s => by
    have h1 : mk C (LusztigFree.word (u s).1) ∈ weightSpace C μ := by
      have h2 := mk_word_mem_weightSpace C (u s).1
      rwa [weight_eq_count, funext (u s).2] at h2
    rw [mk_word_powerWord] at h1 ⊢
    rw [eq_sum_coord ((Submodule.smul_mem_iff _ (prod_qFactorial_ne_zero C _)).1 h1), map_smul,
      map_sum, smul_eq_mul, map_mul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_smul, smul_eq_mul, map_mul]
  obtain ⟨e, he, het, heN⟩ := exists_equiv_of_gram ha ha' (c := c)
    (t := fun s j => HahnSeries.C (ε j) * HahnSeries.ofFinsupp (t s j))
    (t' := fun s j => HahnSeries.C (ε j) * HahnSeries.ofFinsupp ((t s j).mapDomain Neg.neg))
    (M := fun b b' => realSeries (form C b.1 b'.1))
    (N := fun j j' => HahnSeries.C (ε j) * HahnSeries.C (ε j') * N j j')
    (fun s b h => (hA b).2.2 s.1 s.2.1 fun h0 => h ((congrArg realSeries h0).trans (map_zero _)))
    (fun s j h => (hB j).2.2 s.1 s.2.1 fun h0 => h (by rw [(ht s j).1 h0, map_zero, mul_zero]))
    (fun b => (congrArg realSeries (hA b).2.1).trans (map_one _))
    (fun j => (congrArg (HahnSeries.C (ε j) * HahnSeries.ofFinsupp ·) (hε' j)).trans (hεC j))
    (fun s b n => coeff_coord_monomial _ _ _ _ _) (fun s j n => by
      rw [HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        HahnSeries.coeff_smul, HahnSeries.coeff_ofFinsupp, HahnSeries.coeff_ofFinsupp]
      conv_lhs => rw [← neg_neg n]
      rw [Finsupp.mapDomain_apply neg_injective])
    (fun b b' => by
      simpa only [Subtype.ext_iff] using coeff_form_canonicalBasis b.1 b'.1)
    (fun j j' => by
      have h1 : ∀ n, (HahnSeries.C (ε j) * HahnSeries.C (ε j') * N j j').coeff n =
          ε j * ε j' * (R j).twistTrace (R j') n := fun n => by
        rw [← map_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
        rfl
      refine ⟨fun n hn => by rw [h1, (hRR j j').1 n hn, mul_zero], ?_⟩
      rw [h1, (hRR j j').2]
      split_ifs with h2
      · rw [← h2, hεε, mul_one]
      · rw [mul_zero])
    (fun s s' => by
      refine mul_left_cancel₀ (mul_ne_zero (hφ s) (hφ s')) ?_
      have h1 := key (mk C (LusztigFree.word (u s).1)) s'
      have h2 : realSeries (form C (mk C (LusztigFree.word (u s).1))
          (mk C (LusztigFree.word (u s').1))) = φ s' * ∑ j', HahnSeries.ofFinsupp (t s' j') *
            (φ s * ∑ j, HahnSeries.ofFinsupp ((t s j).mapDomain Neg.neg) * N j j') :=
        HahnSeries.ext (funext fun n => (trace_fibrePiece C (u s) (u s') n).symm.trans
          ((ht' s' (fibrePiece C (u s)) _ n).1 fun j' n =>
            ((ht' s (R j') (fun j => N j j') n).2 fun j n => rfl).symm))
      have h3 := fun b' : {b : canonicalBasis C // (b : LusztigAlgebraB C) ∈ weightSpace C μ} =>
        (congrArg realSeries (form_symm C (mk C (LusztigFree.word (u s).1)) b'.1)).trans
          (key b'.1 s)
      simp only [h3] at h1
      refine Eq.trans ?_ ((h1.symm.trans h2).trans ?_)
      · rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
        rw [form_symm C b'.1.1]
        ring
      · rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => ?_
        linear_combination (-(φ s * φ s' * HahnSeries.ofFinsupp ((t s j).mapDomain Neg.neg) *
          N j j' * HahnSeries.ofFinsupp (t s' j'))) *
            (HahnSeries.C (ε j') * HahnSeries.C (ε j') * hεC j + hεC j'))
  refine ⟨e, fun b => ?_⟩
  have hfin : ∀ (w : Word ν) (n : ℤ), (R (e b)).twistTrace (fibrePiece C w) n = ε (e b) *
      (realSeries (form C (b.1 : LusztigAlgebraB C) (mk C (LusztigFree.word w.1)))).coeff n := by
    intro w n
    have hlen : w.1.length = μ.degree := by
      rw [length_word, Finsupp.degree_eq_sum]
      rfl
    obtain ⟨s, rfl⟩ : ∃ s, u s = w := by
      obtain ⟨s, hs, hsw⟩ := exists_powerWord_rounds_eq (hlen.le.trans (le_max_left _ μ'.degree))
      exact ⟨⟨s, hs, fun i => (congrArg (List.count i) hsw).trans (w.2 i)⟩, Subtype.ext hsw⟩
    have h1 : φ s * ∑ b', c s b' * realSeries (form C (b.1 : LusztigAlgebraB C) b'.1) =
        HahnSeries.C (ε (e b)) * (φ s * ∑ j, HahnSeries.ofFinsupp (t s j) * N (e b) j) := by
      rw [mul_left_comm, ← e.sum_comp]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [← het, ← heN]
      linear_combination HahnSeries.ofFinsupp (t s (e b')) * HahnSeries.C (ε (e b)) *
        N (e b) (e b') * hεC (e b')
    rw [key, h1, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, ← mul_assoc, hεε,
      one_mul]
    exact (ht' _ (R (e b)) (N (e b)) n).1 fun j n => rfl
  rcases hε (e b) with h | h
  · exact ⟨R (e b), hR _, fun w n => by rw [hfin, h, one_mul]⟩
  · exact ⟨(R (e b)).neg, hR _, fun w n => by
      rw [TwistedPiece.twistTrace_neg, hfin, h, neg_one_mul, neg_neg]⟩

end FurtherTheorems.CanonicalBasis
