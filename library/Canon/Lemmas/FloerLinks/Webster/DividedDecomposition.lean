import Canon.KLR.StendhalDividedIdempotent
import Canon.Lemmas.KLR.DividedPowerFactorial
import Canon.Lemmas.KLR.StendhalDividedIdempotent
import Canon.Lemmas.KLR.StendhalJuxtapositionGrading
import Canon.Lemmas.KLR.JuxtHom
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# The idempotent of the letters splits into copies of the divided powers

In an algebra with degrees an idempotent `E` is split into shifted copies of an element `x` by
families `a j`, `b j` of opposite degrees with `b j * a l = δ_jl x` and `∑ a j * b j = E`. The
nilHecke rings give such a splitting of the idempotent of the letters of a divided-power
sequence, with the product of quantum factorials as the generating function of the degrees, and
juxtaposition and reflection carry it to the algebras with red strands.

## Main definitions

* `FloerLinks.Webster.HasSplitting`
* `FloerLinks.Webster.letters`, `FloerLinks.Webster.dividedFactor`

## Main results

* `FloerLinks.Webster.hasSplitting_dividedSeqIdem`
* `FloerLinks.Webster.exists_triple_hasSplitting`: the same between two red strands.
-/

universe u v

open scoped TensorProduct LaurentPolynomial

namespace FloerLinks.Webster

open KLR KLRAlgebra LaurentPolynomial

section Abstract

variable {A : Type*} [Ring A]

/-- `E` splits into copies of `x` whose shifts have the generating function `P`. -/
def HasSplitting (G : ℤ → Set A) (E x : A) (P : ℤ[T;T⁻¹]) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (a b : ι → A) (δ : ι → ℤ),
    (∀ j, a j ∈ G (δ j) ∧ b j ∈ G (-δ j) ∧ a j * x = a j ∧ x * b j = b j) ∧
      (∀ j l, b j * a l = if j = l then x else 0) ∧ ∑ j, a j * b j = E ∧
        ∑ j, T (δ j) = P

variable {G : ℤ → Set A} {E x : A} {P : ℤ[T;T⁻¹]}

/-- An idempotent of degree `0` splits into one copy of itself. -/
theorem hasSplitting_self (h : x * x = x) (h0 : x ∈ G 0) : HasSplitting G x x 1 := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => x, fun _ => x, fun _ => 0, fun _ =>
    ⟨h0, by simpa using h0, h, h⟩, fun j l => ?_, ?_, ?_⟩
  · rw [if_pos (Subsingleton.elim j l)]; exact h
  · simp [h]
  · simp

/-- An additive map that respects products and degrees carries splittings to splittings. -/
theorem HasSplitting.map {B : Type*} [Ring B] {H : ℤ → Set B} (f : A →+ B)
    (hmul : ∀ y z, f (y * z) = f y * f z) (hdeg : ∀ d y, y ∈ G d → f y ∈ H d)
    (h : HasSplitting G E x P) : HasSplitting H (f E) (f x) P := by
  obtain ⟨ι, i1, i2, a, b, δ, h1, h2, h3, h4⟩ := h
  refine ⟨ι, i1, i2, fun j => f (a j), fun j => f (b j), δ, fun j => ?_, fun j l => ?_, ?_, h4⟩
  · obtain ⟨ha, hb, hax, hxb⟩ := h1 j
    exact ⟨hdeg _ _ ha, hdeg _ _ hb, by rw [← hmul, hax], by rw [← hmul, hxb]⟩
  · rw [← hmul, h2]
    split_ifs <;> simp
  · simp_rw [← hmul, ← map_sum, h3]

/-- An additive map that reverses products and respects degrees reverses the shifts. -/
theorem HasSplitting.map_anti {B : Type*} [Ring B] {H : ℤ → Set B} (f : A →+ B)
    (hmul : ∀ y z, f (y * z) = f z * f y) (hdeg : ∀ d y, y ∈ G d → f y ∈ H d)
    (h : HasSplitting G E x P) : HasSplitting H (f E) (f x) (invert P) := by
  obtain ⟨ι, i1, i2, a, b, δ, h1, h2, h3, h4⟩ := h
  refine ⟨ι, i1, i2, fun j => f (b j), fun j => f (a j), fun j => -δ j, fun j => ?_,
    fun j l => ?_, ?_, ?_⟩
  · obtain ⟨ha, hb, hax, hxb⟩ := h1 j
    refine ⟨hdeg _ _ hb, ?_, by rw [← hmul, hxb], by rw [← hmul, hax]⟩
    rw [neg_neg]
    exact hdeg _ _ ha
  · rw [← hmul, h2]
    by_cases hjl : j = l
    · rw [if_pos hjl, if_pos hjl.symm]
    · rw [if_neg hjl, if_neg (Ne.symm hjl), map_zero]
  · simp_rw [← hmul, ← map_sum, h3]
  · rw [← h4, map_sum]
    exact Finset.sum_congr rfl fun j _ => (invert_T _).symm

/-- A biadditive map that respects products and degrees multiplies the generating functions. -/
theorem HasSplitting.map₂ {A' B : Type*} [Ring A'] [Ring B] {G' : ℤ → Set A'} {H : ℤ → Set B}
    {E' x' : A'} {P' : ℤ[T;T⁻¹]} (f : A →+ A' →+ B)
    (hmul : ∀ y y' z z', f (y * y') (z * z') = f y z * f y' z')
    (hdeg : ∀ d d' y z, y ∈ G d → z ∈ G' d' → f y z ∈ H (d + d'))
    (h : HasSplitting G E x P) (h' : HasSplitting G' E' x' P') :
    HasSplitting H (f E E') (f x x') (P * P') := by
  obtain ⟨ι, i1, i2, a, b, δ, h1, h2, h3, h4⟩ := h
  obtain ⟨ι', i1', i2', a', b', δ', h1', h2', h3', h4'⟩ := h'
  refine ⟨ι × ι', inferInstance, inferInstance, fun p => f (a p.1) (a' p.2),
    fun p => f (b p.1) (b' p.2), fun p => δ p.1 + δ' p.2, fun p => ?_, fun p p' => ?_, ?_, ?_⟩
  · obtain ⟨ha, hb, hax, hxb⟩ := h1 p.1
    obtain ⟨ha', hb', hax', hxb'⟩ := h1' p.2
    refine ⟨hdeg _ _ _ _ ha ha', ?_, by rw [← hmul, hax, hax'], by rw [← hmul, hxb, hxb']⟩
    rw [neg_add]
    exact hdeg _ _ _ _ hb hb'
  · rw [← hmul, h2, h2']
    by_cases hj : p.1 = p'.1
    · by_cases hl : p.2 = p'.2
      · rw [if_pos hj, if_pos hl, if_pos (Prod.ext hj hl)]
      · rw [if_neg hl, map_zero, if_neg fun e => hl (congrArg Prod.snd e)]
    · rw [if_neg hj, map_zero, AddMonoidHom.zero_apply,
        if_neg fun e => hj (congrArg Prod.fst e)]
  · rw [Fintype.sum_prod_type, ← h3, map_sum, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h3', map_sum]
    exact Finset.sum_congr rfl fun l _ => (hmul _ _ _ _).symm
  · rw [← h4, ← h4', Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => LaurentPolynomial.T_add _ _

/-- Equal elements and equal generating functions give the same splittings. -/
theorem HasSplitting.congr {E' x' : A} {P' : ℤ[T;T⁻¹]} (h : HasSplitting G E x P) (hE : E = E')
    (hx : x = x') (hP : P = P') : HasSplitting G E' x' P' :=
  hE ▸ hx ▸ hP ▸ h

end Abstract

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The letters of a divided-power sequence, each repeated as often as its exponent says. -/
def letters (w : List (I × ℕ)) : List I :=
  w.flatMap fun p => List.replicate p.2 p.1

/-- The letters of a sequence of exponents `1` are its entries. -/
theorem letters_of_forall_eq_one : ∀ w : List (I × ℕ), (∀ p ∈ w, p.2 = 1) →
    letters w = w.map Prod.fst
  | [], _ => rfl
  | p :: w, h => by
    show List.replicate p.2 p.1 ++ letters w = _
    rw [letters_of_forall_eq_one w fun q hq => h q (List.mem_cons_of_mem p hq),
      h p List.mem_cons_self]
    rfl

/-- The product over the entries `i^(a)` of the `1 + q_i + ⋯ + q_i ^ j`, `j < a`, where
`q_i = T ^ (i · i)`. -/
noncomputable def dividedFactor (w : List (I × ℕ)) : ℤ[T;T⁻¹] :=
  (w.map fun p => ∏ j ∈ Finset.range p.2, ∑ s ∈ Finset.range (j + 1),
    (T (c p.1 p.1) : ℤ[T;T⁻¹]) ^ s).prod

/-- The identity of a nilHecke ring splits into copies of the reflected idempotent of the
divided power. -/
theorem hasSplitting_psi_nilIdem (i : I) (a : ℕ) :
    HasSplitting (fun d => (grading c Q (a • ({i} : Multiset I)) d : Set _)) 1
      (psi Q _ (nilIdem Q i a)) (dividedFactor c [(i, a)]) := by
  have h : ∀ x ∈ a • ({i} : Multiset I), x = i := fun x hx =>
    Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 hx).2
  have h' : ∀ x ∈ a • ({i} : Multiset I), ∀ y ∈ a • ({i} : Multiset I), x = y :=
    fun x hx y hy => (h x hx).trans (h y hy).symm
  have hcard : Multiset.card (a • ({i} : Multiset I)) = a := by simp
  have hx : psi Q _ (nilIdem Q i a) = longCross Q _ * stairDots Q (a • ({i} : Multiset I)) :=
    psi_stairDots_mul_longCross Q h'
  rw [hx]
  have hN := isNilHecke Q h'
  have hX : ∀ b, b < Multiset.card (a • ({i} : Multiset I)) →
      dotAt Q (a • ({i} : Multiset I)) b ∈
        (fun d : ℤ => (grading c Q _ d).toAddSubgroup) (c i i) := fun b hb => by
    rw [dotAt_of_lt Q hb]
    exact dotSum_mem_grading_of_forall_eq Q c h _
  obtain ⟨ι, hι, hd, u, v, e, ho, hs, hu, hv, hgf⟩ :=
    hN.exists_dual_bases (fun d : ℤ => (grading c Q _ d).toAddSubgroup) (c i i)
      (one_mem_grading c Q _) (fun _ _ _ _ hy hz => mul_mem_grading c Q _ hy hz) hX
      (n := Multiset.card (a • ({i} : Multiset I))) le_rfl
  rw [← longCross_eq] at ho hs
  set L := longCross Q (a • ({i} : Multiset I))
  set S := stairDots Q (a • ({i} : Multiset I))
  have hu' : ∀ j, u j ∈ grading c Q _ (e j * c i i) := hu
  have hv' : ∀ j, v j ∈ grading c Q _
      ((((Multiset.card (a • ({i} : Multiset I))).choose 2 : ℕ) - (e j : ℤ)) * c i i) := hv
  have hL : L ∈ grading c Q _
      (-(((Multiset.card (a • ({i} : Multiset I))).choose 2 : ℕ) * c i i)) := by
    have := longCross_mem_grading Q c h
    rwa [sum_range_cast_eq_choose_two] at this
  have hLSL : L * S * L = L := longCross_mul_stairDots_mul_longCross Q h'
  refine ⟨ι, hι, hd, fun j => u j * (L * S), fun j => L * v j, fun j => e j * c i i,
    fun j => ⟨?_, ?_, ?_, ?_⟩, fun j l => ?_, ?_, ?_⟩
  · have h1 := mul_mem_grading c Q _ (hu' j) (longCross_mul_stairDots_mem_grading Q c h)
    rwa [add_zero] at h1
  · have h1 := mul_mem_grading c Q _ hL (hv' j)
    show L * v j ∈ grading c Q _ (-(e j * c i i))
    convert h1 using 2
    ring
  · calc u j * (L * S) * (L * S) = u j * ((L * S * L) * S) := by simp only [mul_assoc]
      _ = u j * (L * S) := by rw [hLSL]
  · rw [← mul_assoc, hLSL]
  · have h1 : L * v j * (u l * (L * S)) = (L * v j * u l * L) * S := by simp only [mul_assoc]
    rw [h1, ho]
    split_ifs <;> simp
  · rw [← hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc u j * (L * S) * (L * v j) = u j * (L * S * L) * v j := by simp only [mul_assoc]
      _ = u j * L * v j := by rw [hLSL]
  · rw [dividedFactor, List.map_singleton, List.prod_singleton]
    have h1 := hgf ℤ[T;T⁻¹] (T (c i i))
    rw [hcard] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => (T_pow _ _).symm

variable (hc : ∀ i j, c i j = c j i)
include hc

/-- The identity of a nilHecke ring splits into copies of the idempotent of the divided power,
with the shifts reversed. -/
theorem hasSplitting_nilIdem (i : I) (a : ℕ) :
    HasSplitting (fun d => (grading c Q (a • ({i} : Multiset I)) d : Set _)) 1
      (nilIdem Q i a) (invert (dividedFactor c [(i, a)])) :=
  ((hasSplitting_psi_nilIdem c Q i a).map_anti (psi Q _).toAddMonoidHom (psi_mul Q)
    fun _ _ hy => psi_mem_grading Q c hc hy).congr
      (show psi Q _ 1 = 1 by rw [← map_one (algebraMap k _), psi_algebraMap]) (psi_psi Q _) rfl

/-- The idempotent of the letters of a divided-power sequence splits into copies of the
idempotent of the sequence. -/
theorem hasSplitting_dividedSeqIdem (w : List (I × ℕ)) :
    ∃ s : Seq (divContent w), List.ofFn s.1 = letters w ∧
      HasSplitting (fun d => (grading c Q (divContent w) d : Set _)) (KLRAlgebra.idem Q s)
        (dividedSeqIdem Q w) (invert (dividedFactor c w)) := by
  induction w with
  | nil =>
    obtain ⟨s⟩ := Seq.nonempty (divContent ([] : List (I × ℕ)))
    refine ⟨s, List.ofFn_zero, ?_⟩
    have hs1 := idem_eq_one_of_forall_eq Q
      (fun x (hx : x ∈ (0 : Multiset I)) => absurd hx (Multiset.notMem_zero x)) s
    exact (hasSplitting_self (one_mul 1) (one_mem_grading c Q _)).congr hs1.symm rfl
      (by simp [dividedFactor])
  | cons p w ih =>
    obtain ⟨s, hs, hsplit⟩ := ih
    obtain ⟨i, a⟩ := p
    obtain ⟨t⟩ := Seq.nonempty (a • ({i} : Multiset I))
    have hmem : ∀ x ∈ a • ({i} : Multiset I), x = i := fun x hx =>
      Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 hx).2
    have ht : KLRAlgebra.idem Q t = 1 := idem_eq_one_of_forall_eq Q
      (fun x hx y hy => (hmem x hx).trans (hmem y hy).symm) t
    have key : ∃ s' : Seq (a • ({i} : Multiset I) + divContent w),
        List.ofFn s'.1 = letters ((i, a) :: w) ∧
          HasSplitting (fun d => (grading c Q (a • ({i} : Multiset I) + divContent w) d : Set _))
            (KLRAlgebra.idem Q s') (juxt Q _ _ (nilIdem Q i a ⊗ₜ[k] dividedSeqIdem Q w))
            (invert (dividedFactor c ((i, a) :: w))) := by
      refine ⟨t.append s, ?_, ?_⟩
      · have happ : List.ofFn (t.append s).1 = List.ofFn t.1 ++ List.ofFn s.1 := by
          rw [← List.ofFn_fin_append]
          exact (List.ofFn_congr (Multiset.card_add _ _) _).trans rfl
        have h1 : List.ofFn t.1 = List.replicate a i := by
          refine List.eq_replicate_iff.2 ⟨by simp, fun x hx => ?_⟩
          obtain ⟨b, rfl⟩ := (List.mem_ofFn' _ _).1 hx
          exact hmem _ (t.mem b)
        rw [happ, h1, hs]
        rfl
      · have h2 : HasSplitting
            (fun d => (grading c Q (a • ({i} : Multiset I) + divContent w) d : Set _))
            (juxtHom Q _ _ (KLRAlgebra.idem Q t) (KLRAlgebra.idem Q s))
            (juxtHom Q _ _ (nilIdem Q i a) (dividedSeqIdem Q w))
            (invert (dividedFactor c [(i, a)]) * invert (dividedFactor c w)) :=
          ((hasSplitting_nilIdem c Q hc i a).congr ht.symm rfl rfl).map₂ (juxtHom Q _ _)
            (fun y y' z z' => by
              show juxt Q _ _ ((y * y') ⊗ₜ[k] (z * z')) = _
              rw [← Algebra.TensorProduct.tmul_mul_tmul, map_mul]
              rfl) (fun d d' y z hy hz => juxt_mem_grading Q c hy hz) hsplit
        refine h2.congr (juxt_idem_tmul_idem Q t s) rfl ?_
        rw [← map_mul]
        exact congrArg _ (by simp [dividedFactor])
    exact key

open KLR.StendhalAlgebra (blockPos)
open KLR.StendhalAlgebra.ofTensorKLR

variable (d : I → ℤ) (hcd : ∀ i, c i i = 2 * d i)
include hcd

/-- With no black strand on the left of two red strands and single letters on the right of
them, the idempotent of the triple of the letters splits into copies of the reflected
idempotent of the divided-power sequences. -/
theorem exists_triple_hasSplitting (lam : Fin 2 → I → ℕ) (b : Fin 3 → List (I × ℕ))
    (h0 : b 0 = []) (h2 : ∀ p ∈ b 2, p.2 = 1) :
    ∃ s : StendhalTriple lam (∑ j, divContent (b j)),
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = (letters (b 1)).length ∧
        List.ofFn s.seq.1 = letters (b 1) ++ letters (b 2) ∧
          HasSplitting
            (fun n => (TensorProductAlgebra.grading c d Q lam (∑ j, divContent (b j)) n : Set _))
            (TensorProductAlgebra.idem Q lam s)
            (TensorProductAlgebra.flip Q lam (TensorProductAlgebra.mk Q lam
              (StendhalAlgebra.ofTensorKLR Q lam (fun j => divContent (b j))
                (PiTensorProduct.tprod k fun j => dividedSeqIdem Q (b j)))))
            (dividedFactor c (b 1)) := by
  classical
  let ν : Fin 3 → Multiset I := fun j => divContent (b j)
  obtain ⟨t1, ht1, hsplit⟩ := hasSplitting_dividedSeqIdem c Q hc (b 1)
  obtain ⟨t2, ht2, hidem2⟩ := exists_dividedSeqIdem_eq_idem Q (b 2) h2
  have hc0 : Multiset.card (ν 0) = 0 := by simp [ν, h0, divContent]
  have hlen1 : Multiset.card (ν 1) = (letters (b 1)).length := by
    rw [← ht1, List.length_ofFn]
  obtain ⟨t0⟩ := Seq.nonempty (ν 0)
  let i : ∀ j, Seq (ν j) := Fin.cons t0 (Fin.cons t1 (Fin.cons t2 fun j => j.elim0))
  obtain ⟨s, hs, hlab⟩ := exists_mem_splitTriples lam ν i
  have hsum : Multiset.card (∑ j, ν j) = Multiset.card (ν 1) + Multiset.card (ν 2) := by
    rw [Multiset.card_sum, Fin.sum_univ_three, hc0, zero_add]
  have hst1 : segStart ν 1 = 0 := by
    rw [segStart, show Finset.Iio (1 : Fin 3) = {0} by decide, Finset.sum_singleton, hc0]
  have hst2 : segStart ν 2 = Multiset.card (ν 1) := by
    rw [segStart, show Finset.Iio (2 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide),
      hc0, zero_add]
  refine ⟨s, ((mem_splitTriples.1 hs).1 0).trans hst1,
    ((mem_splitTriples.1 hs).1 1).trans (hst2.trans hlen1), ?_, ?_⟩
  · have e2 : letters (b 2) = List.ofFn t2.1 := by
      rw [ht2]
      exact letters_of_forall_eq_one (b 2) h2
    rw [← ht1, e2, ← List.ofFn_fin_append]
    refine List.ext_getElem (by simp [hsum, ν]) fun a h1 h1' => ?_
    simp only [List.getElem_ofFn]
    rw [List.length_ofFn] at h1
    have h1n : a < Multiset.card (∑ j, ν j) := h1
    by_cases ha : a < Multiset.card (ν 1)
    · have h3 := hlab 1 ⟨a, ha⟩
      have hp : blockPos (segStart ν 1) (segStart_add_card_le ν 1) ⟨a, ha⟩ = ⟨a, h1⟩ :=
        Fin.ext (by simp [blockPos, hst1])
      rw [hp] at h3
      exact h3.trans (Fin.append_left t1.1 t2.1 ⟨a, ha⟩).symm
    · have h4 : a - Multiset.card (ν 1) < Multiset.card (ν 2) := by omega
      have h3 := hlab 2 ⟨_, h4⟩
      have hp : blockPos (segStart ν 2) (segStart_add_card_le ν 2) ⟨_, h4⟩ = ⟨a, h1⟩ :=
        Fin.ext (by simp only [blockPos, hst2]; omega)
      rw [hp] at h3
      refine h3.trans ((Fin.append_right t1.1 t2.1 ⟨_, h4⟩).symm.trans ?_)
      exact congrArg _ (Fin.ext (show Multiset.card (ν 1) + (a - Multiset.card (ν 1)) = a by omega))
  · let x0 : ∀ j, KLRAlgebra Q (ν j) := fun j => dividedSeqIdem Q (b j)
    have hdiv : ∀ j, j ≠ (1 : Fin 3) → x0 j = KLRAlgebra.idem Q (i j) := fun j hj => by
      fin_cases j
      · refine Eq.trans ?_ (idem_eq_one_of_forall_eq Q (fun x hx => absurd hx ?_) t0).symm
        · show dividedSeqIdem Q (b 0) = 1
          rw [h0]
          rfl
        · rw [Multiset.card_eq_zero.1 hc0]
          exact Multiset.notMem_zero x
      · exact absurd rfl hj
      · exact hidem2
    -- a diagram between the red strands, the idempotents outside
    let f : KLRAlgebra Q (ν 1) →+ StendhalAlgebra Q lam (∑ j, ν j) :=
      ((StendhalAlgebra.ofTensorKLR Q lam ν : _ →+ _).comp
        ((PiTensorProduct.tprod k).toLinearMap x0 1).toAddMonoidHom)
    have hf : ∀ y, f y =
        StendhalAlgebra.ofTensorKLR Q lam ν (PiTensorProduct.tprod k (Function.update x0 1 y)) :=
      fun y => rfl
    have hx0 : ∀ j, j ≠ (1 : Fin 3) → x0 j * x0 j = x0 j := fun j _ =>
      dividedSeqIdem_mul_self Q (b j)
    have hmul : ∀ y z, f (y * z) = f y * f z := fun y z => by
      rw [hf, hf, hf, StendhalAlgebra.ofTensorKLR_tprod_mul_tprod]
      congr 2
      funext j
      by_cases hj : j = 1
      · subst hj
        simp
      · simp [hj, hx0 j hj]
    have hdeg : ∀ n y, y ∈ (grading c Q (ν 1) n : Set _) →
        f y ∈ (StendhalAlgebra.grading c d Q lam (∑ j, ν j) n : Set _) := fun n y hy => by
      have hy' : f y = f 1 * StendhalAlgebra.ofTensorKLR Q lam ν
          (PiTensorProduct.tprod k (Pi.mulSingle 1 y)) := by
        rw [hf, hf, StendhalAlgebra.ofTensorKLR_tprod_mul_tprod]
        congr 2
        funext j
        by_cases hj : j = 1
        · subst hj
          simp
        · simp [hj]
      rw [hy', StendhalAlgebra.ofTensorKLR_mulSingle, hf]
      have h1 : ∀ j, Function.update x0 1 1 j ∈ grading c Q (ν j) 0 := fun j => by
        by_cases hj : j = 1
        · subst hj
          rw [Function.update_self]
          exact one_mem_grading c Q _
        · rw [Function.update_of_ne hj]
          exact dividedSeqIdem_mem_grading Q c _
      have h3 := StendhalAlgebra.mul_mem_grading Q lam c d
        (StendhalAlgebra.ofTensorKLR_tprod_mem_grading Q lam c d hcd ν _ h1)
        (StendhalAlgebra.blockHom_mem_grading Q lam c d hcd (isBlock_splitTriples lam ν 1) hy)
      rwa [zero_add] at h3
    have k1 := hsplit.map (H := fun n => (StendhalAlgebra.grading c d Q lam (∑ j, ν j) n : Set _))
      f hmul hdeg
    have k2 := k1.map (H := fun n => (TensorProductAlgebra.grading c d Q lam (∑ j, ν j) n : Set _))
      (TensorProductAlgebra.mk Q lam).toAddMonoidHom 
      (fun y z => map_mul (TensorProductAlgebra.mk Q lam) y z)
      (fun n y hy => TensorProductAlgebra.mk_mem_grading Q lam c d hy)
    refine (k2.map_anti (TensorProductAlgebra.flip Q lam).toAddMonoidHom
      (TensorProductAlgebra.flip_mul Q lam)
      fun n y hy => TensorProductAlgebra.flip_mem_grading Q lam c d hc hy).congr ?_ ?_ ?_
    · show TensorProductAlgebra.flip Q lam (TensorProductAlgebra.mk Q lam (f _)) = _
      rw [hf]
      have he : Function.update x0 1 (KLRAlgebra.idem Q t1) = fun j => KLRAlgebra.idem Q (i j) := by
        funext j
        by_cases hj : j = 1
        · subst hj
          rw [Function.update_self]
          rfl
        · rw [Function.update_of_ne hj, hdiv j hj]
      rw [he, StendhalAlgebra.ofTensorKLR_tprod_idem_of_seq Q lam ν hs i hlab]
      exact TensorProductAlgebra.flip_idem Q lam s
    · show TensorProductAlgebra.flip Q lam (TensorProductAlgebra.mk Q lam (f _)) = _
      rw [hf, Function.update_eq_self_iff.2 rfl]
    · exact (LaurentPolynomial.invert_symm (R := ℤ) ▸ LaurentPolynomial.invert.apply_symm_apply _)

end FloerLinks.Webster
