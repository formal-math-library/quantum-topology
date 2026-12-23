import Canon.KLR.GrothendieckRing
import Canon.KLR.GraphCartanDatum
import Canon.Lemmas.KLR.Gamma.Defs
import Canon.Lemmas.KLR.RestrictionTwoStrands
import Canon.Lemmas.KTheory.IdemSingle
import Canon.Lemmas.QuantumGroup.LusztigShuffle

/-!
# The comultiplication `[Res]` on the class of a word

For a word `i = i₁ ⋯ i_m` of vertices, the module `P_i = R(ν) 1_i` restricts to
`R(ν') ⊗ R(ν'')` as the direct sum, over the markings `t` of the positions of `i` whose marked
letters have content `ν'`, of the outer tensor products `P_{i|t} {d t} ⊠ P_{i|tᶜ}` of the
modules of the marked and of the unmarked subword (Khovanov–Lauda, Propositions 2.18 and 2.19).
This file turns such a decomposition of modules into the value of the comultiplication on
classes,

`[Res] [P_i] = ∑_t q ^ (d t) [P_{i|t}] ⊗ [P_{i|tᶜ}]`,

the sum over all the markings, in the form of Lusztig's formula for `r` on a monomial
(`QuantumGroup.LusztigAlgebraB.comul_mk_word_ofFn`). The decomposition of modules is a
hypothesis here; sequences are compared through the lists of their entries, so that no
identification of positions enters.

## Main results

* `KLRAlgebra.K0.of_idemClass`: the class `[P_i]` of a word is the class of `R(ν) 1_u` for the
  sequence `u` with the letters of the word as entries.
* `KLRAlgebra.IsRestriction.map_lof_apply_idemClass`: the value of a map induced by
  `Res_{ν',ν''}` on the class of `R(ν' + ν'') 1_u`, from a decomposition.
* `KLRAlgebra.K0.IsComul.map_divClass_simpleWord_of`: the formula for `[Res] [P_i]`.
-/

universe u v

open scoped TensorProduct DirectSum

open KTheory.GradedK0 IdemModule

namespace KLRAlgebra

open QuantumGroup

section Sequence

variable {I : Type u}

/-- A sequence is determined by the list of its entries. -/
theorem Seq.ext_ofFn {ν : Multiset I} {u v : Seq ν} (h : List.ofFn u.1 = List.ofFn v.1) :
    u = v :=
  Subtype.ext (List.ofFn_injective h)

/-- A sequence of content `ν`, regarded as one of content `μ = ν`, has the same entries. -/
theorem Seq.ofFn_cast {ν μ : Multiset I} (h : ν = μ) (u : Seq ν) :
    List.ofFn (u.cast h).1 = List.ofFn u.1 := by
  subst h
  rfl

/-- The entries of the concatenation of two sequences. -/
theorem Seq.ofFn_append {ν ν' : Multiset I} (u : Seq ν) (v : Seq ν') :
    List.ofFn (u.append v).1 = List.ofFn u.1 ++ List.ofFn v.1 := by
  rw [← List.ofFn_fin_append]
  exact (List.ofFn_congr (Multiset.card_add ν ν') _).trans rfl

/-- The content of a word, as a divided power sequence with all powers `1`. -/
theorem divContent_simpleWord (w : List I) : divContent (simpleWord w) = (w : Multiset I) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change (1 : ℕ) • ({l} : Multiset I) + divContent (simpleWord w) = _
    rw [ih, one_smul]
    rfl

/-- The integer `⟨i⟩` of a word vanishes. -/
theorem divShift_simpleWord (w : List I) : divShift (simpleWord w) = 0 := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have h : divShift (simpleWord (l :: w)) = ((1 * (1 - 1) / 2 : ℕ) : ℤ) +
        divShift (simpleWord w) := by
      simp [divShift, simpleWord]
    rw [h, ih]
    norm_num

end Sequence

section Ring

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The idempotent `1_i` of a word, regarded as a divided power sequence with all powers `1`, is
the idempotent of the sequence with the letters of the word as entries. -/
theorem exists_divIdem_simpleWord (w : List I) :
    ∃ s : Seq (divContent (simpleWord w)), List.ofFn s.1 = w ∧
      divIdem Q (simpleWord w) = idem Q s := by
  induction w with
  | nil =>
    obtain ⟨s⟩ := Seq.nonempty (divContent (simpleWord ([] : List I)))
    exact ⟨s, List.ofFn_zero,
      (idem_eq_one_of_forall_eq Q (fun x hx => absurd hx (Multiset.notMem_zero x)) s).symm⟩
  | cons l w ih =>
    obtain ⟨s, hs, hidem⟩ := ih
    obtain ⟨t⟩ := Seq.nonempty ((1 : ℕ) • ({l} : Multiset I))
    have hmem : ∀ x ∈ (1 : ℕ) • ({l} : Multiset I), x = l := fun x hx => by
      rw [one_smul] at hx
      exact Multiset.mem_singleton.1 hx
    have ht : idem Q t = 1 :=
      idem_eq_one_of_forall_eq Q (fun x hx y hy => (hmem x hx).trans (hmem y hy).symm) t
    have key : ∃ s' : Seq ((1 : ℕ) • ({l} : Multiset I) + divContent (simpleWord w)),
        List.ofFn s'.1 = l :: w ∧
        juxt Q _ _ (nilIdem Q l 1 ⊗ₜ[k] divIdem Q (simpleWord w)) = idem Q s' := by
      refine ⟨t.append s, ?_, ?_⟩
      · rw [Seq.ofFn_append, hs]
        have h1 : Multiset.card ((1 : ℕ) • ({l} : Multiset I)) = 1 := by simp
        have h2 : (List.ofFn t.1).length = 1 := by rw [List.length_ofFn, h1]
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h2
        have h3 : x ∈ List.ofFn t.1 := by rw [hx]; exact List.mem_singleton_self x
        obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 h3
        rw [hx, hmem _ (t.mem a)]
        rfl
      · rw [nilIdem_one, hidem, ← ht, juxt_idem_tmul_idem]
    exact key

end Ring

section Class

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The class `[R(ν) 1_u {a}]` in `K₀(R(ν))` of the module of a sequence `u` of content `ν` with
the grading shifted by `a`, cut out by the matrix of size one with entry the idempotent `1_u`. -/
noncomputable def K0.idemClass {ν : Multiset I} (u : Seq ν) (a : ℤ) : K₀ c Q ν :=
  ofMatrix (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => idem Q u)
    (single_mul_single (idem_mul_idem Q u)) (IsHomog.single (idem_mem_grading c Q ν u) a)

/-- `[R(ν) 1_u {a}] = q ^ a [R(ν) 1_u]`. -/
theorem K0.idemClass_eq_T_smul {ν : Multiset I} (u : Seq ν) (a : ℤ) :
    K0.idemClass c Q u a =
      (LaurentPolynomial.T a : LaurentPolynomial ℤ) • K0.idemClass c Q u 0 :=
  (T_smul_ofIdem_single (idem_mul_idem Q u) (idem_mem_grading c Q ν u) a).symm

variable [DecidableEq I]

/-- The component in `K₀(R(μ))` of the class `[R(ν) 1_u {a}]`, for `ν = μ`, is the class of the
same sequence regarded as one of content `μ`. -/
theorem K0.component_lof_idemClass {ν μ : Multiset I} (h : ν = μ) (u : Seq ν) (a : ℤ) :
    DirectSum.component (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q) μ
        (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q) ν (K0.idemClass c Q u a)) =
      K0.idemClass c Q (u.cast h) a := by
  subst h
  exact DirectSum.component.lof_self (LaurentPolynomial ℤ) _ _

variable [hc : Fact (∀ i j, c i j = c j i)] [Fact (∀ i, c i i = 2)]

/-- The class `[P_i]` of a word `i`, as a divided power sequence with all powers `1`, is the
class of `R(ν) 1_u` for the sequence `u` with the letters of the word as entries. -/
theorem K0.of_idemClass (w : List I) {ν : Multiset I} (h : divContent (simpleWord w) = ν)
    (u : Seq ν) (hu : List.ofFn u.1 = w) :
    DirectSum.of (K₀ c Q) ν (K0.idemClass c Q u 0) = K0.divClass c Q (simpleWord w) := by
  subst h
  obtain ⟨s, hs, hidem⟩ := exists_divIdem_simpleWord Q w
  obtain rfl : u = s := Seq.ext_ofFn (hu.trans hs.symm)
  refine congrArg (DirectSum.of (K₀ c Q) (divContent (simpleWord w)))
    (ofMatrix_congr ?_ ?_ _ _ _ _)
  · funext _
    rw [divShift_simpleWord, neg_zero]
  · rw [hidem, psi_idem]

end Class

section Restriction

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]
  [hc : Fact (∀ i j, c i j = c j i)] [Fact (∀ i, c i i = 2)]

/-- The value on the class of `R(ν' + ν'') 1_u` of a map induced by the restriction
`Res_{ν',ν''}`, from a decomposition of the restriction of `R(ν' + ν'') 1_u` into the outer
tensor products `R(ν') 1_{u|t} {d t} ⊠ R(ν'') 1_{u|tᶜ}` over the markings `t` of the positions of
`u` whose marked entries have content `ν'`: the sum of the `q ^ (d t) [P_{u|t}] ⊗ [P_{u|tᶜ}]`. -/
theorem IsRestriction.map_lof_apply_idemClass {ν' ν'' : Multiset I}
    {res : K₀ c Q (ν' + ν'') →ₗ[LaurentPolynomial ℤ]
      K₀ c Q ν' ⊗[LaurentPolynomial ℤ] K₀ c Q ν''}
    (hres : IsRestriction c Q ν' ν'' res) (u : Seq (ν' + ν''))
    (d : (Fin (Multiset.card (ν' + ν'')) → Bool) → ℤ) {n : ℕ}
    (s : Fin n → Fin (Multiset.card (ν' + ν'')) → Bool) (u' : Fin n → Seq ν')
    (u'' : Fin n → Seq ν'') (hs : Function.Injective s)
    (hrange : ∀ t, (∃ a, s a = t) ↔
      ((LusztigFree.subword u.1 t true : List I) : Multiset I) = ν')
    (hu' : ∀ a, List.ofFn (u' a).1 = LusztigFree.subword u.1 (s a) true)
    (hu'' : ∀ a, List.ofFn (u'' a).1 = LusztigFree.subword u.1 (s a) false)
    (hdec : IsRestrictionDecomposition c Q
      (cutModule c Q (idem Q u) (idem_mem_grading c Q _ u) 0)
      (fun a => cutModule c Q (idem Q (u' a)) (idem_mem_grading c Q _ (u' a)) (d (s a)))
      (fun a => cutModule c Q (idem Q (u'' a)) (idem_mem_grading c Q _ (u'' a)) 0)) :
    TensorProduct.map (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q) ν')
        (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q) ν'')
        (res (K0.idemClass c Q u 0)) =
      ∑ t ∈ Finset.univ.filter fun t : Fin (Multiset.card (ν' + ν'')) → Bool =>
          ((LusztigFree.subword u.1 t true : List I) : Multiset I) = ν',
        (LaurentPolynomial.T (d t) : LaurentPolynomial ℤ) •
          (K0.divClass c Q (simpleWord (LusztigFree.subword u.1 t true)) ⊗ₜ[LaurentPolynomial ℤ]
            K0.divClass c Q (simpleWord (LusztigFree.subword u.1 t false))) := by
  have h1 := hres.2 (cutModule c Q (idem Q u) (idem_mem_grading c Q _ u) 0)
    ⟨IdemModule.finite (single_mul_single (idem_mul_idem Q u)),
      IdemModule.projective (single_mul_single (idem_mul_idem Q u))⟩ n
    (fun a => cutModule c Q (idem Q (u' a)) (idem_mem_grading c Q _ (u' a)) (d (s a)))
    (fun a => cutModule c Q (idem Q (u'' a)) (idem_mem_grading c Q _ (u'' a)) 0)
    (fun a => ⟨IdemModule.finite (single_mul_single (idem_mul_idem Q (u' a))),
      IdemModule.projective (single_mul_single (idem_mul_idem Q (u' a)))⟩)
    (fun a => ⟨IdemModule.finite (single_mul_single (idem_mul_idem Q (u'' a))),
      IdemModule.projective (single_mul_single (idem_mul_idem Q (u'' a)))⟩) hdec
  have h2 : res (K0.idemClass c Q u 0) = ∑ a, K0.idemClass c Q (u' a) (d (s a))
      ⊗ₜ[LaurentPolynomial ℤ] K0.idemClass c Q (u'' a) 0 := h1
  have himage : (Finset.univ.filter fun t : Fin (Multiset.card (ν' + ν'')) → Bool =>
      ((LusztigFree.subword u.1 t true : List I) : Multiset I) = ν') =
      Finset.univ.image s := by
    ext t
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    exact (hrange t).symm
  rw [h2, map_sum, himage, Finset.sum_image fun a _ b _ h => hs h]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h' : divContent (simpleWord (LusztigFree.subword u.1 (s a) true)) = ν' :=
    (divContent_simpleWord _).trans ((congrArg _ (hu' a).symm).trans
      ((Fin.univ_val_map (u' a).1).symm.trans (u' a).2))
  have h'' : divContent (simpleWord (LusztigFree.subword u.1 (s a) false)) = ν'' :=
    (divContent_simpleWord _).trans ((congrArg _ (hu'' a).symm).trans
      ((Fin.univ_val_map (u'' a).1).symm.trans (u'' a).2))
  rw [TensorProduct.map_tmul, K0.idemClass_eq_T_smul, map_smul, TensorProduct.smul_tmul',
    DirectSum.lof_eq_of, DirectSum.lof_eq_of, K0.of_idemClass c Q _ h' (u' a) (hu' a),
    K0.of_idemClass c Q _ h'' (u'' a) (hu'' a)]

/-- The value on the class of `R(ν' + ν'') 1_u` of a map induced by the restriction
`Res_{ν',ν''}`, for a sequence `u` with the entries of a word `i`, when the restrictions of the
modules of sequences decompose over the markings with the shifts `d`: the sum over the markings
`t` of the positions of `i` whose marked letters have content `ν'` of the
`q ^ (d t) [P_{i|t}] ⊗ [P_{i|tᶜ}]`. -/
theorem IsRestriction.map_lof_apply_idemClass_of
    (d : ∀ m : ℕ, (Fin m → I) → (Fin m → Bool) → ℤ)
    (hdec : ∀ (ν' ν'' : Multiset I) (u : Seq (ν' + ν'')),
      ∃ (n : ℕ) (s : Fin n → Fin (Multiset.card (ν' + ν'')) → Bool) (u' : Fin n → Seq ν')
        (u'' : Fin n → Seq ν''), Function.Injective s ∧
        (∀ t, (∃ a, s a = t) ↔
          ((LusztigFree.subword u.1 t true : List I) : Multiset I) = ν') ∧
        (∀ a, List.ofFn (u' a).1 = LusztigFree.subword u.1 (s a) true) ∧
        (∀ a, List.ofFn (u'' a).1 = LusztigFree.subword u.1 (s a) false) ∧
        IsRestrictionDecomposition c Q
          (cutModule c Q (idem Q u) (idem_mem_grading c Q _ u) 0)
          (fun a => cutModule c Q (idem Q (u' a)) (idem_mem_grading c Q _ (u' a))
            (d _ u.1 (s a)))
          (fun a => cutModule c Q (idem Q (u'' a)) (idem_mem_grading c Q _ (u'' a)) 0))
    {ν' ν'' : Multiset I}
    {res : K₀ c Q (ν' + ν'') →ₗ[LaurentPolynomial ℤ]
      K₀ c Q ν' ⊗[LaurentPolynomial ℤ] K₀ c Q ν''}
    (hres : IsRestriction c Q ν' ν'' res) (u : Seq (ν' + ν'')) {m : ℕ} (i : Fin m → I)
    (h : List.ofFn u.1 = List.ofFn i) :
    TensorProduct.map (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q) ν')
        (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q) ν'')
        (res (K0.idemClass c Q u 0)) =
      ∑ t ∈ Finset.univ.filter fun t : Fin m → Bool =>
          ((LusztigFree.subword i t true : List I) : Multiset I) = ν',
        (LaurentPolynomial.T (d m i t) : LaurentPolynomial ℤ) •
          (K0.divClass c Q (simpleWord (LusztigFree.subword i t true)) ⊗ₜ[LaurentPolynomial ℤ]
            K0.divClass c Q (simpleWord (LusztigFree.subword i t false))) := by
  have hm : Multiset.card (ν' + ν'') = m := by
    have h' := congrArg List.length h
    rwa [List.length_ofFn, List.length_ofFn] at h'
  subst hm
  obtain rfl : u.1 = i := List.ofFn_injective h
  obtain ⟨n, s, u', u'', hs, hrange, hu', hu'', hdec'⟩ := hdec ν' ν'' u
  exact IsRestriction.map_lof_apply_idemClass c Q hres u (d _ u.1) s u' u'' hs hrange hu' hu''
    hdec'

omit [DecidableEq I] in
/-- The contents of the two subwords of a marking add up to the content of the word. -/
theorem coe_subword_add_coe_subword {m : ℕ} (i : Fin m → I) (t : Fin m → Bool) :
    ((LusztigFree.subword i t true : List I) : Multiset I) +
        ((LusztigFree.subword i t false : List I) : Multiset I) =
      ((List.ofFn i : List I) : Multiset I) := by
  have h : (fun a : Fin m => t a == false) = fun a => !(t a == true) := by
    funext a
    cases t a <;> rfl
  unfold LusztigFree.subword
  rw [Multiset.coe_add, ← List.map_append, List.ofFn_eq_map, h]
  exact Multiset.coe_eq_coe.2 ((List.filter_append_perm _ _).map i)

/-- **The comultiplication on the class of a word**, from the decomposition of the restrictions
of the modules of sequences over the markings with the shifts `d`:
`[Res] [P_i] = ∑_t q ^ (d t) [P_{i|t}] ⊗ [P_{i|tᶜ}]`, the sum over all the markings `t` of the
positions of the word `i`. -/
theorem K0.IsComul.map_divClass_simpleWord_of
    (d : ∀ m : ℕ, (Fin m → I) → (Fin m → Bool) → ℤ)
    (hdec : ∀ (ν' ν'' : Multiset I) (u : Seq (ν' + ν'')),
      ∃ (n : ℕ) (s : Fin n → Fin (Multiset.card (ν' + ν'')) → Bool) (u' : Fin n → Seq ν')
        (u'' : Fin n → Seq ν''), Function.Injective s ∧
        (∀ t, (∃ a, s a = t) ↔
          ((LusztigFree.subword u.1 t true : List I) : Multiset I) = ν') ∧
        (∀ a, List.ofFn (u' a).1 = LusztigFree.subword u.1 (s a) true) ∧
        (∀ a, List.ofFn (u'' a).1 = LusztigFree.subword u.1 (s a) false) ∧
        IsRestrictionDecomposition c Q
          (cutModule c Q (idem Q u) (idem_mem_grading c Q _ u) 0)
          (fun a => cutModule c Q (idem Q (u' a)) (idem_mem_grading c Q _ (u' a))
            (d _ u.1 (s a)))
          (fun a => cutModule c Q (idem Q (u'' a)) (idem_mem_grading c Q _ (u'' a)) 0))
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[LaurentPolynomial ℤ]
      (⨁ ν, K₀ c Q ν) ⊗[LaurentPolynomial ℤ] (⨁ ν, K₀ c Q ν)}
    (hΔ : K0.IsComul c Q Δ) {m : ℕ} (i : Fin m → I) :
    Δ (K0.divClass c Q (simpleWord (List.ofFn i))) = ∑ t : Fin m → Bool,
      (LaurentPolynomial.T (d m i t) : LaurentPolynomial ℤ) •
        (K0.divClass c Q (simpleWord (LusztigFree.subword i t true)) ⊗ₜ[LaurentPolynomial ℤ]
          K0.divClass c Q (simpleWord (LusztigFree.subword i t false))) := by
  obtain ⟨res, hres, hΔ'⟩ := hΔ
  obtain ⟨u₀, hu₀, -⟩ := exists_divIdem_simpleWord Q (List.ofFn i)
  have hν : divContent (simpleWord (List.ofFn i)) = ((List.ofFn i : List I) : Multiset I) :=
    divContent_simpleWord _
  rw [← K0.of_idemClass c Q (List.ofFn i) rfl u₀ hu₀, ← DirectSum.lof_eq_of (LaurentPolynomial ℤ),
    hΔ']
  have key : ∀ p ∈ (Multiset.antidiagonal (divContent (simpleWord (List.ofFn i)))).toFinset,
      TensorProduct.map (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q) p.1)
          (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q) p.2)
          (res p.1 p.2 (DirectSum.component (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q)
            (p.1 + p.2) (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q)
              (divContent (simpleWord (List.ofFn i))) (K0.idemClass c Q u₀ 0)))) =
        ∑ t ∈ Finset.univ.filter fun t : Fin m → Bool =>
            (((LusztigFree.subword i t true : List I) : Multiset I),
              ((LusztigFree.subword i t false : List I) : Multiset I)) = p,
          (LaurentPolynomial.T (d m i t) : LaurentPolynomial ℤ) •
            (K0.divClass c Q (simpleWord (LusztigFree.subword i t true))
              ⊗ₜ[LaurentPolynomial ℤ]
              K0.divClass c Q (simpleWord (LusztigFree.subword i t false))) := by
    intro p hp
    have hp' : p.1 + p.2 = divContent (simpleWord (List.ofFn i)) :=
      Multiset.mem_antidiagonal.1 (Multiset.mem_toFinset.1 hp)
    rw [K0.component_lof_idemClass c Q hp'.symm,
      IsRestriction.map_lof_apply_idemClass_of c Q d hdec (hres p.1 p.2) _ i
        ((Seq.ofFn_cast _ _).trans hu₀)]
    refine Finset.sum_congr (Finset.filter_congr fun t _ => ⟨fun ht => ?_, fun ht => ?_⟩)
      fun _ _ => rfl
    · refine Prod.ext ht (add_left_cancel (a := p.1) ?_)
      rw [hp', hν, ← coe_subword_add_coe_subword i t, ht]
    · rw [← ht]
  rw [Finset.sum_congr rfl key]
  refine Finset.sum_fiberwise_of_maps_to (fun t _ => ?_) _
  rw [Multiset.mem_toFinset, Multiset.mem_antidiagonal, hν]
  exact coe_subword_add_coe_subword i t

end Restriction

end KLRAlgebra
