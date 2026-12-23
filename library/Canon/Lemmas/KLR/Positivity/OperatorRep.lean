/-
The Khovanov–Lauda–Rouquier algebras of a quiver act by the operators between words.
-/
import Canon.Lemmas.KLR.Positivity.QuiverBasis
import Canon.Lemmas.KLR.Positivity.SeqWord
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Closure

/-!
# The algebras of a quiver act by operators between words

For a quiver on an ordered set whose arrows increase, with the symmetric Cartan datum `C` counting
them, the faithful representation of `R(ν)` over the reals, written in the variables of the levels,
sends `a` to a matrix of operators between the words: its entry from `i` to `j` is homogeneous of
the degree of `a`.

* `KLRAlgebra.operatorEntry`: the entries, `KLRAlgebra.operatorEntry_mul`,
  `KLRAlgebra.operatorEntry_one`, `KLRAlgebra.operatorEntry_idem`: they are multiplicative.
* `KLRAlgebra.operatorEntry_mem_gradedOperators`: they are operators of the degree.
-/

open MvPolynomial QuantumGroup QuantumGroup.PositivityRoute

noncomputable section

universe w

namespace KLRAlgebra

/-- Renaming along a bijection of variables carries divided differences to divided differences. -/
theorem rename_demazure_equiv {α β : Type*} [DecidableEq α] [DecidableEq β] {R : Type*}
    [CommRing R] (e : α ≃ β) {c d : α} (hcd : c ≠ d) (f : MvPolynomial α R) :
    rename e (Soergel.demazure c d f) = Soergel.demazure (e c) (e d) (rename e f) := by
  refine (Soergel.demazure_eq_of_mul_eq (fun h => hcd (e.injective h)) ?_).symm
  have hsw : ⇑(Equiv.swap (e c) (e d)) ∘ ⇑e = ⇑e ∘ ⇑(Equiv.swap c d) :=
    funext fun x => (e.injective.swap_apply c d x)
  have h := congrArg (rename e) (Soergel.demazure_spec c d f)
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, rename_rename, ← hsw] at h
  rw [rename_rename]
  exact h

variable {I : Type} [Fintype I] [LinearOrder I] (Γ : Quiver.{w} I) {ν : Multiset I}

open Classical in
/-- The entry from the sequence `i` to the sequence `j` of the operator of an element of `R(ν)`,
in the variables of the levels. -/
def operatorEntry (j i : Seq ν) :
    KLRAlgebra (orientedDatum (k := ℝ) Γ) ν →ₗ[ℝ] Module.End ℝ (Pol (seqWeight ν)) where
  toFun a := (rename (seqPlace j).symm).toLinearMap ∘ₗ LinearMap.proj j ∘ₗ quiverRep Γ a ∘ₗ
    LinearMap.single ℝ _ i ∘ₗ (rename (seqPlace i)).toLinearMap
  map_add' a b := by ext; simp
  map_smul' r a := by ext; simp

open Classical in
/-- The value of an entry. -/
theorem operatorEntry_apply (j i : Seq ν) (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν)
    (f : Pol (seqWeight ν)) :
    operatorEntry Γ j i a f =
      rename (seqPlace j).symm (quiverRep Γ a (Pi.single i (rename (seqPlace i) f)) j) := rfl

/-- The entries of a product are the products of the matrices of entries. -/
theorem operatorEntry_mul (k i : Seq ν) (a b : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν) :
    operatorEntry Γ k i (a * b) = ∑ m, operatorEntry Γ k m a * operatorEntry Γ m i b := by
  classical
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.sum_apply, Module.End.mul_apply, operatorEntry_apply, rename_rename,
    Equiv.self_comp_symm, rename_id_apply, map_mul]
  rw [← map_sum]
  conv_lhs =>
    rw [← Finset.univ_sum_single (quiverRep Γ b (Pi.single i (rename (seqPlace i) f)))]
  rw [map_sum, Finset.sum_apply]

open Classical in
/-- The entries of the identity. -/
theorem operatorEntry_one (j i : Seq ν) :
    operatorEntry Γ j i 1 = if j = i then 1 else 0 := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [operatorEntry_apply, map_one, Module.End.one_apply]
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same, rename_rename, Equiv.symm_comp_self, rename_id_apply,
      Module.End.one_apply]
  · rw [Pi.single_eq_of_ne h, map_zero, LinearMap.zero_apply]

open Classical in
/-- The entries of an idempotent. -/
theorem operatorEntry_idem (j i s : Seq ν) :
    operatorEntry Γ j i (idem (orientedDatum Γ) s) = if j = s ∧ i = s then 1 else 0 := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [operatorEntry_apply, quiverRep, factorRep_idem_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [Pi.single_eq_same, Pi.single_eq_same, rename_rename, Equiv.symm_comp_self,
      rename_id_apply, Module.End.one_apply]
  · rw [LinearMap.zero_apply]
    by_cases hj : j = s
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (fun e => h ⟨rfl, e.symm⟩), map_zero]
    · rw [Pi.single_eq_of_ne hj, map_zero]

open Classical in
/-- The entries of a dot. -/
theorem operatorEntry_dot (j i s : Seq ν) (a : Fin (Multiset.card ν)) :
    operatorEntry Γ j i (dot (orientedDatum Γ) a s) =
      if j = s ∧ i = s then
        (X ((seqPlace s).symm a) : Pol (seqWeight ν)) • (1 : Module.End ℝ (Pol (seqWeight ν)))
      else 0 := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [operatorEntry_apply, quiverRep, factorRep_dot_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [Pi.single_eq_same, Pi.single_eq_same, map_mul, rename_rename, Equiv.symm_comp_self,
      rename_id_apply, rename_X]
    rfl
  · rw [LinearMap.zero_apply]
    by_cases hj : j = s
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (fun e => h ⟨rfl, e.symm⟩), mul_zero, map_zero]
    · rw [Pi.single_eq_of_ne hj, map_zero]

/-- The operator of a crossing in the variables of the levels. -/
def levelCrossing (a : Fin (Multiset.card ν - 1)) (s : Seq ν) :
    Module.End ℝ (Pol (seqWeight ν)) :=
  if s (lo a) = s (hi a) then Soergel.demazure (loVar a s) (hiVar a s)
  else ((X (hiVar a s) - X (loVar a s)) ^ Nat.card (Γ.Hom (s (lo a)) (s (hi a))) :
    Pol (seqWeight ν)) • (1 : Module.End ℝ (Pol (seqWeight ν)))

open Classical in
/-- The entries of a crossing. -/
theorem operatorEntry_cross (j i s : Seq ν) (a : Fin (Multiset.card ν - 1)) :
    operatorEntry Γ j i (cross (orientedDatum Γ) a s) =
      if j = s.swap a ∧ i = s then levelCrossing Γ a s else 0 := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [operatorEntry_apply, quiverRep, factorRep_cross_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [Pi.single_eq_same, Pi.single_eq_same, factorCrossOp, levelCrossing]
    split_ifs with hc
    · rw [hc, factorOp_self, Seq.swap_eq_self hc, rename_demazure_equiv _ (lo_ne_hi a),
        rename_rename, Equiv.symm_comp_self, rename_id_apply]
      rfl
    · rw [factorOp_of_ne _ hc, map_mul, rename_rename, rename_rename, seqPlace_swap hc,
        crossFactor, arrowFactor, map_pow, map_sub, aeval_X, aeval_X]
      have hid : ⇑((seqPlace i).trans (Equiv.swap (lo a) (hi a))).symm ∘
          ⇑(Equiv.swap (lo a) (hi a)) ∘ ⇑(seqPlace i) = id := by
        funext x
        simp
      rw [Function.comp_assoc, hid, rename_id_apply]
      simp [loVar, hiVar, map_pow, map_sub]
  · rw [LinearMap.zero_apply]
    by_cases hj : j = s.swap a
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (fun e => h ⟨rfl, e.symm⟩), map_zero, map_zero]
    · rw [Pi.single_eq_of_ne hj, map_zero]

variable (C : CartanDatum I) (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  (hC : ∀ x, C.pairing x x = 2)
include hC

/-- The divided difference at neighbours of equal colour is an operator of degree `-2`. -/
theorem demazure_mem_gradedOperators {a : Fin (Multiset.card ν - 1)} {s : Seq ν}
    (h : s (lo a) = s (hi a)) :
    Soergel.demazure (loVar a s) (hiVar a s) ∈
      gradedOperators C (seqWeight ν) (seqWord s) (seqWord s) (-2) := by
  classical
  have hne : loVar a s ≠ hiVar a s := fun e => lo_ne_hi a ((seqPlace s).symm.injective e)
  have hcol : ∀ x, (Equiv.swap (loVar a s) (hiVar a s) x).1 = x.1 := by
    intro x
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, loVar_fst, hiVar_fst, h]
    · rw [h2, loVar_fst, hiVar_fst, h]
    · rfl
  obtain ⟨σ, hσ⟩ := exists_levelPerm (seqWeight ν) hcol
  refine ⟨(mem_operators_iff C hC).2 ⟨fun p hp g => ?_, fun g => ?_⟩, ?_⟩
  · refine Soergel.demazure_invariant_mul hne ?_ g
    rw [hσ]
    exact hp σ
  · rw [Soergel.demazure_invariant_mul hne ?_ g]
    · exact dvd_mul_right _ _
    have hfil : entryRoots C (seqWeight ν) (seqWord s) =
        ∏ z ∈ (crossedPairs s).filter (fun z => z.1.1 ≠ z.2.1),
          (X z.2 - X z.1) ^ arrows C z.1.1 z.2.1 := by
      rw [entryRoots_seqWord, Finset.prod_filter_of_ne]
      intro z _ hz e
      exact hz (by rw [arrows_eq_zero C (by rw [e]; exact lt_irrefl _), pow_zero])
    rw [hfil, map_prod]
    refine Finset.prod_equiv ((Equiv.swap (loVar a s) (hiVar a s)).prodCongr
      (Equiv.swap (loVar a s) (hiVar a s)))
      (fun z => ?_) (fun z _ => ?_)
    · obtain ⟨x, y⟩ := z
      simp only [crossedPairs, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodCongr_apply,
        Prod.map_fst, Prod.map_snd, hcol, ne_eq, and_congr_left_iff]
      intro hxy
      have hx := seq_seqPlace s x
      have hy := seq_seqPlace s y
      have n1 : ¬(seqPlace s x = lo a ∧ seqPlace s y = hi a) := fun e =>
        hxy (by rw [← hx, ← hy, e.1, e.2, h])
      have n2 : ¬(seqPlace s x = hi a ∧ seqPlace s y = lo a) := fun e =>
        hxy (by rw [← hx, ← hy, e.1, e.2, h])
      simp only [loVar, hiVar, Equiv.swap_apply_def, Equiv.eq_symm_apply,
        apply_ite (seqPlace s), Equiv.apply_symm_apply]
      split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, lo_val, hi_val] at * <;> omega
    · simp [hcol, map_sub, map_pow]
  · have hd := mem_shiftMaps_of_shiftsDegree C (seqWord s) (seqWord s)
      (ShiftsDegree.demazure (R := ℝ) hne)
    simpa [operatorDegree] using hd

omit [Fintype I] hC in
/-- The degree of a crossing of different colours. -/
theorem pairing_eq_neg_arrows_add {x y : I} (h : x ≠ y) :
    C.pairing x y = -((arrows C x y : ℤ) + arrows C y x) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [pairing_eq_neg_arrows C h', arrows_eq_zero C (lt_asymm h')]
    simp
  · rw [show C.pairing x y = C.pairing y x from C.symm x y, pairing_eq_neg_arrows C h',
      arrows_eq_zero C (lt_asymm h')]
    simp

include hΓ in
/-- The operator of a crossing of different colours is an operator of the degree of the
crossing. -/
theorem levelCrossing_mem_gradedOperators (a : Fin (Multiset.card ν - 1)) (s : Seq ν) :
    levelCrossing Γ a s ∈ gradedOperators C (seqWeight ν) (seqWord s) (seqWord (s.swap a))
      (-C.pairing (s (lo a)) (s (hi a))) := by
  classical
  by_cases h : s (lo a) = s (hi a)
  · rw [levelCrossing, if_pos h, h, hC, Seq.swap_eq_self h]
    exact demazure_mem_gradedOperators C hC h
  obtain ⟨S, hS, hS', hi', hj'⟩ := crossedPairs_swap h
  have hp : ((X (hiVar a s) - X (loVar a s)) ^ arrows C (s (lo a)) (s (hi a)) :
      Pol (seqWeight ν)).IsHomogeneous (arrows C (s (lo a)) (s (hi a))) := by
    simpa using ((isHomogeneous_X ℝ (hiVar a s)).sub (isHomogeneous_X ℝ (loVar a s))).pow
      (arrows C (s (lo a)) (s (hi a)))
  rw [levelCrossing, if_neg h, hΓ _ _ h]
  refine ⟨(mem_operators_iff C hC).2 ⟨fun q _ g => ?_, fun g => ?_⟩, ?_⟩
  · simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul]
    ring
  · simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, entryRoots_seqWord,
      hi', hj', Finset.prod_insert hS, Finset.prod_insert hS', loVar_fst, hiVar_fst]
    exact ⟨(X (loVar a s) - X (hiVar a s)) ^ arrows C (s (hi a)) (s (lo a)) * g, by ring⟩
  · have hd := mem_shiftMaps_of_shiftsDegree C (seqWord s) (seqWord (s.swap a))
      ((ShiftsDegree.one (R := ℝ) (σ := Var (seqWeight ν))).smul hp)
    have he : operatorDegree C (seqWeight ν) (seqWord s) (seqWord (s.swap a))
        ((arrows C (s (lo a)) (s (hi a)) : ℤ) + 0) = -C.pairing (s (lo a)) (s (hi a)) := by
      rw [operatorDegree, natDegree_entryProduct_seqWord, natDegree_entryProduct_seqWord, hi', hj',
        Finset.sum_insert hS, Finset.sum_insert hS', loVar_fst, hiVar_fst,
        pairing_eq_neg_arrows_add C h]
      push_cast
      ring
    rw [he] at hd
    exact hd

include hΓ in
/-- The entries of a generator are operators of its degree. -/
theorem operatorEntry_gen_mem (c : I → I → ℤ) (hc : ∀ x y, c x y = C.pairing x y)
    (g : Gen ν) (j i : Seq ν) :
    operatorEntry Γ j i (mk (orientedDatum Γ) (FreeAlgebra.ι ℝ g)) ∈
      gradedOperators C (seqWeight ν) (seqWord i) (seqWord j) (genDegree c g) := by
  classical
  rcases g with s | ⟨a, s⟩ | ⟨a, s⟩
  · change operatorEntry Γ j i (idem (orientedDatum Γ) s) ∈ _
    rw [operatorEntry_idem]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact one_mem_gradedOperators C _
    · exact zero_mem _
  · change operatorEntry Γ j i (dot (orientedDatum Γ) a s) ∈ _
    rw [operatorEntry_dot]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have hd := smul_mem_gradedOperators C hC (one_mem_gradedOperators C (seqWord i))
        (isHomogeneous_X ℝ ((seqPlace i).symm a))
      simpa [genDegree, hc, hC] using hd
    · exact zero_mem _
  · change operatorEntry Γ j i (cross (orientedDatum Γ) a s) ∈ _
    rw [operatorEntry_cross]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simpa [genDegree, hc] using levelCrossing_mem_gradedOperators Γ C hΓ hC a i
    · exact zero_mem _

include hΓ in
/-- **The entries of an element of degree `N` are operators of degree `N`.** -/
theorem operatorEntry_mem_gradedOperators (c : I → I → ℤ) (hc : ∀ x y, c x y = C.pairing x y)
    {N : ℤ} {a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν}
    (ha : a ∈ grading c (orientedDatum Γ) ν N) (j i : Seq ν) :
    operatorEntry Γ j i a ∈ gradedOperators C (seqWeight ν) (seqWord i) (seqWord j) N := by
  induction ha using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    induction l generalizing j with
    | nil =>
      rw [List.map_nil, List.sum_nil, List.map_nil, List.prod_nil, operatorEntry_one]
      split_ifs with h
      · subst h
        exact one_mem_gradedOperators C _
      · exact zero_mem _
    | cons g l ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, operatorEntry_mul,
        add_comm (genDegree c g)]
      exact Submodule.sum_mem _ fun m _ => mul_mem_gradedOperators C hC (ih m)
        (operatorEntry_gen_mem Γ C hΓ hC c hc g j m)

end KLRAlgebra

end
