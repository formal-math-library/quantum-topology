/-
The graded dimension of the Nichols algebra of a large braiding.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.CartanType.Datum
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.CartanType.Divisibility
import Canon.RootSystem.ReducedWord
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The dimension of the Nichols algebra

Along a reduced word the geometric sums at the roots of the word divide the graded dimension, and
the quotient moved by the word belongs to the reflected braiding.  For a longest word this quotient
is in non-negative and in non-positive degrees, so it is one.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.wordDegreeHom`: the reflections of a word, on degrees.
* `GarsideBaxter.FiniteGeneration.Pointed.wordFactor`: the geometric sums of the roots of a word.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.hilbert_eq_prod`: the graded dimension.
* `GarsideBaxter.FiniteGeneration.Pointed.finrank_nullQuotient_eq_prod`: the dimension.
-/

noncomputable section

open AddMonoidAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [DecidableEq ι] [Fintype ι]

/-- The reflections along a word, on degrees. -/
def wordDegreeHom (q : ι → ι → k) (w : List ι) : (ι → ℤ) →+ (ι → ℤ) :=
  w.foldr (fun i φ => (reflectDegree q i).comp φ) (AddMonoidHom.id _)

/-- The product of the geometric sums at the roots of a word. -/
def wordFactor (q : ι → ι → k) : List ι → AddMonoidAlgebra ℤ (ι → ℤ)
  | [] => 1
  | i :: u => geomSum (Pi.single i 1) (orderOf (q i i)) *
      mapDomainRingHom ℤ (reflectDegree q i) (wordFactor q u)

variable {q : ι → ι → k}

/-- Braidings with the same diagram reflect degrees in the same way. -/
theorem HasSameDiagram.reflectDegree_eq {f : ι → ι → k} (h : HasSameDiagram f q) (i : ι) :
    reflectDegree f i = reflectDegree q i := by
  refine AddMonoidHom.ext fun v => funext fun b => ?_
  by_cases hb : b = i
  · subst hb
    simp only [reflectDegree_apply_self, h.stringLength_eq]
  · simp only [reflectDegree_apply_of_ne _ hb]

/-- The reflection of the group ring is an involution. -/
theorem mapDomain_reflectDegree_twice (i : ι) (f : AddMonoidAlgebra ℤ (ι → ℤ)) :
    mapDomainRingHom ℤ (reflectDegree q i) (mapDomainRingHom ℤ (reflectDegree q i) f) = f := by
  rw [← RingHom.comp_apply, ← mapDomainRingHom_comp,
    show (reflectDegree q i).comp (reflectDegree q i) = AddMonoidHom.id _ from
      AddMonoidHom.ext fun v => reflectDegree_reflectDegree v,
    mapDomainRingHom_id, RingHom.id_apply]

/-- Degree maps compose along concatenation. -/
theorem wordDegreeHom_append (u w : List ι) :
    wordDegreeHom q (u ++ w) = (wordDegreeHom q u).comp (wordDegreeHom q w) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change (reflectDegree q i).comp (wordDegreeHom q (u ++ w)) = _
    rw [ih]
    rfl

/-- The factor of a word extended by a letter. -/
theorem wordFactor_append_singleton (u : List ι) (i : ι) :
    wordFactor q (u ++ [i]) =
      wordFactor q u * geomSum (wordDegreeHom q u (Pi.single i 1)) (orderOf (q i i)) := by
  induction u with
  | nil =>
    simp only [List.nil_append, wordFactor, map_one, mul_one, one_mul]
    rfl
  | cons j u ih =>
    simp only [List.cons_append, wordFactor, ih, map_mul, mapDomain_geomSum]
    rw [mul_assoc]
    rfl

variable {C : QuantumGroup.CartanDatum ι}

/-- The reflection of the root lattice is that of degrees. -/
theorem coe_rootLatticeReflection (hC : C.cartan = stringMatrix q) (i : ι) (μ : ι →₀ ℤ) :
    ⇑(C.rootLatticeReflection i μ) = reflectDegree q i ⇑μ := by
  funext b
  rw [C.rootLatticeReflection_apply, Finsupp.sub_apply]
  by_cases hb : b = i
  · subst hb
    rw [Finsupp.single_eq_same, reflectDegree_apply_self, C.simpleCoroot_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ b), C.cartan_diag, hC,
      Finset.sum_congr rfl fun a ha => show μ a * stringMatrix q b a =
        -((stringLength q b a : ℤ) * μ a) by
          simp [stringMatrix, (Finset.ne_of_mem_erase ha).symm, mul_comm],
      Finset.sum_neg_distrib]
    ring
  · rw [reflectDegree_apply_of_ne q hb, Finsupp.single_eq_of_ne hb, sub_zero]

/-- The action of a word on the root lattice is that on degrees. -/
theorem coe_wordProd (hC : C.cartan = stringMatrix q) (w : List ι) (μ : ι →₀ ℤ) :
    ⇑(C.wordProd w μ) = wordDegreeHom q w ⇑μ := by
  induction w with
  | nil => rfl
  | cons i u ih =>
    rw [C.wordProd_cons, AddMonoidHom.comp_apply, coe_rootLatticeReflection hC, ih]
    rfl

/-- The product over the roots of a word. -/
theorem wordFactor_eq_prod (hC : C.cartan = stringMatrix q) (w : List ι) :
    wordFactor q w =
      ∏ r : Fin w.length, geomSum ⇑(C.wordRoot w r) (orderOf (q (w.get r) (w.get r))) := by
  induction w with
  | nil => rfl
  | cons i u ih =>
    rw [wordFactor, ih, map_prod]
    refine Eq.trans ?_ (Fin.prod_univ_succ (n := u.length) fun r =>
      geomSum ⇑(C.wordRoot (i :: u) r) (orderOf (q ((i :: u).get r) ((i :: u).get r)))).symm
    congr 1
    · rw [show ⇑(C.wordRoot (i :: u) 0) = Pi.single i (1 : ℤ) from funext fun b => by
        simp [QuantumGroup.CartanDatum.wordRoot, QuantumGroup.CartanDatum.wordProd,
          Finsupp.single_apply, Pi.single_apply, eq_comm]]
      rfl
    · refine Finset.prod_congr rfl fun r _ => ?_
      rw [mapDomain_geomSum, ← coe_rootLatticeReflection hC]
      congr 2

omit [DecidableEq ι] [Fintype ι] in
/-- A geometric sum in a positive degree lies in non-negative degrees, with constant term one. -/
theorem inNonnegCone_geomSum {v : ι → ℤ} (hv : 0 ≤ v) (hv0 : v ≠ 0) {N : ℕ} (hN : 0 < N) :
    InNonnegCone (geomSum v N) ∧ (geomSum v N).coeff 0 = 1 := by
  classical
  have hc : ∀ u, (geomSum v N).coeff u =
      ∑ n ∈ Finset.range N, if (n : ℤ) • v = u then 1 else 0 := fun u => by
    simp [geomSum, Finsupp.single_apply]
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [hc] at hu
    obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hv0
    intro b
    rw [← (ite_ne_right_iff.1 hn).1]
    exact mul_nonneg (Int.natCast_nonneg n) (hv b)
  · rw [hc, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hN) fun n _ hn => ?_]
    · simp
    · refine if_neg fun h => ?_
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hv0
      have h1 := congrFun h a
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at h1
      exact h1.elim hn ha

variable [CharZero k] [Module.Finite k (NullQuotient q)]

omit [CharZero k] in
/-- The geometric sums of a reduced word lie in non-negative degrees, with constant term one. -/
theorem inNonnegCone_wordFactor (hC : C.cartan = stringMatrix q) {w : List ι}
    (hw : C.IsReducedWord w) :
    InNonnegCone (wordFactor q w) ∧ (wordFactor q w).coeff 0 = 1 := by
  rw [wordFactor_eq_prod hC]
  refine Finset.prod_induction _
    (fun f : AddMonoidAlgebra ℤ (ι → ℤ) => InNonnegCone f ∧ f.coeff 0 = 1)
    (fun f g hf hg => ⟨hf.1.mul hg.1, by rw [hf.1.coeff_mul_zero hg.1, hf.2, hg.2, one_mul]⟩)
    ⟨fun v hv => ?_, by simp [one_def]⟩ fun r _ => inNonnegCone_geomSum
      (Finsupp.coe_le_coe.2 (QuantumGroup.CartanDatum.IsReducedWord.wordRoot_nonneg C hw r))
      (fun h => C.wordRoot_ne_zero w r
        (DFunLike.coe_injective (h.trans Finsupp.coe_zero.symm))) (orderOf_diag_pos _)
  rw [one_def, coeff_single, Finsupp.single_apply] at hv
  exact (ite_ne_right_iff.1 hv).1.le

omit [CharZero k] in
/-- The geometric sum at a simple root is coprime to those of the roots of a word which stays
reduced after it. -/
theorem geomSum_dvd_of_dvd_wordFactor_mul (hC : C.cartan = stringMatrix q) {i : ι} {u : List ι}
    (hiu : C.IsReducedWord (i :: u)) {X : AddMonoidAlgebra ℤ (ι → ℤ)}
    (h : geomSum (Pi.single i 1) (orderOf (q i i)) ∣ wordFactor q u * X) :
    geomSum (Pi.single i 1) (orderOf (q i i)) ∣ X := by
  have hu : C.IsReducedWord u :=
    QuantumGroup.CartanDatum.IsReducedWord.of_append_right C (u := [i]) hiu
  rw [wordFactor_eq_prod hC] at h
  -- every root of the word has a positive coordinate away from the index
  have hroot : ∀ r : Fin u.length, ∃ a, a ≠ i ∧ C.wordRoot u r a ≠ 0 := fun r => by
    by_contra! hall
    refine C.wordRoot_ne_zero u r (Finsupp.ext fun b => ?_)
    by_cases hb : b = i
    · subst hb
      have h1 : 0 ≤ C.wordRoot u r b :=
        Finsupp.le_def.1 (QuantumGroup.CartanDatum.IsReducedWord.wordRoot_nonneg C hu r) b
      have h2 : 0 ≤ C.wordRoot (b :: u) r.succ b :=
        Finsupp.le_def.1 (QuantumGroup.CartanDatum.IsReducedWord.wordRoot_nonneg C hiu r.succ) b
      rw [show C.wordRoot (b :: u) r.succ = C.rootLatticeReflection b (C.wordRoot u r) by
          rw [QuantumGroup.CartanDatum.wordRoot, QuantumGroup.CartanDatum.wordRoot, Fin.val_succ,
            List.take_succ_cons, C.wordProd_cons]
          rfl,
        coe_rootLatticeReflection hC, reflectDegree_apply_self,
        Finset.sum_eq_zero fun a ha => by rw [hall a (Finset.ne_of_mem_erase ha), mul_zero]] at h2
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    · simpa using hall b hb
  have hN : ∀ a, 0 < orderOf (q a a) := fun a => orderOf_diag_pos a
  suffices ∀ s : Finset (Fin u.length), geomSum (Pi.single i 1) (orderOf (q i i)) ∣
      (∏ r ∈ s, geomSum ⇑(C.wordRoot u r) (orderOf (q (u.get r) (u.get r)))) * X →
      geomSum (Pi.single i 1) (orderOf (q i i)) ∣ X from this _ h
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    intro h'
    rw [Finset.prod_insert hr, mul_assoc] at h'
    refine ih (geomSum_dvd_of_dvd_mul (hN _) (by simp) (fun n hn => ?_) h')
    obtain ⟨a, ha, hne⟩ := hroot r
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hn
    have := congrFun hm a
    simp only [Pi.smul_apply, Pi.single_eq_of_ne ha, smul_eq_mul, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hne

/-- **The factor of a reduced word**, and the reflected braiding. -/
theorem exists_eq_wordFactor_mul (hC : C.cartan = stringMatrix q)
    {w : List ι} (hw : C.IsReducedWord w) {f : ι → ι → k} (hf : IsLargeBraiding f)
    (hfin : Module.Finite k (NullQuotient f)) (hfq : HasSameDiagram f q) :
    ∃ F f', (IsLargeBraiding f' ∧ Module.Finite k (NullQuotient f') ∧ HasSameDiagram f' q) ∧
      hilbert f = wordFactor q w * F ∧
      hilbert f' =
        wordFactor q w.reverse * mapDomainRingHom ℤ (wordDegreeHom q w.reverse) F := by
  induction w generalizing f with
  | nil =>
    refine ⟨hilbert f, f, ⟨hf, hfin, hfq⟩, by simp [wordFactor], ?_⟩
    simp [wordFactor, wordDegreeHom, mapDomainRingHom_id]
  | cons i u ih =>
    have hu : C.IsReducedWord u :=
      QuantumGroup.CartanDatum.IsReducedWord.of_append_right C (u := [i]) hw
    obtain ⟨hfin', K, -, -, -, hK, hK'⟩ := exists_hilbert_factor (i := i) hf
    have hd := hasSameDiagram_reflect hf i
    obtain ⟨F, f', hf', hF, hF'⟩ := ih hu (isLargeBraiding_reflect hf i) hfin'
      ⟨fun a => (hd.1 a).trans (hfq.1 a), fun a b => (hd.2 a b).trans (hfq.2 a b)⟩
    set R := mapDomainRingHom ℤ (reflectDegree q i)
    set G := geomSum (Pi.single i (1 : ℤ)) (orderOf (q i i))
    have hK2 : hilbert (reflect f i) = G * R K := by
      rw [hK', hfq.1 i, hfq.reflectDegree_eq i]
      rfl
    obtain ⟨F₂, rfl⟩ : G ∣ F :=
      geomSum_dvd_of_dvd_wordFactor_mul hC hw ⟨R K, by rw [← hF, hK2]⟩
    have hG0 : G ≠ 0 := fun h => by
      have := (inNonnegCone_geomSum (v := Pi.single i (1 : ℤ)) (Pi.single_nonneg.2 zero_le_one)
        (by simp) (orderOf_diag_pos (q := q) i)).2
      rw [show geomSum (Pi.single i (1 : ℤ)) (orderOf (q i i)) = 0 from h] at this
      simp at this
    have hRK : R K = wordFactor q u * F₂ := by
      refine mul_left_cancel₀ hG0 ?_
      rw [← hK2, hF]
      ring
    refine ⟨R F₂, f', hf', ?_, ?_⟩
    · rw [hK, hfq.1 i, ← mapDomain_reflectDegree_twice (q := q) i K, hRK, map_mul, wordFactor,
        mul_assoc]
    · rw [hF', List.reverse_cons, wordFactor_append_singleton, wordDegreeHom_append,
        mapDomainRingHom_comp, RingHom.comp_apply, map_mul, mapDomain_geomSum, mul_assoc,
        show mapDomainRingHom ℤ (wordDegreeHom q [i]) (R F₂) = F₂ from
          mapDomain_reflectDegree_twice i F₂]

/-- **The graded dimension**: the product of the geometric sums at the positive roots. -/
theorem hilbert_eq_prod (hq : IsLargeBraiding q) (hC : C.cartan = stringMatrix q) {w : List ι}
    (hw : C.IsLongestWord w) :
    hilbert q =
      ∏ r : Fin w.length, geomSum ⇑(C.wordRoot w r) (orderOf (q (w.get r) (w.get r))) := by
  classical
  have hrev := QuantumGroup.CartanDatum.IsLongestWord.reverse C hw
  obtain ⟨F, f', ⟨hf', hfin', -⟩, hF, hF'⟩ :=
    exists_eq_wordFactor_mul hC hw.1 hq inferInstance ⟨fun _ => rfl, fun _ _ => rfl⟩
  set φ := wordDegreeHom q w.reverse with hφ
  have hcone : InNonnegCone F := by
    obtain ⟨h1, h2⟩ := inNonnegCone_wordFactor hC hw.1
    exact inNonnegCone_of_mul h1 (by rw [h2]; exact one_ne_zero)
      (hF ▸ fun v hv => (nonneg_of_coeff_hilbert v).2 hv)
  have hcone' : InNonnegCone (mapDomainRingHom ℤ φ F) := by
    obtain ⟨h1, h2⟩ := inNonnegCone_wordFactor hC hrev.1
    exact inNonnegCone_of_mul h1 (by rw [h2]; exact one_ne_zero)
      (hF' ▸ fun v hv => (nonneg_of_coeff_hilbert (q := f') v).2 hv)
  have hφinj : Function.Injective φ := fun a b hab => by
    have := C.wordProd_injective w.reverse (a₁ := Finsupp.equivFunOnFinite.symm a)
      (a₂ := Finsupp.equivFunOnFinite.symm b) (DFunLike.coe_injective (by
        rw [coe_wordProd hC, coe_wordProd hC]; simpa using hab))
    exact Finsupp.equivFunOnFinite.symm.injective this
  have hF1 : F = 1 := by
    have hsupp : ∀ v, F.coeff v ≠ 0 → v = 0 := fun v hv => by
      have hpos : 0 ≤ φ v := hcone' (φ v) (by
        change (mapDomain φ F).coeff (φ v) ≠ 0
        rwa [coeff_mapDomain, Finsupp.mapDomain_apply hφinj])
      have hneg := QuantumGroup.CartanDatum.IsLongestWord.wordProd_nonpos C hrev
        (b := Finsupp.equivFunOnFinite.symm v) (Finsupp.coe_le_coe.1 (by simpa using hcone v hv))
      have hneg' : φ v ≤ 0 := fun b => by
        simpa [coe_wordProd hC] using Finsupp.le_def.1 hneg b
      exact hφinj ((le_antisymm hneg' hpos).trans (map_zero φ).symm)
    have h0 : F.coeff 0 = 1 := by
      have := coeff_hilbert_zero (q := q)
      rw [hF, (inNonnegCone_wordFactor hC hw.1).1.coeff_mul_zero hcone,
        (inNonnegCone_wordFactor hC hw.1).2, one_mul] at this
      exact this
    refine AddMonoidAlgebra.ext (Finsupp.ext fun v => ?_)
    rw [one_def, coeff_single, Finsupp.single_apply]
    by_cases hv : v = 0
    · rw [hv, if_pos rfl, h0]
    · rw [if_neg (Ne.symm hv)]
      exact of_not_not fun h => hv (hsupp v h)
  rw [hF, hF1, mul_one, wordFactor_eq_prod hC]

/-- **The dimension of the Nichols algebra.** -/
theorem finrank_nullQuotient_eq_prod (hq : IsLargeBraiding q) (hC : C.cartan = stringMatrix q)
    {w : List ι} (hw : C.IsLongestWord w) :
    Module.finrank k (NullQuotient q) =
      ∏ r : Fin w.length, orderOf (q (w.get r) (w.get r)) := by
  have h : TrivSqZeroExt.fst (momentHom (0 : (ι → ℤ) →+ ℤ) (hilbert q)) =
      ∏ r : Fin w.length, (orderOf (q (w.get r) (w.get r)) : ℤ) := by
    rw [hilbert_eq_prod hq hC hw, map_prod]
    refine (map_prod (TrivSqZeroExt.fstHom ℤ ℤ ℤ) _ _).trans ?_
    exact Finset.prod_congr rfl fun r _ => fst_momentHom_geomSum _ _ _
  rw [fst_momentHom, Finsupp.sum_of_support_subset _ (s := (finite_ne_bot q).toFinset) (fun v hv =>
    ?_) _ fun _ _ => rfl, ← finrank_nullQuotient, ← Nat.cast_prod, Nat.cast_inj] at h
  · exact h
  · rw [Set.Finite.mem_toFinset]
    intro hbot
    refine Finsupp.mem_support_iff.1 hv ?_
    rw [hilbert_apply, Submodule.finrank_eq_zero.2 hbot, Nat.cast_zero]

end GarsideBaxter.FiniteGeneration.Pointed
