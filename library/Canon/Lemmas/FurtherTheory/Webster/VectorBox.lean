import Canon.Lemmas.FurtherTheory.Webster.BoxIdempotent
import Canon.Lemmas.FurtherTheory.Webster.DistinctLabels
import Canon.Lemmas.FurtherTheory.Webster.VectorLetters
import Canon.Lemmas.FloerLinks.Webster.PairClass

/-!
# The module of a cap of the vector representation

The box of a cap whose left end has the label of the vector representation of `𝔰𝔩_(n + 1)` has the
strands `0, …, n - 1` in order. Every crossing from this arrangement leads to one in which a strand
can be pulled to the left of all others, or through the right end of the cap, and the dots on it are
double crossings. So the module `L_λ` of the cap is one-dimensional.

## Main results

* `FurtherTheory.WebsterCups.finrank_piece_pairObj`: the module of a pair whose box has a character.
* `FurtherTheory.WebsterCups.finrank_piece_pairObj_vector`: the case of the vector representation.
-/

universe u v

namespace FurtherTheory.WebsterCups

open CategoryTheory KLR KLR.CupCap QuantumGroup FoamCat.Webster Webster
open KhovanovStudies.WebsterCupWord
open KLRAlgebra (lo hi)

/-- A box whose entries are at most `1` is not shifted. -/
theorem boxShift_eq_zero {I : Type u} {C : CartanDatum I} {w : List I} {lam : I → ℕ}
    (h : ∀ p ∈ extremalSequence C w fun i => (lam i : ℤ), p.2 ≤ 1) : boxShift C w lam = 0 := by
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le (h p hp)), mul_zero]

/-- The box of a pair whose entries are at most `1` is the straight diagram with its letters as
strands between the red ends. -/
theorem exists_boxIdem_eq_idem {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) {w : List I} {lam : I → ℕ} (mu : I → ℕ)
    (h : ∀ p ∈ extremalSequence C w fun i => (lam i : ℤ), p.2 ≤ 1) :
    ∃ s : StendhalTriple ![lam, mu] (content C w lam),
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (content C w lam) ∧
      List.ofFn s.seq.1 = strandLetters C w (fun i => (lam i : ℤ)) ∧
      boxIdem C Q w lam mu = TensorProductAlgebra.idem Q ![lam, mu] s := by
  set L := extremalSequence C w fun i => (lam i : ℤ)
  obtain ⟨s, hs, hidem⟩ := KLRAlgebra.exists_dividedSeqIdem_eq_idem Q (strandEntries L)
    fun p hp => by
      obtain ⟨hp, hp0⟩ := List.mem_filter.1 hp
      have := h p hp
      have : p.2 ≠ 0 := by simpa using hp0
      omega
  let box : (Σ' g : Multiset I, KLRAlgebra Q g) →
      Σ' g : Multiset I, TensorProductAlgebra Q (capPair ![lam, mu] (0 : Fin 1)) g :=
    fun d => ⟨d.1, TensorProductAlgebra.flip Q _ (boxHom ![lam, mu] (0 : Fin 1) _ Q d.2)⟩
  have h1 : capBox C Q ![lam, mu] (0 : Fin 1) w = box (seqData Q (strandEntries L)) :=
    (capBox_eq_boxHom C Q ![lam, mu] 0 w).trans (congrArg box (seqData_strandEntries Q L).symm)
  have h2 : box (seqData Q (strandEntries L)) =
      ⟨_, TensorProductAlgebra.idem Q _ (between ![lam, mu] (0 : Fin 1) s)⟩ :=
    congrArg (PSigma.mk _) ((congrArg (fun x => TensorProductAlgebra.flip Q _
      (boxHom ![lam, mu] (0 : Fin 1) _ Q x)) hidem).trans ((congrArg (fun x =>
        TensorProductAlgebra.flip Q _ (TensorProductAlgebra.mk Q _ x)) (betweenHom_idem s)).trans
          (TensorProductAlgebra.flip_idem Q _ _)))
  have key : ∀ {g g' : Multiset I} {e : TensorProductAlgebra Q ![lam, mu] g} {t : KLRAlgebra.Seq g'},
      (⟨g, e⟩ : Σ' g : Multiset I, TensorProductAlgebra Q ![lam, mu] g) =
        ⟨g', TensorProductAlgebra.idem Q _ (between ![lam, mu] (0 : Fin 1) t)⟩ →
      ∃ s : StendhalTriple ![lam, mu] g, (s.kappa 0 : ℕ) = 0 ∧
        (s.kappa 1 : ℕ) = Multiset.card g ∧ List.ofFn s.seq.1 = List.ofFn t.1 ∧
          e = TensorProductAlgebra.idem Q ![lam, mu] s := by
    rintro g g' e t h
    obtain rfl : g = g' := congrArg PSigma.fst h
    exact ⟨between ![lam, mu] (0 : Fin 1) t, rfl, rfl, rfl, eq_of_heq (PSigma.mk.inj h).2⟩
  obtain ⟨t, h3, h4, h5, h6⟩ := key (h1.trans h2)
  exact ⟨t, h3, h4, h5.trans hs, h6⟩

/-- The Cartan integers of type `A`. -/
theorem cartan_typeA {n : ℕ} (i j : Fin n) : (CartanDatum.typeA n).cartan i j =
    if (i : ℕ) = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by
  simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Fin.ext_iff]

section Vector

variable {n : ℕ} {k : Type v} [Field k] {Q : Fin n → Fin n → MvPolynomial (Fin 2) k}
  {lam mu : Fin n → ℕ} {ν : Multiset (Fin n)} {s₀ : StendhalTriple ![lam, mu] ν}

/-- The crossings of neighbours lead to an arrangement that is zero. -/
theorem idem_swap_eq_zero (hQ : IsParameterPolynomials (CartanDatum.typeA n) Q)
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0) (h0 : (s₀.kappa 0 : ℕ) = 0)
    (h1 : (s₀.kappa 1 : ℕ) = Multiset.card ν) (hs : ∀ a, (s₀.seq a : ℕ) = a)
    (a : Fin (Multiset.card ν - 1)) :
    TensorProductAlgebra.idem Q ![lam, mu] (s₀.swap a) = 0 := by
  have ha := a.isLt
  have hp : (s₀.swap a).seq ⟨a, by omega⟩ = s₀.seq (hi a) :=
    congrArg s₀.seq (Equiv.swap_apply_left _ _)
  refine idem_eq_zero_of_free hQ a (by omega) _ h0 (fun m hm => ?_) ?_ fun q hq => ?_
  · obtain rfl := Fin.eq_one_of_ne_zero m hm
    show (a : ℕ) < s₀.kappa 1
    omega
  · rw [hp]
    show lam _ = 0
    rw [hlam, hs, if_neg (by simp)]
  · rw [hp, show (s₀.swap a).seq q = s₀.seq q from congrArg s₀.seq
      (Equiv.swap_apply_of_ne_of_ne (fun e => by simp [e] at hq) fun e => by simp [e] at hq),
      cartan_typeA, hs, hs, KLRAlgebra.hi_val, if_neg (by omega), if_neg (by omega)]

/-- A dot on the straight diagram is zero. -/
theorem mk_dot_eq_zero (hQ : IsParameterPolynomials (CartanDatum.typeA n) Q)
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0) (h0 : (s₀.kappa 0 : ℕ) = 0)
    (h1 : (s₀.kappa 1 : ℕ) = Multiset.card ν) (hs : ∀ a, (s₀.seq a : ℕ) = a) :
    ∀ (p : ℕ) (hp : p < Multiset.card ν),
      TensorProductAlgebra.mk Q ![lam, mu] (StendhalAlgebra.dot Q _ ⟨p, hp⟩ s₀) = 0
  | 0, hp => by
    obtain ⟨t, h⟩ := s₀.exists_step 0 (by omega) fun m hm => Fin.lt_def.2 (by
      obtain rfl := Fin.eq_one_of_ne_zero m hm.ne'
      omega)
    have ht : t.IsViolated := ⟨⟨0, hp⟩, fun m => by
      fin_cases m
      · exact (Nat.succ_pos _).trans_eq h.kappa_eq.symm
      · rw [h.kappa_eq_of_ne (by simp)]
        exact hp.trans_eq h1.symm⟩
    have h2 := TensorProductAlgebra.mk_dot_pow_mul_idem_eq_zero Q ![lam, mu] h ht
    have h3 : h.strand = ⟨0, hp⟩ := Fin.ext h0
    have h4 : (![lam, mu] : Fin 2 → Fin n → ℕ) 0 (s₀.seq h.strand) = 1 := by
      show lam _ = 1
      rw [hlam, hs, h3, if_pos rfl]
    rwa [h4, pow_one, StendhalAlgebra.dot_mul_idem, h3] at h2
  | p + 1, hp => by
    let a : Fin (Multiset.card ν - 1) := ⟨p, by omega⟩
    have hadj : s₀.Adjacent a := fun m => by
      fin_cases m
      · exact fun e => absurd (h0.symm.trans e) (by simp)
      · exact fun e => absurd (h1.symm.trans e) (by simp [a]; omega)
    have hne : s₀.seq (lo a) ≠ s₀.seq (hi a) := fun e => by
      have := congrArg Fin.val e
      rw [hs, hs] at this
      simp at this
    have h2 := congrArg (TensorProductAlgebra.mk Q ![lam, mu])
      (StendhalAlgebra.cross_mul_cross_of_ne Q ![lam, mu] hadj hne)
    have hc : (CartanDatum.typeA n).cartan (s₀.seq (hi a)) (s₀.seq (lo a)) = -1 := by
      rw [cartan_typeA, hs, hs, if_neg (by simp), if_pos (by simp)]
    rw [← StendhalAlgebra.idem_mul_cross Q _ a s₀ hadj, ← mul_assoc, map_mul, map_mul,
      TensorProductAlgebra.mk_idem, idem_swap_eq_zero hQ hlam h0 h1 hs, mul_zero, zero_mul,
      KLRAlgebra.map_evalTwo, show TensorProductAlgebra.mk Q ![lam, mu]
        (StendhalAlgebra.dot Q _ (lo a) s₀) = 0 from mk_dot_eq_zero hQ hlam h0 h1 hs p (by omega),
      evalTwo_zero_left hQ, hc, ← map_pow, ← map_mul] at h2
    have hu := hQ.isUnit_coeff_single_one hne
    rw [hc] at hu
    have h3 := (smul_eq_zero.1 h2.symm).resolve_left hu.ne_zero
    rwa [neg_neg, Int.toNat_one, pow_one, StendhalAlgebra.idem_mul_dot] at h3

end Vector

section Line

open FloerLinks.Webster

variable {I : Type u} {C : CartanDatum I} {D : ℕ} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I}
  {lam mu : I → ℕ} {s₀ : StendhalTriple ![lam, mu] (content C w lam)}
  (hbox : boxIdem C Q w lam mu = TensorProductAlgebra.idem Q ![lam, mu] s₀)
  (h1 : (s₀.kappa 1 : ℕ) = Multiset.card (content C w lam))
  {χ : Block C Q w lam mu →ₐ[k] k} (hχ : χ (TensorProductAlgebra.idem Q ![lam, mu] s₀) = 1)

omit [Fact (IsParameterPolynomials C Q)] in
include hχ in
/-- A character of one arrangement is zero on the others. -/
theorem character_idem_of_ne {t : StendhalTriple ![lam, mu] (content C w lam)} (ht : t ≠ s₀) :
    χ (TensorProductAlgebra.idem Q ![lam, mu] t) = 0 := by
  have h := congrArg χ (TensorProductAlgebra.idem_mul_idem_of_ne Q ![lam, mu] ht)
  rwa [map_mul, hχ, mul_one, map_zero] at h

include hbox h1 hχ in
/-- A character of the box is zero on what is killed. -/
theorem span_killed_le_ker : Submodule.span (Block C Q w lam mu)
    (killed C Q D w lam mu : Set (Block C Q w lam mu)) ≤ RingHom.ker χ := by
  refine Submodule.span_le.2 ?_
  rintro z (rfl | ⟨t, ht, -, y, -, rfl⟩)
  · show χ _ = 0
    rw [map_sub, map_one, hbox, hχ, sub_self]
  · show χ _ = 0
    rw [map_mul, map_mul, character_idem_of_ne hχ fun e => (e ▸ ht).ne h1, zero_mul, zero_mul]

include hbox h1 hχ in
/-- When the other generating diagrams from the box are zero or killed, all elements are scalars
modulo what is killed. -/
theorem sub_algebraMap_mem_span_killed
    (hdot : ∀ a, TensorProductAlgebra.mk Q ![lam, mu] (StendhalAlgebra.dot Q _ a s₀) = 0)
    (hcross : ∀ a h, TensorProductAlgebra.mk Q ![lam, mu] (StendhalAlgebra.cross Q _ a s₀ h) = 0)
    (hup : ∀ (m : Fin 2) (t : StendhalTriple ![lam, mu] (content C w lam)) (h : s₀.Step m t),
      TensorProductAlgebra.mk Q ![lam, mu] (StendhalAlgebra.up Q _ h) = 0)
    (hdown : ∀ (m : Fin 2) (t : StendhalTriple ![lam, mu] (content C w lam)), t.Step m s₀ →
      (t.kappa 1 : ℕ) < Multiset.card (content C w lam)) (x : Block C Q w lam mu) :
    x - algebraMap k _ (χ x) ∈ Submodule.span (Block C Q w lam mu)
      (killed C Q D w lam mu : Set (Block C Q w lam mu)) := by
  set K : Submodule (Block C Q w lam mu) (Block C Q w lam mu) := Submodule.span _
    (killed C Q D w lam mu : Set (Block C Q w lam mu)) with hK
  let S : Subalgebra k (Block C Q w lam mu) :=
    { carrier := {x | x - algebraMap k _ (χ x) ∈ K}
      mul_mem' := fun {x y} hx hy => by
        have h := K.add_mem (K.smul_mem x hy) (K.smul_mem (algebraMap k _ (χ y)) hx)
        rw [smul_eq_mul, smul_eq_mul, mul_sub, mul_sub, ← Algebra.commutes (χ y) x,
          sub_add_sub_cancel, ← map_mul, mul_comm (χ y)] at h
        show x * y - algebraMap k _ (χ (x * y)) ∈ K
        rwa [map_mul]
      add_mem' := fun {x y} hx hy => by
        have h := K.add_mem hx hy
        rw [sub_add_sub_comm, ← map_add, ← map_add] at h
        exact h
      algebraMap_mem' := fun r => by
        show _ - _ ∈ K
        rw [AlgHom.commutes]
        simp }
  have hS : ∀ y ∈ K, y ∈ S := fun y hy => by
    have h : χ y = 0 := span_killed_le_ker hbox h1 hχ hy
    show y - algebraMap k _ (χ y) ∈ K
    rwa [h, map_zero, sub_zero]
  have h1e : 1 - TensorProductAlgebra.idem Q ![lam, mu] s₀ ∈ K :=
    Submodule.subset_span (Or.inl (by rw [hbox]; rfl))
  have hbottom : ∀ (s : StendhalTriple ![lam, mu] (content C w lam)) (y : Block C Q w lam mu),
      y * TensorProductAlgebra.idem Q ![lam, mu] s = y → s ≠ s₀ → y ∈ S := fun s y hy hs => by
    have h0 : y * TensorProductAlgebra.idem Q ![lam, mu] s₀ = 0 := by
      rw [← hy, mul_assoc, TensorProductAlgebra.idem_mul_idem_of_ne Q _ hs, mul_zero]
    have h := K.smul_mem y h1e
    rw [smul_eq_mul, mul_sub, mul_one, h0, sub_zero] at h
    exact hS y h
  obtain ⟨y, rfl⟩ := TensorProductAlgebra.mk_surjective Q ![lam, mu] x
  refine StendhalAlgebra.mem_of_generators Q ![lam, mu]
    (S.comap (TensorProductAlgebra.mk Q ![lam, mu])) (fun s => ?_) (fun a s => ?_)
    (fun a s h => ?_) (fun m s t h => ?_) (fun m s t h => ?_) y
  · by_cases hs : s = s₀
    · subst hs
      have h := S.sub_mem S.one_mem (hS _ h1e)
      rwa [sub_sub_cancel] at h
    · exact hbottom s _ (TensorProductAlgebra.idem_mul_idem Q _ s) hs
  · by_cases hs : s = s₀
    · subst hs
      exact (Subalgebra.mem_comap _ _ _).2 (hdot a ▸ S.zero_mem)
    · exact hbottom s _ ((map_mul _ _ _).symm.trans
        (congrArg _ (StendhalAlgebra.dot_mul_idem Q _ a s))) hs
  · by_cases hs : s = s₀
    · subst hs
      exact (Subalgebra.mem_comap _ _ _).2 (hcross a h ▸ S.zero_mem)
    · exact hbottom s _ ((map_mul _ _ _).symm.trans
        (congrArg _ (StendhalAlgebra.cross_mul_idem Q _ a s h))) hs
  · by_cases hs : s = s₀
    · subst hs
      exact (Subalgebra.mem_comap _ _ _).2 (hup m t h ▸ S.zero_mem)
    · exact hbottom s _ ((map_mul _ _ _).symm.trans
        (congrArg _ (StendhalAlgebra.up_mul_idem Q _ h))) hs
  · by_cases hs : t = s₀
    · subst hs
      refine hS _ (Submodule.subset_span (Or.inr ⟨s, hdown m s h, _, _,
        TensorProductAlgebra.mk_mem_grading Q _ _ _
          (StendhalAlgebra.down_mem_grading Q ![lam, mu] (form C D) (symmetrizer C D) h), ?_⟩))
      rw [hbox, TensorProductAlgebra.idem, TensorProductAlgebra.idem, ← map_mul, ← map_mul,
        StendhalAlgebra.idem_mul_down_mul_idem]
      rfl
    · exact hbottom t _ ((map_mul _ _ _).symm.trans
        (congrArg _ (StendhalAlgebra.down_mul_idem Q _ h))) hs

include hbox h1 hχ in
/-- The module of a pair is then the line of the character, in degree `0`. -/
theorem finrank_piece_pairObj (hσ : boxShift C w lam = 0)
    (hspan : ∀ x : Block C Q w lam mu, x - algebraMap k _ (χ x) ∈ Submodule.span
      (Block C Q w lam mu) (killed C Q D w lam mu : Set (Block C Q w lam mu)))
    (s : StendhalTriple ![lam, mu] (content C w lam)) (d : ℤ) [Decidable (d = 0 ∧ s = s₀)] :
    Module.finrank k ((piece C Q D ![lam, mu] s d).obj (pairObj C D Q w lam mu)) =
      if d = 0 ∧ s = s₀ then 1 else 0 := by
  let P := pieceSubspace C Q D ![lam, mu] s d (pairObj C D Q w lam mu)
  let v := pairClass C D Q w lam mu 1
  have hmul : ∀ x, pairClass C D Q w lam mu x = χ x • v := fun x => by
    have h := (pairClass_eq_zero C D Q w lam mu).2 (hspan x)
    rwa [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, sub_eq_zero] at h
  have hv : v ≠ 0 := fun e => by
    have h : χ 1 = 0 := span_killed_le_ker hbox h1 hχ ((pairClass_eq_zero C D Q w lam mu).1 e)
    exact one_ne_zero ((map_one χ).symm.trans h)
  have hdeg : ∀ r : k, ofVector (r • v) ∈ (pairObj C D Q w lam mu).obj.deg 0 := fun r =>
    (mem_pairObj_deg C D Q w lam mu).2 ⟨r • 1, Submodule.smul_mem _ _ (by
      rw [hσ, Nat.cast_zero, mul_zero, add_zero]
      exact TensorProductAlgebra.one_mem_grading Q _ _ _), map_smul _ _ _⟩
  show Module.finrank k P = _
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have : P = Submodule.span k {v} := by
      refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨?_, ?_⟩)
      · obtain ⟨z, rfl⟩ := pairClass_surjective C D Q w lam mu x
        exact Submodule.mem_span_singleton.2 ⟨χ z, (hmul z).symm⟩
      · have := hdeg 1
        rwa [one_smul] at this
      · refine (smul_pairClass C D Q w lam mu _ _).trans ?_
        rw [mul_one, hmul, hχ, one_smul]
    rw [this, finrank_span_singleton hv]
  · have : P = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      obtain ⟨z, rfl⟩ := pairClass_surjective C D Q w lam mu x
      by_cases hs : s = s₀
      · have hd : d ≠ 0 := fun e => h ⟨e, hs⟩
        have h3 := hdeg (χ z)
        rw [← hmul] at h3
        exact (GradedModule.component_of_mem _ hx.1).symm.trans
          (GradedModule.component_of_mem_ne (pairObj C D Q w lam mu).obj.isInternal h3 hd.symm)
      · have h3 := hx.2.symm.trans (smul_pairClass C D Q w lam mu _ _)
        rw [hmul, hmul, map_mul, character_idem_of_ne hχ hs, zero_mul, zero_smul] at h3
        rw [hmul]
        exact h3
    rw [this, finrank_bot]

end Line

/-- **The module of a cap of the vector representation of `𝔰𝔩_(n + 1)` is a line**: it sits in
degree `0`, at the arrangement with the strands `0, …, n - 1` in order between the red ends. -/
theorem finrank_piece_pairObj_vector {n : ℕ} {k : Type v} [Field k] (D : ℕ)
    (Q : Fin n → Fin n → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA n) Q)]
    {w : List (Fin n)} (hw : (CartanDatum.typeA n).IsLongestWord w) {lam mu : Fin n → ℕ}
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0)
    (hmu : ∀ i : Fin n, (i : ℕ) + 1 = n → 1 ≤ mu i)
    (s : StendhalTriple ![lam, mu] (content (CartanDatum.typeA n) w lam)) (d : ℤ) :
    Module.finrank k ((piece (CartanDatum.typeA n) Q D ![lam, mu] s d).obj
        (FloerLinks.Webster.pairObj (CartanDatum.typeA n) D Q w lam mu)) =
      if d = 0 ∧ (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = n ∧ ∀ a, (s.seq.1 a : ℕ) = a
        then 1 else 0 := by
  classical
  have hQ : IsParameterPolynomials (CartanDatum.typeA n) Q := Fact.out
  obtain ⟨h1, hL⟩ := strandLetters_vector hw hlam
  obtain ⟨s₀, hk0, hk1, hs, hbox⟩ := exists_boxIdem_eq_idem Q mu h1
  rw [hL] at hs
  have hcard : Multiset.card (content (CartanDatum.typeA n) w lam) = n := by
    simpa using congrArg List.length hs
  have hseq : ∀ a, (s₀.seq a : ℕ) = a := fun a => by
    have h := congrArg (fun L : List (Fin n) => L[(a : ℕ)]?) hs
    simp only [List.getElem?_ofFn, a.isLt, dif_pos] at h
    rw [List.getElem?_eq_getElem (by simpa using a.isLt.trans_eq hcard), List.getElem_finRange] at h
    exact congrArg Fin.val (Option.some_injective _ h)
  have hright : ∀ t, ¬ s₀.Step 1 t := fun t h => by
    have h2 : (t.kappa 1 : ℕ) = s₀.kappa 1 + 1 := h.kappa_eq
    have h3 := (t.kappa 1).isLt
    omega
  have hleft : ∀ t : StendhalTriple _ _, ¬ t.Step 0 s₀ := fun t h => by
    have h2 : (s₀.kappa 0 : ℕ) = t.kappa 0 + 1 := h.kappa_eq
    omega
  have hlast : ∀ t : StendhalTriple _ _, t.Step 1 s₀ →
      (t.kappa 1 : ℕ) + 1 = Multiset.card (content (CartanDatum.typeA n) w lam) :=
    fun t h => h.kappa_eq.symm.trans hk1
  obtain ⟨χ, hχ⟩ := exists_character (Q := Q) (s₀ := s₀)
    (fun ⟨a, ha⟩ => absurd (ha 0) (by omega))
    (fun a b h => Fin.ext (by rw [← hseq a, ← hseq b]; exact congrArg Fin.val h))
    (fun a _ => by
      by_contra h
      have h := hQ.weight_eq h
      rw [cartan_typeA, hseq, hseq, if_neg (by simp), if_pos (by simp)] at h
      simp [CartanDatum.typeA, CartanDatum.ofSymm] at h)
    (fun m t h => by
      fin_cases m
      · show lam _ ≠ 0
        rw [hlam, hseq, if_pos (by exact hk0)]
        exact one_ne_zero
      · exact absurd h (hright t))
    (fun m t h => by
      fin_cases m
      · exact absurd h (hleft t)
      · refine Nat.one_le_iff_ne_zero.1 (hmu _ ?_)
        rw [← h.seq_eq, hseq]
        exact (hlast t h).trans hcard)
  have hiff : d = 0 ∧ s = s₀ ↔
      d = 0 ∧ (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = n ∧ ∀ a, (s.seq.1 a : ℕ) = a := by
    refine and_congr_right fun _ => ⟨?_, fun ⟨e0, e1, e⟩ => ?_⟩
    · rintro rfl
      exact ⟨hk0, hk1.trans hcard, hseq⟩
    · refine StendhalTriple.ext (Subtype.ext (funext fun a => Fin.ext ((e a).trans (hseq a).symm)))
        (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
      fin_cases m
      · exact e0.trans hk0.symm
      · exact e1.trans (hk1.trans hcard).symm
  refine (finrank_piece_pairObj hbox hk1 hχ (boxShift_eq_zero h1)
    (sub_algebraMap_mem_span_killed hbox hk1 hχ
      (fun a => mk_dot_eq_zero hQ hlam hk0 hk1 hseq a a.isLt) (fun a h => ?_) (fun m t h => ?_)
      fun m t h => ?_) s d).trans (if_congr hiff rfl rfl)
  · rw [← StendhalAlgebra.idem_mul_cross, map_mul, TensorProductAlgebra.mk_idem,
      idem_swap_eq_zero hQ hlam hk0 hk1 hseq, zero_mul]
  · fin_cases m
    · have h2 : (t.kappa 0 : ℕ) = s₀.kappa 0 + 1 := h.kappa_eq
      have ht : t.IsViolated := ⟨⟨0, by have := (t.kappa 0).isLt; omega⟩, fun m =>
        (show 0 < (t.kappa 0 : ℕ) by omega).trans_le (t.kappa.monotone (Fin.zero_le m))⟩
      rw [← StendhalAlgebra.idem_mul_up, map_mul, TensorProductAlgebra.mk_idem,
        TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ ht, zero_mul]
    · exact absurd h (hright t)
  · fin_cases m
    · exact absurd h (hleft t)
    · exact (Nat.lt_succ_self _).trans_eq (hlast t h)

end FurtherTheory.WebsterCups
