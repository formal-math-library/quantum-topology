/-
The module of the box of a cap.
-/
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxCorner

/-!
# The module of the box

In the block of the box of a cap the elements killed in `L_λ` are exactly those `z` with
`e P z e = 0` for the box idempotent `e` (Webster, Lemma 7.3). So `L_λ` is simple, it is killed by
the triples with a black strand on the right of both red strands, and its part at any other
triple `t` is `e(t) P e`.

## Main results

* `FloerLinks.Webster.mem_killedSpan_iff`: the elements killed in the box module.
* `FloerLinks.Webster.boxElt_notMem_killedSpan`: the box module is not zero.
* `FloerLinks.Webster.eq_zero_of_mem_killedSpan`: its part at a triple between the red strands.
-/

noncomputable section

universe u v

open QuantumGroup KLR KLR.CupCap
open QuantumGroup.IntegrableModule

namespace FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) (w : List I)
  (lam : I → ℕ)

/-- The elements killed in the module of the box, in the block. -/
abbrev killedSpan : Submodule (Block C Q w lam (dualWeight C w lam))
    (Block C Q w lam (dualWeight C w lam)) :=
  Submodule.span _ (killed C Q D w lam (dualWeight C w lam) :
    Set (Block C Q w lam (dualWeight C w lam)))

omit [Fintype I] [DecidableEq I] in
/-- The complement of the box is killed. -/
theorem one_sub_mul_mem_killedSpan (z : Block C Q w lam (dualWeight C w lam)) :
    z - z * boxElt C Q w lam ∈ killedSpan C Q D w lam := by
  rw [show z - z * boxElt C Q w lam = z • (1 - boxElt C Q w lam) by
    rw [smul_eq_mul, mul_sub, mul_one]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))

omit [Fintype I] [DecidableEq I] in
/-- The diagrams from the box through a triple with a black strand on the right are killed. -/
theorem idem_mul_mem_killedSpan {s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)}
    (hs : (s.kappa 1 : ℕ) < Multiset.card (content C w lam))
    (y : Block C Q w lam (dualWeight C w lam)) :
    TensorProductAlgebra.idem Q _ s * y * boxElt C Q w lam ∈ killedSpan C Q D w lam := by
  have hy : y ∈ ⨆ m, TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
      ![lam, dualWeight C w lam] (content C w lam) m := by
    rw [TensorProductAlgebra.iSup_grading]
    exact Submodule.mem_top
  induction hy using Submodule.iSup_induction' with
  | mem m y hy => exact Submodule.subset_span (Or.inr ⟨s, hs, m, y, hy, rfl⟩)
  | zero => rw [mul_zero, zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add, add_mul]; exact add_mem hy hz

omit [Fintype I] [DecidableEq I] in
/-- The sets `{u | ∀ z, (∀ p, e p z e = 0) → u z e ∈ N}` for a left ideal `N`, as two-sided
ideals. -/
abbrev annihilatorIdeal {A : Type*} [Ring A] (e : A) (N : Submodule A A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {u | ∀ z, (∀ p, e * p * z * e = 0) → u * z * e ∈ N}
    (fun z _ => by simp)
    (fun hu hv z hz => by simpa [add_mul] using add_mem (hu z hz) (hv z hz))
    (fun hu z hz => by simpa [neg_mul] using neg_mem (hu z hz))
    (fun {x u} hu z hz => by simpa [mul_assoc] using N.smul_mem x (hu z hz))
    (fun {u x} hu z hz => by
      simpa [mul_assoc] using hu (x * z) fun p => by simpa [mul_assoc] using hz (p * x))

omit [Fintype I] [DecidableEq I] in
/-- The elements `z` with `e P z P e = 0`, as a two-sided ideal. -/
abbrev sandwichIdeal {A : Type*} [Ring A] (e : A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {z | ∀ p q, e * p * z * q * e = 0}
    (fun p q => by simp) (fun hy hz p q => by simp [mul_add, add_mul, hy p q, hz p q])
    (fun hy p q => by simp [mul_neg, neg_mul, hy p q])
    (fun {u z} hz p q => by simpa [mul_assoc] using hz (p * u) q)
    (fun {z u} hz p q => by simpa [mul_assoc] using hz p (u * q))

omit [Fintype I] [DecidableEq I] in
/-- Membership in `sandwichIdeal`. -/
theorem mem_sandwichIdeal {A : Type*} [Ring A] {e z : A} :
    z ∈ sandwichIdeal e ↔ ∀ p q, e * p * z * q * e = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

omit [Fintype I] [DecidableEq I] in
/-- Membership in `annihilatorIdeal`. -/
theorem mem_annihilatorIdeal {A : Type*} [Ring A] {e u : A} {N : Submodule A A} :
    u ∈ annihilatorIdeal e N ↔ ∀ z, (∀ p, e * p * z * e = 0) → u * z * e ∈ N :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

variable (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
include hC hw

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] hC hw in
/-- The box idempotent is idempotent. -/
theorem boxElt_mul_self : boxElt C Q w lam * boxElt C Q w lam = boxElt C Q w lam := by
  obtain ⟨t, -, -, -, hsplit⟩ := exists_boxTriple C Q w lam
  exact hsplit.mul_self_of_ends (hasEnds_dividedFactor C (boxList C w lam))

/-- A two-sided ideal that contains the box idempotent contains the idempotents of the triples
between the red strands. -/
theorem idem_mem_of_boxTriple
    {t : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)}
    (h0 : (t.kappa 0 : ℕ) = 0) (h1 : (t.kappa 1 : ℕ) = Multiset.card (content C w lam))
    (hl : List.ofFn t.seq.1 = letters (boxList C w lam))
    (hsplit : HasSplitting (unitDeg C Q w lam) (TensorProductAlgebra.idem Q _ t)
      (boxElt C Q w lam) (dividedFactor C.pairing (boxList C w lam)))
    (J : TwoSidedIdeal (Block C Q w lam (dualWeight C w lam))) (hJ : boxElt C Q w lam ∈ J)
    (u : StendhalTriple ![lam, dualWeight C w lam] (content C w lam))
    (hu : (u.kappa 1 : ℕ) = Multiset.card (content C w lam)) :
    TensorProductAlgebra.idem Q _ u ∈ J := by
  by_cases hu0 : (u.kappa 0 : ℕ) = 0
  swap
  · by_cases hn : 0 < Multiset.card (content C w lam)
    · rw [TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ ⟨⟨0, hn⟩, fun m =>
        lt_of_lt_of_le (Nat.pos_of_ne_zero hu0) (Fin.le_def.1 (u.kappa.monotone (Fin.zero_le m)))⟩]
      exact J.zero_mem
    · exact absurd (by have := (u.kappa 0).isLt; omega) hu0
  have hcont : ((List.ofFn u.seq.1 : List I) : Multiset I) = content C w lam := by
    rw [← Fin.univ_val_map]
    exact u.seq.2
  obtain ⟨r, hr⟩ := exists_monomialVector_eq_smul C lam hC hw hcont
  have ht0 : TensorProductAlgebra.idem Q ![lam, dualWeight C w lam] t ≠ 0 := fun h => by
    obtain ⟨ι, _, _, a, b, δ, hab, hba, hE, hP⟩ := hsplit
    obtain ⟨-, -, hne⟩ := boxCorner_deg C Q w lam hC hw h0 h1 hl
      ⟨ι, _, _, a, b, δ, hab, hba, hE, hP⟩
    obtain ⟨j, -⟩ := ((hasEnds_dividedFactor C (boxList C w lam)).mem hP).2.1
    refine hne ?_
    have hbt : b j * TensorProductAlgebra.idem Q _ t = b j := by
      rw [← hE]
      erw [Finset.mul_sum]
      simp only [← mul_assoc, hba, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact (hab j).2.2.2
    rw [← if_pos (rfl : j = j) (t := boxElt C Q w lam) (e := 0), ← hba j j, ← hbt, h, mul_zero,
      zero_mul]
  have hprop : Carrier.standardVector C ![lam, dualWeight C w lam] u =
      (r * (divFactorial C (boxList C w lam))⁻¹) •
        Carrier.standardVector C ![lam, dualWeight C w lam] t := by
    rw [standardVector_boxTriple C w lam h0 h1 hl, smul_smul, mul_assoc,
      inv_mul_cancel₀ (divFactorial_ne_zero C _), mul_one, standardVector_between C _ u hu0 hu]
    exact (congrArg (tensorVector C ![lam, dualWeight C w lam]) hr).trans (map_smul _ _ _)
  refine TwoSidedIdeal.span_le.2 (fun y hy => ?_)
    (idem_mem_span_of_standardVector_eq_smul C Q t u ht0 hprop)
  rw [Set.mem_singleton_iff] at hy
  subst hy
  obtain ⟨ι, _, _, a, b, δ, hab, hba, hE, -⟩ := hsplit
  rw [← hE]
  refine Finset.sum_induction _ (· ∈ J) (fun _ _ => J.add_mem) J.zero_mem fun j _ => ?_
  rw [← (hab j).2.2.1]
  exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hJ)

/-- No diagram from the box to itself passes through a triple with a black strand on the right
of both red strands. -/
theorem boxElt_mul_eq_zero {s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)}
    (hs : (s.kappa 1 : ℕ) < Multiset.card (content C w lam))
    (p q : Block C Q w lam (dualWeight C w lam)) :
    boxElt C Q w lam * p * TensorProductAlgebra.idem Q _ s * q * boxElt C Q w lam = 0 := by
  classical
  obtain ⟨t, t0, t1, tl, hsplit⟩ := exists_boxTriple C Q w lam
  set bE := boxElt C Q w lam
  let J := sandwichIdeal bE
  have hone : ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (s.kappa 1 : ℕ) + 1 = Multiset.card (content C w lam) →
        TensorProductAlgebra.idem Q _ s ∈ J := fun s h => mem_sandwichIdeal.2
    (boxIdem_mul_idem_mul_boxIdem C Q w lam hC hw t0 t1 tl hsplit s h)
  -- the sum of the triples between the red strands commutes with everything modulo `J`
  let S : Finset (StendhalTriple ![lam, dualWeight C w lam] (content C w lam)) :=
    Finset.univ.filter fun u => (u.kappa 1 : ℕ) = Multiset.card (content C w lam)
  let ET : Block C Q w lam (dualWeight C w lam) := ∑ u ∈ S, TensorProductAlgebra.idem Q _ u
  have hET : ∀ u, ET * TensorProductAlgebra.idem Q _ u =
      if u ∈ S then TensorProductAlgebra.idem Q _ u else 0 := fun u => by
    show (∑ v ∈ S, TensorProductAlgebra.idem Q _ v) * TensorProductAlgebra.idem Q _ u = _
    erw [Finset.sum_mul]
    by_cases hu : u ∈ S
    · rw [if_pos hu]
      refine (Finset.sum_eq_single_of_mem u hu fun v _ hv => ?_).trans ?_
      · exact TensorProductAlgebra.idem_mul_idem_of_ne Q _ hv
      · exact TensorProductAlgebra.idem_mul_idem Q _ u
    · rw [if_neg hu]
      exact Finset.sum_eq_zero fun v hv =>
        TensorProductAlgebra.idem_mul_idem_of_ne Q _ fun e => hu (e ▸ hv)
  have hTE : ∀ u, TensorProductAlgebra.idem Q _ u * ET =
      if u ∈ S then TensorProductAlgebra.idem Q _ u else 0 := fun u => by
    show TensorProductAlgebra.idem Q _ u * (∑ v ∈ S, TensorProductAlgebra.idem Q _ v) = _
    erw [Finset.mul_sum]
    by_cases hu : u ∈ S
    · rw [if_pos hu]
      refine (Finset.sum_eq_single_of_mem u hu fun v _ hv => ?_).trans ?_
      · exact TensorProductAlgebra.idem_mul_idem_of_ne Q _ (Ne.symm hv)
      · exact TensorProductAlgebra.idem_mul_idem Q _ u
    · rw [if_neg hu]
      exact Finset.sum_eq_zero fun v hv =>
        TensorProductAlgebra.idem_mul_idem_of_ne Q _ fun e => hu (e ▸ hv)
  -- an element between two triples
  have hbetween : ∀ u v (y : Block C Q w lam (dualWeight C w lam)),
      TensorProductAlgebra.idem Q _ v * y = y → y * TensorProductAlgebra.idem Q _ u = y →
      ((u ∈ S ↔ v ∈ S) ∨ TensorProductAlgebra.idem Q _ u ∈ J ∨
        TensorProductAlgebra.idem Q _ v ∈ J) → ET * y - y * ET ∈ J := by
    intro u v y hv hu h
    rcases h with h | h | h
    · have e1 : ET * y = if v ∈ S then y else 0 := by
        rw [← hv, ← mul_assoc, hET]
        split_ifs <;> simp [hv]
      have e2 : y * ET = if u ∈ S then y else 0 := by
        rw [← hu, mul_assoc, hTE]
        split_ifs <;> simp [hu]
      rw [e1, e2]
      simp only [h, sub_self]
      exact J.zero_mem
    · have hy : y ∈ J := hu ▸ J.mul_mem_left _ _ h
      exact J.sub_mem (J.mul_mem_left _ _ hy) (J.mul_mem_right _ _ hy)
    · have hy : y ∈ J := hv ▸ J.mul_mem_right _ _ h
      exact J.sub_mem (J.mul_mem_left _ _ hy) (J.mul_mem_right _ _ hy)
  have hcomm : ∀ y : Block C Q w lam (dualWeight C w lam), ET * y - y * ET ∈ J := by
    intro y
    obtain ⟨y', rfl⟩ := TensorProductAlgebra.mk_surjective Q _ y
    obtain ⟨g, rfl⟩ := StendhalAlgebra.mk_surjective Q _ y'
    induction g using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes, sub_self]
      exact J.zero_mem
    | grade1 g =>
      have hsame : ∀ u v : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
          (u.kappa 1 : ℕ) = v.kappa 1 → (u ∈ S ↔ v ∈ S) := fun u v h => by simp [S, h]
      rcases g with u | ⟨a, u⟩ | ⟨⟨a, u⟩, h⟩ | ⟨⟨m, u, v⟩, h⟩ | ⟨⟨m, u, v⟩, h⟩
      · refine hbetween u u _ ?_ ?_ (Or.inl Iff.rfl) <;>
          exact (map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.idem_mul_idem Q _ u))
      · refine hbetween u u _ ?_ ?_ (Or.inl Iff.rfl)
        · exact (map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.idem_mul_dot Q _ a u))
        · exact (map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.dot_mul_idem Q _ a u))
      · refine hbetween u (u.swap a) _ ?_ ?_ (Or.inl (hsame _ _ rfl))
        · exact (map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.idem_mul_cross Q _ a u h))
        · exact (map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.cross_mul_idem Q _ a u h))
      · refine hbetween u v _ ?_ ?_ ?_
        · exact (map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.idem_mul_up Q _ h))
        · exact (map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.up_mul_idem Q _ h))
        · by_cases hm : m = 1
          · subst hm
            have hk : (v.kappa 1 : ℕ) = (u.kappa 1 : ℕ) + 1 := h.kappa_eq
            have := (v.kappa 1).isLt
            by_cases hv : (v.kappa 1 : ℕ) = Multiset.card (content C w lam)
            · exact Or.inr (Or.inl (hone u (by omega)))
            · refine Or.inl ?_
              simp [S, hv]
              omega
          · exact Or.inl (hsame _ _ (congrArg Fin.val (h.kappa_eq_of_ne (Ne.symm hm))).symm)
      · refine hbetween v u _ ?_ ?_ ?_
        · exact (map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.idem_mul_down Q _ h))
        · exact (map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.down_mul_idem Q _ h))
        · by_cases hm : m = 1
          · subst hm
            have hk : (v.kappa 1 : ℕ) = (u.kappa 1 : ℕ) + 1 := h.kappa_eq
            have := (v.kappa 1).isLt
            by_cases hv : (v.kappa 1 : ℕ) = Multiset.card (content C w lam)
            · exact Or.inr (Or.inr (hone u (by omega)))
            · refine Or.inl ?_
              simp [S, hv]
              omega
          · exact Or.inl (hsame _ _ (congrArg Fin.val (h.kappa_eq_of_ne (Ne.symm hm))))
    | mul y z hy hz =>
      rw [map_mul, map_mul]
      set y₁ := TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ y)
      set z₁ := TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ z)
      have e : ET * (y₁ * z₁) - y₁ * z₁ * ET =
          (ET * y₁ - y₁ * ET) * z₁ + y₁ * (ET * z₁ - z₁ * ET) := by
        simp only [sub_mul, mul_sub, mul_assoc]
        abel
      rw [e]
      exact J.add_mem (J.mul_mem_right _ _ hy) (J.mul_mem_left _ _ hz)
    | add y z hy hz =>
      rw [map_add, map_add]
      set y₁ := TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ y)
      set z₁ := TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ z)
      have e : ET * (y₁ + z₁) - (y₁ + z₁) * ET =
          (ET * y₁ - y₁ * ET) + (ET * z₁ - z₁ * ET) := by
        simp only [mul_add, add_mul]
        abel
      rw [e]
      exact J.add_mem hy hz
  have hsS : s ∉ S := by simp [S]; omega
  have htS : t ∈ S := by simp [S, t1]
  obtain ⟨ι, _, _, a, b, δ, hab, hba, hE, hP⟩ := hsplit
  obtain ⟨j, -⟩ := ((hasEnds_dividedFactor C (boxList C w lam)).mem hP).2.1
  have hbj : b j * a j = bE := (hba j j).trans (if_pos rfl)
  have hbt : b j * TensorProductAlgebra.idem Q _ t = b j := by
    rw [← hE]
    erw [Finset.mul_sum]
    simp only [← mul_assoc, hba, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (hab j).2.2.2
  -- `e(s) y e(t)` lies in `J`
  have hst : ∀ y : Block C Q w lam (dualWeight C w lam),
      TensorProductAlgebra.idem Q _ s * y * TensorProductAlgebra.idem Q _ t ∈ J := fun y => by
    have h := J.mul_mem_right _ (TensorProductAlgebra.idem Q _ t)
      (J.mul_mem_left (TensorProductAlgebra.idem Q _ s) _ (hcomm y))
    rw [mul_sub, sub_mul, ← mul_assoc, hTE, if_neg hsS, zero_mul, zero_mul, zero_sub,
      mul_assoc, mul_assoc y, hET, if_pos htS, ← mul_assoc] at h
    simpa using J.neg_mem h
  have hidem : bE * bE = bE := boxElt_mul_self C Q w lam
  have e : b j * TensorProductAlgebra.idem Q _ t * a j * bE = bE := by rw [hbt, hbj, hidem]
  calc bE * p * TensorProductAlgebra.idem Q _ s * q * bE
      = bE * p * TensorProductAlgebra.idem Q _ s * q *
          (b j * TensorProductAlgebra.idem Q _ t * a j * bE) := by rw [e]
    _ = bE * p * (TensorProductAlgebra.idem Q _ s * (q * b j) * TensorProductAlgebra.idem Q _ t) *
          a j * bE := by simp only [mul_assoc]
    _ = 0 := mem_sandwichIdeal.1 (hst (q * b j)) p (a j)

/-- The elements killed in the module of the box are those `z` with `e P z e = 0`. -/
theorem mem_killedSpan_iff (z : Block C Q w lam (dualWeight C w lam)) :
    z ∈ killedSpan C Q D w lam ↔ ∀ p, boxElt C Q w lam * p * z * boxElt C Q w lam = 0 := by
  classical
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      intro p
      rcases hx with rfl | ⟨s, hs, n, y, -, rfl⟩
      · show boxElt C Q w lam * p * (1 - boxElt C Q w lam) * boxElt C Q w lam = 0
        rw [mul_sub, sub_mul, mul_one, mul_assoc _ (boxElt C Q w lam) (boxElt C Q w lam),
          boxElt_mul_self C Q w lam, sub_self]
      · show boxElt C Q w lam * p * (TensorProductAlgebra.idem Q _ s * y * boxElt C Q w lam) *
          boxElt C Q w lam = 0
        calc _ = boxElt C Q w lam * p * TensorProductAlgebra.idem Q _ s * y *
              (boxElt C Q w lam * boxElt C Q w lam) := by simp only [mul_assoc]
          _ = 0 := by
            rw [boxElt_mul_self C Q w lam, boxElt_mul_eq_zero C Q w lam hC hw hs]
    | zero => intro p; simp
    | add x y _ _ hx hy => intro p; rw [mul_add, add_mul, hx p, hy p, add_zero]
    | smul a x _ hx =>
      intro p
      have := hx (p * a)
      simpa [smul_eq_mul, mul_assoc] using this
  · intro hz
    set bE := boxElt C Q w lam
    obtain ⟨t, t0, t1, tl, hsplit⟩ := exists_boxTriple C Q w lam
    have hid : ∀ u : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
        TensorProductAlgebra.idem Q _ u * z * bE ∈ killedSpan C Q D w lam := by
      intro u
      by_cases hu : (u.kappa 1 : ℕ) < Multiset.card (content C w lam)
      · exact idem_mul_mem_killedSpan C Q D w lam hu z
      refine mem_annihilatorIdeal.1 (idem_mem_of_boxTriple C Q w lam hC hw t0 t1 tl hsplit
        (annihilatorIdeal bE (killedSpan C Q D w lam)) (mem_annihilatorIdeal.2 fun y hy => ?_) u
        (by have := (u.kappa 1).isLt; omega)) z hz
      have h := hy 1
      rw [mul_one] at h
      rw [h]
      exact zero_mem _
    have hsum : z * bE = ∑ u, TensorProductAlgebra.idem Q _ u * z * bE := by
      conv_lhs => rw [← one_mul z, ← TensorProductAlgebra.sum_idem Q]
      erw [Finset.sum_mul, Finset.sum_mul]
      rfl
    have h1 : z * bE ∈ killedSpan C Q D w lam := by
      rw [hsum]
      exact Submodule.sum_mem _ fun u _ => hid u
    have h2 := add_mem (one_sub_mul_mem_killedSpan C Q D w lam z) h1
    change z - z * bE + z * bE ∈ _ at h2
    rwa [sub_add_cancel] at h2

/-- The box module is not zero. -/
theorem boxElt_notMem_killedSpan :
    boxElt C Q w lam ∉ killedSpan C Q D w lam := by
  intro h
  obtain ⟨t, t0, t1, tl, hsplit⟩ := exists_boxTriple C Q w lam
  refine (boxCorner_deg C Q w lam hC hw t0 t1 tl hsplit).2.2 ?_
  have h1 := (mem_killedSpan_iff C Q D w lam hC hw _).1 h 1
  rwa [mul_one, boxElt_mul_self C Q w lam, boxElt_mul_self C Q w lam] at h1

/-- At a triple between the red strands nothing but zero of `e(t) P e` is killed. -/
theorem eq_zero_of_mem_killedSpan
    {t : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)}
    (ht : (t.kappa 1 : ℕ) = Multiset.card (content C w lam))
    {z : Block C Q w lam (dualWeight C w lam)}
    (hz : z ∈ killedSpan C Q D w lam)
    (hl : TensorProductAlgebra.idem Q _ t * z = z) (hr : z * boxElt C Q w lam = z) : z = 0 := by
  set bE := boxElt C Q w lam
  obtain ⟨u, u0, u1, ul, hsplit⟩ := exists_boxTriple C Q w lam
  have h := mem_annihilatorIdeal.1 (idem_mem_of_boxTriple C Q w lam hC hw u0 u1 ul hsplit
    (annihilatorIdeal bE ⊥) (mem_annihilatorIdeal.2 fun y hy => by
      have h := hy 1
      rw [mul_one] at h
      rw [h]
      exact zero_mem _) t ht) z ((mem_killedSpan_iff C Q D w lam hC hw z).1 hz)
  rw [hl, hr] at h
  exact (Submodule.mem_bot _).1 h

end FloerLinks.Webster
