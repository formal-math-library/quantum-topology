/-
The boxes of a cap along two reduced words of the longest element.
-/
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxModule
import Canon.Lemmas.FloerLinks.Webster.BoxShiftDual
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Lemmas.KhovanovStudies.WebsterCupWord.Congruence

/-!
# Two boxes of one cap are isomorphic idempotents

For two reduced words of the longest element the boxes of a cap with labels `λ`, `λ*` have the
same labels. The standard vectors of their arrangements are multiples of the lowest weight vector,
so the diagrams from one box to the other form a line in degree `0`, and a diagram that spans it
carries what is killed in the module of one box to what is killed in that of the other.

## Main definitions

* `KhovanovStudies.WebsterCupWord.IsBoxIdem`: what is used of the idempotent of a box.

## Main results

* `KhovanovStudies.WebsterCupWord.IsBoxIdem.exists_pair`: two such idempotents are isomorphic in
  degree `0`.
* `KhovanovStudies.WebsterCupWord.isBoxIdem_boxData`: the boxes of reduced words of the longest
  element are such idempotents.
-/

noncomputable section

universe u v

namespace KhovanovStudies.WebsterCupWord

open QuantumGroup QuantumGroup.IntegrableModule KLR KLR.CupCap
open FloerLinks.Webster
open scoped LaurentPolynomial
open LaurentPolynomial (T)

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]
  {lam mu : I → ℕ} {g : Multiset I}

/-- The grading in the units of the pairing of the Cartan datum. -/
abbrev unitGrading (lam mu : I → ℕ) (g : Multiset I) (m : ℤ) :
    Submodule k (TensorProductAlgebra Q ![lam, mu] g) :=
  TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q ![lam, mu] g m

/-- An arrangement with all black strands between the two red ends. -/
abbrev IsMiddle (s : StendhalTriple ![lam, mu] g) : Prop :=
  (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card g

/-- What is used of the idempotent `e` of a box with standard vector a multiple of `x ⊗ v'`, `x`
of norm `1`, and shift `σ`: `e` is an idempotent, not zero, no diagram from it to itself passes
outside the red ends, what is killed in its module is the annihilator of the pairing with it, its
corner is the field, it generates the arrangements between the red ends, and it is cut out of
one of them in the degrees `0` and `2σ`. -/
structure IsBoxIdem (D : ℕ) (x : IntegrableModule.RootForm C lam) (σ : ℕ)
    (e : TensorProductAlgebra Q ![lam, mu] g) : Prop where
  mul_self : e * e = e
  ne_zero : e ≠ 0
  sandwich : ∀ s, ¬IsMiddle s → ∀ p q, e * p * TensorProductAlgebra.idem Q _ s * q * e = 0
  killed_iff : ∀ z, z ∈ killedBy C Q D lam mu g e ↔ ∀ p, e * p * z * e = 0
  corner : ∀ y, ∃ r : k, e * y * e = r • e
  idem_mem : ∀ J : TwoSidedIdeal (TensorProductAlgebra Q ![lam, mu] g), e ∈ J →
    ∀ s, IsMiddle s → TensorProductAlgebra.idem Q _ s ∈ J
  exists_split : ∃ (t : StendhalTriple ![lam, mu] g) (L : List (I × ℕ)),
    IsMiddle t ∧ dividedShift C L = σ ∧
      Carrier.standardVector C ![lam, mu] t =
        divFactorial C L • tensorVector C ![lam, mu] x ∧
      ∀ d : ℤ, d = 0 ∨ d = 2 * σ → ∃ a ∈ unitGrading C Q lam mu g d,
        ∃ b ∈ unitGrading C Q lam mu g (-d),
          TensorProductAlgebra.idem Q _ t * a = a ∧ b * TensorProductAlgebra.idem Q _ t = b ∧
            b * a = e

variable {C Q} {D : ℕ} {x : IntegrableModule.RootForm C lam} {σ : ℕ}
  {e e' : TensorProductAlgebra Q ![lam, mu] g}

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- An additive map that is not zero is not zero at some degree. -/
theorem exists_mem_ne_zero {M : Type*} [AddCommMonoid M]
    (f : TensorProductAlgebra Q ![lam, mu] g →+ M) {p : TensorProductAlgebra Q ![lam, mu] g}
    (hp : f p ≠ 0) : ∃ m, ∃ y ∈ unitGrading C Q lam mu g m, f y ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have hmem : p ∈ ⨆ m, unitGrading C Q lam mu g m := by
    simp only [unitGrading, TensorProductAlgebra.iSup_grading, Submodule.mem_top]
  refine hp (Submodule.iSup_induction _ (motive := fun y => f y = 0) hmem hne (map_zero f)
    fun y z hy hz => ?_)
  rw [map_add, hy, hz, add_zero]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A box idempotent has degree `0`. -/
theorem IsBoxIdem.mem_zero (h : IsBoxIdem C Q D x σ e) : e ∈ unitGrading C Q lam mu g 0 := by
  obtain ⟨t, L, -, -, -, hsplit⟩ := h.exists_split
  obtain ⟨a, ha, b, hb, -, -, rfl⟩ := hsplit 0 (.inl rfl)
  have := TensorProductAlgebra.mul_mem_grading Q _ _ _ hb ha
  rwa [neg_zero, add_zero] at this

/-- Diagrams between two box idempotents of one shift have degree `0`. -/
theorem IsBoxIdem.eq_zero_of_mem (hx : Carrier.shapovalov C lam x x = 1)
    (h : IsBoxIdem C Q D x σ e) (h' : IsBoxIdem C Q D x σ e') {m : ℤ} (hm : m ≠ 0)
    {z : TensorProductAlgebra Q ![lam, mu] g} (hz : z ∈ unitGrading C Q lam mu g m)
    (hfix : e * z * e' = z) : z = 0 := by
  obtain ⟨t, L, -, hL, hv, hsplit⟩ := h.exists_split
  obtain ⟨t', L', -, hL', hv', hsplit'⟩ := h'.exists_split
  have hform : twistedShapovalov C ![lam, mu] (Carrier.standardVector C _ t)
      (Carrier.standardVector C _ t') = toRatFunc (T (-(2 * σ : ℤ)) *
        (dividedFactor C.pairing L * dividedFactor C.pairing L')) := by
    rw [hv, hv']
    refine (twistedShapovalov_smul_tensorVector C _ _ _ _ _).trans ?_
    rw [ratFuncBar_divFactorial, map_mul, map_mul, toRatFunc_T, toRatFunc_dividedFactor,
      toRatFunc_dividedFactor, hL, hL']
    rw [show Carrier.shapovalov C (![lam, mu] 0) x x = 1 from hx, mul_one, two_mul, zpow_neg,
      zpow_add₀ RatFunc.X_ne_zero]
    field_simp [RatFunc.X_ne_zero]
  have hc := (((hasEnds_dividedFactor C L).mul (hasEnds_dividedFactor C L')).coeff_T_mul
    (-(2 * σ : ℤ))).1
  have hzero : ∀ d, d < -(2 * σ : ℤ) ∨ (2 * σ : ℤ) < d →
      ∀ y ∈ hom C Q ![lam, mu] t t' d, y = 0 := fun d hd y hy => by
    refine eq_zero_of_finrank_hom_eq_zero C Q ?_ hy
    have h1 := coeff_twistedShapovalov_standardVector C Q t t' d
    rw [hform, coeff_toRatFunc, hc d (by rw [hL, hL']; omega), Int.cast_zero] at h1
    exact_mod_cast h1.symm
  have key : ∀ d d' : ℤ, (d = 0 ∨ d = 2 * σ) → (d' = 0 ∨ d' = 2 * σ) →
      (d + m + -d' < -(2 * σ : ℤ) ∨ (2 * σ : ℤ) < d + m + -d') → z = 0 := by
    intro d d' hd hd' hout
    obtain ⟨a, ha, b, hb, hta, hbt, hba⟩ := hsplit d hd
    obtain ⟨a', ha', b', hb', hta', hbt', hba'⟩ := hsplit' d' hd'
    have hy : a * z * b' ∈ hom C Q ![lam, mu] t t' (d + m + -d') := ⟨by
      calc TensorProductAlgebra.idem Q _ t * (a * z * b') * TensorProductAlgebra.idem Q _ t'
          = TensorProductAlgebra.idem Q _ t * a * z * (b' * TensorProductAlgebra.idem Q _ t') := by
            simp only [mul_assoc]
        _ = a * z * b' := by rw [hta, hbt'],
      TensorProductAlgebra.mul_mem_grading Q _ _ _
        (TensorProductAlgebra.mul_mem_grading Q _ _ _ ha hz) hb'⟩
    calc z = b * a * z * (b' * a') := by rw [hba, hba', hfix]
      _ = b * (a * z * b') * a' := by simp only [mul_assoc]
      _ = 0 := by rw [hzero _ hout _ hy, mul_zero, zero_mul]
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · exact key 0 (2 * σ) (.inl rfl) (.inr rfl) (.inl (by omega))
  · exact key (2 * σ) 0 (.inr rfl) (.inl rfl) (.inr (by omega))

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- One box is not orthogonal to another. -/
theorem IsBoxIdem.exists_ne_zero (h : IsBoxIdem C Q D x σ e) (h' : IsBoxIdem C Q D x σ e') :
    ∃ p q, e * p * e' * q * e ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  obtain ⟨t, L, ht, -, -, hsplit⟩ := h.exists_split
  obtain ⟨a, -, b, -, -, hbt, hba⟩ := hsplit 0 (.inl rfl)
  have hmem := mem_sandwichIdeal.1 (h'.idem_mem (sandwichIdeal e) (mem_sandwichIdeal.2 hne) t ht)
    b a
  refine h.ne_zero ?_
  rw [← hmem]
  calc e = e * (b * TensorProductAlgebra.idem Q _ t * a) * e := by
        rw [hbt, hba, h.mul_self, h.mul_self]
    _ = e * b * TensorProductAlgebra.idem Q _ t * a * e := by simp only [mul_assoc]

/-- **Two boxes of one shift are isomorphic idempotents, in degree `0`.** -/
theorem IsBoxIdem.exists_pair (hx : Carrier.shapovalov C lam x x = 1)
    (h : IsBoxIdem C Q D x σ e) (h' : IsBoxIdem C Q D x σ e') :
    ∃ u ∈ unitGrading C Q lam mu g 0, ∃ u' ∈ unitGrading C Q lam mu g 0,
      e * u * e' = u ∧ e' * u' * e = u' ∧ u * u' = e ∧ u' * u = e' := by
  obtain ⟨p, q, hpq⟩ := h.exists_ne_zero h'
  obtain ⟨m, y, hy, hy'⟩ := exists_mem_ne_zero (C := C)
    (((AddMonoidHom.mulRight e).comp (AddMonoidHom.mulRight q)).comp
      ((AddMonoidHom.mulRight e').comp (AddMonoidHom.mulLeft e))) (p := p) hpq
  change e * y * e' * q * e ≠ 0 at hy'
  obtain ⟨n, z, hz, hz'⟩ := exists_mem_ne_zero (C := C)
    ((AddMonoidHom.mulRight e).comp (AddMonoidHom.mulLeft (e * y * e'))) (p := q) hy'
  change e * y * e' * z * e ≠ 0 at hz'
  set u₁ := e * y * e' with hu₁
  set u' := e' * z * e with hu'
  have hfix₁ : e * u₁ * e' = u₁ := by
    rw [hu₁, ← mul_assoc, ← mul_assoc, h.mul_self, mul_assoc _ e' e', h'.mul_self]
  have hfix' : e' * u' * e = u' := by
    rw [hu', ← mul_assoc, ← mul_assoc, h'.mul_self, mul_assoc _ e e, h.mul_self]
  have hprod : u₁ * u' = e * y * e' * z * e := by
    rw [hu₁, hu', mul_assoc e' z e, ← mul_assoc _ e', mul_assoc _ e' e', h'.mul_self,
      ← mul_assoc]
  have hdeg₁ : u₁ ∈ unitGrading C Q lam mu g m := by
    have := TensorProductAlgebra.mul_mem_grading Q _ _ _
      (TensorProductAlgebra.mul_mem_grading Q _ _ _ h.mem_zero hy) h'.mem_zero
    rwa [zero_add, add_zero] at this
  have hdeg' : u' ∈ unitGrading C Q lam mu g n := by
    have := TensorProductAlgebra.mul_mem_grading Q _ _ _
      (TensorProductAlgebra.mul_mem_grading Q _ _ _ h'.mem_zero hz) h.mem_zero
    rwa [zero_add, add_zero] at this
  obtain rfl : m = 0 := by
    by_contra hm
    exact hz' (by rw [← hprod, h.eq_zero_of_mem hx h' hm hdeg₁ hfix₁, zero_mul])
  obtain rfl : n = 0 := by
    by_contra hn
    exact hz' (by rw [← hprod, h'.eq_zero_of_mem hx h hn hdeg' hfix', mul_zero])
  obtain ⟨r, hr⟩ := h.corner (y * e' * z)
  have hr' : u₁ * u' = r • e := by rw [hprod, ← hr]; simp only [mul_assoc]
  have hr0 : r ≠ 0 := fun h0 => hz' (by rw [← hprod, hr', h0, zero_smul])
  have hright : e * u₁ = u₁ := by
    rw [hu₁, ← mul_assoc, ← mul_assoc, h.mul_self]
  have hleft : u₁ * e' = u₁ := by rw [hu₁, mul_assoc _ e' e', h'.mul_self]
  refine ⟨r⁻¹ • u₁, Submodule.smul_mem _ _ hdeg₁, u', hdeg',
    by rw [mul_smul_comm, smul_mul_assoc, hfix₁], hfix',
    by rw [smul_mul_assoc, hr', smul_smul, inv_mul_cancel₀ hr0, one_smul], ?_⟩
  obtain ⟨s, hs⟩ := h'.corner (u' * (r⁻¹ • u₁))
  have hs' : u' * (r⁻¹ • u₁) = s • e' := by
    rw [← hs, hu']
    simp only [← mul_assoc, h'.mul_self]
    rw [mul_assoc _ _ e', smul_mul_assoc, hleft]
  have huu : r⁻¹ • u₁ * u' = e := by
    rw [smul_mul_assoc, hr', smul_smul, inv_mul_cancel₀ hr0, one_smul]
  have hs1 : s • e = e := by
    calc s • e = s • (r⁻¹ • u₁ * u') := by rw [huu]
      _ = r⁻¹ • u₁ * (s • e') * u' := by
        simp only [mul_smul_comm, smul_mul_assoc, hleft, smul_smul, mul_comm s]
      _ = r⁻¹ • u₁ * u' * (r⁻¹ • u₁ * u') := by rw [← hs']; simp only [mul_assoc]
      _ = e := by rw [huu, h.mul_self]
  have : s = 1 := by
    by_contra hne
    refine h.ne_zero ?_
    have h1 : (s - 1) • e = 0 := by
      rw [Algebra.smul_def, map_sub, map_one, sub_mul, one_mul, ← Algebra.smul_def, hs1, sub_self]
    rw [← one_smul k e, ← inv_mul_cancel₀ (sub_ne_zero.2 hne), mul_smul, h1, smul_zero]
  rw [hs', this, one_smul]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- What is killed at one box goes to what is killed at the other. -/
theorem IsBoxIdem.mul_mem_killedBy (h : IsBoxIdem C Q D x σ e) (h' : IsBoxIdem C Q D x σ e')
    {u u' z : TensorProductAlgebra Q ![lam, mu] g} (hu : e * u * e' = u)
    (hu' : e' * u' * e = u') (huu : u' * u = e') (hz : z ∈ killedBy C Q D lam mu g e) :
    z * u ∈ killedBy C Q D lam mu g e' := by
  refine (h'.killed_iff _).2 fun p => ?_
  have hl : u' * e = u' := by rw [← hu', mul_assoc _ e e, h.mul_self]
  calc e' * p * (z * u) * e' = u' * e * u * p * z * (e * u * e') * e' := by
        rw [hl, huu, hu]; simp only [mul_assoc]
    _ = u' * (e * (u * p) * z * e) * (u * e' * e') := by simp only [mul_assoc]
    _ = 0 := by rw [(h.killed_iff z).1 hz (u * p), mul_zero, zero_mul]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- An arrangement not between the red ends is violated or has a black strand on the right. -/
theorem isMiddle_or_kappa (s : StendhalTriple ![lam, mu] g) (hs : ¬IsMiddle s) :
    TensorProductAlgebra.idem Q _ s = 0 ∨ (s.kappa 1 : ℕ) < Multiset.card g := by
  by_cases h0 : (s.kappa 0 : ℕ) = 0
  · exact .inr (lt_of_le_of_ne (Nat.le_of_lt_succ (s.kappa 1).isLt) fun h1 => hs ⟨h0, h1⟩)
  · refine .inl (TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ ⟨⟨0, ?_⟩, fun m => ?_⟩)
    · have := (s.kappa 0).isLt
      omega
    · exact lt_of_lt_of_le (Nat.pos_of_ne_zero h0)
        (Fin.le_def.1 (s.kappa.monotone (Fin.zero_le m)))

/-- **The box of a reduced word of the longest element.** -/
theorem isBoxIdem_boxData (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)
    (D : ℕ) (hmu : mu = dualWeight C w lam) :
    IsBoxIdem C Q D (RootForm.extremalVector C lam w.reverse) (boxShift C w lam)
      (boxData C Q w lam mu).2 := by
  subst hmu
  obtain ⟨t, t0, t1, tl, hsplit⟩ := exists_boxTriple C Q w lam
  have hends := hasEnds_dividedFactor C (boxList C w lam)
  refine
    { mul_self := boxElt_mul_self C Q w lam
      ne_zero := (boxCorner_deg C Q w lam hC hw t0 t1 tl hsplit).2.2
      sandwich := fun s hs p q => ?_
      killed_iff := fun z => mem_killedSpan_iff C Q D w lam hC hw z
      corner := fun y => exists_boxIdem_mul_eq_smul C Q w lam hC hw t0 t1 tl hsplit y
      idem_mem := fun J hJ s hs =>
        idem_mem_of_boxTriple C Q w lam hC hw t0 t1 tl hsplit J hJ s hs.2
      exists_split := ⟨t, boxList C w lam, ⟨t0, t1⟩, rfl,
        standardVector_boxTriple C w lam t0 t1 tl, ?_⟩ }
  · rcases isMiddle_or_kappa (Q := Q) s hs with h | h
    · rw [h, mul_zero, zero_mul, zero_mul]
    · exact boxElt_mul_eq_zero C Q w lam hC hw h p q
  · intro d hd
    obtain ⟨ι, _, _, a, b, δ, hab, hba, hE, hP⟩ := hsplit
    obtain ⟨-, ⟨j₀, hj₀⟩, j₁, hj₁⟩ := hends.mem hP
    obtain ⟨j, rfl⟩ : ∃ j, δ j = d := by
      rcases hd with rfl | rfl
      exacts [⟨j₀, hj₀⟩, ⟨j₁, hj₁⟩]
    refine ⟨a j, (hab j).1, b j, (hab j).2.1, ?_, ?_, (hba j j).trans (if_pos rfl)⟩
    · rw [← hE]
      erw [Finset.sum_mul]
      simp only [mul_assoc, hba, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact (hab j).2.2.1
    · rw [← hE]
      erw [Finset.mul_sum]
      simp only [← mul_assoc, hba, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact (hab j).2.2.2

end KhovanovStudies.WebsterCupWord

end
