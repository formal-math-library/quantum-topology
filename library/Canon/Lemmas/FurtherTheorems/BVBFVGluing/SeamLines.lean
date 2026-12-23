/-
The lines of a fibre integral made of two families of vectors that a differential pairs.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Frame
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Frame

/-!
# Lines of two paired families

On the coordinates of one component let a differential pair a family of `A`-vectors with a family
of `B`-vectors, both orthogonal to an embedded space of coordinates on which the differential
vanishes.  On all components these vectors are the lines of a fibre integral to that space, and
their images under the differential are the conjugates.

## Main definitions

* `FurtherTheorems.BVBFVGluing.IsPairedFamily`: the two families.
* `FurtherTheorems.BVBFVGluing.pairedLine`: the lines.

## Main results

* `FurtherTheorems.BVBFVGluing.IsPairedFamily.frame`: the lines and their conjugates are a frame.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical
open Module BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {ρ ρ' J : Type} [Fintype ρ] [Fintype ρ'] [Fintype J]

/-- The families `u` and `v` of vectors of the form degrees `p` and `p + 1` are paired by the
differential `D` and complement the image of `A`. -/
structure IsPairedFamily (deg : ρ → ℕ) (D : ρ → ρ → ℝ) (A : Bool → ρ' → ρ → ℝ) (p : J → ℕ)
    (u v : J → ρ → ℝ) : Prop where
  /-- The degrees of the first family. -/
  fst_eq_zero : ∀ j r, deg r ≠ p j → u j r = 0
  /-- The degrees of the second family. -/
  snd_eq_zero : ∀ j r, deg r ≠ p j + 1 → v j r = 0
  /-- The differential pairs them. -/
  dual : ∀ i j, ∑ r, ∑ s, u i r * D r s * v j s = if i = j then 1 else 0
  /-- They are orthogonal. -/
  isotropic : ∀ i j, ∑ r, u i r * v j r = 0
  /-- The first family is orthogonal to the image among the `B`-fields. -/
  fst_orthogonal : ∀ t j, ∑ r, A false t r * u j r = 0
  /-- The second family is orthogonal to the image among the `A`-fields. -/
  snd_orthogonal : ∀ t j, ∑ r, A true t r * v j r = 0
  /-- There are enough of them. -/
  card : Fintype.card ρ = Fintype.card ρ' + 2 * Fintype.card J

/-- The differential of an `A`-vector. -/
def imageVector (D : ρ → ρ → ℝ) (u : ρ → ℝ) (s : ρ) : ℝ :=
  ∑ r, u r * D r s

/-- The transposed differential of a `B`-vector. -/
def coimageVector (D : ρ → ρ → ℝ) (v : ρ → ℝ) (r : ρ) : ℝ :=
  ∑ s, D r s * v s

/-- The lines: on every component the vectors of the first family among the `A`-fields and those
of the second among the `B`-fields. -/
def pairedLine {ι : Type} (u v : J → ρ → ℝ) : Bool × ι × J → Bool × ι × ρ → ℝ
  | (true, i, j) => componentVector true i (u j)
  | (false, i, j) => componentVector false i (v j)

/-- The conjugates of the lines. -/
def pairedConjugate {ι : Type} (n : ℕ) (D : ρ → ρ → ℝ) (p : J → ℕ) (u v : J → ρ → ℝ) :
    Bool × ι × J → Bool × ι × ρ → ℝ
  | (true, i, j) => pairingSign n (p j) • componentVector false i (coimageVector D (v j))
  | (false, i, j) => pairingSign n (p j + 1) • componentVector true i (imageVector D (u j))

/-- The degrees of the lines. -/
def pairedDegree {ι : Type} (p : J → ℕ) : Bool × ι × J → ℤ
  | (true, _, j) => 1 - (p j : ℤ)
  | (false, _, j) => (p j : ℤ) - 1

section Frame

variable {n : ℕ} {ι : Type} [Fintype ι] {deg : ρ → ℕ} {deg' : ρ' → ℕ} {D : ρ → ρ → ℝ}
  {A : Bool → ρ' → ρ → ℝ} {p : J → ℕ} {u v : J → ρ → ℝ}

omit [Fintype ρ] [Fintype ι] in
/-- A vector of one kind made of a homogeneous one is homogeneous. -/
theorem componentVector_eq_zero_of_degree (k : Bool) (i : ι) {q : ℕ} {a : ρ → ℝ}
    (ha : ∀ r, deg r ≠ q → a r = 0) (y : Bool × ι × ρ)
    (h : coordinateDegree deg y ≠ (if k then 1 - (q : ℤ) else (q : ℤ) - 2)) :
    componentVector k i a y = 0 := by
  rw [componentVector_apply]
  by_cases hy : y.1 = k ∧ y.2.1 = i
  · rw [if_pos hy]
    refine ha _ fun e => h ?_
    obtain ⟨b, j, r⟩ := y
    obtain ⟨rfl, -⟩ := hy
    simp only [coordinateDegree]
    rw [show deg r = q from e]
  · rw [if_neg hy]

/-- **The lines and their conjugates are the frame of a fibre integral.** -/
theorem IsPairedFamily.frame (h : IsPairedFamily deg D A p u v)
    (hD : ∀ r s, deg s ≠ deg r + 1 → D r s = 0)
    (hAA : ∀ t t', ∑ r, A true t r * A false t' r = if t = t' then 1 else 0)
    (hA : ∀ b t r, deg r ≠ deg' t → A b t r = 0)
    (hAD : ∀ t s, ∑ r, A true t r * D r s = 0) (hDA : ∀ t r, ∑ s, D r s * A false t s = 0) :
    (∀ (l : Bool × ι × J) y,
      (coordinateDegree deg y ≠ pairedDegree p l → pairedLine u v l y = 0) ∧
      (coordinateDegree deg y ≠ -1 - pairedDegree p l → pairedConjugate n D p u v l y = 0)) ∧
    (∀ (l : Bool × ι × J) x,
      coordinatePairing n deg (pairedLine u v l) (componentMatrix ι A x) = 0 ∧
      coordinatePairing n deg (pairedConjugate n D p u v l) (componentMatrix ι A x) = 0) ∧
    (∀ l l' : Bool × ι × J,
      coordinatePairing n deg (pairedLine u v l) (pairedLine u v l') = 0 ∧
      coordinatePairing n deg (pairedLine u v l) (pairedConjugate n D p u v l') =
        if l = l' then 1 else 0) ∧
    Submodule.span ℝ (Set.range (componentMatrix ι A) ∪ Set.range (pairedLine (ι := ι) u v) ∪
      Set.range (pairedConjugate (ι := ι) n D p u v)) = ⊤ := by
  have hDu : ∀ j s, deg s ≠ p j + 1 → imageVector D (u j) s = 0 := fun j s hs =>
    Finset.sum_eq_zero fun r _ => by
      by_cases hr : deg r = p j
      · rw [hD r s (by rw [hr]; exact hs), mul_zero]
      · rw [h.fst_eq_zero j r hr, zero_mul]
  have hDv : ∀ j r, deg r ≠ p j → coimageVector D (v j) r = 0 := fun j r hr =>
    Finset.sum_eq_zero fun s _ => by
      by_cases hs : deg s = p j + 1
      · rw [hD r s (by omega), zero_mul]
      · rw [h.snd_eq_zero j s hs, mul_zero]
  have hdual : ∀ i j, ∑ r, u i r * coimageVector D (v j) r = if i = j then 1 else 0 :=
    fun i j => by
      rw [← h.dual i j]
      exact Finset.sum_congr rfl fun r _ => by
        rw [coimageVector, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm
  have hdual' : ∀ i j, ∑ s, v i s * imageVector D (u j) s = if i = j then 1 else 0 :=
    fun i j => by
      rw [show (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 from
        if_congr eq_comm rfl rfl, ← h.dual j i, Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by
        rw [imageVector, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hpair : ∀ (k k' : Bool) (i i' : ι) {q : ℕ} {a : ρ → ℝ} (b : ρ → ℝ),
      (∀ r, deg r ≠ q → a r = 0) →
      coordinatePairing n deg (componentVector k i a) (componentVector k' i' b) =
        if k ≠ k' ∧ i = i' then pairingSign n q * ∑ r, a r * b r else 0 :=
    fun k k' i i' q a b ha => by
      rw [coordinatePairing_componentVector, sum_pairingSign_mul ha]
  have hsmul : ∀ (c : ℝ) (x y : Bool × ι × ρ → ℝ),
      coordinatePairing n deg (c • x) y = c * coordinatePairing n deg x y ∧
      coordinatePairing n deg x (c • y) = c * coordinatePairing n deg x y := fun c x y => by
    show pairingForm deg n _ _ = _ * pairingForm deg n _ _ ∧
      pairingForm deg n _ _ = _ * pairingForm deg n _ _
    simp
  have horth : ∀ (l : Bool × ι × J) x,
      coordinatePairing n deg (pairedLine u v l) (componentMatrix ι A x) = 0 ∧
      coordinatePairing n deg (pairedConjugate n D p u v l) (componentMatrix ι A x) = 0 := by
    have h₁ : ∀ t j, ∑ r, u j r * A false t r = 0 := fun t j => by
      simp only [mul_comm (u j _), h.fst_orthogonal]
    have h₂ : ∀ t j, ∑ r, v j r * A true t r = 0 := fun t j => by
      simp only [mul_comm (v j _), h.snd_orthogonal]
    have h₃ : ∀ t j, ∑ r, coimageVector D (v j) r * A true t r = 0 := fun t j => by
      simp only [coimageVector, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [show ∑ r, D r s * v j s * A true t r = v j s * ∑ r, A true t r * D r s by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring, hAD, mul_zero]
    have h₄ : ∀ t j, ∑ s, imageVector D (u j) s * A false t s = 0 := fun t j => by
      simp only [imageVector, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum, hDA, mul_zero]
    rintro ⟨_ | _, i, j⟩ ⟨_ | _, i', t⟩ <;> rw [componentMatrix_eq] <;>
      simp only [pairedLine, pairedConjugate, hsmul, hpair _ _ _ _ _ (h.fst_eq_zero j),
        hpair _ _ _ _ _ (h.snd_eq_zero j), hpair _ _ _ _ _ (hDu j), hpair _ _ _ _ _ (hDv j),
        h₁, h₂, h₃, h₄, mul_zero, ite_self, and_self, ne_eq, not_true_eq_false, false_and,
        if_false]
  have hlines : ∀ l l' : Bool × ι × J,
      coordinatePairing n deg (pairedLine u v l) (pairedLine u v l') = 0 ∧
      coordinatePairing n deg (pairedLine u v l) (pairedConjugate n D p u v l') =
        if l = l' then 1 else 0 := by
    have h₁ : ∀ i j, ∑ r, v i r * u j r = 0 := fun i j => by
      simp only [mul_comm (v i _), h.isotropic]
    rintro ⟨_ | _, i, j⟩ ⟨_ | _, i', j'⟩ <;>
      refine ⟨by simp [pairedLine, hpair _ _ _ _ _ (h.fst_eq_zero j),
        hpair _ _ _ _ _ (h.snd_eq_zero j), h.isotropic, h₁], ?_⟩ <;>
      simp only [pairedLine, pairedConjugate, hsmul, hpair _ _ _ _ _ (h.fst_eq_zero j),
        hpair _ _ _ _ _ (h.snd_eq_zero j), hdual, hdual']
    all_goals
      by_cases hij : i = i' ∧ j = j'
      · obtain ⟨rfl, rfl⟩ := hij
        simp [pairingSign_mul_self]
      · rcases not_and_or.1 hij with e | e <;> simp [e]
  refine ⟨fun l y => ?_, horth, hlines, ?_⟩
  · obtain ⟨_ | _, i, j⟩ := l <;> refine ⟨fun hy => ?_, fun hy => ?_⟩
    · refine componentVector_eq_zero_of_degree false i (h.snd_eq_zero j) y fun e => hy (e.trans ?_)
      simp only [pairedDegree, Bool.false_eq_true, if_false]
      push_cast
      ring
    · rw [pairedConjugate, Pi.smul_apply, componentVector_eq_zero_of_degree true i (hDu j) y
        fun e => hy (e.trans ?_), smul_zero]
      simp only [pairedDegree, if_true]
      push_cast
      ring
    · exact componentVector_eq_zero_of_degree true i (h.fst_eq_zero j) y hy
    · rw [pairedConjugate, Pi.smul_apply, componentVector_eq_zero_of_degree false i (hDv j) y
        fun e => hy (e.trans ?_), smul_zero]
      simp only [pairedDegree, Bool.false_eq_true, if_false]
      ring
  · have hind : LinearIndependent ℝ (componentMatrix ι A) := by
      have hAA' : ∀ t t', ∑ r, A false t r * A true t' r = if t = t' then 1 else 0 :=
        fun t t' => by
          simp only [mul_comm (A false t _), hAA]
          exact if_congr eq_comm rfl rfl
      rw [Fintype.linearIndependent_iff]
      intro g hg x
      have hx := congrArg (pairingForm deg n (componentMatrix ι A (!x.1, x.2))) hg
      simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hx
      have hx' : ∀ x', pairingForm deg n (componentMatrix ι A (!x.1, x.2))
          (componentMatrix ι A x') = if x' = x then pairingSign n (deg' x.2.2) else 0 := by
        intro x'
        show coordinatePairing n deg _ _ = _
        obtain ⟨k, i, t⟩ := x
        obtain ⟨k', i', t'⟩ := x'
        rw [componentMatrix_eq, componentMatrix_eq, hpair _ _ _ _ _ (hA (!k) t)]
        cases k <;> cases k' <;> simp only [Bool.not_true, Bool.not_false, hAA, hAA', ne_eq,
          not_true_eq_false, false_and, if_false, Bool.false_eq_true, Bool.true_eq_false,
          not_false_eq_true, true_and, Prod.mk.injEq]
        all_goals
          by_cases hi : i = i' <;> by_cases ht : t = t' <;> simp [hi, ht, eq_comm]
      simp only [hx', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hx
      refine (mul_eq_zero.1 hx).resolve_right fun h0 => ?_
      have h1 := pairingSign_mul_self n (deg' x.2.2)
      simp [h0] at h1
    have hli := GluedState.linearIndependent_frame hind horth hlines
    have hspan := hli.span_eq_top_of_card_eq_finrank' (by
      rw [finrank_fintype_fun_eq_card]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, h.card]
      ring)
    rwa [Set.Sum.elim_range, Set.Sum.elim_range, ← Set.union_assoc] at hspan

end Frame

end FurtherTheorems.BVBFVGluing
