import Canon.Lemmas.Lie.TwistedRMatrix.Partners
import Canon.Lemmas.Lie.TwistedRMatrix.Positive
import Canon.Lemmas.Lie.TwistedRMatrix.SimpleCoefficients

/-!
# The simple weights of a family of operators

For a family of operators with the equations of a trigonometric r-matrix the weights of the lines in
`one` are the positive ones of an additive function. The partner of a vector of simple weight is
zero or again of simple weight: otherwise, by the opposite pair, the first weight would be a sum of
two positive ones.

## Main definitions

* `LieAlgebra.IsFamilyOrder`: an additive function for the weights of a family.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.exists_isFamilyOrder`: existence.
* `LieAlgebra.IsFamilyOrder.isSimpleWeight_partner`: partners of vectors of simple weight.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.BelavinDrinfeld

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {h : LieSubalgebra K L} {N : ℕ}
  {V : ℤ → Submodule K L} {F : ℤ → Module.End K L} {f : L × ℤ →+ ℚ} {m n : ℤ} {s t e u v x : L}

/-- An additive function on the weights of a torus that preserves a family of operators, positive on
exactly the nonzero weights of `one`. -/
structure IsFamilyOrder (N : ℕ) (V : ℤ → Submodule K L) (F : ℤ → Module.End K L)
    (h : LieSubalgebra K L) (f : L × ℤ →+ ℚ) : Prop where
  order : IsWeightOrder N V h f
  framed : IsFramedBy h V F
  cayley : IsLoopCayley (killingForm K L) N V F
  isUpperWeight_iff : ∀ t n, IsLoopWeight V h t n → t ≠ 0 → (IsUpperWeight V F h t n ↔ 0 < f (t, n))

variable [FiniteDimensional K L] [IsSimple K L] [CharZero K] [IsAlgClosed K]

/-- Every family has such a function. -/
theorem BelavinDrinfeld.IsLoopCayley.exists_isFamilyOrder
    (hF : IsLoopCayley (killingForm K L) N V F) : ∃ h f, IsFamilyOrder N V F h f := by
  obtain ⟨h, hV, hH⟩ := hF.exists_isLoopTorus
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := hV.exists_height hH hF
  refine ⟨h, f, ⟨⟨hV, ?_, hf1, fun t n ht ht0 ↦ ?_, hf2⟩, hH, hF, fun t n ht ht0 ↦ ?_⟩⟩
  · by_contra! h0
    refine IsSimple.non_abelian K (L := L) ⟨fun x y ↦ ?_⟩
    induction x using hV.induction_loopWeight with
    | h0 => simp
    | hadd u w h1 h2 => rw [add_lie, h1, h2, add_zero]
    | hp s hs i v hv =>
      induction y using hV.induction_loopWeight with
      | h0 => simp
      | hadd u w h1 h2 => rw [lie_add, h1, h2, add_zero]
      | hp t ht j w hw =>
        rw [h0 s hs] at hv
        rw [h0 t ht] at hw
        exact hV.lie_eq_zero_of_mem_zero hv hw
  · by_cases hu : IsUpperWeight V F h t n
    · exact (hf3 t n hu).ne'
    · exact (hf4 t n ht ht0 hu).ne
  · refine ⟨hf3 t n, fun hpos ↦ ?_⟩
    by_contra hu
    exact absurd hpos (hf4 t n ht ht0 hu).le.not_gt

namespace IsFamilyOrder

section Dual

omit [FiniteDimensional K L] [IsSimple K L] [CharZero K] [IsAlgClosed K]

/-- The additive function of the reversed family. -/
def dualOrder (f : L × ℤ →+ ℚ) : L × ℤ →+ ℚ :=
  f.comp (AddMonoidHom.prodMap (-AddMonoidHom.id L) (AddMonoidHom.id ℤ))

theorem dualOrder_apply (t : L) (n : ℤ) : dualOrder f (t, n) = f (-t, n) := rfl

end Dual

variable (hf : IsFamilyOrder N V F h f)
include hf

theorem dual : IsFamilyOrder N (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) h (dualOrder f) := by
  have hneg : ∀ t n, f (-t, n) = -f (t, -n) := fun t n ↦ by rw [← map_neg]; simp
  refine ⟨⟨hf.order.torus.reverse, hf.order.exists_ne_zero, ?_, fun t n ht ht0 ↦ ?_,
    fun t n ht ↦ ?_⟩, hf.framed.dual, hf.cayley.dual, fun t n ht ht0 ↦ ?_⟩
  · simpa [dualOrder_apply] using hf.order.pos
  · rw [dualOrder_apply, hneg, neg_ne_zero]
    exact hf.order.ne_zero t (-n) ht ht0
  · obtain ⟨k, hk⟩ := hf.order.exists_int t (-n) ht
    exact ⟨-k, by rw [dualOrder_apply, hneg, hk, Int.cast_neg]⟩
  · have ht' : IsLoopWeight V h t (-n) := ht
    have hiff := hf.isUpperWeight_iff t (-n) ht' ht0
    rw [dualOrder_apply, hneg, neg_pos]
    refine ⟨fun hu ↦ ?_, fun hlt ↦ ⟨ht0, ht, fun v hv ↦ ?_⟩⟩
    · refine lt_of_le_of_ne (le_of_not_gt fun hpos ↦ ?_) (hf.order.ne_zero t (-n) ht' ht0)
      obtain ⟨v, hv, hv0⟩ := ht'.exists_mem
      have h1 := hu.le_one hv
      rw [loopOne, IsLoopCayley.eigen_dual, sub_self] at h1
      exact hv0 (IsLoopCayley.one_inf_zero _ ((hiff.2 hpos).le_one hv) h1)
    · have hv' : v ∈ loopWeight V h t (-n) := hv
      rw [loopOne, IsLoopCayley.eigen_dual, sub_self]
      rcases eq_or_ne v 0 with rfl | hv0
      · exact zero_mem _
      refine (hf.order.torus.mem_one_or_zero hf.framed hf.cayley ht.1 ht0 hv').resolve_left
        fun h1 ↦ hlt.not_gt (hiff.1 ⟨ht0, ht', fun y hy ↦ ?_⟩)
      obtain ⟨a, rfl⟩ := hf.order.torus.exists_eq_smul ht.1 ht0 hv' hv0 hy
      exact Submodule.smul_mem _ _ h1

/-- The partner of a vector of positive weight is zero or of positive weight in the same degree. -/
theorem exists_partner (ht0 : t ≠ 0) (ht : IsPositiveWeight V h f (t, n))
    (he : e ∈ loopWeight V h t n) : ∃ v ∈ loopOne V F n, IsLoopPair V F n e v ∧ (v = 0 ∨
      ∃ s ∈ h, s ≠ 0 ∧ 0 < f (s, n) ∧ v ∈ loopWeight V h s n ∧ IsLoopPair V F 0 t s) := by
  have hV := hf.order.torus
  obtain ⟨v, hv, hp⟩ := IsLoopPair.exists_mem_one hf.cayley
    (((hf.isUpperWeight_iff t n ht.1 ht0).2 ht.2).le_one he)
  refine ⟨v, hv, hp, or_iff_not_imp_left.2 fun hv0 ↦ ?_⟩
  obtain ⟨s, hs, hvs, hp0⟩ := hV.exists_partner hf.framed hf.cayley ht.1.1 he hv hp hv0
  have hsw := isLoopWeight_of_mem hs hvs hv0
  have hs0 : s ≠ 0 := by
    rintro rfl
    have e1 := hp0.form hf.cayley (by rw [neg_zero]; exact hp0)
    rw [map_zero] at e1
    exact hV.killingForm_self_ne_zero ht.1 ht0 e1
  refine ⟨s, hs, hs0, (hf.isUpperWeight_iff s n hsw hs0).1 ⟨hs0, hsw, fun y hy ↦ ?_⟩, hvs, hp0⟩
  obtain ⟨a, rfl⟩ := hV.exists_eq_smul hs hs0 hvs hv0 hy
  exact Submodule.smul_mem _ _ hv

omit [IsSimple K L] [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] hf in
theorem isLoopPair_pow_ad [IsKilling K L] (hF : IsLoopCayley (killingForm K L) N V F) {u' v' : L}
    (hu : IsLoopPair V F n u u') (hv : IsLoopPair V F m v v') (k : ℕ) :
    IsLoopPair V F (m + k * n) ((ad K L u ^ k) v) ((ad K L u' ^ k) v') := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ad_apply, ad_apply,
      show m + ((k + 1 : ℕ) : ℤ) * n = n + (m + k * n) by push_cast; ring]
    exact hu.lie hF ih

/-- The partner of a vector of simple weight is zero or of simple weight. -/
theorem isSimpleWeight_partner (ht : IsSimpleWeight V h f (t, n)) (he : e ∈ loopWeight V h t n)
    (hp : IsLoopPair V F n e v) (hs : s ∈ h) (hs0 : s ≠ 0) (hsf : 0 < f (s, n))
    (hv : v ∈ loopWeight V h s n) (hv0 : v ≠ 0) : IsSimpleWeight V h f (s, n) := by
  by_contra hns
  have hV := hf.order.torus
  have hspos : IsPositiveWeight V h f (s, n) := ⟨isLoopWeight_of_mem hs hv hv0, hsf⟩
  obtain ⟨q, hq, k, hk, hpos, hne0, hlt⟩ := hf.order.exists_descent hspos hs0 hns
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hlt
  obtain ⟨w, hw, hvw⟩ := hV.exists_killingForm_ne_zero hs hv hv0
  -- the opposite vector is a repeated bracket with one of a simple weight
  have hqn := hV.isLoopWeight_neg hq.2.1.1
  obtain ⟨g, hg, hg0⟩ := hqn.exists_mem
  obtain ⟨g', hg', hsl⟩ := hV.exists_isSl2Triple hqn (neg_ne_zero.2 hq.1) hg hg0
  obtain ⟨w', hw', rfl⟩ := hV.loopWeight_le_map hqn (neg_ne_zero.2 hq.1) hsl hg hg' (s := -s)
    (m := -n) (c := k) (by simpa using hk) hw
  have hw0 : w' ≠ 0 := by
    rintro rfl
    simp at hvw
  have hsub : (s, n) - k • q = (s - (k : ℤ) • q.1, n - k * q.2) := by ext <;> simp
  rw [hsub] at hpos hne0
  replace hw' : w' ∈ loopWeight V h (-(s - (k : ℤ) • q.1)) (-(n - k * q.2)) := by
    rwa [show -(s - (k : ℤ) • q.1) = -s - (k : ℤ) • -q.1 by module,
      show -(n - k * q.2) = -n - k * -q.2 by ring]
  -- the partners of the reversed family
  obtain ⟨z₁, hz₁, hp₁, h₁⟩ := hf.dual.exists_partner (neg_ne_zero.2 hq.1)
    ⟨hqn, by rw [dualOrder_apply, neg_neg]; exact hq.2.1.2⟩ hg
  obtain ⟨z₂, hz₂, hp₂, h₂⟩ := hf.dual.exists_partner (neg_ne_zero.2 hne0)
    ⟨hV.isLoopWeight_neg hpos.1, by rw [dualOrder_apply, neg_neg]; exact hpos.2⟩ hw'
  have hp' := isLoopPair_pow_ad hf.dual.cayley hp₁ hp₂ k
  rw [show n - k * q.2 + k * q.2 = - -n by ring, IsLoopPair.dual_iff] at hp'
  have hform := hp.form hf.cayley hp'
  rw [← hform] at hvw
  have hne : (ad K L z₁ ^ k) z₂ ≠ 0 := fun h0 ↦ hvw (by rw [h0, map_zero])
  have hz₂0 : z₂ ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
  have hz₁0 : z₁ ≠ 0 := by
    rintro rfl
    exact hne (by simp [hk0])
  obtain ⟨r₁, hr₁, -, hf₁, hz₁', -⟩ := h₁.resolve_left hz₁0
  obtain ⟨r₂, hr₂, -, hf₂, hz₂', -⟩ := h₂.resolve_left hz₂0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  replace hz₁' : z₁ ∈ loopWeight V h r₁ (-q.2) := hz₁'
  replace hz₂' : z₂ ∈ loopWeight V h r₂ (-(n - (j + 1 : ℕ) * q.2)) := hz₂'
  have hy := hV.pow_ad_mem_loopWeight hz₁' hz₂' j
  have hy1 := hV.pow_ad_mem_loopWeight hz₁' hz₂' (j + 1)
  have hy0 : (ad K L z₁ ^ j) z₂ ≠ 0 := fun h0 ↦ hne (by
    rw [pow_succ', Module.End.mul_apply, h0, map_zero])
  -- the weight is a sum of two positive ones
  have hsum : t + (r₂ + ((j + 1 : ℕ) : ℤ) • r₁) = 0 := by
    by_contra hne'
    exact hvw (hV.killingForm_eq_zero_of_add_ne_zero ht.2.1.1.1
      (h.add_mem hr₂ (zsmul_mem hr₁ _)) he hy1 hne')
  have hb := hV.isLoopWeight_neg (isLoopWeight_of_mem hr₁ hz₁' hz₁0)
  have hc := hV.isLoopWeight_neg (isLoopWeight_of_mem (h.add_mem hr₂ (zsmul_mem hr₁ _)) hy hy0)
  rw [neg_neg] at hb
  rw [dualOrder_apply] at hf₁ hf₂
  have hcn : -(-(n - (j + 1 : ℕ) * q.2) + j * -q.2) = n - q.2 := by push_cast; ring
  rw [hcn] at hc
  refine ht.2.2 (-r₁, q.2) (-(r₂ + (j : ℤ) • r₁), n - q.2) ⟨hb, hf₁⟩ ⟨hc, ?_⟩ ?_
  · rw [show (-(r₂ + (j : ℤ) • r₁), n - q.2) = (-r₂, n - (j + 1 : ℕ) * q.2) + j • (-r₁, q.2) by
      ext
      · simp [add_comm]
      · push_cast
        simp
        ring, map_add, map_nsmul]
    positivity
  · ext
    · simp only [Prod.mk_add_mk]
      rw [eq_neg_of_add_eq_zero_left hsum]
      push_cast
      module
    · simp

end IsFamilyOrder

end LieAlgebra
