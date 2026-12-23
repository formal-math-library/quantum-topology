import Canon.Lemmas.GroupTheory.MagnusLie
import Canon.Lemmas.RingTheory.FreeSeriesCoeff
import Mathlib.Data.List.Lex
import Mathlib.Order.Preorder.Finite

/-!
# Comparing Magnus expansions at their first differing word

The words in a linearly ordered alphabet are ordered first by length and then lexicographically.
Two series with integer coefficients in non-commuting variables are compared at the first word
on which their coefficients differ.  Pulled back along the Magnus expansion this is a strict
total order on the free group.  It is invariant under multiplication on both sides, and also
under every endomorphism that is the identity on the abelianisation, because multiplication by
a series with constant term `1`, and such an endomorphism, leave the first non-zero term of a
series unchanged.

## Main definitions

* `FreeGroup.WordPrecedes`: the order on words by length and then lexicographically.
* `FreeGroup.SeriesLT`: comparison of two series at the first word where they differ.

## Main results

* `FreeGroup.magnus_seriesLT_trichotomy`, `FreeGroup.magnus_seriesLT_mul_left`,
  `FreeGroup.magnus_seriesLT_mul_right`: the bi-invariant total order on the free group.
* `FreeGroup.magnus_seriesLT_map`: invariance under endomorphisms trivial on the abelianisation.
-/

open GradedCompletion FreeAlgebra

namespace FreeGroup

variable {X : Type*} [LinearOrder X]

/-- The word `u` comes before the word `v` when it is shorter, or of the same length and
lexicographically smaller. -/
def WordPrecedes (u v : List X) : Prop :=
  u.length < v.length ∨ u.length = v.length ∧ u < v

/-- The order on words is irreflexive. -/
theorem WordPrecedes.irrefl (u : List X) : ¬WordPrecedes u u := by
  rintro (h | ⟨-, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl u h

/-- The order on words is transitive. -/
theorem WordPrecedes.trans {u v w : List X} (h : WordPrecedes u v) (h' : WordPrecedes v w) :
    WordPrecedes u w := by
  rcases h with h | ⟨h, h2⟩ <;> rcases h' with h' | ⟨h', h2'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h'.symm ▸ h)
  · exact Or.inl (h.symm ▸ h')
  · exact Or.inr ⟨h.trans h', h2.trans h2'⟩

/-- Two different words are comparable. -/
theorem WordPrecedes.trichotomy (u v : List X) : WordPrecedes u v ∨ u = v ∨ WordPrecedes v u := by
  rcases lt_trichotomy u.length v.length with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy u v with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The series `f` is smaller than the series `g` when at the first word, by length and then
lexicographically, where their coefficients differ, the coefficient of `f` is smaller. -/
def SeriesLT (f g : GradedCompletion (gradedPart ℤ X)) : Prop :=
  ∃ v : List X, (∀ w, WordPrecedes w v → wordCoeff ℤ w f = wordCoeff ℤ w g) ∧
    wordCoeff ℤ v f < wordCoeff ℤ v g

/-- No series is smaller than itself. -/
theorem seriesLT_irrefl (f : GradedCompletion (gradedPart ℤ X)) : ¬SeriesLT f f := by
  rintro ⟨v, -, h⟩
  exact lt_irrefl _ h

/-- The comparison of series is transitive. -/
theorem SeriesLT.trans {f g h : GradedCompletion (gradedPart ℤ X)} (h₁ : SeriesLT f g)
    (h₂ : SeriesLT g h) : SeriesLT f h := by
  obtain ⟨v, hv, hlt⟩ := h₁
  obtain ⟨v', hv', hlt'⟩ := h₂
  rcases WordPrecedes.trichotomy v v' with h' | rfl | h'
  · refine ⟨v, fun w hw => (hv w hw).trans (hv' w (hw.trans h')), ?_⟩
    rw [← hv' v h']
    exact hlt
  · exact ⟨v, fun w hw => (hv w hw).trans (hv' w hw), hlt.trans hlt'⟩
  · refine ⟨v', fun w hw => (hv w (hw.trans h')).trans (hv' w hw), ?_⟩
    rw [hv v' h']
    exact hlt'

omit [LinearOrder X] in
/-- The coefficient of a word, as a linear functional. -/
theorem wordCoeff_eq_wordCoeffL (v : List X) (f : GradedCompletion (gradedPart ℤ X)) :
    wordCoeff ℤ v f = wordCoeffL ℤ (FreeMonoid.ofList v) f :=
  (wordCoeffL_eq_wordCoeff ℤ (FreeMonoid.ofList v) f).symm

/-- The comparison of two series depends only on the first term in which they differ. -/
theorem seriesLT_of_component_sub_eq {d : ℕ} {f g f' g' : GradedCompletion (gradedPart ℤ X)}
    (hd : g - f ∈ degreeGE (gradedPart ℤ X) d) (hne : component (gradedPart ℤ X) d (g - f) ≠ 0)
    (hd' : g' - f' ∈ degreeGE (gradedPart ℤ X) d)
    (heq : component (gradedPart ℤ X) d (g' - f') = component (gradedPart ℤ X) d (g - f))
    (h : SeriesLT f g) : SeriesLT f' g' := by
  obtain ⟨v, hv, hlt⟩ := h
  have hle : v.length ≤ d := by
    by_contra hgt
    refine hne (component_eq_zero_iff.mpr fun w hw => ?_)
    rw [map_sub, wordCoeffL_eq_wordCoeff, wordCoeffL_eq_wordCoeff,
      hv (FreeMonoid.toList w) (Or.inl ?_), sub_self]
    change w.length < v.length
    omega
  have hlen : v.length = d := by
    refine le_antisymm hle (le_of_not_gt fun hlt' => ?_)
    have := mem_degreeGE_iff.mp hd (FreeMonoid.ofList v) hlt'
    rw [map_sub, ← wordCoeff_eq_wordCoeffL, ← wordCoeff_eq_wordCoeffL] at this
    omega
  have key : ∀ w : List X, w.length = d →
      wordCoeff ℤ w g' - wordCoeff ℤ w f' = wordCoeff ℤ w g - wordCoeff ℤ w f := by
    intro w hw
    have := component_eq_component_iff.mp heq (FreeMonoid.ofList w) hw
    rwa [map_sub, map_sub, ← wordCoeff_eq_wordCoeffL, ← wordCoeff_eq_wordCoeffL,
      ← wordCoeff_eq_wordCoeffL, ← wordCoeff_eq_wordCoeffL] at this
  refine ⟨v, fun w hw => ?_, by have := key v hlen; omega⟩
  rcases hw with hw | ⟨hw, hw2⟩
  · have := mem_degreeGE_iff.mp hd' (FreeMonoid.ofList w) (hlen ▸ hw)
    rw [map_sub, ← wordCoeff_eq_wordCoeffL, ← wordCoeff_eq_wordCoeffL] at this
    omega
  · have := key w (hw.trans hlen)
    have := hv w (Or.inr ⟨hw, hw2⟩)
    omega

omit [LinearOrder X] in
/-- Two different series differ first in some degree. -/
theorem exists_first_component_sub {f g : GradedCompletion (gradedPart ℤ X)} (h : f ≠ g) :
    ∃ d, g - f ∈ degreeGE (gradedPart ℤ X) d ∧ component (gradedPart ℤ X) d (g - f) ≠ 0 := by
  classical
  have hex : ∃ d, component (gradedPart ℤ X) d (g - f) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact h (sub_eq_zero.mp (GradedCompletion.ext fun d => by rw [hall d, map_zero])).symm
  exact ⟨Nat.find hex, mem_degreeGE.mpr fun e he => not_not.mp (Nat.find_min hex he),
    Nat.find_spec hex⟩

/-- Two different series are comparable. -/
theorem seriesLT_trichotomy (f g : GradedCompletion (gradedPart ℤ X)) :
    SeriesLT f g ∨ f = g ∨ SeriesLT g f := by
  classical
  by_cases h : f = g
  · exact Or.inr (Or.inl h)
  obtain ⟨d, hd, hne⟩ := exists_first_component_sub h
  let s : Finset (List X) :=
    ((basisFreeMonoid ℤ X).repr (component (gradedPart ℤ X) d (g - f))).support.image
      FreeMonoid.toList
  have hsne : s.Nonempty := by
    rw [Finset.image_nonempty, Finsupp.support_nonempty_iff]
    exact fun h0 => hne ((LinearEquiv.map_eq_zero_iff _).mp h0)
  obtain ⟨u, hu, hmin⟩ := s.exists_minimal hsne
  have hmem : ∀ w : List X, w ∈ s ↔ w.length = d ∧ wordCoeff ℤ w f ≠ wordCoeff ℤ w g := by
    intro w
    rw [wordCoeff_eq_wordCoeffL, wordCoeff_eq_wordCoeffL, ne_comm (a := wordCoeffL ℤ _ f),
      ← sub_ne_zero, ← map_sub]
    constructor
    · intro hw
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
      rw [Finsupp.mem_support_iff] at hm
      have hlen : m.length = d := by_contra fun hne' => hm (repr_component_eq_zero hne' _)
      exact ⟨hlen, by rwa [FreeMonoid.ofList_toList, wordCoeffL_apply_of_length hlen]⟩
    · rintro ⟨hlen, hw⟩
      refine Finset.mem_image.mpr ⟨FreeMonoid.ofList w, Finsupp.mem_support_iff.mpr ?_, rfl⟩
      rwa [← wordCoeffL_apply_of_length (show (FreeMonoid.ofList w).length = d from hlen)]
  obtain ⟨hlen, hcne⟩ := (hmem u).mp hu
  have hbefore : ∀ w, WordPrecedes w u → wordCoeff ℤ w f = wordCoeff ℤ w g := by
    rintro w (hw | ⟨hw, hw2⟩)
    · have := mem_degreeGE_iff.mp hd (FreeMonoid.ofList w) (hlen ▸ hw)
      rw [map_sub, ← wordCoeff_eq_wordCoeffL, ← wordCoeff_eq_wordCoeffL] at this
      omega
    · by_contra hne'
      exact not_le_of_gt hw2 (hmin ((hmem w).mpr ⟨hw.trans hlen, hne'⟩) hw2.le)
  rcases lt_or_gt_of_ne hcne with hlt | hlt
  · exact Or.inl ⟨u, hbefore, hlt⟩
  · exact Or.inr (Or.inr ⟨u, fun w hw => (hbefore w hw).symm, hlt⟩)

/-- Multiplying by series with constant term `1` preserves the comparison. -/
theorem seriesLT_mul_mul {f g a b : GradedCompletion (gradedPart ℤ X)}
    (ha : component (gradedPart ℤ X) 0 a = 1) (hb : component (gradedPart ℤ X) 0 b = 1)
    (h : SeriesLT f g) : SeriesLT (a * f * b) (a * g * b) := by
  have hne : f ≠ g := fun e => seriesLT_irrefl g (e ▸ h)
  obtain ⟨d, hd, hcomp⟩ := exists_first_component_sub hne
  have e : a * g * b - a * f * b = a * (g - f) * b := by rw [mul_sub, sub_mul]
  have h0 : ∀ x : GradedCompletion (gradedPart ℤ X), x ∈ degreeGE (gradedPart ℤ X) 0 := by simp
  have hag : a * (g - f) ∈ degreeGE (gradedPart ℤ X) d := by
    simpa using mul_mem_degreeGE (h0 a) hd
  refine seriesLT_of_component_sub_eq hd hcomp ?_ ?_ h
  · rw [e]
    simpa using mul_mem_degreeGE hag (h0 b)
  · have h1 := component_add_mul_of_mem_degreeGE hag (h0 b)
    have h2 := component_add_mul_of_mem_degreeGE (h0 a) hd
    rw [add_zero] at h1
    rw [zero_add] at h2
    rw [e, h1, h2, ha, hb, one_mul, mul_one]

/-- The Magnus expansion of a group element has constant term `1`. -/
theorem component_zero_magnus {Y : Type*} (g : FreeGroup Y) :
    component (gradedPart ℤ Y) 0
      (magnus ℤ Y g : (GradedCompletion (gradedPart ℤ Y))ˣ) = 1 := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [_root_.map_one, Units.val_one, component_zero_one]
  | of x => rw [component_magnus_of, if_pos rfl]
  | inv_of x ih => rw [component_magnus_of_inv, pow_zero]
  | mul g h hg hh => rw [_root_.map_mul, Units.val_mul, component_zero_mul, hg, hh, one_mul]

/-- The order on the free group is trichotomous. -/
theorem magnus_seriesLT_trichotomy (u v : FreeGroup X) :
    SeriesLT (magnus ℤ X u).val (magnus ℤ X v).val ∨ u = v ∨
      SeriesLT (magnus ℤ X v).val (magnus ℤ X u).val :=
  (seriesLT_trichotomy _ _).imp_right (Or.imp_left fun h =>
    magnus_injective ℤ X (Units.ext h))

/-- The order on the free group is invariant under multiplication on the left. -/
theorem magnus_seriesLT_mul_left (g : FreeGroup X) {u v : FreeGroup X}
    (h : SeriesLT (magnus ℤ X u).val (magnus ℤ X v).val) :
    SeriesLT (magnus ℤ X (g * u)).val (magnus ℤ X (g * v)).val := by
  simpa using seriesLT_mul_mul (component_zero_magnus g) component_zero_one h

/-- The order on the free group is invariant under multiplication on the right. -/
theorem magnus_seriesLT_mul_right (g : FreeGroup X) {u v : FreeGroup X}
    (h : SeriesLT (magnus ℤ X u).val (magnus ℤ X v).val) :
    SeriesLT (magnus ℤ X (u * g)).val (magnus ℤ X (v * g)).val := by
  simpa using seriesLT_mul_mul component_zero_one (component_zero_magnus g) h

omit [LinearOrder X] in
/-- The linear term of the Magnus expansion is additive on products. -/
theorem component_one_magnus_sub_one_mul (g h : FreeGroup X) :
    component (gradedPart ℤ X) 1 ((magnus ℤ X (g * h)).val - 1) =
      component (gradedPart ℤ X) 1 ((magnus ℤ X g).val - 1) +
        component (gradedPart ℤ X) 1 ((magnus ℤ X h).val - 1) := by
  have hm : ∀ x : FreeGroup X, (magnus ℤ X x).val - 1 ∈ degreeGE (gradedPart ℤ X) 1 := by
    intro x
    rw [mem_degreeGE]
    intro d hd
    obtain rfl : d = 0 := by omega
    rw [map_sub, component_zero_magnus, component_zero_one, sub_self]
  rw [_root_.map_mul, Units.val_mul]
  exact component_mul_of_sub_one_mem_degreeGE one_pos (hm g) (hm h)

omit [LinearOrder X] in
/-- An endomorphism that is the identity on the abelianisation keeps the first non-zero term of
the expansion of the group algebra: on the `n`-th power of the augmentation ideal it keeps the
term of degree `n`. -/
theorem component_magnusAlg_mapDomain {φ : FreeGroup X →* FreeGroup X}
    (hφ : ∀ x, component (gradedPart ℤ X) 1 ((magnus ℤ X (φ (of x))).val - 1) =
      component (gradedPart ℤ X) 1 ((magnus ℤ X (of x)).val - 1))
    {n : ℕ} {y : MonoidAlgebra ℤ (FreeGroup X)} (hy : y ∈ GroupAlgebra.augPow ℤ (FreeGroup X) n) :
    magnusAlg ℤ X (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ y) ∈ degreeGE (gradedPart ℤ X) n ∧
      component (gradedPart ℤ X) n (magnusAlg ℤ X (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ y)) =
        component (gradedPart ℤ X) n (magnusAlg ℤ X y) := by
  have hg : ∀ g, component (gradedPart ℤ X) 1 (magnus ℤ X (φ g)).val =
      component (gradedPart ℤ X) 1 (magnus ℤ X g).val := by
    intro g
    rw [← sub_left_inj (a := component (gradedPart ℤ X) 1 (1 : GradedCompletion (gradedPart ℤ X))),
      ← map_sub, ← map_sub]
    induction g using FreeGroup.induction_on with
    | C1 => rw [_root_.map_one]
    | of x => exact hφ x
    | inv_of x ih =>
      have h1 := component_one_magnus_sub_one_mul (φ (of x)) (φ (of x))⁻¹
      have h2 := component_one_magnus_sub_one_mul (of x) (of x)⁻¹
      rw [mul_inv_cancel, ih] at h1
      rw [mul_inv_cancel] at h2
      rw [_root_.map_inv]
      exact add_left_cancel (h1.symm.trans h2)
    | mul a b ha hb =>
      rw [_root_.map_mul, component_one_magnus_sub_one_mul, component_one_magnus_sub_one_mul,
        ha, hb]
  have haug : ∀ c, GroupAlgebra.aug ℤ (FreeGroup X) (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ c) =
      GroupAlgebra.aug ℤ (FreeGroup X) c := by
    intro c
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g r => simp
  induction n generalizing y with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [component_zero_magnusAlg, component_zero_magnusAlg, haug]
  | succ n ih =>
    rw [GroupAlgebra.augPow_succ] at hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have hlin : ∀ c, component (gradedPart ℤ X) 1
          (magnusAlg ℤ X (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ c)) =
            component (gradedPart ℤ X) 1 (magnusAlg ℤ X c) := by
        intro c
        induction c using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single g r =>
          rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
            magnusAlg_single, magnusAlg_single, map_smul, map_smul, hg]
      have hA : magnusAlg ℤ X (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ a) ∈
          degreeGE (gradedPart ℤ X) 1 := by
        rw [mem_degreeGE]
        intro d hd
        obtain rfl : d = 0 := by omega
        rw [component_zero_magnusAlg, haug, GroupAlgebra.mem_augSub.mp ha, map_zero]
      obtain ⟨hB, hBc⟩ := ih hb
      rw [add_comm n 1, _root_.map_mul (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ),
        _root_.map_mul (magnusAlg ℤ X), _root_.map_mul (magnusAlg ℤ X)]
      refine ⟨mul_mem_degreeGE hA hB, ?_⟩
      rw [component_add_mul_of_mem_degreeGE hA hB,
        component_add_mul_of_mem_degreeGE (magnusAlg_mem_degreeGE_one ℤ X ha)
          (magnusAlg_mem_degreeGE ℤ X hb), hlin, hBc]
    | add a _ b _ ha hb =>
      simp only [map_add]
      exact ⟨add_mem ha.1 hb.1, by rw [ha.2, hb.2]⟩

omit [LinearOrder X] in
/-- The extension of the Magnus expansion at a group element. -/
theorem magnusAlg_single_one (g : FreeGroup X) :
    magnusAlg ℤ X (MonoidAlgebra.single g 1) = (magnus ℤ X g).val := by
  rw [magnusAlg_single]
  exact one_smul ℤ _

/-- The order on the free group is invariant under an endomorphism that is the identity on the
abelianisation, for instance one that sends every generator to a conjugate of itself. -/
theorem magnus_seriesLT_map {φ : FreeGroup X →* FreeGroup X}
    (hφ : ∀ x, ∃ w, φ (of x) = w * of x * w⁻¹) {u v : FreeGroup X}
    (h : SeriesLT (magnus ℤ X u).val (magnus ℤ X v).val) :
    SeriesLT (magnus ℤ X (φ u)).val (magnus ℤ X (φ v)).val := by
  have hφ' : ∀ x, component (gradedPart ℤ X) 1 ((magnus ℤ X (φ (of x))).val - 1) =
      component (gradedPart ℤ X) 1 ((magnus ℤ X (of x)).val - 1) := by
    intro x
    obtain ⟨w, hw⟩ := hφ x
    have h1 := component_one_magnus_sub_one_mul w w⁻¹
    have h0 := component_one_magnus_sub_one_mul (1 : FreeGroup X) 1
    rw [mul_one, left_eq_add] at h0
    rw [mul_inv_cancel, h0] at h1
    rw [hw, component_one_magnus_sub_one_mul, component_one_magnus_sub_one_mul, add_right_comm,
      ← h1, zero_add]
  have hne : (magnus ℤ X u).val ≠ (magnus ℤ X v).val := fun e => seriesLT_irrefl _ (e ▸ h)
  obtain ⟨d, hd, hcomp⟩ := exists_first_component_sub hne
  let y : MonoidAlgebra ℤ (FreeGroup X) := MonoidAlgebra.single v 1 - MonoidAlgebra.single u 1
  have hy : magnusAlg ℤ X y = (magnus ℤ X v).val - (magnus ℤ X u).val := by
    simp [y, magnusAlg_single_one]
  have hy' : magnusAlg ℤ X (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ y) =
      (magnus ℤ X (φ v)).val - (magnus ℤ X (φ u)).val := by
    rw [map_sub, map_sub]
    simp [magnusAlg_single_one]
  have hmem : y ∈ GroupAlgebra.augPow ℤ (FreeGroup X) d := by
    rw [mem_augPow_iff_magnusAlg_mem_degreeGE, hy]
    exact hd
  obtain ⟨h1, h2⟩ := component_magnusAlg_mapDomain hφ' hmem
  rw [hy'] at h1 h2
  rw [hy] at h2
  exact seriesLT_of_component_sub_eq hd hcomp h1 h2 h

end FreeGroup
