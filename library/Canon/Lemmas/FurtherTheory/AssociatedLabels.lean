/-
The fusion categories associated with O(N) and Sp(N) by the labels of their simple objects.
-/
import Canon.Lemmas.FurtherTheory.AssociatedFusionSets
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.FusionRegimes
import Canon.Lemmas.StatementNotions.TubaWenzl.FiniteQuotient
import Canon.TensorCat.GrothendieckEquivalence

/-!
# Associated fusion categories and their fusion rules

Section 6.2 of Tuba and Wenzl describes three fusion rings by a set of Young diagrams, bounded
by `N` and `M`, and the rule of adding or removing one box. A semisimple braided tensor category
has one of these rings exactly when it has the Grothendieck ring of a category associated with
the group, at a root of unity `q` whose order is fixed by `N` and `M`.

* `FurtherTheory.exists_associated_of_labelling`: a category so labelled is, up to the twist
  along the parity, tensor equivalent to an associated one.
* `FurtherTheory.symplectic_associated_iff`: case (c), `Sp(N)` and `q ^ 2` of order
  `2 N + 2 M + 2`.
* `FurtherTheory.orthoSymplectic_associated_iff`: case (b), seen from `Sp(M)`, with `q ^ 2` of
  order `N + 2 M`.
* `FurtherTheory.orthogonal_associated_iff`: case (a), `O(N)` and `q ^ 2` of order `N + M - 2`,
  where the label set has one diagram more than is printed.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl TubaWenzl
  FurtherTheory.AssociatedFusion

namespace FurtherTheory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [IsSemisimple C]
  [IsTensor ℂ C] {o o' : Bool} {N M : ℕ} {X : YoungDiagram → C}

/-- A category with these labels has a model with the same bounds. -/
theorem hasBoundModel_of_labelling (hN : 2 ≤ N) (hM : 2 ≤ M) (ho : o = true → 3 ≤ N)
    (ho' : o' = true → 3 ≤ M) (hX : IsBoxRuleLabelling (sectionLabels o o' N M) X) :
    HasBoundModel C o o' N M := by
  cases o'
  · replace hX : IsBoxRuleLabelling (labelSet o false N M) X := by cases o <;> exact hX
    rcases eq_or_lt_of_le hM with rfl | hM3
    · exact hasBoundModel_twoColumns hN ho hX
    rcases eq_or_lt_of_le hN with rfl | hN3
    · obtain rfl : o = false := by
        by_contra h
        exact absurd (ho (by simpa using h)) (by norm_num)
      have h := hX.transpose
      rw [preimage_transpose_labelSet] at h
      exact (hasBoundModel_twoColumns hM (fun h => by simp at h) h).transpose
    · exact hasBoundModel_fusion hN3 hM3 hX
  · cases o
    · have h := (show IsBoxRuleLabelling (labelSet false true N M) X from hX).transpose
      rw [preimage_transpose_labelSet] at h
      rcases eq_or_lt_of_le hN with rfl | hN3
      · exact (hasBoundModel_twoColumns hM ho' h).transpose
      · exact (hasBoundModel_fusion (ho' rfl) hN3 h).transpose
    · exact hasBoundModel_completed (ho rfl) (ho' rfl) hX

/-- **From the labels to the category.** A category with one of the three label sets and the
one-box rule has the Grothendieck ring of a category associated with the group of the column
bound, and is tensor equivalent to it or to its twist along the parity. -/
theorem exists_associated_of_labelling (hN : 2 ≤ N) (hM : 2 ≤ M) (ho : o = true → 3 ≤ N)
    (ho' : o' = true → 3 ≤ M) (hX : IsBoxRuleLabelling (sectionLabels o o' N M) X) :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D) (_ : MonoidalCategory D)
      (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D) (_ : BraidedCategory D) (V : D) (q : ℂ),
      IsAssociatedFusionCategory (!o) N q V ∧
      IsPrimitiveRoot (q ^ 2) (exponent o N + exponent o' M) ∧ IsGrothendieckEquivalent D C ∧
      (IsTensorEquivalent ℂ C D ∨
        ∃ (γ : Grading (Multiplicative (ZMod 2)) D) (ξ : ℂˣ) (hξ : ξ ^ 4 = 1),
          (∀ (W : D) (n : ℕ), Simple W → Nontrivial (W ⟶ BraidRep.tensorPow V n) →
            γ.component (Multiplicative.ofAdd (n : ZMod 2)) W) ∧
          (ξ : ℂ) ^ 2 = -1 ∧ IsTensorEquivalent ℂ C (ParityTwist γ ξ hξ).1) := by
  obtain ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, V, q, r, l, hl, hb, hb', hd, hK, ⟨j, hj⟩, heq⟩ :=
    hasBoundModel_of_labelling hN hM ho ho' hX
  have hfinC : (GrothendieckRing.simpleClasses C).Finite := by
    refine ((finite_sectionLabels ho ho').image fun μ => GrothendieckRing.mk (X μ)).subset ?_
    rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨μ, ⟨hμ, ⟨e⟩⟩, -⟩ := hX.2.2.2.2.1 Z hZ
    exact ⟨μ, hμ, (GrothendieckRing.mk_eq_of_iso e).symm⟩
  have hfinD : (GrothendieckRing.simpleClasses D).Finite :=
    Set.Finite.of_finite_image (hj.symm ▸ hfinC) j.injective.injOn
  exact ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, q,
    StatementNotions.isAssociatedFusionCategory_of_bound (by omega) hl hb hd hK hfinD,
    order_eq_exponent_add hl hb hb' ▸ hl, ⟨j, hj⟩, heq⟩

omit [IsSemisimple C] [IsTensor ℂ C] in
/-- **From the category to the labels.** The simple objects of an associated category are
labelled by the diagrams of the bound `N` and of the bound `M` that the order of `q ^ 2` gives.
The hypothesis `hkind` says that this order leaves no choice of the kind of the second bound. -/
theorem exists_labelling_of_associated {q : ℂ} {V : C}
    (h : IsAssociatedFusionCategory (!o) N q V)
    (hl : IsPrimitiveRoot (q ^ 2) (exponent o N + exponent o' M)) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkind : (o' = false → o = false) ∧ (o' = true → Odd M ∨ o = true ∧ Even N)) :
    ∃ Y : YoungDiagram → C, IsBoxRuleLabelling (sectionLabels o o' N M) Y := by
  obtain ⟨_, -, r, l, hlr, -, hd, hG, hK⟩ := isAssociatedFusionCategory_iff.1 h
  obtain rfl : l = exponent o N + exponent o' M := hlr.unique hl
  have hb : Bound o (exponent o N + exponent o' M) N q r := by
    cases o
    · refine ⟨?_, (hG.resolve_left (by simp)).2.2⟩
      cases o' <;> simp only [exponent] <;> omega
    · exact ⟨hN, (hG.resolve_right (by simp)).2⟩
  obtain ⟨o₁, M₁, hM₁, hb₁, -⟩ := exists_second_bound hl (by rwa [add_comm]) hb
  have he := order_eq_exponent_add hl hb hb₁
  obtain rfl : o₁ = o' := by
    cases o₁ <;> cases o'
    · rfl
    · rcases hkind.2 rfl with hodd | ⟨rfl, hev⟩
      · obtain ⟨t, rfl⟩ := hodd
        simp only [exponent] at he
        omega
      · exact absurd (hb.odd_of_symplectic hl hb₁) (Nat.not_odd_iff_even.2 hev)
    · obtain rfl := hkind.1 rfl
      obtain ⟨htb, htb', -⟩ := isFusionParameter_transpose hl (by rwa [add_comm]) hb hb₁
      obtain ⟨t, rfl⟩ := htb.odd_of_symplectic (isPrimitiveRoot_neg_inv_sq hl) htb'
      simp only [exponent] at he
      omega
    · rfl
  obtain rfl : M₁ = M := by
    cases o₁ <;> simp only [exponent] at he <;> omega
  obtain ⟨Y, hY, -⟩ := exists_marked hK hd hl hb hb₁ (GrothendieckRing.finite_simpleClasses ℂ C)
  exact ⟨Y, hY⟩

/-- The ring of an associated category is the fusion ring of its labels. -/
theorem associated_iff_labelling (hN : 2 ≤ N) (hM : 2 ≤ M) (ho : o = true → 3 ≤ N)
    (ho' : o' = true → 3 ≤ M)
    (hkind : (o' = false → o = false) ∧ (o' = true → Odd M ∨ o = true ∧ Even N)) :
    (∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : BraidedCategory D) (V : D) (q : ℂ),
      IsAssociatedFusionCategory (!o) N q V ∧
      IsPrimitiveRoot (q ^ 2) (exponent o N + exponent o' M) ∧ IsGrothendieckEquivalent D C) ↔
      ∃ Y : YoungDiagram → C, IsBoxRuleLabelling (sectionLabels o o' N M) Y := by
  constructor
  · rintro ⟨D, _, _, _, _, _, _, _, V, q, h, hl, i, hi⟩
    have := h.isFusion
    obtain ⟨Y, hY⟩ := exists_labelling_of_associated h hl hN hM hkind
    obtain ⟨Y', hY', -⟩ := (BraidedCategorification.self ℂ D).exists_labelling
      ({ C := C, iso := ⟨i, hi⟩ } :
        BraidedCategorification.{0, u, v, u} ℂ (GrothendieckRing.simpleClasses D)) hY
    exact ⟨Y', hY'⟩
  · rintro ⟨Y, hY⟩
    obtain ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, q, h, hl, hi, -⟩ :=
      exists_associated_of_labelling hN hM ho ho' hY
    exact ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, q, h, hl, hi⟩

/-- **The symplectic fusion category** of section 6.2 (c): a category has the Grothendieck ring
of a category associated with `Sp(N)` at `q ^ 2` of order `2 N + 2 M + 2` exactly when its simple
objects are the diagrams with at most `N` rows and `M` columns, with the one-box rule. -/
theorem symplectic_associated_iff (hN : 2 ≤ N) (hM : 2 ≤ M) :
    (∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : BraidedCategory D) (V : D) (q : ℂ),
      IsAssociatedFusionCategory true N q V ∧
      IsPrimitiveRoot (q ^ 2) (2 * N + 2 * M + 2) ∧ IsGrothendieckEquivalent D C) ↔
      ∃ Y : YoungDiagram → C, IsBoxRuleLabelling (symplecticLabels N M) Y := by
  have e : exponent false N + exponent false M = 2 * N + 2 * M + 2 := by
    simp only [exponent]; omega
  have h := associated_iff_labelling (C := C) (o := false) (o' := false) hN hM
    (fun h => by simp at h) (fun h => by simp at h) ⟨fun _ => rfl, fun h => by simp at h⟩
  rw [show sectionLabels false false N M = symplecticLabels N M from labelSet_false_false N M,
    e] at h
  exact h

/-- **The ortho-symplectic fusion category** of section 6.2 (b), for odd `N`: a category has the
Grothendieck ring of a category associated with `Sp(M)` at `q ^ 2` of order `N + 2 M` exactly
when its simple objects are the diagrams with at most `N` boxes in the first two columns and `M`
in the first row, with the one-box rule. -/
theorem orthoSymplectic_associated_iff (hN : 3 ≤ N) (hodd : Odd N) (hM : 2 ≤ M) :
    (∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : BraidedCategory D) (V : D) (q : ℂ),
      IsAssociatedFusionCategory true M q V ∧
      IsPrimitiveRoot (q ^ 2) (N + 2 * M) ∧ IsGrothendieckEquivalent D C) ↔
      ∃ Y : YoungDiagram → C, IsBoxRuleLabelling (orthoSymplecticLabels N M) Y := by
  have e : exponent false M + exponent true N = N + 2 * M := by
    simp only [exponent]; omega
  have h := associated_iff_labelling (C := C) (o := false) (o' := true) hM
    (le_trans (by norm_num) hN) (fun h => by simp at h) (fun _ => hN)
    ⟨fun h => by simp at h, fun _ => Or.inl hodd⟩
  rw [e] at h
  refine h.trans ⟨?_, ?_⟩ <;> rintro ⟨Y, hY⟩ <;> refine ⟨fun μ => Y μ.transpose, ?_⟩
  · rw [← labelSet_true_false, ← preimage_transpose_labelSet false true M N]
    exact hY.transpose
  · show IsBoxRuleLabelling (labelSet false true M N) _
    rw [← preimage_transpose_labelSet true false N M, labelSet_true_false]
    exact hY.transpose

/-- **The orthogonal fusion category** of section 6.2 (a), for even `N` or odd `M`: a category
has the Grothendieck ring of a category associated with `O(N)` at `q ^ 2` of order `N + M - 2`
exactly when its simple objects are the diagrams with at most `N` boxes in the first two columns
and `M` in the first two rows and one diagram more, with the one-box rule. For odd `N` and even
`M` the order does not tell the sign of `r`; exchange the two bounds. -/
theorem orthogonal_associated_iff (hN : 3 ≤ N) (hM : 3 ≤ M) (hNM : Even N ∨ Odd M) :
    (∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : BraidedCategory D) (V : D) (q : ℂ),
      IsAssociatedFusionCategory false N q V ∧
      IsPrimitiveRoot (q ^ 2) (N + M - 2) ∧ IsGrothendieckEquivalent D C) ↔
      ∃ Y : YoungDiagram → C, IsBoxRuleLabelling (completedLabels N M) Y := by
  have e : exponent true N + exponent true M = N + M - 2 := by simp only [exponent]; omega
  have h := associated_iff_labelling (C := C) (o := true) (o' := true) (le_trans (by norm_num) hN)
    (le_trans (by norm_num) hM) (fun _ => hN) (fun _ => hM)
    ⟨fun h => by simp at h, fun _ => hNM.symm.imp id fun h => ⟨rfl, h⟩⟩
  rw [e] at h
  exact h

end FurtherTheory
