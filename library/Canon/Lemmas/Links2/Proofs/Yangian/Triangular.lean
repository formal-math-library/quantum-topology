/-
The relations and the highest weight series of the Yangian with parameter one.
-/
import Canon.Lemmas.YangianWord.Triangular
import Canon.Published2.YangianVerma

/-!
# The relations of the Yangian with parameter one

The proofs construct modules of the Yangian of a simple Lie algebra at the parameter `ħ = 1`. They
first treat Drinfeld's relations without those among generators `x^±_{i,r}` of one sign, which are
`YangianWord.IsTriangular` for the matrix with the entries `(α_i, α_j) / 2`. With the exchange
relations and the Serre relations added they are the relations of the official Yangian. The series
of a highest weight in the proofs are the official ones.

## Main results

* `Published2.Links.Yangian.exists_algHom_iff`: the elements of an algebra which are the images of
  the generators of the Yangian.
* `Published2.Links.Yangian.series_eq`: the series of a highest weight agree.
-/

open QuantumGroup QuantumGroup.Yangian

namespace Published2.Links.Yangian

/-- **The series of a highest weight in the proofs is the official one** at the parameter one. -/
theorem series_eq {ι : Type*} (δ : ι → ℕ → ℂ) (i : ι) :
    YangianWord.series δ i = YangianVerma.weightSeries 1 (δ i) := by
  ext n
  cases n with
  | zero => simp [YangianVerma.weightSeries]
  | succ n => simp [YangianVerma.weightSeries, PowerSeries.coeff_one]

/-- **The relations of the Yangian in the proofs.** Elements of an algebra are the images of the
generators of the Yangian with the parameter one exactly when they satisfy the triangular relations
of the proofs, for the matrix with the entries `(α_i, α_j) / 2`, the exchange relations and the
Serre relations. -/
theorem exists_algHom_iff {I : Type*} [DecidableEq I] (C : CartanDatum I) {A : Type*} [Ring A]
    [Algebra ℂ A] (e : Bool → I → ℕ → A) (h : I → ℕ → A) :
    (∃ φ : QuantumGroup.Yangian C 1 →ₐ[ℂ] A,
        (∀ ε i r, φ (x C 1 ε i r) = e ε i r) ∧ ∀ i r, φ (xi C 1 i r) = h i r) ↔
      YangianWord.IsTriangular (fun i j => (C.pairing i j : ℂ) / 2) (e true) (e false) h ∧
        (∀ ε i j r s, ⁅e ε i (r + 1), e ε j s⁆ - ⁅e ε i r, e ε j (s + 1)⁆ =
          (sgn ε * C.pairing i j / 2) • (e ε i r * e ε j s + e ε j s * e ε i r)) ∧
        ∀ ε i j, i ≠ j → ∀ (r : Fin (C.serreExp i j) → ℕ) (s : ℕ),
          ∑ π : Equiv.Perm (Fin (C.serreExp i j)),
            (List.ofFn fun k => e ε i (r (π k))).foldr (fun a b => ⁅a, b⁆) (e ε j s) = 0 := by
  set ρ := FreeAlgebra.lift ℂ (Gen.rec e h : Gen I → A)
  have hx : ∀ ε i r, ρ (free (.x ε i r)) = e ε i r := fun _ _ _ => FreeAlgebra.lift_ι_apply _ _
  have hxi : ∀ i r, ρ (free (.xi i r)) = h i r := fun _ _ => FreeAlgebra.lift_ι_apply _ _
  have hlie : ∀ a b, ρ ⁅a, b⁆ = ⁅ρ a, ρ b⁆ := fun a b => by
    rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
  have hfold : ∀ (l : List (FreeAlgebra ℂ (Gen I))) (a : FreeAlgebra ℂ (Gen I)),
      ρ (l.foldr (fun p q => ⁅p, q⁆) a) = (l.map ρ).foldr (fun p q => ⁅p, q⁆) (ρ a) := fun l a => by
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, hlie, ih]
  trans ∀ ⦃a b⦄, Rel C 1 a b → ρ a = ρ b
  · refine ⟨?_, fun hrel => ⟨RingQuot.liftAlgHom ℂ ⟨ρ, hrel⟩,
      fun ε i r => (RingQuot.liftAlgHom_mkAlgHom_apply ℂ ρ hrel _).trans (hx ε i r),
      fun i r => (RingQuot.liftAlgHom_mkAlgHom_apply ℂ ρ hrel _).trans (hxi i r)⟩⟩
    rintro ⟨φ, hφ, hφ'⟩ a b hab
    have h1 : φ.comp (RingQuot.mkAlgHom ℂ (Rel C 1)) = ρ :=
      FreeAlgebra.hom_ext (funext fun g => by
        rcases g with ⟨ε, i, r⟩ | ⟨i, r⟩
        · exact (hφ ε i r).trans (hx ε i r).symm
        · exact (hφ' i r).trans (hxi i r).symm)
    rw [← h1]
    exact congrArg φ (RingQuot.mkAlgHom_rel ℂ hab)
  constructor
  · intro H
    have hshift : ∀ ε i j n s, YangianWord.cartanTerm h i (n + 1) * e ε j s -
        YangianWord.cartanTerm h i n * e ε j (s + 1) -
          (sgn ε * C.pairing i j / 2) • (YangianWord.cartanTerm h i n * e ε j s) =
        e ε j s * YangianWord.cartanTerm h i (n + 1) -
          e ε j (s + 1) * YangianWord.cartanTerm h i n +
            (sgn ε * C.pairing i j / 2) • (e ε j s * YangianWord.cartanTerm h i n) := by
      intro ε i j n s
      cases n with
      | zero =>
        have := H (.xi_zero_x ε i j s)
        rw [hlie, map_smul, hx, hxi, Ring.lie_def] at this
        simp only [YangianWord.cartanTerm_zero, YangianWord.cartanTerm_succ, one_mul, mul_one]
        linear_combination (norm := module) this
      | succ r =>
        have := H (.xi_x ε i j r s)
        simp only [map_sub, map_smul, map_add, map_mul, hx, hxi, Ring.lie_def] at this
        simp only [YangianWord.cartanTerm_succ]
        linear_combination (norm := module) this
    refine ⟨⟨fun i r j s => ?_, fun i j n s => ?_, fun i j n s => ?_, fun i j r s => ?_⟩,
      fun ε i j r s => ?_, fun ε i j hij r s => ?_⟩
    · have := H (.xi_xi i j r s)
      rw [hlie, hxi, hxi, map_zero] at this
      exact commute_iff_lie_eq.2 this
    · have := hshift true i j n s
      rwa [sgn, if_pos rfl, one_mul] at this
    · have := hshift false i j n s
      rw [sgn, if_neg Bool.false_ne_true, neg_one_mul, neg_div] at this
      linear_combination (norm := module) this
    · rw [← sub_eq_iff_eq_add', ← Ring.lie_def, ← hx, ← hx, ← hlie]
      split_ifs with hij
      · subst hij
        exact (H (.xPlus_xMinus i r s)).trans (hxi i _)
      · exact (H (.xPlus_xMinus_of_ne i j hij r s)).trans (map_zero ρ)
    · have := H (.x_x ε i j r s)
      simpa only [map_sub, hlie, map_smul, map_add, map_mul, hx, mul_one] using this
    · have := H (.serre ε i j hij r s)
      simpa only [map_sum, hfold, map_zero, List.map_ofFn, Function.comp_def, hx] using this
  · rintro ⟨H, h1, h2⟩ a b hab
    cases hab with
    | xi_xi i j r s =>
      rw [hlie, hxi, hxi, map_zero]
      exact (H.cartan_comm i r j s).lie_eq
    | xi_zero_x ε i j s =>
      rw [hlie, map_smul, hx, hxi, Ring.lie_def]
      cases ε
      · have := H.lower_shift i j 0 s
        simp only [YangianWord.cartanTerm, one_mul, mul_one] at this
        rw [sgn, if_neg Bool.false_ne_true]
        linear_combination (norm := module) this
      · have := H.raise_shift i j 0 s
        simp only [YangianWord.cartanTerm, one_mul, mul_one] at this
        rw [sgn, if_pos rfl]
        linear_combination (norm := module) this
    | xi_x ε i j r s =>
      simp only [map_sub, map_smul, map_add, map_mul, hx, hxi, Ring.lie_def]
      cases ε
      · have := H.lower_shift i j (r + 1) s
        simp only [YangianWord.cartanTerm_succ] at this
        rw [sgn, if_neg Bool.false_ne_true]
        linear_combination (norm := module) this
      · have := H.raise_shift i j (r + 1) s
        simp only [YangianWord.cartanTerm_succ] at this
        rw [sgn, if_pos rfl]
        linear_combination (norm := module) this
    | x_x ε i j r s =>
      rw [map_sub, hlie, hlie, map_smul, map_add, map_mul, map_mul, hx, hx, hx, hx, mul_one]
      exact h1 ε i j r s
    | xPlus_xMinus i r s =>
      rw [hlie, hx, hx, hxi, Ring.lie_def, H.raise_lower, if_pos rfl, add_sub_cancel_left]
    | xPlus_xMinus_of_ne i j hij r s =>
      rw [hlie, hx, hx, map_zero, Ring.lie_def, H.raise_lower, if_neg hij, add_zero, sub_self]
    | serre ε i j hij r s =>
      simpa only [map_sum, hfold, map_zero, List.map_ofFn, Function.comp_def, hx] using
        h2 ε i j hij r s

end Published2.Links.Yangian
