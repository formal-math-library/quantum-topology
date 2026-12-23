/-
The categories of orthogonal type as quotients of the Kauffman skein category.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.DeterminationClassical
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientModel

/-!
# Categories of orthogonal type as Kauffman quotients

* `TubaWenzl.isKauffmanQuotient_of_familyData`: a category labelled by the diagrams of `O(N)`
  whose scalar `γ` squares to `1` is a Kauffman quotient.
* `TubaWenzl.exists_orthogonal_parameters`: its parameters in the normal form of Tuba and Wenzl.
* `TubaWenzl.exists_parityGrading_tensorPow`: the parity of the tensor powers of the generator.
* `TubaWenzl.eq_or_eq_neg_inv`: the solutions of `t - t⁻¹ = q - q⁻¹`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl

universe w v u

/-- The two solutions of `t - t⁻¹ = q - q⁻¹`. -/
theorem eq_or_eq_neg_inv {k : Type*} [Field k] {q t : k} (hq : q ≠ 0) (ht : t ≠ 0)
    (h : t - t⁻¹ = q - q⁻¹) : t = q ∨ t = -q⁻¹ := by
  have e : (t - q) * (t + q⁻¹) = 0 := by
    field_simp at h ⊢
    linear_combination h
  rcases mul_eq_zero.1 e with e | e
  · exact Or.inl (sub_eq_zero.1 e)
  · exact Or.inr (eq_neg_of_add_eq_zero_left e)

/-- The parameters `γ (q - q⁻¹)`, `γ q ^ (N - 1)`, `1 + [N - 1]` with a sign `γ`, in normal
form: `q` is not a root of unity and `r` is `± q ^ (N - 1)`, or `q = r = ±1`. -/
theorem exists_orthogonal_parameters {N : ℕ} (hN : 1 ≤ N) {q : ℂˣ}
    (hq : IsClassicalValue (q : ℂ)) {γ : ℂ} (hγ : γ ^ 2 = 1) :
    ∃ q' r' d : ℂ,
      ((q' ≠ 0 ∧ ¬ IsOfFinOrder q' ∧
          (Even N ∧ r' = q' ^ ((N : ℤ) - 1) ∨
            Odd N ∧ (r' = q' ^ ((N : ℤ) - 1) ∨ r' = -q' ^ ((N : ℤ) - 1))) ∧
          d = 1 + (r' - r'⁻¹) / (q' - q'⁻¹)) ∨
        ((q' = 1 ∨ q' = -1) ∧ r' = q' ∧ (d = (N : ℂ) ∨ Odd N ∧ d = 2 - (N : ℂ)))) ∧
      γ * ((q : ℂ) - (q : ℂ)⁻¹) = q' - q'⁻¹ ∧ γ * (q : ℂ) ^ (N - 1) = r' ∧
      1 + qInt q (N - 1) = d := by
  obtain hγ' : γ = 1 ∨ γ = -1 := sq_eq_one_iff.1 hγ
  have hγi : γ⁻¹ = γ := by rcases hγ' with rfl | rfl <;> norm_num
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases hfin : IsOfFinOrder (q : ℂ)
  · obtain ⟨s, hs, rfl⟩ : ∃ s : ℂˣ, (s = 1 ∨ s = -1) ∧ q = s := by
      rcases hq with h | h | h
      · exact ⟨1, Or.inl rfl, Units.ext h⟩
      · exact ⟨-1, Or.inr rfl, Units.ext (by simpa using h)⟩
      · exact absurd hfin h
    refine ⟨γ * (q : ℂ) ^ n, γ * (q : ℂ) ^ n, _, Or.inr ⟨?_, rfl, ?_⟩, ?_, rfl, rfl⟩
    · have : (γ * (q : ℂ) ^ n) ^ 2 = 1 := by
        rw [mul_pow, hγ, one_mul, ← pow_mul, mul_comm n 2, pow_mul]
        rcases hs with rfl | rfl <;> simp
      exact sq_eq_one_iff.1 this
    · rcases hs with rfl | rfl
      · left
        rw [qInt_one_unit]
        push_cast
        ring
      · rw [qInt_neg_one]
        rcases Nat.even_or_odd n with h | h
        · refine Or.inr ⟨h.add_one, ?_⟩
          rw [h.neg_one_pow]
          push_cast
          ring
        · left
          rw [h.neg_one_pow]
          push_cast
          ring
    · rcases hγ' with rfl | rfl <;> rcases hs with rfl | rfl <;>
        rcases neg_one_pow_eq_or ℂ n with h | h <;> simp [h]
  · have hfin' : ¬ IsOfFinOrder (γ * (q : ℂ)) := fun h => hfin (by
      obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * m, by omega, ?_⟩
      have := congrArg (· ^ 2) e
      simp only [one_pow, ← pow_mul, mul_comm m 2] at this
      rwa [mul_pow, pow_mul γ, hγ, one_pow, one_mul] at this)
    have hz : γ * ((q : ℂ) - (q : ℂ)⁻¹) = γ * q - (γ * q)⁻¹ := by rw [mul_inv, hγi]; ring
    have hne : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := fun e => hfin (by
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩
      have := q.ne_zero
      field_simp at e
      linear_combination e)
    refine ⟨γ * q, γ * (q : ℂ) ^ n, _, Or.inl ⟨mul_ne_zero ?_ q.ne_zero, hfin', ?_, ?_⟩, hz,
      rfl, rfl⟩
    · intro h; simp [h] at hγ
    · have e : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      rw [e, zpow_natCast, mul_pow]
      rcases hγ' with rfl | rfl
      · rcases Nat.even_or_odd (n + 1) with h | h
        · exact Or.inl ⟨h, by simp⟩
        · exact Or.inr ⟨h, Or.inl (by simp)⟩
      · rcases Nat.even_or_odd n with h | h
        · exact Or.inr ⟨h.add_one, Or.inr (by simp [h.neg_one_pow])⟩
        · exact Or.inl ⟨h.add_one, by simp [h.neg_one_pow]⟩
    · rw [← hz, mul_inv, hγi, ← mul_sub, mul_div_mul_left _ _ (by intro h; simp [h] at hγ),
        ← inv_pow, ← qInt_mul_sub, mul_div_cancel_right₀ _ hne]

variable {A : Type w} [Ring A] {B : Set A}

/-- **A category labelled by the diagrams of `O(N)` with `γ ^ 2 = 1` is a Kauffman quotient.** -/
theorem isKauffmanQuotient_of_familyData {N : ℕ} (hN : 3 ≤ N)
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {L : YoungDiagram → 𝒞.C}
    (hL : IsBoxRuleLabelling (permissibleOrthogonal N) L) {q : ℂˣ} {γ : ℂ}
    (hq : IsClassicalValue (q : ℂ)) (hγ : γ ^ 2 = 1) (h : HasFamilyData 1 (N - 1) L q γ) :
    IsKauffmanQuotient ℂ (L oneBox) (γ * ((q : ℂ) - (q : ℂ)⁻¹)) (γ * (q : ℂ) ^ (N - 1))
      (1 + qInt q (N - 1)) := by
  obtain ⟨h₂, h₁₁⟩ := two_mem_permissibleOrthogonal (N := N) (by omega)
  obtain ⟨P, hPq, hPr, hPd, A₀, _, B₀, 𝒵, Z, T₀, hZ, h₀, hgen₀⟩ :=
    exists_reference_orthogonal.{w, v, u} hN q hq
  obtain ⟨he, hd⟩ := h
  have := 𝒞.isSemisimple
  have := 𝒞.isTensor
  have := 𝒞.isTensor.toIsMultitensor
  have : ∀ Y W : 𝒵.C, FiniteDimensional ℂ (Y ⟶ W) := 𝒵.isTensor.finite_hom
  have := 𝒵.isTensor.toIsMultitensor
  have := IsLocallyFinite.hasKernels ℂ 𝒞.C
  have : ∀ Y W : 𝒞.C, FiniteDimensional ℂ (Y ⟶ W) := 𝒞.isTensor.finite_hom
  have : MonoidalPreadditive 𝒵.C := IsMultitensor.monoidalPreadditiveB ℂ
  have hq2 : (P.q : ℂ) ^ 2 ≠ -1 := hPq ▸ sq_ne_neg_one_of_classicalValue hq
  rw [← hPd] at hd
  rw [← hPr, ← hPq] at he
  obtain ⟨p, T, hT, hbot, -⟩ := exists_powerTower_of_eigenvalues
    (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hL h₂ h₁₁) P
    (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hγ, one_pow]) hq2 he hd
  have : ∀ n, Module.Finite ℂ (End (lpow (L oneBox) n)) := fun n =>
    𝒞.isTensor.finite_hom (lpow (L oneBox) n) (lpow (L oneBox) n)
  have hgen := T.genHom_surjective_of_finrank_le T₀ hbot.injective h₀ hgen₀ fun n =>
    ((finrank_end_lpow ℂ hL n).trans (finrank_end_lpow ℂ hZ n).symm).le
  have hK := hT.isKauffmanQuotient hL (.of_le mem_permissibleOrthogonal_of_le) rfl hγ hgen
  rwa [Param.eta, hPq, hPr, hPd, one_mul, one_mul] at hK

/-- **The parity of the tensor powers.** A category labelled by diagrams connected below has a
grading in which every simple summand of the `n`th power of the one-box object has degree
`n mod 2`, and every simple object is such a summand. -/
theorem exists_parityGrading_tensorPow (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
    {S : Set YoungDiagram} {L : YoungDiagram → 𝒞.C} (hL : IsBoxRuleLabelling S L)
    (hS : IsConnectedBelow S) :
    (∀ Y : 𝒞.C, Simple Y → ∃ n, Nontrivial (Y ⟶ BraidRep.tensorPow (L oneBox) n)) ∧
    ∃ γ : Grading (Multiplicative (ZMod 2)) 𝒞.C,
      γ.component (Multiplicative.ofAdd 1) (L oneBox) ∧
      ∀ (Y : 𝒞.C) (n : ℕ), Simple Y → Nontrivial (Y ⟶ BraidRep.tensorPow (L oneBox) n) →
        γ.component (Multiplicative.ofAdd (n : ZMod 2)) Y := by
  have := 𝒞.isSemisimple
  have := 𝒞.isTensor
  have := IsLocallyFinite.hasKernels ℂ 𝒞.C
  have : ∀ Y W : 𝒞.C, FiniteDimensional ℂ (Y ⟶ W) := 𝒞.isTensor.finite_hom
  refine ⟨fun Y hY => ?_, ?_⟩
  · obtain ⟨m, ⟨R⟩⟩ := exists_retract_lpow ℂ hL hS Y hY
    refine ⟨m, nontrivial_of_ne (R.i ≫ (lpowTensorPowIso _ m).hom) 0 fun h0 => id_nonzero Y ?_⟩
    rw [← R.retract, ← Category.comp_id R.i, ← (lpowTensorPowIso (L oneBox) m).hom_inv_id,
      ← Category.assoc R.i, h0, zero_comp, zero_comp]
  · obtain ⟨γ, hγ⟩ := exists_parityGrading ℂ hL hS
    refine ⟨γ, hγ oneBox hL.2.1, fun Y n hY hne => ?_⟩
    obtain ⟨μ, ⟨hμ, ⟨e⟩⟩, -⟩ := hL.2.2.2.2.1 Y hY
    obtain ⟨path⟩ := nonempty_boxPath hS μ.card ⟨μ, hμ, le_rfl, rfl⟩ rfl
    obtain ⟨R⟩ : Nonempty (Retract (L μ) (lpow (L oneBox) μ.card)) :=
      ⟨(boxPieri ℂ hL).retract path⟩
    obtain ⟨f, hf⟩ := exists_ne (0 : Y ⟶ BraidRep.tensorPow (L oneBox) n)
    have hmod : μ.card ≡ n [MOD 2] := by
      by_contra hne'
      refine hf ?_
      have h0 := hom_lpow_eq_zero_of_not_modEq ℂ hL hne'
        (R.r ≫ e.inv ≫ f ≫ (lpowTensorPowIso _ n).inv)
      calc f = e.hom ≫ R.i ≫ (R.r ≫ e.inv ≫ f ≫ (lpowTensorPowIso _ n).inv) ≫
            (lpowTensorPowIso _ n).hom := by
            simp only [Category.assoc, R.retract_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
              Category.comp_id]
        _ = 0 := by rw [h0, zero_comp, comp_zero, comp_zero]
    have := γ.isClosedUnderIsomorphisms (Multiplicative.ofAdd (n : ZMod 2))
    refine (γ.component _).prop_of_iso e.symm ?_
    rw [show (Multiplicative.ofAdd (n : ZMod 2)) = boxParity μ from
      congrArg Multiplicative.ofAdd ((ZMod.natCast_eq_natCast_iff _ _ 2).2 hmod).symm]
    exact hγ μ hμ

end TubaWenzl
