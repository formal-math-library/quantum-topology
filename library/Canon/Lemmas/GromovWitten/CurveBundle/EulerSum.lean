/-
Euler classes of sums and of trivial curve bundles.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerMap

/-!
# Euler classes of sums and of trivial bundles

The equivariant Euler class of a sum of curve bundles is the product.  That of a trivial bundle is
the product of the weights times a power of the parameter.

## Main results

* `GromovWitten.CurveBundle.eulerPolynomial_sum`: sums.
* `GromovWitten.CurveBundle.eulerPolynomial_trivial`: trivial bundles.
-/

open Set Topology StableMappingClass.Moduli Polynomial

noncomputable section

namespace GromovWitten.CurveBundle

variable {g n : ℕ} {ι ι' : Type} [Fintype ι] [Fintype ι'] {w : ι → ℕ} {w' : ι' → ℕ}

/-- **The Euler class of a sum** is the product. -/
theorem eulerPolynomial_sum (V : CurveBundle g n w) (V' : CurveBundle g n w') (hw : ∀ i, 0 < w i)
    (hw' : ∀ i, 0 < w' i) (h : ∀ i, 0 < Sum.elim w w' i) (hg : 2 < 2 * g + n) :
    (V.sum V').eulerPolynomial h hg = V.eulerPolynomial hw hg * V'.eulerPolynomial hw' hg := by
  refine (eulerPolynomial_mul h hg hw hw' ⟨Total.fst, Total.continuous_fst⟩
    ⟨Total.snd, Total.continuous_snd⟩ (fun x => ?_) (fun x => ?_) (fun t x => ?_) (fun t x => ?_)
    (fun x => ?_) Fintype.card_sum.symm ?_).symm
  iterate 4 exact Quotient.inductionOn x fun _ => rfl
  · obtain ⟨C, v, rfl⟩ := Total.exists_mk x
    exact fun h₁ h₂ => Total.mk_mem_range_zeroSection.2
      (Prod.ext (Total.mk_mem_range_zeroSection.1 h₁) (Total.mk_mem_range_zeroSection.1 h₂))
  · rw [Fintype.prod_sum_type]
    rfl

/-- **The Euler class of a trivial bundle.** -/
theorem eulerPolynomial_trivial (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) :
    (trivial g n w).eulerPolynomial hw hg = C ((∏ i, (w i : ℂ)) • 1) * X ^ Fintype.card ι := by
  have := nonempty_moduli hg
  have : Nonempty (SmallModuli g n) := (toSmallModuli g n).symm.nonempty
  match h : Fintype.card ι with
  | 0 =>
    have := Fintype.card_eq_zero_iff.1 h
    rw [eulerPolynomial_of_isEmpty]
    simp
  | m + 1 =>
    let e := (Fintype.equivFinOfCardEq h).symm
    obtain ⟨i, hi, his, hi0⟩ := (trivial g n w).exists_homeomorph_small e hw hg
    let ℓ : C((trivial g n w).Total, ι → ℂ) :=
      ⟨Quotient.lift (fun x => x.2) fun x y ⟨_, _, h⟩ => h, Total.continuous_iff.2 fun C F hN =>
        continuous_snd.continuousOn⟩
    rw [eulerPolynomial_eq e, Orbibundle.eulerPolynomial_of_coordinates _
      ⟨fun x k => ℓ (i.symm x) (e k), by fun_prop⟩ ?_ ?_]
    · rw [← e.prod_comp fun i => (w i : ℂ)]
      simp
    · refine fun t => i.surjective.forall.2 fun x => ?_
      obtain ⟨C, v, rfl⟩ := Total.exists_mk x
      rw [his]
      simp only [ContinuousMap.coe_mk, i.symm_apply_apply]
      rfl
    · refine i.surjective.forall.2 fun x hx => (hi0 x).2 ?_
      obtain ⟨C, v, rfl⟩ := Total.exists_mk x
      simp only [ContinuousMap.coe_mk, i.symm_apply_apply] at hx
      exact Total.mk_mem_range_zeroSection.2 (funext (e.surjective.forall.2 (congrFun hx)))

end GromovWitten.CurveBundle
