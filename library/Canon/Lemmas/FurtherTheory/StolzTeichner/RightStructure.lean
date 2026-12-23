import Canon.Lemmas.FurtherTheory.StolzTeichner.Comparison

/-!
# The underlying spectrum of a ring spectrum with the circle on the right

## Main results

* `FurtherTheory.exists_homeomorph_structMap`
-/

open FurtherNotions

namespace FurtherTheory

/-- **The circle on the right.**  The spectrum `underlyingSpectrum.obj A` is naturally isomorphic to
the one with the same spaces `A_n` and the structure maps `A_n ∧ S¹ → A_n ∧ A₁ → A_{n+1}`, which
multiply with the unit map `S¹ → A₁` on the right. -/
theorem exists_homeomorph_structMap :
    ∃ e : ∀ (A : CommutativeRingSpectrum) (n : ℕ), A.obj.X n ≃ₜ A.obj.X n,
      (∀ A n, e A n (A.obj.base n) = A.obj.base n) ∧
        (∀ A n t x, e A (n + 1) ((underlyingSpectrum.obj A).structMap n (t, x)) =
          A.obj.μ n 1 (n + 1) rfl (e A n x)
            (A.obj.σ 0 1 1 rfl A.obj.ι (SymmetricSpectrum.circleCoord.1 t))) ∧
          ∀ (A B : CommutativeRingSpectrum) (φ : A ⟶ B) n x,
            e B n (φ.hom.f n x) = φ.hom.f n (e A n x) := by
  have hc : ∀ (A : CommutativeRingSpectrum) n, Continuous (A.obj.act n (reversal n)) := fun A n =>
    (A.obj.continuous_act n).comp (continuous_const.prodMk continuous_id)
  refine ⟨fun A n => ⟨⟨A.obj.act n (reversal n), A.obj.act n (reversal n), act_reversal_self A n,
    act_reversal_self A n⟩, hc A n, hc A n⟩, fun A n => A.obj.act_base n _, fun A n t x =>
      (act_reversal A n _ x).trans (A.obj.σ_eq_μ n 1 (n + 1) rfl _ _), fun A B φ n x => ?_⟩
  exact (φ.hom.f_act n _ x).symm

end FurtherTheory
