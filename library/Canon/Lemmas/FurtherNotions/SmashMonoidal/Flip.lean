import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Shift

/-!
# The exchange of the arguments of a bimorphism

A bimorphism `b : (Y, X) → Z` of orthogonal spectra gives the bimorphism `(x, y) ↦ b(y, x)`, up to
the order of the coordinates.

## Main definition

* `OrthogonalSpectrum.Bimorphism.flip`: this bimorphism.
-/

universe u

open ComplementaryLemmas.OrthogonalSmash

namespace OrthogonalSpectrum.Bimorphism

variable {X Y Z : OrthogonalSpectrum.{u}}

/-- The bimorphism `(x, y) ↦ b(y, x)`, up to the order of the coordinates. -/
def flip (b : Bimorphism Y X Z) : Bimorphism X Y Z where
  map n m k h x y := Z.act k (exchange 0 m n (by omega)) (b.map m n k (by omega) y x)
  continuous_map n m k h K f := by
    have hf : Continuous fun t => ((f t).2, (f t).1) := f.continuous.snd.prodMk f.continuous.fst
    exact (Z.continuous_act k).comp (continuous_const.prodMk
      (b.continuous_map m n k (by omega) ⟨_, hf⟩))
  map_base n m k h x y := by
    rw [(b.map_base m n k (by omega) y x).1, (b.map_base m n k (by omega) y x).2, Z.act_base]
    exact ⟨rfl, rfl⟩
  map_equivariant n m k h A B C hC x y := by
    obtain rfl : C = blockSum h A B := Subtype.ext hC
    rw [b.map_equivariant m n k (by omega) B A (blockSum (by omega) B A) rfl, ← Z.act_mul,
      ← Z.act_mul, exchange_zero_mul_blockSum]
  map_σ_right n m p q k l h₁ h₂ h₃ h₄ x y u := by
    have e₂ : q + n = l := by omega
    have e₃ : m + n = k := by omega
    rw [b.map_σ_left m n p q k l h₁ e₂ e₃ h₄ _ (exchange_join e₃ h₄ h₁ e₂), σ_act, ← Z.act_mul]
    refine congrArg (Z.act l · _) (orthogonal_ext fun w => ?_)
    obtain ⟨w, c, rfl⟩ := exists_join h₄ w
    obtain ⟨a, b, rfl⟩ := exists_join e₃ w
    rw [mul_mulVec, exchange_join e₃ h₄ h₁ e₂, exchange_zero_join e₂ h₂, extend, blockSum_join,
      exchange_zero_join e₃ h₃, OneMemClass.coe_one, Matrix.one_mulVec, join_join h₃ h₄ h₁ h₂]
  map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC x y u := by
    have e₂ : m + q = l := by omega
    have e₃ : m + n = k := by omega
    rw [b.map_σ_right m n p q k l h₁ e₂ e₃ h₄, σ_act, ← Z.act_mul]
    refine congrArg (Z.act l · _) (orthogonal_ext fun w => ?_)
    obtain ⟨w, c, rfl⟩ := exists_join h₄ w
    obtain ⟨b, a, rfl⟩ := exists_join e₃ w
    rw [mul_mulVec, join_join e₃ h₄ h₁ e₂, exchange_zero_join e₂ h₂, ← join_join e₃ h₄ h₁ e₂,
      extend, blockSum_join, exchange_zero_join e₃ h₃, OneMemClass.coe_one, Matrix.one_mulVec]
    exact (hC a b c).symm

end OrthogonalSpectrum.Bimorphism
