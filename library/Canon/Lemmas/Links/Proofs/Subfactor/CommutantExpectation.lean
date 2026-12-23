import Canon.Lemmas.Subfactor.TowerPositive
import Canon.Published.Subfactor.CommutantExpectation

/-!
# The vertical conditional expectations of a Jones tower

In the Jones tower `T 0 ⊆ T 1 ⊆ ⋯` of a subfactor of finite index, the commutant of `T i` has a
conditional expectation onto the commutant of `T (i + 1)`, computed from a basis of `T (i + 1)` over
`T i`. `Published.Subfactor.commutantExpectation` is this map for a given basis.
`Subfactor.Tower.lexp` chooses the basis and extends the formula to the whole algebra. On the
commutant of `T i` the two are equal, for every basis.

## Main results

* `Published.Links.CommutantExpectation.lexp_eq_commutantExpectation`: the two maps agree on the
  commutant of `T i`.
* `Published.Links.CommutantExpectation.exists_sum_mul_e_mul_star_eq_one`: every level has a basis.
-/

open Subfactor

namespace Published.Links.CommutantExpectation

universe u v

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- Every level `T (i + 1)` of the Jones tower of a subfactor has a finite basis over the level
`T i`, so that `Published.Subfactor.commutantExpectation` is available at every level. -/
theorem exists_sum_mul_e_mul_star_eq_one {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    (h : IsJonesTower N M T e tr) (i : ℕ) :
    ∃ (n : ℕ) (b : Fin n → T (i + 1)), ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1 := by
  obtain ⟨n, a, ha, -, hab⟩ := Tower.exists_isBasisPairAt_star h i
  exact ⟨n, fun k => ⟨a k, ha k⟩, hab⟩

/-- **The vertical conditional expectations agree.** On the commutant of the level `T i` of a Jones
tower, the map `Subfactor.Tower.lexp` is the conditional expectation
`Published.Subfactor.commutantExpectation` onto the commutant of `T (i + 1)`, for every basis `b` of
`T (i + 1)` over `T i`. -/
theorem lexp_eq_commutantExpectation (h : IsJonesTower N M T e tr) (i : ℕ) {ι : Type*} [Fintype ι]
    {b : ι → T (i + 1)} (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1)
    (x : StarSubalgebra.centralizer ℂ (T i : Set B)) :
    Tower.lexp T e tr i (x : B) = Subfactor.commutantExpectation h i hb x := by
  have hτ : ((VonNeumannAlgebra.jonesIndex N M).toReal⁻¹ : ℂ) = tr (e 1) := by
    obtain ⟨r, hr, hre⟩ := h.isAlgebraic.exists_tau_pos
    rw [h.jonesIndex_eq, hre, Complex.ofReal_re, ENNReal.toReal_ofReal (inv_nonneg.2 hr.le)]
    simp
  obtain ⟨n, a, a', ha, ha', haa'⟩ := Tower.exists_isBasisPairAt h.isAlgebraic i
  rw [Tower.lexp_apply h.isAlgebraic ⟨ha, ha', haa'⟩ fun s hs =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 x.2 s hs).1, ← hτ,
    Subfactor.sum_mul_mul_eq_sum_mul_mul h.isAlgebraic i ha ha' (fun k => (b k).2)
      (fun k => star_mem (b k).2) haa' hb x.2]
  rfl

end Published.Links.CommutantExpectation
