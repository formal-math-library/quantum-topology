/-
The trace of a λ-lattice on the strings of a row.
-/
import Canon.Lemmas.LambdaLattice.Basic
import Canon.Lemmas.Links2.Paragroup.JonesRelations

/-!
# The trace on a row of a λ-lattice

* `Published2.Paragroup.StringGraph.expectation`: the conditional expectation of the strings of one
  length onto the shorter ones.
* `Published2.Paragroup.StringGraph.tr_eq_levelTrace`: homomorphisms from the algebras of strings to
  the algebras `A i i ⊆ A i (i + 1) ⊆ ⋯` of a λ-lattice that carry Jones projections to Jones
  projections preserve the trace.
-/

open Matrix

namespace Published2.Paragroup.StringGraph

variable {V : Type} (Γ : StringGraph V)

/-- The conditional expectation of the strings of length `n + 1` onto those of length `n`. -/
noncomputable def expectation (n : ℕ) (x : Γ.Level (n + 1)) : Γ.Level n :=
  fun v => (Γ.cup n v)ᴴ * (Γ.incl (n + 1) x v * Γ.cup n v)

theorem jonesProj_mul_incl_mul_jonesProj (n : ℕ) (x : Γ.Level (n + 1)) :
    Γ.jonesProj n * Γ.incl (n + 1) x * Γ.jonesProj n =
      Γ.incl (n + 1) (Γ.incl n (Γ.expectation n x)) * Γ.jonesProj n := by
  ext v : 1
  simp only [Pi.mul_apply, jonesProj_eq]
  rw [← Matrix.mul_assoc (Γ.incl _ _ v), incl_incl_mul_cup]
  simp only [expectation, Matrix.mul_assoc]

theorem levelTrace_expectation (n : ℕ) (x : Γ.Level (n + 1)) :
    Γ.levelTrace n (Γ.expectation n x) = Γ.levelTrace (n + 1) x := by
  have h0 : (Γ.eigenvalue : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Γ.eigenvalue_pos.ne'
  have h : Γ.levelTrace (n + 2) (Γ.incl (n + 1) x * Γ.jonesProj n) =
      Γ.levelTrace n (Γ.expectation n x) / (Γ.eigenvalue : ℂ) ^ 2 := by
    have h1 : ∑ᶠ p : Σ v, Γ.Path (n + 2) v,
        (Γ.weight p.1 * (Γ.incl (n + 1) x * Γ.jonesProj n) p.1 p.2 p.2 : ℂ) =
          ∑ᶠ p : Σ v, Γ.Path n v, Γ.weight p.1 * Γ.expectation n x p.1 p.2 p.2 :=
      (finsum_congr fun p => by rw [Pi.mul_apply, jonesProj_eq, ← Matrix.mul_assoc]).trans
        (Γ.finsum_mul_comm (fun v => Γ.incl (n + 1) x v * Γ.cup n v) fun v => (Γ.cup n v)ᴴ)
    simp only [levelTrace, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h1]
    push_cast
    field_simp
    ring
  rw [Γ.levelTrace_incl_mul_jonesProj] at h
  exact ((div_left_inj' (pow_ne_zero 2 h0)).1 h).symm

variable {Γ} {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {i : ℕ}

theorem tr_eq_levelTrace (f : ∀ n, Γ.Level n →⋆ₐ[ℂ] 𝔄) (h0 : Function.Injective (f 0))
    (hM : ∀ n, (f n).range ≤ L.alg i (i + n)) (h1 : ∀ n x, f (n + 1) (Γ.incl n x) = f n x)
    (h2 : ∀ n, f (n + 2) (Γ.jonesProj n) = L.e (i + (n + 1))) (n : ℕ) (x : Γ.Level n) :
    L.tr (f n x) = Γ.levelTrace n x := by
  induction n with
  | zero =>
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 ((L.alg_eq_bot i (i + 0) le_rfl).le (hM 0 ⟨x, rfl⟩))
    have hx : algebraMap ℂ _ c = x := h0 ((AlgHomClass.commutes (f 0) c).trans hc)
    change L.tr (f 0 x) = _
    rw [← hx, AlgHomClass.commutes, L.tr_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul,
      Γ.levelTrace_one, smul_eq_mul, mul_one]
  | succ n ih =>
    have h3 : f n (Γ.expectation n x) * L.e (i + (n + 1)) =
        L.e (i + (n + 1)) * f (n + 1) x * L.e (i + (n + 1)) := by
      have h := congrArg (f (n + 2)) (Γ.jonesProj_mul_incl_mul_jonesProj n x)
      rw [map_mul, map_mul, map_mul, h1, h1, h1, h2] at h
      exact h.symm
    rw [L.e_mul_mul_e i (i + (n + 1)) (by omega) (f (n + 1) x) (hM _ ⟨x, rfl⟩)] at h3
    have h4 : L.cond i (i + n) (f (n + 1) x) = f n (Γ.expectation n x) := by
      refine sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero (i := i) (j := i + (n + 1)) (by omega)
        (L.alg_mono i (i + n) i _ le_rfl (by omega)
          (sub_mem (L.cond_mem _ _ _) (hM n ⟨_, rfl⟩))) ?_)
      rw [sub_mul, sub_eq_zero]
      exact h3.symm
    rw [← L.tr_cond i (i + n), h4, ih, Γ.levelTrace_expectation]

end Published2.Paragroup.StringGraph
