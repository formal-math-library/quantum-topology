import Canon.Lemmas.JonesRep.SuGenerate

/-!
# Linking a new index by a conjugation

Let `L` be a real subspace of matrices in which the indices `a`, `b` are linked, and let `g` be
a matrix whose conjugation `X ↦ g X gᴴ` preserves `L`. If `g` multiplies the basis vector of
`a` by a nonzero scalar and maps the basis vector of `b` to a combination of the basis vectors
of `b` and `c` with a nonzero coefficient at `c`, then `a` and `c` are linked in `L`:
`JonesRep.linked_of_conj`. The conjugates of the two root vectors of the pair `a`, `b` have an
`(a, b)` part, which lies in `L`, and an `(a, c)` part, which therefore lies in `L` too.

This starts a sector that has no block of dimension three: a block of dimension two and a
reflection that moves one of its basis vectors out of the block and fixes the other up to a
scalar.
-/

namespace JonesRep

open Matrix

variable {N : Type*} [Fintype N] [DecidableEq N] {L : Submodule ℝ (Matrix N N ℂ)}

omit [Fintype N] in
/-- A basis vector is its own complex conjugate. -/
theorem star_single_one (x : N) : star (Pi.single x (1 : ℂ) : N → ℂ) = Pi.single x 1 := by
  funext y
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- The conjugate of the matrix unit `E_ab` by `g` is the outer product of the column `a` of
`g` with the conjugate of its column `b`. -/
theorem mul_single_mul_conjTranspose (g : Matrix N N ℂ) (a b : N) :
    g * single a b 1 * gᴴ =
      vecMulVec (g *ᵥ Pi.single a 1) (star (g *ᵥ Pi.single b 1)) := by
  rw [single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul, star_mulVec,
    star_single_one]

/-- If `a` and `b` are linked in `L`, the conjugation by `g` preserves `L`, `g` multiplies the
basis vector of `a` by `σ ≠ 0` and maps the basis vector of `b` to `β e_b + γ e_c` with
`γ ≠ 0`, then `a` and `c` are linked in `L`. -/
theorem linked_of_conj {a b c : N} (hab : Linked L a b) {g : Matrix N N ℂ}
    (hg : ∀ X ∈ L, g * X * gᴴ ∈ L) {σ β γ : ℂ}
    (hga : g *ᵥ Pi.single a 1 = σ • Pi.single a 1)
    (hgb : g *ᵥ Pi.single b 1 = β • Pi.single b 1 + γ • Pi.single c 1)
    (hσ : σ ≠ 0) (hγ : γ ≠ 0) : Linked L a c := by
  have hstar : ∀ x : N, star (Pi.single x (1 : ℂ) : N → ℂ) = Pi.single x 1 := star_single_one
  -- the two conjugated matrix units
  have e1 : g * single a b 1 * gᴴ =
      (σ * star β) • single a b 1 + (σ * star γ) • single a c 1 := by
    rw [mul_single_mul_conjTranspose, hga, hgb, star_add, star_smul, star_smul, hstar, hstar,
      vecMulVec_add, smul_vecMulVec, smul_vecMulVec, vecMulVec_smul, vecMulVec_smul,
      ← single_eq_single_vecMulVec_single, ← single_eq_single_vecMulVec_single, smul_smul,
      smul_smul]
  have e2 : g * single b a 1 * gᴴ =
      (β * star σ) • single b a 1 + (γ * star σ) • single c a 1 := by
    rw [mul_single_mul_conjTranspose, hga, hgb, star_smul, hstar, add_vecMulVec,
      smul_vecMulVec, smul_vecMulVec, vecMulVec_smul, vecMulVec_smul,
      ← single_eq_single_vecMulVec_single, ← single_eq_single_vecMulVec_single, smul_smul,
      smul_smul]
  have hsm : ∀ (x y : N) (w : ℂ), w • single x y (1 : ℂ) = single x y w := by
    intro x y w
    rw [smul_single, smul_eq_mul, mul_one]
  have hrs : ∀ w : ℂ, w.re • suA a b + w.im • suS a b ∈ L := fun w =>
    L.add_mem (L.smul_mem _ hab.1) (L.smul_mem _ hab.2)
  -- conjugate of `suA a b`
  have h1 : (σ * star γ).re • suA a c + (σ * star γ).im • suS a c ∈ L := by
    have h := hg _ hab.1
    have e : g * suA a b * gᴴ =
        ((σ * star β).re • suA a b + (σ * star β).im • suS a b) +
          ((σ * star γ).re • suA a c + (σ * star γ).im • suS a c) := by
      rw [← single_sub_single_star, ← single_sub_single_star, suA, mul_sub, sub_mul, e1, e2,
        hsm, hsm, hsm, hsm]
      have s1 : star (σ * star β) = β * star σ := by rw [star_mul', star_star, mul_comm]
      have s2 : star (σ * star γ) = γ * star σ := by rw [star_mul', star_star, mul_comm]
      rw [s1, s2]
      abel
    rw [e] at h
    have h' := L.sub_mem h (hrs (σ * star β))
    rwa [add_sub_cancel_left] at h'
  -- conjugate of `suS a b`
  have h2 : (-(σ * star γ).im) • suA a c + (σ * star γ).re • suS a c ∈ L := by
    have h := hg _ hab.2
    have e : g * suS a b * gᴴ =
        ((Complex.I * (σ * star β)).re • suA a b + (Complex.I * (σ * star β)).im • suS a b) +
          ((Complex.I * (σ * star γ)).re • suA a c +
            (Complex.I * (σ * star γ)).im • suS a c) := by
      rw [← single_sub_single_star, ← single_sub_single_star, suS, mul_smul_comm,
        smul_mul_assoc, mul_add, add_mul, e1, e2, hsm, hsm, hsm, hsm]
      have s1 : star (Complex.I * (σ * star β)) = -(Complex.I * (β * star σ)) := by
        rw [star_mul', star_mul', star_star, Complex.star_def, Complex.conj_I]; ring
      have s2 : star (Complex.I * (σ * star γ)) = -(Complex.I * (γ * star σ)) := by
        rw [star_mul', star_mul', star_star, Complex.star_def, Complex.conj_I]; ring
      rw [s1, s2, smul_add, smul_add, smul_add, ← hsm a b, ← hsm a c, ← hsm b a, ← hsm c a,
        ← hsm a b (Complex.I * _), ← hsm a c (Complex.I * _), ← hsm b a (-_),
        ← hsm c a (-_)]
      simp only [smul_smul, neg_smul]
      abel
    rw [e] at h
    have h' := L.sub_mem h (hrs (Complex.I * (σ * star β)))
    rw [add_sub_cancel_left] at h'
    simpa using h'
  have hu : σ * star γ ≠ 0 := mul_ne_zero hσ (star_ne_zero.mpr hγ)
  exact linked_of_combination hu h1 h2

/-- On a space with the three basis vectors `a`, `b`, `c`: if `L` is closed under commutators,
`a` and `b` are linked in `L`, and a conjugation that preserves `L` fixes the basis vector of
`a` up to a nonzero scalar and moves the basis vector of `b` towards that of `c`, then `L`
contains every traceless skew-Hermitian matrix. -/
theorem mem_of_linked_of_conj {a b c : N} (habc : ∀ x : N, x = a ∨ x = b ∨ x = c)
    (hL : LieClosed L) (hab : Linked L a b) {g : Matrix N N ℂ} (hg : ∀ X ∈ L, g * X * gᴴ ∈ L)
    {σ β γ : ℂ} (hga : g *ᵥ Pi.single a 1 = σ • Pi.single a 1)
    (hgb : g *ᵥ Pi.single b 1 = β • Pi.single b 1 + γ • Pi.single c 1)
    (hσ : σ ≠ 0) (hγ : γ ≠ 0) {Z : Matrix N N ℂ} (hZ : Zᴴ = -Z) (hZt : Z.trace = 0) :
    Z ∈ L := by
  have hac : Linked L a c := linked_of_conj hab hg hga hgb hσ hγ
  have hbc : b ≠ c → Linked L b c := by
    intro hne
    by_cases h1 : b = a
    · rw [h1]; exact hac
    · by_cases h2 : a = c
      · rw [← h2]; exact hab.symm
      · exact Linked.trans hL h1 h2 hne hab.symm hac
  refine mem_of_linked hL (T := Finset.univ) (fun j _ k _ hjk => ?_) hZ hZt
    (fun x y _ => ⟨Finset.mem_univ x, Finset.mem_univ y⟩)
  rcases habc j with rfl | rfl | rfl <;> rcases habc k with rfl | rfl | rfl
  · exact absurd rfl hjk
  · exact hab
  · exact hac
  · exact hab.symm
  · exact absurd rfl hjk
  · exact hbc hjk
  · exact hac.symm
  · exact (hbc (Ne.symm hjk)).symm
  · exact absurd rfl hjk

end JonesRep
