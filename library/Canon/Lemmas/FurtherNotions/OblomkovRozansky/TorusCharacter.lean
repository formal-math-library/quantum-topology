/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.BalancedTwist
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Exponents

/-!
# Regular characters of the Borel subgroups

A regular character of `G × B^ℓ × T_sc` depends on the diagonals only.  With two copies of `B` it is
a character of the first copy and its inverse on the second, if it is trivial on the diagonal
matrices that are the same in both copies, and on `T_sc`.

## Main results

* `FurtherNotions.OblomkovRozansky.character_eq_diagonal`: a regular character depends on the diagonals.
* `FurtherNotions.OblomkovRozansky.exists_balancedCharacter`: the characters that are trivial on equal
  matrices.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky Polynomial

namespace FurtherNotions.OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The matrix with the entries off the diagonal multiplied by `s`. -/
def scaleMatrix (b : borelSubgroup n) (s : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j => if i = j then b.1.val i j else s * b.1.val i j

theorem isUpperTriangular_scaleMatrix (b : borelSubgroup n) (s : ℂ) :
    (scaleMatrix b s).BlockTriangular id := fun i j hij =>
  (if_neg (ne_of_gt hij : i ≠ j)).trans
    ((congrArg (s * ·) ((b.2 : BlockTriangular b.1.val id) hij)).trans (mul_zero s))

/-- The element with the entries above the diagonals multiplied by `s`. -/
def scaleAbove (h : EquivGroup G n ℓ) (s : ℂ) : EquivGroup G n ℓ :=
  (h.1, fun k => ⟨GeneralLinearGroup.mkOfDetNeZero (scaleMatrix (h.2.1 k) s) (by
    rw [det_of_isUpperTriangular (isUpperTriangular_scaleMatrix _ _), Finset.prod_ne_zero_iff]
    intro i _
    rw [scaleMatrix, of_apply, if_pos rfl]
    exact (copyEntry G k i h).ne_zero), isUpperTriangular_scaleMatrix _ _⟩, h.2.2)

theorem comp_scaleAbove_mem {f : EquivGroup G n ℓ → ℂ} (hf : f ∈ equivGroupRing R₀ n ℓ)
    (h : EquivGroup G n ℓ) : (fun s => f (scaleAbove h s)) ∈ polyRing := by
  have hc (c : ℂ) : (fun _ => c) ∈ polyRing := Subalgebra.algebraMap_mem polyRing c
  induction hf using Algebra.adjoin_induction with
  | algebraMap c => exact hc c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  | mem x hx =>
    rcases hx with ((⟨b, -, rfl⟩ | ⟨⟨k, p, q⟩, rfl⟩) | ⟨⟨k, p⟩, rfl⟩) | hx
    · exact hc (b h.1)
    · show (fun s => scaleMatrix (h.2.1 k) s p q) ∈ polyRing
      simp only [scaleMatrix, of_apply]
      split_ifs
      · exact hc _
      · exact Subalgebra.mul_mem _ (Algebra.subset_adjoin rfl) (hc _)
    · show (fun s => (scaleMatrix (h.2.1 k) s p p)⁻¹) ∈ polyRing
      simp only [scaleMatrix, of_apply, if_true]
      exact hc _
    · rcases hx with rfl | rfl | rfl | rfl
      exacts [hc h.2.2.1, hc (h.2.2.1 : ℂ)⁻¹, hc h.2.2.2, hc (h.2.2.2 : ℂ)⁻¹]

/-- A regular character depends on the diagonals only. -/
theorem character_eq_diagonal {χ : EquivGroup G n ℓ →* ℂˣ}
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) (h : EquivGroup G n ℓ) :
    χ h = χ (strongIncl G n ℓ (strongProj G n ℓ h)) := by
  obtain ⟨p, hp⟩ := exists_eval_eq_of_mem_polyRing (comp_scaleAbove_mem hχ h)
  have hp' (s : ℂ) : (χ (scaleAbove h s) : ℂ) = p.eval s := congrFun hp s
  have hd : p.degree = 0 := by
    by_contra hd
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root p hd
    exact (χ (scaleAbove h s)).ne_zero ((hp' s).trans hs)
  have h1 : scaleAbove h 1 = h := Prod.ext rfl (Prod.ext (funext fun k => Subtype.ext
    (Units.ext (Matrix.ext fun i j => by simp [scaleAbove, scaleMatrix]))) rfl)
  have h0 : scaleAbove h 0 = strongIncl G n ℓ (strongProj G n ℓ h) :=
    Prod.ext rfl (Prod.ext (funext fun k => Subtype.ext (Units.ext (Matrix.ext fun i j => by
      obtain rfl | hij := eq_or_ne i j
      · simp [scaleAbove, scaleMatrix, strongIncl, strongProj_apply, copyEntry]
      · simp [scaleAbove, scaleMatrix, strongIncl, strongProj_apply, hij]))) rfl)
  rw [eq_C_of_degree_eq_zero hd] at hp'
  have e := (hp' 1).trans (eval_C.trans (eval_C.symm.trans (hp' 0).symm))
  rw [h1, h0] at e
  exact Units.ext e

/-- With two copies of `B`, a regular character that is trivial on the diagonal matrices that are
the same in both copies, and on `T_sc`, is a character of the first copy and its inverse on the
second. -/
theorem exists_balancedCharacter {χ : EquivGroup Unit n 2 →* ℂˣ}
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing unitFunctions n 2)
    (h : ∀ c t, χ (strongIncl Unit n 2 (1, fun _ => c, t)) = 1) :
    ∃ a : Fin n → ℤ, ∀ g, χ g = (balancedCharacter unitFunctions a 0 1).char g := by
  let θ := χ.comp (strongIncl Unit n 2)
  choose a ha using fun i => exists_exponent (χ := θ) hχ (fun _ => rfl)
    (Pi.single 0 (Pi.single i 1)) 0 0
  refine ⟨a, fun g => ?_⟩
  let u (i : Fin n) : ℂˣ := copyEntry Unit 0 i g * (copyEntry Unit 1 i g)⁻¹
  let s (i : Fin n) : StrongGroup Unit n 2 :=
    cocharacter Unit (Pi.single 0 (Pi.single i 1)) 0 0 (u i)
  have e : strongProj Unit n 2 g = (∏ i, s i) * (1, fun _ i => copyEntry Unit 1 i g, g.2.2) := by
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun k => funext fun i => ?_) ?_)
    · rw [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, Pi.mul_apply, Prod.snd_prod, Prod.fst_prod,
        Finset.prod_apply, Finset.prod_apply]
      have h₂ (j : Fin n) : (s j).2.1 k i =
          u j ^ (Pi.single 0 (Pi.single j 1) : Fin 2 → Fin n → ℤ) k i := rfl
      simp only [h₂, strongProj_apply]
      match k with
      | 0 =>
        rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
        simp [u]
      | 1 => simp
    · rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_prod, Prod.snd_prod]
      have h₂ (j : Fin n) : (s j).2.2 = 1 := Prod.ext (zpow_zero _) (zpow_zero _)
      simp only [h₂, Finset.prod_const_one, one_mul, strongProj_apply]
  rw [character_eq_diagonal hχ, e, balancedCharacter_char]
  refine (map_mul θ _ _).trans ((congrArg _ (h _ _)).trans ((mul_one _).trans
    ((map_prod θ _ _).trans (Finset.prod_congr rfl fun i _ => Units.ext ((ha i (u i)).trans ?_)))))
  simp [u]

end FurtherNotions.OblomkovRozansky
