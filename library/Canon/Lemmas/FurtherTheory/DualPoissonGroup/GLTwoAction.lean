/-
The action of the Lie algebra of `GL₂` on the dual groups of `GL₂` and `SL₂`.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.GLTwo
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Derivation.Lie

/-!
# The infinitesimal conjugation action on pairs of triangular `2 × 2` matrices

Each `2 × 2` matrix `X` gives exactly one derivation of the functions on pairs `(g, h)` that sends
the entries of `M = g h⁻¹` to those of `M X - X M`, and these derivations represent the Lie algebra.

* `FurtherTheory.DualPoissonGLTwo.exists_action`: the action and its equivariance.
-/

noncomputable section

open Matrix

namespace FurtherTheory.DualPoissonGLTwo

open DualPoissonTypeA FlowDerivations

variable {S : Set Pairs}

/-- The entries of `g h⁻¹` in the generators. -/
def imageEntry (i j : Fin 2) : Algebra.adjoin ℂ (Set.range (entry (S := S))) :=
  ![![gen (0, 0, 0) * gen (0, 0, 0) -
        gen (0, 0, 1) * (gen (1, 1, 0) * (gen (0, 0, 0) * gen (0, 1, 1))),
      gen (0, 0, 1) * gen (0, 1, 1)],
    ![-(gen (0, 1, 1) * (gen (1, 1, 0) * (gen (0, 0, 0) * gen (0, 1, 1)))),
      gen (0, 1, 1) * gen (0, 1, 1)]] i j

/-- The value of `imageEntry`. -/
theorem imageEntry_apply (hS : ∀ p ∈ S, IsDualPair p) (i j : Fin 2) (p : S) :
    (imageEntry (S := S) i j).1 p = (p.1.1 * p.1.2⁻¹) i j := by
  obtain ⟨h1, h2, h3, h4⟩ := entries_eq (hS _ p.2)
  have hinv : p.1.2⁻¹ =
      !![p.1.1 0 0, 0; -(p.1.2 1 0 * (p.1.1 0 0 * p.1.1 1 1)), p.1.1 1 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h2] <;> grobner
  rw [hinv]
  fin_cases i <;> fin_cases j <;>
    simp [imageEntry, entry, Matrix.mul_apply, Fin.sum_univ_two, h1]
  all_goals ring

/-- A derivation killing the entries of `g h⁻¹` is zero. -/
theorem derivation_eq_zero (hS : ∀ p ∈ S, IsDualPair p)
    {δ : Derivation ℂ (Algebra.adjoin ℂ (Set.range (entry (S := S))))
      (Algebra.adjoin ℂ (Set.range (entry (S := S))))}
    (h : ∀ i j, δ (imageEntry i j) = 0) (f : Algebra.adjoin ℂ (Set.range (entry (S := S)))) :
    δ f = 0 := by
  let A := Algebra.adjoin ℂ (Set.range (entry (S := S)))
  have hrel : gen (S := S) (0, 0, 0) * gen (1, 0, 0) = 1 ∧
      gen (S := S) (0, 1, 1) * gen (1, 1, 1) = 1 ∧ gen (S := S) (0, 1, 0) = 0 ∧
        gen (S := S) (1, 0, 1) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Subtype.ext (funext fun p => ?_) <;>
      obtain ⟨h1, h2, h3, h4⟩ := entries_eq (hS _ p.2) <;> simp [entry, h1, h2, h3, h4]
  obtain ⟨hu, hv, h10, h01⟩ := hrel
  have hzero : ∀ a a' : A, a * a' = 1 → δ a = 0 → δ a' = 0 := fun a a' ha hd => by
    have e : δ (a * a') = 0 := by rw [ha, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul] at e
    linear_combination a' * e - (δ a') * ha
  have hsq : ∀ a a' : A, a * a' = 1 → δ (a * a) = 0 → δ a = 0 := fun a a' ha hd => by
    rw [Derivation.leibniz, smul_eq_mul] at hd
    have e : (2 : ℂ) • δ a = 0 := by
      rw [two_smul]
      linear_combination a' * hd - (δ a + δ a) * ha
    exact (smul_eq_zero.1 e).resolve_left two_ne_zero
  have dv : δ (gen (0, 1, 1)) = 0 := hsq _ _ hv (by simpa [imageEntry] using h 1 1)
  have dv' : δ (gen (1, 1, 1)) = 0 := hzero _ _ hv dv
  have du : δ (gen (0, 0, 0)) = 0 := by
    refine hsq _ _ hu ?_
    have hdet : gen (0, 0, 0) * gen (0, 0, 0) = (imageEntry 0 0 * imageEntry 1 1 -
        imageEntry 0 1 * imageEntry 1 0) * (gen (S := S) (1, 1, 1) * gen (1, 1, 1)) := by
      simp only [imageEntry, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -(gen (S := S) (0, 0, 0) * gen (0, 0, 0) *
        (gen (0, 1, 1) * gen (1, 1, 1) + 1)) * hv
    rw [hdet, Derivation.leibniz, Derivation.leibniz, dv', map_sub, Derivation.leibniz,
      Derivation.leibniz, h, h, h, h]
    simp
  have du' : δ (gen (1, 0, 0)) = 0 := hzero _ _ hu du
  have dx : δ (gen (0, 0, 1)) = 0 := by
    rw [show gen (S := S) (0, 0, 1) = imageEntry 0 1 * gen (1, 1, 1) by
      simp only [imageEntry, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -(gen (S := S) (0, 0, 1)) * hv, Derivation.leibniz, h, dv']
    simp
  have dy : δ (gen (1, 1, 0)) = 0 := by
    rw [show gen (S := S) (1, 1, 0) = -(imageEntry 1 0 * (gen (1, 0, 0) * (gen (1, 1, 1) *
        gen (1, 1, 1)))) by
      simp only [imageEntry, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -(gen (S := S) (1, 1, 0)) * (gen (0, 1, 1) * gen (1, 1, 1)) *
          (gen (0, 1, 1) * gen (1, 1, 1)) * hu -
        (gen (S := S) (1, 1, 0)) * (gen (0, 1, 1) * gen (1, 1, 1) + 1) * hv, map_neg,
      Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, h, du', dv']
    simp
  induction f using adjoin_induction_subtype with
  | hc k =>
    obtain ⟨s, a, b⟩ := k
    fin_cases s <;> fin_cases a <;> fin_cases b
    exacts [du, dx, (congrArg δ h10).trans (map_zero δ), dv, du',
      (congrArg δ h01).trans (map_zero δ), dy, dv']
  | hr r => exact Derivation.map_algebraMap δ r
  | hadd a b ha hb => rw [map_add, ha, hb, add_zero]
  | hmul a b ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]

/-- One matrix gives a derivation with the values `M X - X M`. -/
theorem exists_equivariant (hS : ∀ p ∈ S, IsDualPair p)
    (hmove : ∀ p ∈ S, ∀ a b c, move a b c p ∈ S) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ Δ : Derivation ℂ (Algebra.adjoin ℂ (Set.range (entry (S := S))))
        (Algebra.adjoin ℂ (Set.range (entry (S := S)))),
      ∀ i j, Δ (imageEntry i j) =
        ∑ k, (X k j • imageEntry i k - X i k • imageEntry k j) := by
  let R : Fin 2 → Fin 2 → Algebra.adjoin ℂ (Set.range (entry (S := S))) :=
    fun i j => ∑ k, (X k j • imageEntry i k - X i k • imageEntry k j)
  let a : Algebra.adjoin ℂ (Set.range (entry (S := S))) :=
    (-(2⁻¹ : ℂ)) • (R 1 1 * (gen (1, 1, 1) * gen (1, 1, 1)))
  let b : Algebra.adjoin ℂ (Set.range (entry (S := S))) :=
    R 0 1 * gen (1, 1, 1) + a * gen (0, 0, 1)
  let c : Algebra.adjoin ℂ (Set.range (entry (S := S))) :=
    a * gen (1, 1, 0) - R 1 0 * (gen (1, 0, 0) * (gen (1, 1, 1) * gen (1, 1, 1)))
  let ρ : ℂ → S → S := fun t p =>
    ⟨move ((a : S → ℂ) p * t) ((b : S → ℂ) p * t) ((c : S → ℂ) p * t) p.1, hmove _ p.2 _ _ _⟩
  let d : Fin 2 × Fin 2 × Fin 2 → S → ℂ := fun x =>
    (a : S → ℂ) * dEntry 0 x + (b : S → ℂ) * dEntry 1 x + (c : S → ℂ) * dEntry 2 x
  obtain ⟨Δ, -, hΔ⟩ := exists_derivation entry ρ
    (fun p => Subtype.ext (by simp [ρ, move_zero (hS _ p.2)])) d (fun x p => by
      have he : HasDerivAt (fun t : ℂ => Complex.exp ((a : S → ℂ) p * t)) ((a : S → ℂ) p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((a : S → ℂ) p)).cexp
      have hn : HasDerivAt (fun t : ℂ => Complex.exp (-((a : S → ℂ) p * t)))
          (-(a : S → ℂ) p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((a : S → ℂ) p)).fun_neg.cexp
      obtain ⟨s, i, j⟩ := x
      fin_cases s <;> fin_cases i <;> fin_cases j <;>
        simp [entry, dEntry, d, ρ, move, hasDerivAt_const] <;>
        first
        | simpa [mul_comm] using he.const_mul (p.1.1 0 0)
        | simpa [mul_comm] using hn.const_mul (p.1.1 1 1)
        | simpa [mul_comm] using hn.const_mul (p.1.2 0 0)
        | simpa [mul_comm] using he.const_mul (p.1.2 1 1)
        | simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((b : S → ℂ) p)).const_add (p.1.1 0 1)
        | simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((c : S → ℂ) p)).const_add (p.1.2 1 0))
    (fun x => by
      have hg : ∀ x, entry x ∈ Algebra.adjoin ℂ (Set.range (entry (S := S))) :=
        fun x => Algebra.subset_adjoin ⟨x, rfl⟩
      refine add_mem (add_mem (mul_mem a.2 ?_) (mul_mem b.2 ?_)) (mul_mem c.2 ?_) <;>
        obtain ⟨s, i, j⟩ := x <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
        simp [dEntry, hg, zero_mem, one_mem])
  refine ⟨Δ, fun i j => Subtype.ext (funext fun p => ?_)⟩
  obtain ⟨h1, h2, h3, h4⟩ := entries_eq (hS _ p.2)
  fin_cases i <;> fin_cases j <;>
    simp only [imageEntry, Fin.mk_zero, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Derivation.leibniz, map_sub, map_neg] <;>
    simp [imageEntry, hΔ, d, a, b, c, R, dEntry, entry, Fin.sum_univ_two] <;>
    grobner

/-- **The Lie algebra acts, equivariantly for `(g, h) ↦ g h⁻¹`.** -/
theorem exists_action (hS : ∀ p ∈ S, IsDualPair p)
    (hmove : ∀ p ∈ S, ∀ a b c, move a b c p ∈ S) :
    ∃ Δ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
        Derivation ℂ (Algebra.adjoin ℂ (Set.range (entry (S := S))))
          (Algebra.adjoin ℂ (Set.range (entry (S := S)))),
      (∀ X Y, Δ (X * Y - Y * X) = ⁅Δ X, Δ Y⁆) ∧
        ∀ X i j, Δ X (imageEntry i j) =
          ∑ k, (X k j • imageEntry i k - X i k • imageEntry k j) := by
  choose Δ hΔ using exists_equivariant (S := S) hS hmove
  have huniq : ∀ (D D' : Derivation ℂ (Algebra.adjoin ℂ (Set.range (entry (S := S))))
      (Algebra.adjoin ℂ (Set.range (entry (S := S))))),
      (∀ i j, D (imageEntry i j) = D' (imageEntry i j)) → D = D' := fun D D' h =>
    Derivation.ext fun f => sub_eq_zero.1 <| by
      rw [← Derivation.sub_apply]
      exact derivation_eq_zero hS (fun i j => by rw [Derivation.sub_apply, h, sub_self]) f
  refine ⟨{ toFun := Δ, map_add' := fun X Y => huniq _ _ fun i j => ?_,
            map_smul' := fun r X => huniq _ _ fun i j => ?_ }, fun X Y => huniq _ _ fun i j => ?_,
    hΔ⟩
  · simp only [hΔ, Derivation.add_apply, Fin.sum_univ_two, Matrix.add_apply, add_smul]
    abel
  · simp only [hΔ, RingHom.id_apply, Derivation.smul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul]
    module
  · change Δ (X * Y - Y * X) _ = _
    simp only [Derivation.commutator_apply, hΔ, LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_two, map_add, map_sub, Derivation.map_smul, hΔ, Matrix.sub_apply,
        Matrix.mul_apply, Fin.mk_zero, Fin.mk_one, Fin.isValue] <;>
      module

end FurtherTheory.DualPoissonGLTwo

end
