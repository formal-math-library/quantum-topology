import Canon.Algebra.Homology.YonedaRing
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# Iterating a double connecting map

In a sequence of short exact sequences `0 → Z n → T n → Z (n + 1) → 0` with classes `E n`, let
the double connecting map send cocycles `z (j + 1) a` indexed by lists to `∑ l, c l · z j (l :: a)`.
If `θ` reads off from `z 0` the lists with all entries `l₀`, then the class of `z q []` pushed
along `θ` is the `q`th power of `c l₀`.

## Main statements

* `GarsideBaxter.FiniteGeneration.of_comp_eq_pow`: the power.
-/

noncomputable section

universe w v u

open CategoryTheory Abelian

namespace GarsideBaxter.FiniteGeneration

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [HasExt.{w} 𝒞] {X : 𝒞} {Z : ℕ → 𝒞}

/-- **The iterated double connecting map gives a power.** -/
theorem of_comp_eq_pow {L : Type*} [Fintype L] [DecidableEq L]
    (C : ∀ n, Ext.{w} (Z n) (Z 0) n) (E : ∀ n, Ext.{w} (Z (n + 1)) (Z n) 1)
    (hC₀ : C 0 = Ext.mk₀ (𝟙 _)) (hC : ∀ n, C (n + 1) = (E n).comp (C n) (add_comm 1 n))
    (q : ℕ) (z : ∀ j, List L → (X ⟶ Z (2 * j))) (c : L → Ext.{w} X X 2)
    (hstep : ∀ j a, a.length + j + 1 = q →
      (Ext.mk₀ (z (j + 1) a)).comp ((E (2 * j + 1)).comp (E (2 * j)) (rfl : 1 + 1 = 2))
          (zero_add 2) = ∑ l, (c l).comp (Ext.mk₀ (z j (l :: a))) (add_zero 2))
    (θ : Z 0 ⟶ X) (l₀ : L)
    (hθ : ∀ a : List L, a.length = q → z 0 a ≫ θ = if ∀ x ∈ a, x = l₀ then 𝟙 X else 0)
    (j : ℕ) (a : List L) (ha : a.length + j = q) :
    ExtAlgebra.of (2 * j)
        ((Ext.mk₀ (z j a)).comp ((C (2 * j)).comp (Ext.mk₀ θ) (add_zero _)) (zero_add _)) =
      if ∀ x ∈ a, x = l₀ then ExtAlgebra.of 2 (c l₀) ^ j else 0 := by
  induction j generalizing a with
  | zero =>
    rw [show C (2 * 0) = Ext.mk₀ (𝟙 _) from hC₀, Ext.mk₀_id_comp, Ext.mk₀_comp_mk₀,
      hθ a (by omega), pow_zero]
    split
    · exact ExtAlgebra.one_def.symm
    · rw [Ext.mk₀_zero]; exact map_zero _
  | succ j ih =>
    have hcomp : (Ext.mk₀ (z (j + 1) a)).comp ((C (2 * (j + 1))).comp (Ext.mk₀ θ) (add_zero _))
        (zero_add _) = ∑ l, (c l).comp
          ((Ext.mk₀ (z j (l :: a))).comp ((C (2 * j)).comp (Ext.mk₀ θ) (add_zero _))
            (zero_add (2 * j))) (by omega) := by
      have h2 : C (2 * (j + 1)) = ((E (2 * j + 1)).comp (E (2 * j)) (rfl : 1 + 1 = 2)).comp
          (C (2 * j)) (by omega) := by
        show C (2 * j + 1 + 1) = _
        rw [hC, hC]
        exact (Ext.comp_assoc _ _ _ _ _ (by omega)).symm
      rw [h2, Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc (Ext.mk₀ _)
          ((E (2 * j + 1)).comp (E (2 * j)) rfl) _ (zero_add 2) _ (by omega),
        hstep j a (by omega)]
      rw [← Ext.bilinearComp_apply_apply, map_sum, AddMonoidHom.finsetSum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Ext.bilinearComp_apply_apply]
      exact Ext.comp_assoc _ _ _ _ _ (by omega)
    rw [hcomp, map_sum]
    have hterm : ∀ l, ExtAlgebra.of (2 * (j + 1)) ((c l).comp
          ((Ext.mk₀ (z j (l :: a))).comp ((C (2 * j)).comp (Ext.mk₀ θ) (add_zero _))
            (zero_add (2 * j))) (by omega)) =
        (if ∀ x ∈ l :: a, x = l₀ then ExtAlgebra.of 2 (c l₀) ^ j else 0) *
          ExtAlgebra.of 2 (c l) := fun l => by
      rw [← ih (l :: a) (by simp; omega)]
      exact (ExtAlgebra.of_mul_of _ _).symm
    simp only [hterm, List.forall_mem_cons]
    split
    · rename_i hall
      rw [Finset.sum_eq_single l₀ (fun l _ hl => by rw [if_neg fun h => hl h.1, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, hall⟩, pow_succ]
    · rename_i hall
      exact Finset.sum_eq_zero fun l _ => by rw [if_neg fun h => hall h.2, zero_mul]

end GarsideBaxter.FiniteGeneration
