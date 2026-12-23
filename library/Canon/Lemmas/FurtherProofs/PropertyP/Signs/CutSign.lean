/-
Relative signs of operators which only differ on a common part of two manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Relative

/-!
# Relative signs are local

Let `S` and `T` be operators on one manifold, and let `S'` and `T'` be operators on another one,
with a common part outside which `S = T` and `S' = T'`.  If the operators on the two manifolds agree
up to a small error where they are cut, then `S` and `T` have the relative sign of `S'` and `T'`.

## Main results

* `FurtherProofs.PropertyP.relSign_eq_of_cut`: relative signs are local.
-/

open Set

namespace FurtherProofs.PropertyP

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- `1 + A B` is invertible if `1 + B A` is. -/
private theorem isInvertible_id_add_comp {A : E →L[ℝ] F} {B : F →L[ℝ] E}
    (h : (.id ℝ E + B ∘L A : E →L[ℝ] E).IsInvertible) :
    (.id ℝ F + A ∘L B : F →L[ℝ] F).IsInvertible := by
  set U := (.id ℝ E + B ∘L A : E →L[ℝ] E).inverse
  have h1 : ∀ x, U x + B (A (U x)) = x := fun x => h.self_apply_inverse x
  have h2 : ∀ x, U (x + B (A x)) = x := fun x => h.inverse_apply_self x
  refine .of_inverse (g := .id ℝ F - A ∘L U ∘L B) (ContinuousLinearMap.ext fun y => ?_)
    (ContinuousLinearMap.ext fun y => ?_)
  · have h3 := congrArg A (h1 (B y))
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply,
      map_sub, map_add] at h3 ⊢
    linear_combination (norm := module) (-1 : ℝ) • h3
  · have h3 := congrArg A (h2 (B y))
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply,
      map_add] at h3 ⊢
    linear_combination (norm := module) (-1 : ℝ) • h3

/-- **Relative signs are local.**  Let `S` and `T` be operators on one manifold and `S'` and `T'`
operators on another one, which agree on a common part up to a small error.  If `S` and `T` only
differ on this part, as `S'` and `T'` do, then the relative signs agree. -/
theorem relSign_eq_of_cut {S T : E →L[ℝ] F} {S' T' : E' →L[ℝ] F'} (hS : S.IsInvertible)
    (hT : T.IsInvertible) (hS' : S'.IsInvertible) (hT' : T'.IsInvertible)
    (h : T' - S' ∈ approximable E' F') {cut : E →L[ℝ] E'} {glue : E' →L[ℝ] E} {glueF : F' →L[ℝ] F}
    (hcut : T - S = glueF ∘L (T' - S') ∘L cut) (hglue : (T' - S') ∘L cut ∘L glue = T' - S')
    {c : ℝ} (hc : ∀ x, c * ‖S' x‖ ≤ ‖T' x‖)
    (hlt : ‖(T' - S') ∘L cut ∘L S.inverse ∘L (S ∘L glue - glueF ∘L S') ∘L S'.inverse‖ < c) :
    relSign S T = relSign S' T' := by
  set K := T' - S' with hK
  have h1 : S.inverse ∘L (T - S) = (S.inverse ∘L glueF) ∘L (K ∘L cut) := by rw [hcut]; rfl
  have h2 := isInvertible_id_add hS hT
  rw [h1] at h2
  have h3 := isInvertible_id_add_comp h2
  have h4 := isInvertible_id_add hS' hT'
  have h5 : (.id ℝ F' + K ∘L S'.inverse : F' →L[ℝ] F').IsInvertible := isInvertible_id_add_comp h4
  have hA := mem_approximable_comp h cut
  rw [relSign, relSign, h1, ← signOneAdd_comp_comm hA h3 h2, ← signOneAdd_comp_comm h h5 h4]
  refine signOneAdd_eq_of_mem_ball (mem_approximable_comp h _) (mem_approximable_comp hA _)
    (c := c) (fun y => ?_) ?_
  · have h6 := hc (S'.inverse y)
    rw [hS'.self_apply_inverse] at h6
    refine h6.trans_eq (congrArg norm ?_)
    rw [ContinuousLinearMap.comp_apply, hK, sub_apply, hS'.self_apply_inverse]
    abel
  · rw [mem_ball_iff_norm, ← norm_neg]
    refine lt_of_eq_of_lt (congrArg norm (ContinuousLinearMap.ext fun y => ?_)) hlt
    have h6 := DFunLike.congr_fun hglue (S'.inverse y)
    simp only [ContinuousLinearMap.comp_apply, neg_apply, sub_apply, map_sub,
      hS.inverse_apply_self, hS'.self_apply_inverse] at h6 ⊢
    rw [← h6]
    abel

end FurtherProofs.PropertyP
