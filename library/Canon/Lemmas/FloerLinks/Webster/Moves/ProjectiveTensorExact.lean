/-
Tensoring with a projective module and exactness up to extra images.
-/
import Canon.Lemmas.FloerLinks.Webster.TorAcyclic

/-!
# Tensoring with a projective module

For a projective right module `M` and linear maps `w : P → P'`, `z : E → P'` and `w' : P' → P''`
of left modules: if the kernel of `w'` lies in the sum of the images of `w` and `z`, the same
holds after tensoring with `M`, and if no nonzero element of `E` goes to the image of `w`, none
of `M ⊗ E` does. So homology in a single degree passes through `M ⊗ -`.

## Main results

* `FloerLinks.Webster.exists_map_add_map_eq`
* `FloerLinks.Webster.eq_zero_of_map_eq_map`
-/

universe u

open BalancedTensorProduct

noncomputable section

namespace FloerLinks.Webster

variable {A : Type u} [Ring A] {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
  [Module.Projective Aᵐᵒᵖ M] {E P P' P'' : Type u} [AddCommGroup E] [Module A E] [AddCommGroup P]
  [Module A P] [AddCommGroup P'] [Module A P'] [AddCommGroup P''] [Module A P'']
  {w : P →ₗ[A] P'} {z : E →ₗ[A] P'}

/-- A kernel inside a sum of two images stays so after tensoring with a projective module. -/
theorem exists_map_add_map_eq {w' : P' →ₗ[A] P''}
    (h : ∀ y, w' y = 0 → ∃ p e, w p + z e = y) {y : BalancedTensorProduct A M P'}
    (hy : map LinearMap.id w' y = 0) :
    ∃ p e, map LinearMap.id w p + map LinearMap.id z e = y := by
  let φ := w.coprod z
  obtain ⟨k, rfl⟩ : ∃ k, map LinearMap.id (LinearMap.ker w').subtype k = y := by
    refine (exact_map_right (f := (LinearMap.ker w').subtype) (g := w'.rangeRestrict) ?_
      w'.surjective_rangeRestrict y).1 (injective_map_of_projective_left
        (g := (LinearMap.range w').subtype) Subtype.val_injective ?_)
    · rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict]
    · rw [map_map, map_zero, LinearMap.id_comp, LinearMap.subtype_comp_codRestrict]
      exact hy
  have hle : LinearMap.ker w' ≤ LinearMap.range φ := fun x hx => by
    obtain ⟨p, e, he⟩ := h x hx
    exact ⟨(p, e), he⟩
  obtain ⟨v, hv⟩ := map_surjective (φ := (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M)) Function.surjective_id
    φ.surjective_rangeRestrict (map LinearMap.id (Submodule.inclusion hle) k)
  refine ⟨map LinearMap.id (LinearMap.fst A P E) v, map LinearMap.id (LinearMap.snd A P E) v, ?_⟩
  have hsum : ∀ u : BalancedTensorProduct A M (P × E),
      map LinearMap.id w (map LinearMap.id (LinearMap.fst A P E) u) +
        map LinearMap.id z (map LinearMap.id (LinearMap.snd A P E) u) = map LinearMap.id φ u :=
    fun u => by
      induction u using tmul_induction with
      | zero => simp
      | tmul m x => exact (map_add (tmulHom A M P' m) _ _).symm
      | add a b ha hb => simp only [map_add, ← ha, ← hb]; abel
  have h1 := congrArg (map (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) (LinearMap.range φ).subtype) hv
  rw [map_map, map_map, LinearMap.id_comp] at h1
  exact (hsum v).trans h1

/-- A module with no nonzero element going to an image keeps this after tensoring with a
projective module. -/
theorem eq_zero_of_map_eq_map (h : ∀ e p, z e = w p → e = 0) {e : BalancedTensorProduct A M E}
    {p : BalancedTensorProduct A M P} (he : map LinearMap.id z e = map LinearMap.id w p) :
    e = 0 := by
  let q := (LinearMap.range w).mkQ
  have hqz : Function.Injective (q ∘ₗ z) := (injective_iff_map_eq_zero _).2 fun e he => by
    obtain ⟨p, hp⟩ := (Submodule.Quotient.mk_eq_zero _).1 he
    exact h e p hp.symm
  refine injective_map_of_projective_left (M := M) hqz ?_
  rw [map_zero, ← LinearMap.id_comp (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M), ← map_map, he, map_map,
    LinearMap.id_comp, show q ∘ₗ w = 0 from LinearMap.ext fun x =>
      (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self w x)]
  exact DFunLike.congr_fun (addHom_ext (φ := map LinearMap.id (0 : P →ₗ[A] _)) (ψ := 0)
    fun m x => map_zero (tmulHom A M _ m)) p

end FloerLinks.Webster

end
