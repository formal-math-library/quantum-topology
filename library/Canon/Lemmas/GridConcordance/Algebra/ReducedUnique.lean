/-
Reduced filtered complexes that are filtered homotopy equivalent are isomorphic.
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Uniqueness of reduced filtered complexes

A filtration is bounded if it is zero at some level and everything at some level; a differential
is reduced if it lowers every level strictly.  A map that differs from the identity by a map that
lowers every level of a bounded filtration strictly is invertible, with an inverse that is a
polynomial in it, so that the inverse preserves whatever the map preserves.  Hence filtered
homotopy equivalences between bounded reduced complexes are isomorphisms.

## Main results

* `GridConcordance.exists_inverse_of_unipotent`: inversion of such a map.
* `GridConcordance.exists_inverse_of_homotopy_of_reduced`: the uniqueness of reduced complexes.
-/

namespace GridConcordance

variable {k M M' : Type*} [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']

/-- An endomorphism differing from the identity by a map which lowers every level of a bounded
filtration has a two-sided inverse which preserves every submodule that it preserves and
commutes with every endomorphism with which it commutes. -/
theorem exists_inverse_of_unipotent {F : ℤ → Submodule k M} (hmono : Monotone F) {a b : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) (u : Module.End k M)
    (hu : ∀ m, ∀ x ∈ F m, u x - x ∈ F (m - 1)) :
    ∃ S : Module.End k M, S * u = 1 ∧ u * S = 1 ∧
      (∀ W : Submodule k M, (∀ x ∈ W, u x ∈ W) → ∀ x ∈ W, S x ∈ W) ∧
      ∀ D : Module.End k M, Commute u D → Commute S D := by
  set q : Module.End k M := 1 - u with hq
  have hlow : ∀ j : ℕ, ∀ m, ∀ x ∈ F m, (q ^ j) x ∈ F (m - j) := fun j => by
    induction j with
    | zero => intro m x hx; simpa using hx
    | succ j ih =>
      intro m x hx
      rw [pow_succ', Module.End.mul_apply,
        show m - ((j + 1 : ℕ) : ℤ) = m - j - 1 by omega]
      have := neg_mem (hu _ _ (ih m x hx))
      simpa [hq] using this
  have hnil : q ^ (b - a).toNat = 0 := LinearMap.ext fun x => by
    have := hmono (show b - (b - a).toNat ≤ a by omega)
      (hlow (b - a).toNat b x (hb ▸ Submodule.mem_top))
    rwa [ha, Submodule.mem_bot] at this
  refine ⟨∑ i ∈ Finset.range (b - a).toNat, q ^ i, ?_, ?_, fun W hW x hx => ?_, fun D hD => ?_⟩
  · rw [show u = 1 - q from (sub_sub_cancel 1 u).symm, geom_sum_mul_neg, hnil, sub_zero]
  · rw [show u = 1 - q from (sub_sub_cancel 1 u).symm, mul_neg_geom_sum, hnil, sub_zero]
  · rw [LinearMap.sum_apply]
    refine sum_mem fun i hi => ?_
    clear hi
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact sub_mem ih (hW _ ih)
  · exact Commute.sum_left _ _ _ fun i _ => ((Commute.one_left D).sub_left hD).pow_left i

/-- **Uniqueness of reduced complexes.**  Let `f` and `g` be chain maps in the two directions
between complexes with bounded filtrations whose differentials lower every level strictly, both
preserving degrees and levels, with both composites homotopic to the identities by maps
preserving the levels.  Then `f` is an isomorphism: its inverse preserves degrees and levels and
commutes with the differentials. -/
theorem exists_inverse_of_homotopy_of_reduced
    {P F : ℤ → Submodule k M} {P' F' : ℤ → Submodule k M'} (hmono : Monotone F)
    (hmono' : Monotone F') {a b a' b' : ℤ} (ha : F a = ⊥) (hb : F b = ⊤) (ha' : F' a' = ⊥)
    (hb' : F' b' = ⊤) {d : M →ₗ[k] M} {d' : M' →ₗ[k] M'}
    (hd : ∀ m, ∀ x ∈ F m, d x ∈ F (m - 1)) (hd' : ∀ m, ∀ x ∈ F' m, d' x ∈ F' (m - 1))
    {f : M →ₗ[k] M'} {g : M' →ₗ[k] M} (hfd : d' ∘ₗ f = f ∘ₗ d) (hgd : d ∘ₗ g = g ∘ₗ d')
    (hfP : ∀ e, ∀ x ∈ P e, f x ∈ P' e) (hgP : ∀ e, ∀ x ∈ P' e, g x ∈ P e)
    (hfF : ∀ m, ∀ x ∈ F m, f x ∈ F' m) (hgF : ∀ m, ∀ x ∈ F' m, g x ∈ F m)
    {h : M →ₗ[k] M} {h' : M' →ₗ[k] M'} (hhF : ∀ m, ∀ x ∈ F m, h x ∈ F m)
    (hhF' : ∀ m, ∀ x ∈ F' m, h' x ∈ F' m)
    (hgf : ∀ x, g (f x) - x ∈ Submodule.span k {d (h x), h (d x)})
    (hfg : ∀ y, f (g y) - y ∈ Submodule.span k {d' (h' y), h' (d' y)}) :
    ∃ g' : M' →ₗ[k] M, g' ∘ₗ f = LinearMap.id ∧ f ∘ₗ g' = LinearMap.id ∧
      d ∘ₗ g' = g' ∘ₗ d' ∧ (∀ e, ∀ y ∈ P' e, g' y ∈ P e) ∧
      ∀ m, ∀ y ∈ F' m, g' y ∈ F m := by
  obtain ⟨S, hSu, -, hSW, hSD⟩ := exists_inverse_of_unipotent hmono ha hb (g ∘ₗ f)
    fun m x hx => by
      refine (Submodule.span_le.2 ?_) (hgf x)
      rintro _ (rfl | rfl)
      exacts [hd m _ (hhF m x hx), hhF _ _ (hd m x hx)]
  obtain ⟨S', -, huS', -, -⟩ := exists_inverse_of_unipotent hmono' ha' hb' (f ∘ₗ g)
    fun m x hx => by
      refine (Submodule.span_le.2 ?_) (hfg x)
      rintro _ (rfl | rfl)
      exacts [hd' m _ (hhF' m x hx), hhF' _ _ (hd' m x hx)]
  have hl : (S ∘ₗ g) ∘ₗ f = LinearMap.id := hSu
  have hr : f ∘ₗ (g ∘ₗ S') = LinearMap.id := huS'
  have heq : S ∘ₗ g = g ∘ₗ S' := by
    calc S ∘ₗ g = (S ∘ₗ g) ∘ₗ (f ∘ₗ (g ∘ₗ S')) := by rw [hr, LinearMap.comp_id]
      _ = g ∘ₗ S' := by rw [← LinearMap.comp_assoc, hl, LinearMap.id_comp]
  have hcomm : Commute (g ∘ₗ f : Module.End k M) d := by
    change (g ∘ₗ f) ∘ₗ d = d ∘ₗ (g ∘ₗ f)
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply]
    rw [show f (d x) = d' (f x) from (LinearMap.congr_fun hfd x).symm]
    exact (LinearMap.congr_fun hgd (f x)).symm
  refine ⟨S ∘ₗ g, hl, heq ▸ hr, ?_, fun e y hy => ?_, fun m y hy => ?_⟩
  · rw [← LinearMap.comp_assoc, show d ∘ₗ S = S ∘ₗ d from (hSD d hcomm).eq.symm,
      LinearMap.comp_assoc, hgd, LinearMap.comp_assoc]
  · exact hSW _ (fun x hx => hgP e _ (hfP e x hx)) _ (hgP e y hy)
  · exact hSW _ (fun x hx => hgF m _ (hfF m x hx)) _ (hgF m y hy)

end GridConcordance
