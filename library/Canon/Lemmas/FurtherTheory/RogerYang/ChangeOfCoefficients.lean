/-
Change of coefficients in the relations of the skein algebra of arcs and links.
-/
import Canon.Skein.RogerYang

/-!
# Change of coefficients in the relations of Roger and Yang

A ring homomorphism takes the four relations at `s` and `u'` to the four relations at the images of
`s` and `u'`.

## Main results

* `FurtherTheory.RogerYang.mapRange_mem_relators`
-/

open scoped Manifold ContDiff
open Skein.RogerYang

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  (o : Manifold.Orientation (𝓡 2) Sbar) {R' R : Type*} [CommRing R'] [CommRing R]

/-- A relation goes to a relation when the coefficients are changed along `f`. -/
theorem mapRange_mem_relators (f : R' →+* R) {s' : R'ˣ} {s : Rˣ} {u' : V → R'ˣ} {u : V → Rˣ}
    (hs : f s' = s) (hu : ∀ v, f (u' v) = u v) {x : LinkClass V →₀ R'}
    (hx : x ∈ relators o R' s' u') :
    Finsupp.mapRange.linearMap f.toSemilinearMap x ∈ relators o R s u := by
  have hi : f ((s'⁻¹ : R'ˣ) : R') = ((s⁻¹ : Rˣ) : R) := by
    rw [show s = Units.map f.toMonoidHom s' from Units.ext hs.symm, ← map_inv]
    rfl
  have hm : ∀ (c : LinkClass V) r, Finsupp.mapRange.linearMap f.toSemilinearMap (.single c r) =
      Finsupp.single c (f r) := fun _ _ => Finsupp.mapRange_single (hf := map_zero f)
  rcases hx with ((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) | ⟨L, L', h, rfl⟩) |
    ⟨v, L, L', h, rfl⟩
  · exact .inl (.inl (.inl ⟨Lp, LA, LB, h, by
      simp only [map_sub, map_smulₛₗ, hm, map_one, Units.val_pow_eq_pow_val, map_pow, hs, hi]⟩))
  · exact .inl (.inl (.inr ⟨v, Lp, Ll, Lr, h, by
      simp only [map_sub, map_smulₛₗ, hm, map_one, hs, hi, hu]⟩))
  · exact .inl (.inr ⟨L, L', h, by
      simp only [map_add, map_smulₛₗ, hm, map_one, Units.val_pow_eq_pow_val, map_pow, hs, hi]⟩)
  · exact .inr ⟨v, L, L', h, by
      simp only [map_sub, map_add, map_smulₛₗ, hm, map_one, Units.val_pow_eq_pow_val, map_pow, hs,
        hi]⟩

end FurtherTheory.RogerYang
