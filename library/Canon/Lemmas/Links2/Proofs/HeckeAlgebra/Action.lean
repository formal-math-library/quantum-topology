/-
Operators with the relations of the Hecke algebra are its representations.
-/
import Canon.Hecke.Tower
import Canon.Lemmas.BMW.HeckeContent

/-!
# Operators with the Hecke relations

`BMW.IsHeckeAction q m g` says that the operators `g 0, …, g (m - 2)` satisfy the relations of the
Hecke algebra on `m` strands, with the quadratic relation `x ^ 2 = (q - q⁻¹) x + 1`.  They are then
the images of the generators under a representation of the official `HeckeAlgebraB` with the
parameters `q - q⁻¹` and `1`, and conversely.

## Main statements

* `Published2.Links.HeckeAlgebra.isHeckeAction_iff`
-/

namespace Published2.Links.HeckeAlgebra

/-- **Operators satisfy the Hecke relations exactly when a representation of the official Hecke
algebra takes the generators to them**, for every `q`, every number `m` of strands and all operators
on a vector space. -/
theorem isHeckeAction_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (q : K) (m : ℕ)
    (g : ℕ → Module.End K V) :
    BMW.IsHeckeAction q m g ↔ ∃ ρ : HeckeAlgebraB K (q - q⁻¹) 1 m →ₐ[K] Module.End K V,
      ∀ i, ρ (HeckeAlgebraB.T _ _ i) = g i := by
  constructor
  · intro h
    refine ⟨HeckeAlgebraB.lift _ _ (fun i => g i) (fun i => ?_) (fun i j hij => ?_)
      fun i j hij => h.far i j hij (by omega), HeckeAlgebraB.lift_T _ _ _ _ _ _⟩
    · rw [map_one]
      exact h.quad i (by omega)
    · rw [hij]
      exact h.braid i (by omega)
  · rintro ⟨ρ, hρ⟩
    have hg (i : ℕ) (hi : i + 1 < m) : g i = ρ (HeckeAlgebraB.T _ _ ⟨i, by omega⟩) :=
      (hρ ⟨i, by omega⟩).symm
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i l hil hl => ?_⟩
    · rw [hg i hi, ← map_mul, HeckeAlgebraB.T_mul_self, map_add, map_smul, AlgHom.commutes, map_one]
    · rw [hg i (by omega), hg (i + 1) hi, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        HeckeAlgebraB.T_braid _ _ _ _ rfl]
    · rw [hg i (by omega), hg l hl, ← map_mul, ← map_mul, HeckeAlgebraB.T_comm _ _ _ _ hil]

end Published2.Links.HeckeAlgebra
