/-
The linking numbers of the tubes about the Hopf link.
-/
import Canon.Lemmas.Knot.SphereFramingLinking

/-!
# The linking numbers of the tubes about the Hopf link

The parallel of the first component of the complex Hopf link in the tube `Kirby.hopfTube k` has
linking number `k` with it, and that of the second component has linking number `0` with it.
-/

namespace Kirby

open Knot.SphereTube Manifold3

/-- The parallels of the components of the complex Hopf link with respect to the tube
`hopfTube k` have the linking numbers `k` and `0` with their components. -/
theorem sphereLinkingNumber_corePair_hopfTube (k : ℤ) (i : Fin 2) :
    ((hopfTube k).corePair i).sphereLinkingNumber 0 1 = ![k, 0] i := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [corePair_hopfTube, sphereLinkingNumber_corePair_tube]
    rfl
  · let b : ↥(Set.range (complexHopf 1))ᶜ :=
      ⟨hopfTube k 1 (0, 1), (hopfTube k).apply_notMem_range 1 _ one_ne_zero⟩
    have hl := (hopfTube k).framingLoop_one_zero_apply 1 (b := b) rfl
    have hw := coWinding_hopfTube_one k (subset_refl _)
      ((hopfTube k).framingLoop 1 (b := b) rfl 1 0) (fun s => 2 * Real.pi * s)
      ⟨fun _ => 0, continuous_const⟩ (fun s => by rw [hl]; simp) 0 (by simp)
    rw [Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← (hopfTube k).abelianization_parallel_eq_one_iff 1 _ hl,
      coWinding_injective b (hw.trans (map_one _).symm), map_one]

end Kirby
