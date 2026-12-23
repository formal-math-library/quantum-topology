import Canon.OblomkovRozansky.Convolution
import Canon.OblomkovRozansky.FreeHilbert

/-!
# One copy of `GL n × 𝔫`

The product `GL n × 𝔫` as a space with an action of `B × T_sc` alone: `B` acts on the right of the
group element and by conjugation on the matrix, and `T_sc` scales the matrix.

## Main definitions

* `FurtherNotions.OblomkovRozansky.flagSpace n`: this space.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherNotions.OblomkovRozansky

/-- The inclusion of `B × T_sc` in `GL n × B × T_sc`. -/
def forgetUnit (n : ℕ) : EquivGroup Unit n 1 →* EquivGroup (GL (Fin n) ℂ) n 1 where
  toFun h := (1, h.2)
  map_one' := rfl
  map_mul' g h := by simp

theorem comp_forgetUnit_mem {n : ℕ} {f : EquivGroup (GL (Fin n) ℂ) n 1 → ℂ}
    (hf : f ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n 1) :
    (fun h => f (forgetUnit n h)) ∈ equivGroupRing unitFunctions n 1 := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨b, -, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact Subalgebra.algebraMap_mem _ (b 1)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, rfl⟩))
    · rcases hx with rfl | rfl | rfl | rfl <;>
        exact Algebra.subset_adjoin (Or.inr (by simp [forgetUnit]))
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The product `GL n × 𝔫` with the action of `B × T_sc`. -/
def flagSpace (n : ℕ) : BorelSpace Unit unitFunctions n 1 where
  Point := flagFibre n
  action := MulAction.compHom (flagFibre n) (forgetUnit n)
  ring := (configRing n 1).map (restrictFlag n)
  variety := isCoordinateRing_restrictFlag
  regular_inv _ _ := trivial
  regular_smul := by
    rintro a ⟨b, hb, rfl⟩
    suffices ∀ f ∈ prodRing (equivGroupRing (regularFunctions (Fin n) ℂ) n 1) (configRing n 1),
        (fun p : EquivGroup Unit n 1 × flagFibre n => f (forgetUnit n p.1, p.2.1)) ∈
          prodRing (equivGroupRing unitFunctions n 1) ((configRing n 1).map (restrictFlag n)) from
      this _ (configRing_smul hb)
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · exact fst_mem_prodRing (comp_forgetUnit_mem hc)
      · exact snd_mem_prodRing (b := restrictFlag n c) ⟨c, hc, rfl⟩
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

end FurtherNotions.OblomkovRozansky
