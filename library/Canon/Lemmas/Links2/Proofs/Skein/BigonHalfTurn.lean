/-
The half turn of the stated skein algebra of the bigon, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Skein.BigonEntries
import Canon.Published2.BigonSkein.HalfTurn

/-!
# The half turn of the bigon

The rotation of the bigon by half a turn induces an involution of its stated skein algebra.  The
bigon of the proofs is a disc with two marked points and the official one is a strip.

## Main results

* `Published2.Links.Skein.bigonEquiv_halfTurnHom`: the involutions agree under the isomorphism of
  the two stated skein algebras that sends each arc to the arc with the same states. -/

open Canon.Skein (BigonSkeinAlgebra)
open Canon.Skein.Bigon (halfTurnHom halfTurnHom_arc)
open Skein (StatedSkein StatedSurfaceTangle)
open Skein.Bigon (arcs mapEmbedding_rotate_arcs orientation rotate)

namespace Published2.Links.Skein

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- The official half turn exchanges the two states of an arc. -/
theorem halfTurn_arcs (ν μ : ℤˣ) :
    BigonSkein.halfTurn R u (arcs R u ![ν] ![μ]) = arcs R u ![μ] ![ν] := by
  have e := mapEmbedding_rotate_arcs ν μ
  exact Exists.choose_spec (p := fun F : StatedSkein orientation R u →ₐ[R]
      StatedSkein orientation R u => ∀ T T' : StatedSurfaceTangle _ _,
        T'.1.1 = Prod.map rotate id '' T.1.1 → (∀ l, T'.1.2 l = Prod.map rotate id '' T.1.2 l) →
          F (StatedSkein.mk orientation R u T) = StatedSkein.mk orientation R u T') _
    (arcs.tangle 1 ![ν] ![μ]) (arcs.tangle 1 ![μ] ![ν]) (congrArg (fun T => T.1.1) e).symm
    fun l => (congrArg (fun T => T.1.2 l) e).symm

/-- **The half turn of the bigon.**  Under the isomorphism of the two stated skein algebras of the
bigon the half turn of the proofs is the official one, over every commutative ring. -/
theorem bigonEquiv_halfTurnHom (x : BigonSkeinAlgebra u) :
    bigonEquiv u (halfTurnHom u x) = BigonSkein.halfTurn R u (bigonEquiv u x) := by
  have h₁ := eq_bigonEquiv u (φ := (BigonSkein.halfTurn R u).comp
    ((bigonEquiv u).toAlgHom.comp (halfTurnHom u))) fun ν μ => by
      simp [halfTurnHom_arc, halfTurn_arcs]
  have h₂ := eq_bigonEquiv u (φ := (bigonEquiv u).toAlgHom.comp
    ((halfTurnHom u).comp (halfTurnHom u))) fun ν μ => by simp [halfTurnHom_arc]
  have h₃ : halfTurnHom u (halfTurnHom u x) = x :=
    (bigonEquiv u).injective (DFunLike.congr_fun h₂ x)
  have h₄ := DFunLike.congr_fun h₁ (halfTurnHom u x)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, h₃] at h₄
  exact h₄.symm

end Published2.Links.Skein
