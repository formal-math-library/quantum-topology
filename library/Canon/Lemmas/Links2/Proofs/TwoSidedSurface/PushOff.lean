/-
Push-offs of the surface that a knot bounds in a regluing.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.AlexanderModule
import Canon.Published2.TwoSidedSurface.PushOff

/-!
# Push-offs in a regluing

A three-manifold is split along a surface `H₁ ∩ H₂` and glued again.  The knot of a spanned model
bounds a piece `B` of the surface, pushed into `H₁`.  In the knot complement this piece has a
bicollar, and the push-offs of the proofs are the official ones.

## Main definitions

* `Published2.Links.TwoSidedSurface.pushedPiece`, `Published2.Links.TwoSidedSurface.bicollar`: the
  pushed piece and its bicollar in the knot complement.

## Main results

* `Published2.Links.TwoSidedSurface.compl_range_pushedPiece`: the complement of the pushed piece.
* `Published2.Links.TwoSidedSurface.pushOff_eq`: the push-offs agree.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.TwoSidedSurface

open FiniteTypeFoundations.Regluing (IsRegluingData IsBicollar TwistModel)
open Published2.TwoSidedSurface (pushOff)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M}
  {j₁ j₂ : M → N} {τ ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {D : TwistModel oM H₁ H₂ τ}
  {c : ↥(H₁ ∩ H₂) × ℝ → M} {B : Set ↥(H₁ ∩ H₂)} (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂)
  (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) (hc : IsBicollar H₁ H₂ c) (hsp : D.IsSpanned c B)

/-- The pushed piece in the knot complement: the level `0` of its bicollar. -/
def pushedPiece : C(B, ↥(h.knot D).complement) where
  toFun x := h.pushCollar hs hc hsp (x, 0)
  continuous_toFun := (h.isOpenEmbedding_pushCollar hs hc hsp).continuous.comp (by fun_prop)

/-- The bicollar of the pushed piece in the knot complement. -/
def bicollar : (pushedPiece h hs hc hsp).Bicollar where
  toFun := ⟨_, (h.isOpenEmbedding_pushCollar hs hc hsp).continuous⟩
  isOpenEmbedding := h.isOpenEmbedding_pushCollar hs hc hsp
  zero _ := rfl

omit [T2Space M] in
/-- The complement of the pushed piece is the one of the proofs. -/
theorem compl_range_pushedPiece : (range (pushedPiece h hs hc hsp))ᶜ = h.cutCompl D c B := by
  rw [compl_eq_comm, h.compl_cutCompl hs hc hsp]
  ext u
  exact ⟨fun ⟨⟨x, t⟩, ht, hu⟩ => ⟨x, by obtain rfl : t = 0 := ht; exact hu⟩,
    fun ⟨x, hu⟩ => ⟨(x, 0), rfl, hu⟩⟩

omit [T2Space M] in
/-- **Push-offs agree.**  The push-off of the pushed piece at a level `s ≠ 0` is the official one,
into the same complement. -/
theorem pushOff_eq {s : ℝ} (hs0 : s ≠ 0) :
    h.pushOff hs hc hsp s hs0 = (Homeomorph.setCongr (compl_range_pushedPiece h hs hc hsp) :
      C(_, _)).comp (pushOff (bicollar h hs hc hsp) hs0) :=
  rfl

end Published2.Links.TwoSidedSurface
