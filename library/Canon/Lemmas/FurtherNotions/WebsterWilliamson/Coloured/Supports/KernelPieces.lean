import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Pieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Corners
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.WebGroup

/-!
# The degrees of the pieces of the weight filtration with support in the strata

On the closed substack where the square blocks of a coloured diagram have given ranks, the sections
of the pieces of its weight filtration with support there lie in large degrees.

## Main results

* `FurtherNotions.WebsterWilliamson.isZero_restriction_closedPart_kernelPiece`
-/

open CategoryTheory DerivedCategory Limits Matrix WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} (κ : ∀ t, W.Corner (m t)) (J : ι → ℕ)

section

variable (k : Type) [CommRing k]

/-- The square blocks on the space of the web in which their first columns are split off. -/
abbrev spaceBlock (t : ι) : Map ((Web.kernelWeb κ J).stack k).spaceStack (matrixStack (m t) k) :=
  ((κ t).map k).comp (((W.fromRefined _).map k).comp ((Web.kernelWeb κ J).stack k).fromSpace)

variable {κ}

theorem deformFreely_spaceBlock {k : Type} [Field k]
    (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) : DeformFreely (spaceBlock κ J k) :=
  fun _ _ _ _ hI x M hM ↦ Web.Corner.deformFreely κ (fun _ _ h ↦ hκ (congrArg W.right h)) hI x M hM

theorem locusIdeal_columnFunctions {k : Type} [Field k] {F : Type} [Field F] [Algebra k F]
    (p : Chart ((Web.kernelWeb κ J).stack k).spaceStack F) :
    p.locusIdeal (columnFunctions (spaceBlock κ J k) J) =
      Web.entryIdeal (Web.kernelEntries κ J) (((Web.kernelWeb κ J).stack k).fromSpace.onPoints
        p.point) := by
  refine congrArg Ideal.span (Set.ext fun c ↦ ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨t, i, j, hj, rfl⟩, rfl⟩
    exact ⟨_, ((κ t).row i, (κ t).col j), ⟨t, rfl, ⟨i, rfl⟩, j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, _⟩, ⟨t, rfl, ⟨i, rfl⟩, j, hj, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, i, j, hj, rfl⟩, rfl⟩

end

open _root_.StatementNotions.WebsterWilliamson

variable {κ J} [Finite W.Edge] [Fintype ι] {k : Type} [Field k] [Fintype k] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
  [HasFrobeniusForm ℤ_[ℓ] O]

/-- Let the square blocks of sizes `m t` have the ranks `a t` on a closed substack of an open
substack. The sections of a piece of the weight filtration with support there lie in degrees at
least twice the sum of the numbers `(m t - a t) * (m t - a t - J t)`. -/
theorem isZero_restriction_closedPart_kernelPiece
    (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {q : Oˣ} (hq : (q : O) = Nat.card k)
    (u : Oˣ) {U V : OpenPart (W.stack k)} {a : ι → ℕ}
    (hU : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
      ∀ t, (matrixStack.points L (((κ t).map k).onPoints x)).rank = a t) {j : ℤ}
    (hj : j < 2 * (∑ t, (m t - a t) * (m t - a t - J t) : ℕ)) :
    IsZero ((Charts.restriction F O V).obj ((Plus.homologyFunctor _ j).obj
      ((Charts.closedPart F O U true).obj
        (Web.kernelPiece J hκ F (adicQuotients ℓ O) (scalarAut _ u))))) := by
  have hf : ((W.fromRefined (Web.kernelColumns κ J)).map k).IsSmooth := W.isSmooth_fromRefined _ k
  obtain ⟨e⟩ := nonempty_derivedChartImage_closedPart_iso F hf O U
  refine IsZero.of_iso ?_ ((Charts.restriction F O V).mapIso
    ((Plus.homologyFunctor _ j).mapIso (e.app _)))
  refine isZero_restriction_derivedChartImage hf (fun i hi ↦ ?_) hj
  have : Finite (Web.kernelWeb κ J).Edge := ‹Finite W.Edge›
  have hP := (Web.kernelWeb κ J).isConnectedCover_fromSpace k F
  refine isZero_restriction_closedPart_of_isConnectedCover hP ?_
  obtain ⟨e'⟩ := nonempty_inverseImage_closedPart_iso (F := F) hP.isSmooth (adicQuotients ℓ O)
    (scalarAut _ u) (U := Web.nonzeroPart (Web.isBlockUnion_kernelEntries J hκ) k)
    (Z := columnFunctions (spaceBlock κ J k) J) fun p ↦ by
      rw [locusIdeal_columnFunctions]
      rfl
  refine IsZero.of_iso ?_ ((Charts.restriction F O _).mapIso ((Plus.homologyFunctor _ i).mapIso
    ((Charts.closedPart F O _ true).mapIso e')))
  exact isZero_restriction_closedPart_columns (deformFreely_spaceBlock J hκ) J a hq u
    (fun L _ _ x ↦ hU L _) hi

end FurtherNotions.WebsterWilliamson
