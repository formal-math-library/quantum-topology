/-
Framed Lagrangians of spaces with trivial group.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedPoint
import Canon.Lemmas.FurtherTheory.SkeinFloer.FramedMarking

/-!
# Framed Lagrangians of spaces with trivial group

The perverse sheaf of the framed Lagrangians of a splitting has hypercohomology of rank one, in
degree zero, over every commutative ring, if the group of the space is trivial.
-/

open Set
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer.FramedLagrangians

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  {h : Manifold3.IsHeegaardSplitting g U₀ U₁} (L : FramedLagrangians h)
  [Subsingleton (FundamentalGroup Y L.base.1)]

/-- **Framed Lagrangians of a space with trivial group**: the hypercohomology of their perverse
sheaf has rank one, in degree zero. -/
theorem hypercohomology_of_subsingleton {k : Type} [CommRing k]
    {K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair k L.isIntersection K) :
    Nonempty ((ClassicalLanglands.hypercohomology k L.intersection 0).obj K ≃ₗ[k] k) ∧
      ∀ i ≠ 0, Subsingleton ((ClassicalLanglands.hypercohomology k L.intersection i).obj K) := by
  obtain ⟨A, m, s₀, s₁, H⟩ := SkeinFloer.exists_isEmbeddedPair L.framedPair
  obtain ⟨j, hj, -, hK'⟩ := L.exists_isPerverseSheafOfPair_explicit_iff H.isSmoothEmbedding
    H.range_eq H.form_eq (Set.ext H.mem_fst_iff) (Set.ext H.mem_snd_iff)
  exact LagrangianFloer.hypercohomology_of_subsingleton h L.marking H ((hK' k K).1 hK)

end FurtherTheory.LagrangianFloer.FramedLagrangians

end
