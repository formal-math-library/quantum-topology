/-
The perverse sheaf of a pair of Lagrangians in a larger symplectic manifold.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LargerManifold.NeighbourhoodIso

/-!
# The perverse sheaf of a pair of Lagrangians in a larger manifold

The perverse sheaf of two simply connected Lagrangians depends only on a neighbourhood of them.

## Main results

* `FurtherTheory.LagrangianFloer.isPerverseSheafOfPair_iff_of_isOpenEmbedding`
-/

open Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ}

/-- **The perverse sheaf in a larger manifold.**  An open embedding of complex symplectic manifolds
which identifies two simply connected Lagrangians with two others identifies the perverse sheaves of
the two pairs, for any spin structures. -/
theorem isPerverseSheafOfPair_iff_of_isOpenEmbedding {A B : LagrangianPair n}
    {ι : A.ambient → B.ambient} (hι : IsOpenEmbedding ι)
    (hd : IsLocalDiffeomorph 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ω ι)
    (hform : ∀ (x : A.ambient) (v w : TangentSpace 𝓘(ℂ, Coord n × Coord n) x),
      B.form (ι x) ![mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ι x v,
        mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ι x w] = A.form x ![v, w])
    (h₀ : ι '' A.fst.carrier = B.fst.carrier) (h₁ : ι '' A.snd.carrier = B.snd.carrier)
    (hs₀ : SimplyConnectedSpace A.fst.carrier) (hs₁ : SimplyConnectedSpace A.snd.carrier)
    (k : Type) [CommRing k] {X : TopCat.{0}} {j : X → A.ambient} (hj : IsIntersection A j)
    (hj' : IsIntersection B (ι ∘ j)) (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))) :
    IsPerverseSheafOfPair k hj K ↔ IsPerverseSheafOfPair k hj' K := by
  have : Nonempty A.ambient := (inferInstance : Nonempty A.fst.carrier).map Subtype.val
  let G := hι.toOpenPartialHomeomorph ι
  let e : NeighbourhoodIso A B :=
    { toHomeo := G
      contMDiffOn := hd.contMDiff.contMDiffOn
      contMDiffOn_symm := by
        intro y hy
        obtain ⟨x, -, rfl⟩ := G.image_source_eq_target.symm.subset hy
        refine ((hd x).localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [(hd x).localInverse_eventuallyEq_right] with z hz
        exact (congrArg G.symm hz).symm.trans (G.left_inv (mem_univ _))
      form_eq := fun x _ => hform x
      fst_subset := subset_univ _
      snd_subset := subset_univ _
      image_fst := h₀
      image_snd := h₁ }
  have : SimplyConnectedSpace B.fst.carrier :=
    e.fst.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace B.snd.carrier :=
    e.snd.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨e.isPerverseSheafOfPair fun _ => rfl,
    e.symm.isPerverseSheafOfPair fun x => G.left_inv (mem_univ (j x))⟩

end FurtherTheory.LagrangianFloer

end
