/-
A closure of a taut sutured manifold by a disc may have no instanton homology.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Exists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.OddSphereMap
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Proofs.OddCurve

/-!
# Closures by a disc, refuted

A balanced sutured manifold `M` is closed up by an auxiliary surface `T`, which gives a closed
manifold with a closed surface `R̄`.  A wider claim, without the source's condition on `T`, is
that its instanton homology is not zero if `M` is taut, for every connected surface `T` for which
the genus of `R̄` is at least two.  **If `T` is a disc it is false.**

**The witness.** Let `A` be a surface of genus two less a disc.  Glue the product of `A` and a
circle to the product of a circle and a torus less a disc, so that the boundary of `A` is the circle
of the second product.  Less a product neighbourhood of one copy of `A` this is a sutured manifold
`M` with one suture, and it is taut.  A torus in the second product that contains the boundary of
`A` becomes an annulus in `M`, with both boundary circles at the suture.  If `T` is a disc, two
copies of it make the annulus a sphere.  The sphere does not separate the closure, and some closed
curve crosses it once and `R̄` once.  The bundle dual to this curve is odd on the sphere, so it has
no flat connections, and its homology is zero.

Kronheimer and Mrowka exclude discs, as they ask for a curve on `T` that does not separate `R̄`.
The claim is true if `T` does not lie in a disc of `R̄`:
`InstantonFloer.Admissible.nontrivial_of_isTaut`.

## Main results

* `FurtherProofs.exists_disc_closure_subsingleton_homology`: the witness.
* `FurtherProofs.not_suturedHomology_ne_bot_of_isTaut`: **the wider claim, as we read and formalise it, fails in Lean.**
-/

open scoped Manifold ContDiff Canon.Models.RiemannSphereOnePoint
open Set Manifold InstantonFloer.Admissible Sutured
open FurtherProofs.InstantonKnot

noncomputable section

namespace FurtherProofs

/-- **The witness**: a taut sutured manifold, a closure of genus two by a disc, and a closed curve
that crosses the surface of the closure once and gives zero. -/
theorem exists_disc_closure_subsingleton_homology :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o)
      (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY)
      (c : C^∞⟮𝓡 1, Circle; 𝓡 3, Y⟯), γ.IsBalanced ∧ γ.IsTaut ∧ C.genusT = 0 ∧ C.genus = 2 ∧
        Topology.IsEmbedding c ∧ IsTransverseCurve (𝓡 3) C.dual (range c) ∧
          (range c ∩ C.surface).ncard = 1 ∧
            (∃ a : FloerData oY (range c), Nonempty (OrientationData a)) ∧
              ∀ (a : FloerData oY (range c)) (d : OrientationData a), Subsingleton d.homology := by
  obtain ⟨h, M, _, _, _, _, _, o, γ, o₀, e, hc, hγ, ht, hχ⟩ := DiscClosure.exists_copy
  obtain ⟨Y, _, _, _, _, _, oY, C, w, hT, hw⟩ := GaugeAnalysis.Closure.exists_closure γ hγ 0
  have h1 := DiscClosure.Hole.numAnnuli_eq_one hc
  have : Nonempty M := ⟨γ.collar ⟨0, h1.symm ▸ one_pos⟩ (1, 0)⟩
  have := connectedSpace_of_isBalanced C hγ
  obtain ⟨c, f, q, hce, hct, hcS, hf, hfq⟩ := DiscClosure.Hole.exists_oddCurve hc hT hw
  have hc' : IsOddCurve C (range c) := ⟨hct, by rw [hcS]; exact odd_one⟩
  let A : Marked := .ofClosure C hc'.meetsOddly isCircleMap_neg_one
  refine ⟨M, _, _, ‹_›, ‹_›, ‹_›, o, γ, Y, _, _, ‹_›, ‹_›, ‹_›, oY, C, c, hγ, ht, hT, ?_, hce, hct,
    hcS, allLaws.exists_data A, fun a d => ?_⟩
  · rw [C.genus_eq, hT, hχ, h1]
    rfl
  · have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have := (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3)
      (by simp)).toHomotopyEquiv.simplyConnectedSpace
    exact subsingleton_homology_of_odd_card allLaws.toBasicLaws (A := A) f.continuous (F := {q})
      (fun p => (hf p).trans Finset.mem_singleton.symm)
      (fun p hp => Finset.mem_singleton.1 hp ▸ hfq) (by simp) d

/-- **A wider claim, without the source's condition excluding discs, is false**, already its half
on instanton homology.  It covers all closures of genus at least two and all closed curves that
cross their surface in one point. -/
theorem not_suturedHomology_ne_bot_of_isTaut :
    ¬ ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
      (γ : SuturedManifold o) (_ : γ.IsBalanced) (_ : γ.IsTaut)
      (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
      [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] (oY : Manifold.Orientation (𝓡 3) Y)
      (C : γ.Closure oY), 2 ≤ C.genus →
        ∀ w, IsTransverseCurve (𝓡 3) C.dual w → (w ∩ C.surface).ncard = 1 →
          ∀ (a : FloerData oY w) (d : OrientationData a), d.suturedHomology C ≠ ⊥ := by
  intro h
  obtain ⟨M, _, _, _, _, _, o, γ, Y, _, _, _, _, _, oY, C, c, hγ, ht, -, hg, -, hct, hcS,
    ⟨a, ⟨d⟩⟩, h0⟩ := exists_disc_closure_subsingleton_homology
  have := h0 a d
  exact h γ hγ ht Y oY C hg.ge _ hct hcS a d (Subsingleton.elim _ _)

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
