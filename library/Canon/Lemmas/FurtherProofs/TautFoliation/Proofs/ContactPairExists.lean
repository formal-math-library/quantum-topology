/-
Contact pairs exist on closed three-manifolds with taut foliations.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.PeriodicHomology
import Canon.Lemmas.FurtherProofs.TautFoliation.Atlas.Exists
import Canon.Lemmas.FurtherProofs.TautFoliation.ContactPair
import Canon.Lemmas.FurtherProofs.TautFoliation.ExactOneForms
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.FiniteMinimalSets
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.Proofs.LeafLoop
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Local
import Canon.Lemmas.FurtherProofs.TautFoliation.Structure.LipschitzExists
import Canon.Lemmas.FurtherProofs.TautFoliation.Structure.Rises
import Canon.Lemmas.FurtherProofs.TautFoliation.Transitive.ContactForm
import Canon.Lemmas.Topology.Pseudogroup.TransversalC1

/-!
# Contact pairs

A co-orientable taut foliation of a closed oriented three-manifold `Y` with finite first homology is
near two contact structures, one of each sign (Eliashberg and Thurston).  Their forms and the
differential of one one-form `β` make up a contact pair.

The foliation may have little smoothness across its leaves.  So the forms live on a smooth manifold
homeomorphic to `Y` in which the foliation is the kernel of a Lipschitz form.  This form is positive
on the two-form `dβ`.  The holonomy of a leaf loop near each minimal set pushes it into a form with
contact volume there, and curves in the kernel carry the volume to all points.

## Main result

* `FurtherProofs.TautFoliation.exists_isContactPair`
-/

open Set Manifold Topology.Pseudogroup FurtherProofs.GraphManifold
open scoped ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 IsPositiveAt)

noncomputable section

namespace FurtherProofs.TautFoliation

universe u

/-- **Contact pairs exist.**  A closed oriented three-manifold with finite first homology and a
co-orientable taut foliation is homeomorphic to a smooth manifold with a contact pair. -/
theorem exists_isContactPair {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace Space3 Y] [IsManifold (𝓡 3) ∞ Y]
    (hor : Manifold.IsOrientableB (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {F : CodimensionFoliation 3 1 Y} (hco : IsCoorientable F) (ht : IsTaut (𝓡 3) F) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace Space3 N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : Y ≃ₜ N) (o : Manifold.Orientation (𝓡 3) N)
      (β α α' : (x : N) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ), IsContactPair o β α α' := by
  obtain ⟨o⟩ := hor
  obtain ⟨-, -, _, -, _, hfin⟩ := hY
  have htop : IsTopologicallyTaut F := fun x =>
    (ht.2 x).imp fun γ hγ => ⟨hγ.1.isClosedTransversal, hγ.2⟩
  have : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace Space3 Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact Space3 Y
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable Y
  obtain ⟨x⟩ := ‹ConnectedSpace Y›.toNonempty
  have : Finite (Additive (Abelianization (FundamentalGroup Y x))) :=
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift ℤ))
      ULift.moduleEquiv x).symm.toEquiv
  have : Finite (Abelianization (FundamentalGroup Y x)) := Finite.of_equiv _ Additive.toMul
  -- the foliation, its minimal sets, and a smooth structure in which it has a Lipschitz form
  obtain ⟨S, hS⟩ := exists_isFlowAtlas o ht.1 hco
  have hnull := FloerAnalysis.Diag.isNull_of_finite_abelianization x
  have hK := finite_setOf_isMinimalSet_of_isTopologicallyTaut x hnull hS.isCoorientation htop
  choose! γ hγ hγK using fun K (hK : IsMinimalSet F K) => hK.exists_isLeafLoop x hnull hS htop
  obtain ⟨_, _, o', Z, α, h, hP⟩ := exists_isLipschitzFoliation hS (hK.image fun K => γ K 0)
  -- the exact form
  obtain ⟨β, hβ, hαβ⟩ := exists_isPositiveAt_extDeriv o' h.continuousInCharts
    (fun x => transGen_isRise_self hS h htop x)
    fun η hη hd => exists_extDeriv_eq_of_finite_abelianization o' x hη hd
  -- the contact forms of both signs
  have key (o : Manifold.Orientation (𝓡 3) Y)
      {η : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} (hη : Manifold.IsSmoothForm (𝓡 3) η)
      (hp : ∀ x, IsPositiveAt o
        (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α η) x) :
      ∃ α', Manifold3.IsContactForm o α' ∧ ∀ x, IsPositiveAt o
        (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α' η) x := by
    obtain ⟨α₁, h1, h2, h3, h4⟩ := exists_confoliation hS h hK
      (fun K hK => ⟨γ K, hγ K hK, hγK K hK, hP _ ⟨K, hK, rfl⟩⟩) hη hp
    exact exists_isContactForm_of_legendrianChains h1 h2 hη h3 h4
  obtain ⟨α₁, hα₁, hα₁β⟩ := key o' hβ.extDeriv hαβ
  obtain ⟨α₂, hα₂, hα₂β⟩ := key (-o') hβ.neg.extDeriv (isPositiveAt_extDeriv_neg hαβ)
  refine ⟨Y, _, _, _, .refl Y, o', β, α₁, α₂, hβ, hα₁, hα₂, hα₁β, ?_⟩
  have h1 := isPositiveAt_extDeriv_neg hα₂β
  rwa [neg_neg, Manifold.Orientation.neg_neg] at h1

end FurtherProofs.TautFoliation
