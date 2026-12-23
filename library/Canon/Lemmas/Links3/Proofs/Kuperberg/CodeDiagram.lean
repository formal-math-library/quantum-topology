/-
Diagrams of a three-manifold with a given crossing code.
-/
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Links3.Proofs.Kuperberg.CollarCode
import Canon.Other.Proofs.Lemmas.Manifold.SplittingImage
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SidesFlow
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Unique

/-!
# Diagrams of a manifold with a given code

The proofs describe a Heegaard diagram, perhaps with redundant circles, by smooth transverse curves
on an oriented surface that is embedded in the manifold.  The official notion takes embedded circles
on a Heegaard surface in the manifold itself, which cross transversely.

## Main results

* `Published3.Links.CodeDiagram.presents_of_codeDiagram`: the code of a diagram of the proofs
  presents the manifold.
-/

open Set Function Topology Canon
open scoped Manifold ContDiff

namespace Published3.Links.CodeDiagram

variable {M : ClosedOrientedManifold 3} {g₁ g' n g : ℕ} {c : Canon.CrossingCode g₁ g' n}

/-- The code of a diagram of the proofs presents the manifold in the official sense. -/
theorem presents_of_codeDiagram (h : c.IsSimple) (D : CodeDiagram M c g) :
    (CrossingCodes.ofSimple c h).Presents (Manifold.Orientation.ofOther M.orientation) g := by
  have := D.connectedSpace
  have := D.connectedSpace_manifold
  obtain ⟨PU⟩ := D.cuttingMap_low
  obtain ⟨PV⟩ := D.cuttingMap_high
  obtain ⟨M', N, φ, Ψ, hφ, hgN, -, -, hΨ, hlow, hhigh⟩ :=
    D.lowerSystem.exists_node_homeomorph D.upperSystem D.isEmbedding_incl D.isClosed_low
      D.isClosed_high D.union_eq_univ D.range_incl PU PV
  have : ConnectedSpace M'.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  obtain ⟨e, he⟩ := D.areOrientedHomeomorphic M' N φ Ψ hφ hΨ hlow hhigh
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_homeomorph M'.orientation M.orientation e he
  have hcode := D.isCrossingCode.of_map (o' := N.middle.surface.orientation)
    (a' := fun j => (D.lowerCurve j).mapDiffeomorph φ)
    (b' := fun i => (D.upperCurve i).mapDiffeomorph φ) (fun _ _ => rfl) (fun _ _ => rfl)
    φ.injective.injOn (fun _ _ => φ.mdifferentiable (by simp) _) fun x _ => hφ x
  let C : N.middle.surface.carrier × ℝ → M.carrier := Φ ∘ N.middle.collar
  have hsplit := Bridge.isHeegaardSplitting_ofOther
    (N.isHeegaardSplitting_lowSide.image Φ.toHomeomorph)
  rw [hgN] at hsplit
  let θ : M.carrier ≃ₜ M.carrier := Ψ.symm.trans Φ.toHomeomorph
  have hθ : ∀ A : Set M'.carrier, θ '' (Ψ '' A) = Φ.toHomeomorph '' A := fun A => by
    rw [image_image]
    exact image_congr fun x _ => congrArg Φ (Ψ.symm_apply_apply x)
  have hθi : ∀ γ : SimpleClosedCurve (𝓡 2) D.surface.carrier, θ '' (D.incl '' γ.range) =
      (fun p => C (p, 0)) '' (γ.mapDiffeomorph φ).range := fun γ => by
    rw [SimpleClosedCurve.range_mapDiffeomorph, image_image, image_image]
    exact image_congr fun p _ => by
      rw [← hΨ]
      exact congrArg Φ (Ψ.symm_apply_apply _)
  have hdlow := D.boundsDiscSystem_low.imageHomeomorph θ
  have hdhigh := D.boundsDiscSystem_high.imageHomeomorph θ
  rw [image_inter θ.injective, ← hlow, ← hhigh, hθ, hθ] at hdlow hdhigh
  simp only [hθi] at hdlow hdhigh
  refine CollarCode.presents_of_collar (F := N.middle.surface) (C := C) ?_ ?_ (fun p => ?_) hsplit
    (fun p t => ?_) (fun p t => ?_) ?_ (fun i j hij => ?_) (fun i j hij => ?_)
    (fun i j => (D.isTransverse j i).mapDiffeomorph φ) hcode (X := D.lowerSystem.map φ)
    (Y := D.upperSystem.map φ) (s := D.lowerIndex) (t := D.upperIndex) (fun i => ?_) (fun i => ?_)
    ?_ ?_
  · exact fun z => (N.middle.isLocalDiffeomorph z).comp (𝓡 3) M.carrier (Φ.isLocalDiffeomorph _)
  · exact Φ.injective.comp N.middle.injective
  · rw [show C = Φ ∘ N.middle.collar from rfl, differential_comp (Φ.mdifferentiable (by simp) _)
      (N.middle.isLocalDiffeomorph.mdifferentiable (by simp) _)]
    exact (N.middle.preservesOrientation (p, 0)).comp (hΦ _)
  · exact (Φ.injective.mem_set_image).trans (N.middle.collar_mem_closure_lowSide_iff p t)
  · exact (Φ.injective.mem_set_image).trans
      ((not_congr (N.middle.isSideCollar.mem_iff p t)).trans not_lt)
  · rw [← image_inter Φ.toHomeomorph.injective, ← Set.sdiff_eq,
      ← N.middle.isOpen_lowSide.frontier_eq, N.middle.closure_lowSide.1, image_image]
    exact (range_eq_iff _ _).2 ⟨fun p => ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩, by
      rintro _ ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      exact ⟨p, rfl⟩⟩
  · show Disjoint ((D.lowerCurve i).mapDiffeomorph φ).range
      ((D.lowerCurve j).mapDiffeomorph φ).range
    rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph]
    exact (disjoint_image_iff φ.injective).2 (D.pairwise_disjoint_lower hij)
  · show Disjoint ((D.upperCurve i).mapDiffeomorph φ).range
      ((D.upperCurve j).mapDiffeomorph φ).range
    rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph]
    exact (disjoint_image_iff φ.injective).2 (D.pairwise_disjoint_upper hij)
  · exact congrArg (·.mapDiffeomorph φ) (D.lowerCurve_lowerIndex i)
  · exact congrArg (·.mapDiffeomorph φ) (D.upperCurve_upperIndex i)
  · exact hdlow
  · exact hdhigh

end Published3.Links.CodeDiagram
