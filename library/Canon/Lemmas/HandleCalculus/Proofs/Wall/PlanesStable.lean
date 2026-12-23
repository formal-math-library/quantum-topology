/-
Simply connected closed four-manifolds are stably sums of planes.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.Invariants
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SpinSum
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.StablyDiffeomorphic
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.Surface.CurveSystem
import Canon.SeibergWitten.Four.Moduli.Proofs.EulerSignature

/-!
# Simply connected manifolds are stably sums of planes

In a sum with a projective plane a turn bounds.  So the stable classification of such manifolds
applies to the sum of a simply connected manifold with two planes and to a sum of planes with the
sphere: as soon as their Euler characteristics and signatures agree, they are stably diffeomorphic.

## Main results

* `HandleCalculus.Wall.isPlanesStable_of_simplyConnected`: stably a sum of planes.
-/

open Set Function Manifold AlgebraicTopology SingularHomology FurtherTheorems FurtherTheorems.StableTheory
open BordismB (IsStabilisation)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {X W V M N : ClosedFour} {p q a b : ℕ}

/-- A turn bounds in a sum with a projective plane. -/
theorem IsPlanesSum.turnBounds [SimplyConnectedSpace W.carrier] (h : IsPlanesSum p (q + 1) W V)
    (x : V.carrier) : TurnBounds univ x := by
  have := h.simplyConnectedSpace
  have : SimplyConnectedSpace ↥(univ : Set V.carrier) :=
    (Homeomorph.Set.univ V.carrier).toHomotopyEquiv.simplyConnectedSpace
  refine turnBounds_of_not_isSpinOn isOpen_univ (fun hV => ?_) (mem_univ x)
  obtain ⟨U, hU, X, hX, hs⟩ := h
  have := simplyConnectedSpace_projectivePlaneModel (-Kirby.ProjectivePlane.orientation)
  have hev := hasEvenForm_of_isSpinOn (hasSphericalClasses_projectivePlaneModel _)
    (isSpinOn_summand (isProjectivePlaneSum_iff.1 hs) hV)
  obtain ⟨Q, φ, hQ, hφ⟩ | ⟨Q, φ, hQ, hφ⟩ := hasDiagForm_plane _ (Or.inr rfl)
  · simpa [hφ] using hev Q hQ (φ.symm (1, 0))
  · simpa [hφ] using hev Q hQ (φ.symm (0, 1))

/-- Closed manifolds have the same image class in a point. -/
theorem sameImageClass_punit (c : C(M.carrier, PUnit)) (d : C(N.carrier, PUnit)) :
    NonspinCover.SameImageClass M N c d := by
  obtain ⟨y, hy⟩ := exists_isFundamentalCycle_of_compactSpace M.orientation (n := 4) (by simp)
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace N.orientation (n := 4) (by simp)
  obtain ⟨w, -, hw⟩ := exists_boundary_eq_of_contractibleSpace (S := {PUnit.unit})
    (sub_mem (singularChainPush_mem_singularChainsIn_of_forall 4 c (fun _ => rfl) y)
      (singularChainPush_mem_singularChainsIn_of_forall 4 d (fun _ => rfl) z))
    (by rw [map_sub, singularChainBoundary_singularChainPush,
      singularChainBoundary_singularChainPush, hy.boundary_eq_zero, hz.boundary_eq_zero, map_zero,
      map_zero, sub_zero])
  exact ⟨y, z, w, hy, hz, hw⟩

/-- The Euler characteristic of a simply connected manifold is counted by its real form. -/
theorem HasRealForm.eulerChar_eq [SimplyConnectedSpace X.carrier] (h : HasRealForm X a b) :
    eulerCharacteristic X.carrier = 2 + a + b := by
  have : SimplyConnectedSpace (overEuclidean X).carrier := ‹SimplyConnectedSpace X.carrier›
  have hχ := BordismB.ClosedOrientedManifold.eulerCharacteristic_four (overEuclidean X)
  have h1 := BordismB.ClosedOrientedManifold.finrank_cohomology_one (overEuclidean X)
  have := subsingleton_singularCohomology_one ℤ (overEuclidean X).carrier ℤ
  rw [Module.finrank_zero_of_subsingleton] at h1
  obtain ⟨e⟩ := h.rank_eq
  have h2 : (bettiNumber 2 (overEuclidean X).carrier).toNat = a + b := by
    rw [toNat_bettiNumber]
    exact e.finrank_eq.trans (by simp)
  rw [← h1, h2] at hχ
  refine Eq.trans (show _ = eulerCharacteristic (overEuclidean X).carrier from rfl) (hχ.trans ?_)
  push_cast
  ring

/-- **A simply connected closed manifold is stably a sum of planes.** -/
theorem isPlanesStable_of_simplyConnected [SimplyConnectedSpace X.carrier] : IsPlanesStable X := by
  have := simplyConnectedSpace_sphereFour
  obtain ⟨r, s, hrs, hP, hP'⟩ := exists_planeSigns
  obtain ⟨a, b, hX⟩ := exists_hasRealForm_of_simplyConnected X
  obtain ⟨V, hV⟩ := exists_planesSum 1 1 X
  obtain ⟨U, hU⟩ := exists_planesSum (a * r + b * s + 1) (a * s + b * r + 1) (BordismB.sphere 3)
  have := hV.simplyConnectedSpace
  have := hU.simplyConnectedSpace
  have hVf := hV.hasRealForm hP hP' hX
  have hUf := hU.hasRealForm hP hP' hasRealForm_sphereFour
  have hab : 0 + (a * r + b * s + 1) * r + (a * s + b * r + 1) * s = a + 1 * r + 1 * s ∧
      0 + (a * r + b * s + 1) * s + (a * s + b * r + 1) * r = b + 1 * s + 1 * r := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1) := by omega
    all_goals omega
  rw [hab.1, hab.2] at hUf
  obtain ⟨n, V₁, U₁, hV₁, hU₁, e⟩ := isStablyDiffeomorphic_of_sameImageClass (M := V) (N := U)
    (hV.turnBounds (Classical.arbitrary _)) (hU.turnBounds (Classical.arbitrary _)) (K := PUnit)
    (c := .const _ PUnit.unit) (d := .const _ PUnit.unit)
    (fun γ _ => Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace γ)
    (fun x y _ => ⟨PathConnectedSpace.somePath x y, SimplyConnectedSpace.paths_homotopic _ _⟩)
    (fun γ _ => Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace γ)
    (fun x y _ => ⟨PathConnectedSpace.somePath x y, SimplyConnectedSpace.paths_homotopic _ _⟩)
    (hVf.eulerChar_eq.trans hUf.eulerChar_eq.symm)
    (fun t => ⟨fun h => h.eq_of_compactSpace hVf.isSignature ▸ hUf.isSignature,
      fun h => h.eq_of_compactSpace hUf.isSignature ▸ hVf.isSignature⟩) (sameImageClass_punit _ _)
  obtain ⟨x, hx⟩ := exists_isInteriorPoint X
  obtain ⟨X₁, hX₁, -⟩ := exists_stabilisation hx n
  exact ⟨n, 1, 1, _, _, X₁, V₁, hX₁, hV.stabilisation hX₁ hV₁,
    (hU.add (StableTheory.planesSum_of_stabilisation (hU.turnBounds (Classical.arbitrary _))
      hU₁)).congr (BordismB.Equiv.refl _) (BordismB.Equiv.symm e)⟩

end HandleCalculus.Wall
