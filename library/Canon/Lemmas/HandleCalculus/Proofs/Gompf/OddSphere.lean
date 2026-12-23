/-
Spheres of odd square in closed four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SumCollapse
import Canon.Lemmas.Manifold.HomeomorphLocalCycle
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.BoundingTurn

/-!
# Spheres of odd square

A sphere mapped to a closed oriented four-manifold has odd square if the intersection form is odd
on some class it carries.  This is invariant under oriented homeomorphisms and passes from a
summand of nondegenerate form to a sum and back from a sum with `S² × S²`.  If a turn bounds in a
connected manifold, the sum with `S² × S²` is one with two projective planes, so there is such a
sphere.

## Main definitions

* `HandleCalculus.Wall.HasOddSphere`: some sphere has odd square.

## Main results

* `HandleCalculus.Wall.HasOddSphere.of_homeomorph`: invariance.
* `HandleCalculus.Wall.hasOddSphere_of_turnBounds`: where a turn bounds, there is such a sphere.
-/

open Set Function Metric AlgebraicTopology SingularHomology Manifold
open BordismB (IsInteriorSum IsSphereProductSum)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {S W W' Z : ClosedFour}

/-- The intersection form is odd on some class carried by a sphere. -/
def HasOddSphere (W : ClosedFour) : Prop :=
  ∃ (Q : LinearMap.BilinForm ℤ (H₂ W.carrier)) (γ : H₂ S2) (g : C(S2, W.carrier)),
    IsHomologyIntersectionForm W.orientation Q ∧ Odd (Q (push₂ g γ) (push₂ g γ))

/-- **Oriented homeomorphisms** carry spheres of odd square to such spheres. -/
theorem HasOddSphere.of_homeomorph (h : HasOddSphere W) (φ : W.carrier ≃ₜ W'.carrier)
    (hφ : W.orientation.HomeomorphPreserves W'.orientation φ) : HasOddSphere W' := by
  obtain ⟨Q, γ, g, hQ, hg⟩ := h
  obtain ⟨Q', hQ', -⟩ := existsUnique_form W'.orientation
  refine ⟨Q', γ, (φ : C(W.carrier, W'.carrier)).comp g, hQ', ?_⟩
  rw [← push₂_comp]
  have key := hQ.apply_map hQ' (φ : C(W.carrier, W'.carrier)) (φ.symm : C(W'.carrier, W.carrier))
    (ContinuousMap.ext fun z => φ.symm_apply_apply z)
    (fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim)
    (fun μ hμ => hμ.push_homeomorphPreserves φ hφ (by simp) fun _ =>
      iff_of_true BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint)
    (push₂ g γ) (push₂ g γ)
  exact key.symm ▸ hg

/-- **Spheres of a summand**: a sphere of odd square in a simply connected summand gives one in the
sum. -/
theorem HasOddSphere.of_summand [SimplyConnectedSpace S.carrier] (h : HasOddSphere S)
    (hs : IsInteriorSum S Z W) : HasOddSphere W := by
  obtain ⟨P, γ, g, hP, hg⟩ := h
  obtain ⟨Q, hQ, -⟩ := existsUnique_form Z.orientation
  obtain ⟨R, hR, -⟩ := existsUnique_form W.orientation
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
  have hn := isNeck_of_sumData hd
  obtain ⟨c₁, c₂, -, hc₁, hc₂, -, -, hform⟩ :=
    exists_sumCollapses_form hd hQ hP hR (form_injective hP)
  obtain ⟨g', hg'⟩ := exists_sphereMap_avoiding g hn.right (i₂ 0)
  have h₁ := hc₁ 0 (push₂ g' γ)
  have h₂ := hc₂ 0 (push₂ g' γ)
  simp only [map_zero, zero_add] at h₁ h₂
  refine ⟨R, γ, hn.symm.glueLeft.comp g', hR, ?_⟩
  rw [← push₂_comp, hform, h₁, h₂, push₂_comp, hg', map_zero, zero_add]
  exact hg

/-- The form of `S² × S²` is even and nondegenerate. -/
theorem even_form_sphereProduct {P : LinearMap.BilinForm ℤ (H₂ S.carrier)}
    (hP : IsHomologyIntersectionForm S.orientation P)
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2)
    (hψ : S.orientation.Preserves ((sphereOrientation 2).prod (sphereOrientation 2)) ψ) :
    Injective P ∧ ∀ x, Even (P x x) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (S2 × S2) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace S.carrier := ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨form_injective hP, fun x => ?_⟩
  obtain ⟨P', e, f, hP', hee, hff, hef, hspan⟩ := exists_hyperbolicBasis ψ hψ
  obtain rfl : P' = P := (existsUnique_form S.orientation).unique hP' hP
  obtain ⟨m, n, rfl⟩ := hspan x
  have hfe : P' f e = 1 := by rw [form_symm hP, hef]
  exact ⟨m * n, by simp [hee, hff, hef, hfe]; ring⟩

/-- A sum with `S² × S²` has spheres of odd square only if the manifold has. -/
theorem HasOddSphere.of_sphereProductSum (h : HasOddSphere W) (hs : IsSphereProductSum Z W) :
    HasOddSphere Z := by
  obtain ⟨S, ψ, hψ, hs⟩ := hs
  obtain ⟨R, γ, g, hR, hg⟩ := h
  obtain ⟨Q, hQ, -⟩ := existsUnique_form Z.orientation
  obtain ⟨P, hP, -⟩ := existsUnique_form S.orientation
  obtain ⟨hPi, hev⟩ := even_form_sphereProduct hP ψ hψ
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
  obtain ⟨c₁, c₂, -, -, -, -, -, hform⟩ := exists_sumCollapses_form hd hQ hP hR hPi
  refine ⟨Q, γ, c₁.comp g, hQ, ?_⟩
  rw [← push₂_comp]
  rw [hform] at hg
  exact (Int.odd_add.1 hg).2 (hev _)

/-- **Turns give spheres**: a connected manifold in which a turn bounds has a sphere of odd
square. -/
theorem hasOddSphere_of_turnBounds [ConnectedSpace Z.carrier] {x : Z.carrier}
    (h : TurnBounds univ x) : HasOddSphere Z := by
  obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum Z (isInteriorPoint x)
  refine HasOddSphere.of_sphereProductSum ?_ hW
  obtain ⟨U, -, X, -, hs⟩ := FurtherTheorems.StableTheory.planesSum_of_turnBounds h hW
  have := simplyConnectedSpace_projectivePlaneModel (-Kirby.ProjectivePlane.orientation)
  refine HasOddSphere.of_summand ?_ (isProjectivePlaneSum_iff.1 hs)
  obtain ⟨γ, hγ⟩ := exists_sphereGenerator
  have hsph := hasSphericalClasses_projectivePlaneModel (-Kirby.ProjectivePlane.orientation) γ hγ
  rcases hasDiagForm_plane _ (.inr rfl) with ⟨P, φ, hP, hφ⟩ | ⟨P, φ, hP, hφ⟩
  · obtain ⟨g, hg⟩ := hsph (φ.symm (1, 0))
    exact ⟨P, γ, g, hP, by simp [hg, hφ]⟩
  · obtain ⟨g, hg⟩ := hsph (φ.symm (0, 1))
    exact ⟨P, γ, g, hP, by simp [hg, hφ]⟩

end HandleCalculus.Wall

end
