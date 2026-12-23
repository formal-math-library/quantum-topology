/-
The two sums of an odd manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SmallExchange
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SweepTransvection
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.NotTwist

/-!
# Sums of odd manifolds with `S² × S²` and with the planes

Let a simply connected manifold have a class of odd square and let all its classes be spherical.
Sweeping a small circle round such a class brings its tube back twisted: otherwise the
transvection along the exchanged sphere would make the square even.  So the two surgeries on the
circle agree: the sum with `S² × S²` is the one with the two projective planes.

## Main results

* `HandleCalculus.Wall.exists_planesSum_of_odd`: the two sums agree.
-/

open Set Function Filter Topology Metric AlgebraicTopology SingularHomology Manifold
open BordismB (IsSphereProductSum IsInteriorSum)
open Manifold.CircleSurgery (circleVector)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {Z W : ClosedFour}

/-- Thinning commutes with the twist. -/
theorem thinCircle_linearTube_axialTwist (r : ℝ) {X : Type*} (T : CircleModel → X) :
    thinCircle r (linearTube T axialTwist) = linearTube (thinCircle r T) axialTwist :=
  funext fun p => congrArg (fun a => T (a, p.2)) <| by
    simp only [squash, map_smul, norm_axialTwist]

/-- **The two sums of an odd manifold agree**: for a simply connected manifold with a class of odd
square, all of whose classes are spherical, the sum with `S² × S²` is a sum with the planes. -/
theorem exists_planesSum_of_odd [SimplyConnectedSpace Z.carrier] (hodd : ¬ HasEvenForm Z)
    {γ : H₂ S2} (hγ : ∀ x, ∃ n : ℤ, x = n • γ)
    (hsph : ∀ y, ∃ g : C(S2, Z.carrier), push₂ g γ = y) (hW : IsSphereProductSum Z W)
    {B : ClosedFour} {Q Q₂ : SphereModel → B.carrier}
    (hQ : IsTwoTubeModel (fun p => (BordismB.gluckTwist p).1) B.orientation Q Q₂) :
    ∃ W', IsInteriorSum B Z W' ∧ W.Equiv W' := by
  have := simplyConnectedSpace_sphereProductSum hW
  obtain ⟨S, ψ, hψ, hs⟩ := id hW
  simp only [HasEvenForm, not_forall] at hodd
  obtain ⟨QZ, hQZ, y, hy⟩ := hodd
  obtain ⟨P, hP, -⟩ := existsUnique_form S.orientation
  obtain ⟨R, hR, -⟩ := existsUnique_form W.orientation
  obtain ⟨o, i₁, i₂, j₁, j₂, hd, Φ, T, F, h, e, D, u, sw, hΦ, -, -, hD, hDb, hu, -⟩ :=
    exists_planeExchange ψ hψ hs hγ hQZ hP hR
  have hH := e.subsingleton_homologyOne_compl
  obtain ⟨f, hf, -, hoff, hsurj⟩ := e.sphereTube.exists_dualClass hR
  obtain ⟨z, hz⟩ := hsurj hH 1
  -- an odd class off the sphere
  have hfu : (Φ f).1 = 0 := by
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨c, rfl⟩ := hγ a
    rw [map_zsmul, map_zsmul, hu]
    exact zsmul_zero c
  obtain ⟨x', hx'⟩ : Φ.symm (y, 0) ∈ classesOff (sphereCore F) := by
    rw [hoff, hΦ, Φ.apply_symm_apply, hfu]
    simp
  -- the sweep of its image
  obtain ⟨A, hA, hA'⟩ := e.circleTube.exists_collarDiscs hD hDb
  let A₀ : C(R2, Z.carrier) := A.comp ⟨fun v => (0, v), by fun_prop⟩
  have hA₀ : ∀ θ, A₀ (circleVector θ) = T (0, θ) := fun θ => by
    show A (0, circleVector θ) = _
    simp [hA]
  obtain ⟨r₀, -, hr₀, v₀, hv₀, hker⟩ := e.exists_homology
  obtain ⟨g, hg⟩ := hsph (push₂ r₀ x')
  obtain ⟨G, r, hr, hG, hGi, ⟨hGD, hGc⟩, hfix | htw⟩ := e.circleTube.exists_return hA₀ g
  · exfalso
    obtain ⟨k, -, -, hk, -⟩ := e.exists_eichler_of_fixed hH hR hγ hf hz hA hA' hr₀ hv₀ hker
      G hG hGi hr hfix hGD (x' := x') (by rw [hGc, hg])
    rw [hx', hΦ, Φ.apply_symm_apply] at hk
    exact hy ⟨k, by simpa [two_mul] using hk⟩
  · obtain ⟨F', h', e'⟩ := e.exists_of_eq_near G hG (half_pos hr)
      fun p hp => htw p (hp.trans_lt (half_lt_self hr))
    rw [thinCircle_linearTube_axialTwist] at e'
    exact exists_planesSum_of_twist (e.thin (half_pos hr)) e' hW hQ

end HandleCalculus.Wall
