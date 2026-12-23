/-
The isomorphism of a diffeomorphism of the 3-sphere is the map of a lasagna diagram.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.SignatureFunctional
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.Twist.ShellTransport
import Canon.Models.LasagnaBall.Radial

/-!
# Transport is the map of a diagram

By Cerf's theorem every orientation-preserving diffeomorphism `g` of the 3-sphere is the end of an
isotopy from the identity.  So it extends over the unit ball by a diffeomorphism that fixes a
smaller ball, and the image of a radial diagram over the link `K` is a diagram with one ball, from
`K` to its image under `g`, whose map is the isomorphism of `g` in every lasagna algebra.

## Main results

* `Lasagna.isSmoothlyIsotopicRefl_of_preserves`: the isotopy.
* `Lasagna.exists_diagram_eq_transport`: **the diagram.**
* `Lasagna.transport_comm_of_evaluate_comm`: maps between two lasagna algebras that commute with
  the maps of all diagrams with one ball commute with the isomorphisms of all diffeomorphisms.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **An orientation-preserving diffeomorphism of the 3-sphere is isotopic to the identity.** -/
theorem isSmoothlyIsotopicRefl_of_preserves {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g) :
    Manifold.IsSmoothlyIsotopicRefl g := by
  obtain ⟨Φ, hΦ, -, h0, h1, -⟩ := BordismPresentation.Signature.isIsotopicToIdIn_sphere_three g hg
  exact .of_family hΦ h0 fun x => congrFun h1 x

/-- **Transport is the map of a diagram**: for every orientation-preserving diffeomorphism `g` of
the 3-sphere that carries `K` to `K'` there is one diagram with one ball whose map is the
isomorphism of `g`, in every lasagna algebra. -/
theorem exists_diagram_eq_transport {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {K K' : SphereLink} (hK : K.IsMappedTo g K') :
    ∃ D : Diagram (fun _ : Unit => K) K', ∀ {R : Type w} [CommRing R] {N : ℕ}
      (A : Theory.{v} R N) (p : ℤ × ℤ) (x : A.space K p),
      DirectSum.of (fun q => A.space K' q) (D.surface.degree N fun _ => p)
          (A.evaluate D (fun _ => p) fun _ => x) =
        DirectSum.of (fun q => A.space K' q) p (A.transport g hg K K' hK p x) := by
  obtain ⟨ψ, hψ, h0, h1⟩ := (isSmoothlyIsotopicRefl_of_preserves hg).exists_family
  set v : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨Φ, hΦo, hΦ⟩ := exists_radialDiffeomorph v hψ h0
  have hval : ∀ (p : S3) (ρ : ℝ), 0 < ρ →
      Φ (ρ • (p : E4)) = ρ • (ψ (Knot.radialTime ρ) p : E4) := fun p ρ hρ => by
    rw [hΦ, Knot.radialExtension, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hρ.le, Manifold.SphereCone.radial_smul v hρ]
  have hΦ1 : ∀ p : S3, Φ p = g p := fun p => by
    simpa [Knot.radialTime_of_ge (show (1 / 2 : ℝ) ≤ 1 by norm_num), h1] using hval p 1 one_pos
  obtain ⟨E, hE, hb⟩ := Diagram.exists_isRadial K (r := 1 / 4) (by norm_num) (by norm_num)
  have hr := Manifold.Orientation.preserves_diffeomorph_refl (Manifold.sphereOrientation 3)
  obtain ⟨D, -, hcl, hc⟩ := E.exists_carried_of_norm_eq (Φ := Φ)
    (Ξ := Diffeomorph.refl (𝓡 3) S3 ∞) (Ξ' := g) (r := 1 / 4) (by norm_num)
    (fun x => by rw [hΦ]; exact Knot.norm_radialExtension v _ x)
    (fun p => by rw [hval p _ (by norm_num), Knot.radialTime_of_le le_rfl, h0]; rfl) hΦ1 hr
    (SphereLink.isMappedTo_refl K) hK hb
  refine ⟨D, fun A p x => ?_⟩
  have key := A.evaluate_natural' E D Φ (Equiv.refl Unit) (fun _ => Diffeomorph.refl (𝓡 3) S3 ∞) g
    hc hΦo hcl hΦ1 hg hK (fun _ => p) (fun _ => p) (fun _ => x) (fun _ => x) fun _ => by
      rw [A.transport_refl']
  rw [koszulSign_of_subsingleton, Units.val_one, one_smul] at key
  have e := congrArg (DirectSum.map fun q => (A.transport g hg K K' hK q).toLinearMap.toAddMonoidHom)
    (A.evaluate_radial' E hE p x)
  rw [DirectSum.map_of, DirectSum.map_of] at e
  exact key.trans e

/-- **Maps that commute with diagrams commute with transport**: if linear maps `θ` between the
spaces of two lasagna algebras commute with the maps of all diagrams with one ball, they commute
with the isomorphisms of all orientation-preserving diffeomorphisms of the 3-sphere. -/
theorem transport_comm_of_evaluate_comm {R : Type w} [CommRing R] {N : ℕ}
    {A B : Theory.{v} R N} (θ : ∀ (K : SphereLink) (p : ℤ × ℤ), A.space K p →ₗ[R] B.space K p)
    (hθ : ∀ (K T : SphereLink) (D : Diagram (fun _ : Unit => K) T) (p : ℤ × ℤ) (x : A.space K p),
      θ T _ (A.evaluate D (fun _ => p) fun _ => x) =
        B.evaluate D (fun _ => p) fun _ => θ K p x)
    {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {K K' : SphereLink} (hK : K.IsMappedTo g K') (p : ℤ × ℤ) (x : A.space K p) :
    θ K' p (A.transport g hg K K' hK p x) = B.transport g hg K K' hK p (θ K p x) := by
  obtain ⟨D, hD⟩ := exists_diagram_eq_transport.{v, w} hg hK
  have e := congrArg (DirectSum.map fun q => (θ K' q).toAddMonoidHom) (hD A p x)
  rw [DirectSum.map_of, DirectSum.map_of] at e
  have e' := hD B p (θ K p x)
  rw [← hθ] at e'
  exact DirectSum.of_injective (β := fun q => B.space K' q) p (e.symm.trans e')

end Lasagna

end
