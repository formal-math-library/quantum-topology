/-
Lasagna algebras for links in `S³` extend to links in all 3-spheres.
-/
import Canon.Lemmas.Lasagna.EverySphere.Algebra
import Canon.Lemmas.Lasagna.EverySphere.Proofs.Gluing
import Canon.Lemmas.Lasagna.EverySphere.Proofs.Isotopy
import Canon.Lemmas.Lasagna.EverySphere.Proofs.Radial

/-!
# Extension of lasagna algebras to all 3-spheres

Every lasagna algebra for links in `S³` is the part in `S³` and in the unit ball of a lasagna
algebra for links in all oriented 3-spheres and diagrams in all 4-balls, and this is unique up to a
unique isomorphism.

## Main results

* `Lasagna.Theory.extension`: the extension of a lasagna algebra for links in `S³`.
* `Lasagna.SphereAlgebra.Extension.existsUnique_isIsomorphism`: uniqueness.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function FurtherTheorems.LinksInSpheres

noncomputable section

namespace Lasagna

universe v v₁ v₂ w

variable {R : Type w} [CommRing R] {N : ℕ}

namespace Theory

variable (A : Theory.{v} R N)

/-- The lasagna algebra for links in all 3-spheres that one for links in `S³` gives. -/
def toSphereAlgebra : SphereAlgebra.{v} R N where
  space X p := A.space (standardLink X) p
  transport g hg hX p := A.sphereTransport g hg hX p
  transport_refl' _ _ p x := A.sphereTransport_refl p x
  transport_trans' _ _ _ _ _ _ _ _ p x := A.sphereTransport_trans p x
  evaluate D d := A.value D d
  evaluate_isotopic' _ _ h d v := A.of_value_eq_of_isIsotopicRel h d v
  evaluate_natural' := A.of_value_eq_of_isCarriedTo
  evaluate_radial' _ h p x := A.of_value_radial h p x
  evaluate_comp' _ _ _ h d₁ d₂ v₁ v₂ := A.of_value_gluing h d₁ d₂ v₁ v₂

/-- **Extension.**  It extends the given algebra. -/
def extension : A.toSphereAlgebra.Extension A where
  equiv g hg hK p := A.coordinate g hg hK p
  equiv_transport' h hf hX _ _ hg' hY _ _ p x :=
    (A.coordinate_sphereTransport (hf := hf) (hX := hX) (hg := hf.diffeomorph_trans hg')
      (hK := hX.diffeomorph_trans hY) (fun _ => rfl) p x).trans (A.transport_coordinate h p x).symm
  equiv_evaluate' _ _ _ _ _ _ _ h d v := A.of_coordinate_value h d v

end Theory

namespace SphereAlgebra.Extension

variable {A : Theory.{v} R N} {𝓛 : SphereAlgebra.{v₁} R N} {𝓛' : SphereAlgebra.{v₂} R N}

/-- The isomorphisms of two diffeomorphisms with `S³` correspond to each other. -/
theorem equiv_eq_transport (E : 𝓛.Extension A) {X : LinkInSphere} {K M : SphereLink}
    {g g' : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {hg hK hg' hM}
    (p : ℤ × ℤ) (x : 𝓛.space X p) :
    E.equiv (K := M) g' hg' hM p x = A.transport (g.symm.trans g')
      (hg.diffeomorph_symm.diffeomorph_trans hg') K M (hK.symm.diffeomorph_trans hM) p
        (E.equiv g hg hK p x) := by
  have h := E.equiv_transport' (f := Diffeomorph.refl (𝓡 3) X.sphere.carrier ∞) (g := g) (g' := g')
    (h := g.symm.trans g') (fun x => by simp)
    (Manifold.Orientation.preserves_diffeomorph_refl _) X.link.isMappedTo_refl hg hK hg' hM
    (hg.diffeomorph_symm.diffeomorph_trans hg') (hK.symm.diffeomorph_trans hM) p x
  rwa [𝓛.transport_refl'] at h

/-- **Uniqueness.**  Two extensions of a lasagna algebra for links in `S³` are isomorphic by exactly
one isomorphism over this algebra. -/
theorem existsUnique_isIsomorphism (E : 𝓛.Extension A) (E' : 𝓛'.Extension A) :
    ∃! φ : ∀ X p, 𝓛.space X p ≃ₗ[R] 𝓛'.space X p, 𝓛.IsIsomorphism 𝓛' φ ∧
      ∀ {X : LinkInSphere} {K : SphereLink}
        (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) hg
        (hK : X.link.IsMappedTo g K) p (x : 𝓛.space X p),
        E'.equiv g hg hK p (φ X p x) = E.equiv g hg hK p x := by
  set φ : ∀ X p, 𝓛.space X p ≃ₗ[R] 𝓛'.space X p := fun X p =>
    (E.equiv (toStandard X) (preserves_toStandard X) (isMappedTo_toStandard X) p).trans
      (E'.equiv (toStandard X) (preserves_toStandard X) (isMappedTo_toStandard X) p).symm with hφ
  have hE : ∀ {X : LinkInSphere} {K : SphereLink}
      (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) hg hK p
      (x : 𝓛.space X p), E'.equiv (K := K) g hg hK p (φ X p x) = E.equiv g hg hK p x :=
    fun {X K} g hg hK p x => by
      rw [E'.equiv_eq_transport (hg := preserves_toStandard X) (hK := isMappedTo_toStandard X),
        E.equiv_eq_transport (hg := preserves_toStandard X) (hK := isMappedTo_toStandard X), hφ]
      simp
  refine ⟨φ, ⟨⟨fun {X Y} f hf hX p x => ?_, fun {ι _ _ B X Y} D d v => ?_⟩, hE⟩, fun ψ hψ => ?_⟩
  · have hh := (preserves_toStandard X).diffeomorph_symm.diffeomorph_trans
      (hf.diffeomorph_trans (preserves_toStandard Y))
    have hM := (isMappedTo_toStandard X).symm.diffeomorph_trans
      (hX.diffeomorph_trans (isMappedTo_toStandard Y))
    have hg : ∀ x, ((toStandard X).symm.trans (f.trans (toStandard Y))) (toStandard X x) =
        toStandard Y (f x) := fun x => by simp
    refine (E'.equiv (toStandard Y) (preserves_toStandard Y)
      (isMappedTo_toStandard Y) p).injective ?_
    rw [hE, E.equiv_transport' hg hf hX (preserves_toStandard X) (isMappedTo_toStandard X)
      (preserves_toStandard Y) (isMappedTo_toStandard Y) hh hM,
      E'.equiv_transport' hg hf hX (preserves_toStandard X) (isMappedTo_toStandard X)
      (preserves_toStandard Y) (isMappedTo_toStandard Y) hh hM, hE]
  · obtain ⟨j, hj⟩ := B.exists_isUnitBall'
    obtain ⟨b, hb⟩ := D.exists_ball
    obtain ⟨k, k₀, L, T, D₀, hD, -⟩ := D.exists_isReading hj hb
    refine (E'.equiv k₀ hD.outer.1 hD.outer.2.1 _).injective
      (DirectSum.of_injective (β := fun p => A.space T p) _ ?_)
    rw [hE, E.equiv_evaluate' D D₀ hD, E'.equiv_evaluate' D D₀ hD]
    simp only [hE]
  · funext X p
    refine LinearEquiv.ext fun x => (E'.equiv (toStandard X) (preserves_toStandard X)
      (isMappedTo_toStandard X) p).injective ?_
    rw [hψ.2, hE]

end SphereAlgebra.Extension

end Lasagna

end
