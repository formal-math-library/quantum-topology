/-
Diffeomorphisms of punctured surfaces acting on skeins of arcs and links.
-/
import Canon.Lemmas.Skein.RogerYang.Transfer.Diffeo
import Canon.Published2.RogerYang.Map

/-!
# Diffeomorphisms and the skein module of arcs and links

The proofs on the skein module of arcs and links move links, isotopy classes and skeins by a
diffeomorphism of surfaces.  These are the official maps induced by embeddings, which include
diffeomorphisms.

## Main results

* `Published2.Links.RogerYang.mapLink_diffeomorph`: generalized framed links.
* `Published2.Links.RogerYang.mapClass_diffeomorph`: isotopy classes.
* `Published2.Links.RogerYang.mapSkein_diffeomorph`: skein modules.
-/

open scoped Manifold ContDiff

namespace Published2.Links.RogerYang

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {S' : Type*} [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S'] {V : Set S'}
  (e : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S')

/-- **Links.**  The proofs and the official maps take a generalized framed link to the same
image. -/
theorem mapLink_diffeomorph :
    (Published2.RogerYang.mapLink e.isLocalDiffeomorph e.injective :
      Skein.RogerYang.Link (e ⁻¹' V) → Skein.RogerYang.Link V) =
      Skein.RogerYang.Link.mapDiffeo e :=
  rfl

/-- **Isotopy classes.**  The proofs and the official maps agree on isotopy classes. -/
theorem mapClass_diffeomorph :
    (Published2.RogerYang.mapClass e.isLocalDiffeomorph e.injective :
      Skein.RogerYang.LinkClass (e ⁻¹' V) → Skein.RogerYang.LinkClass V) =
      Skein.RogerYang.LinkClass.mapDiffeo e :=
  rfl

/-- **Skein modules.**  The proofs give `S` the orientation pulled back along the diffeomorphism,
which is then a diffeomorphism of oriented surfaces.  Their linear map of skein modules is the
official one. -/
theorem mapSkein_diffeomorph (o : Manifold.Orientation (𝓡 2) S') (R : Type*) [CommRing R] (s : Rˣ)
    (u : V → Rˣ) :
    Published2.RogerYang.mapSkein (o := Skein.RogerYang.pullOrientation e o)
        e.isLocalDiffeomorph e.injective (Manifold.Orientation.preserves_comap o _ _ _) R s u =
      Skein.RogerYang.skeinMapDiffeo e o R s u :=
  rfl

end Published2.Links.RogerYang
