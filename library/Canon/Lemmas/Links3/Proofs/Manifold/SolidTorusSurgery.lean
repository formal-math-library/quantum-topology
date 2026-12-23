import Canon.Bridge.Proofs.Surgery.OrientedDehnSurgery
import Canon.Lemmas.Links2.Proofs.Manifold3.DehnSurgeryAlong
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Other.Proofs.Lemmas.Knot.SmoothRationalSurgery

/-!
# Surgery along a solid torus: smooth open gluings and closed solid tori

Some proofs exhibit a smooth manifold as the result of surgery on a knot in the three-sphere by an
open gluing of the complement of the knot and a new open solid torus. The official surgery along an
embedded solid torus removes the open solid torus and glues a closed one back, and it is a relation
between topological spaces. A smooth gluing is a surgery in the official sense, with the same
coefficients, along the unit solid torus of its tube; the official surgeries along that torus are
the spaces homeomorphic to the smooth one.

## Main results

* `Published3.Links.isDehnSurgeryAlong_of_isRationalSurgeryGluing`
* `Published3.Links.isDehnSurgeryAlong_iff_nonempty_homeomorph`
* `Published3.Links.isDehnSurgeryAlong_iff_exists_isRationalSurgeryGluing`
-/

noncomputable section

open Set
open Canon (SolidTorus)

namespace Published3.Links

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X} {W : Type*} [TopologicalSpace W]
  {p q : ℤ}

/-- Surgery along a solid torus with given coefficients is unique up to homeomorphism. -/
theorem isDehnSurgeryAlong_iff_nonempty_homeomorph {N : Type*} [TopologicalSpace N]
    (h : Manifold3.IsDehnSurgeryAlong τ p q N) :
    Manifold3.IsDehnSurgeryAlong τ p q W ↔ Nonempty (W ≃ₜ N) := by
  obtain ⟨h₁, h₂, h₃, c, hc, hN⟩ := h
  constructor
  · rintro ⟨-, -, -, c', hc', hW⟩
    obtain rfl : c' = c := funext fun u => Subtype.ext ((hc' u).trans (hc u).symm)
    exact hW.nonempty_homeomorph hN
  · rintro ⟨e⟩
    exact ⟨h₁, h₂, h₃, c, hc, hN.of_homeomorph_right e.symm⟩

section Sphere

open scoped Manifold ContDiff

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Canon.ManifoldOrientation (𝓡 3) N} {K : Set Canon.SphereThree}
  {τ : Circle × ℂ → Canon.SphereThree} {σ : Circle × ℂ → N} {ψ : Canon.SphereThree → N}

/-- **Smooth surgery.** A smooth open gluing with coefficient `p / q` is surgery in the official
sense, with the same coefficients, along the closed unit solid torus of its tube. -/
theorem isDehnSurgeryAlong_of_isRationalSurgeryGluing [T2Space N]
    (h : Canon.IsRationalSurgeryGluing o K p q τ σ ψ) :
    Manifold3.IsDehnSurgeryAlong (fun x : SolidTorus => τ (x.1, x.2)) p q N := by
  have hpq := h.isCoprime
  obtain ⟨e, f, hef, hglue⟩ := h.gluing
  have hτ : Canon.IsOrientedTube (Canon.ManifoldOrientation.sphere 3) K τ :=
    h.tube.elim fun hτ _ => hτ
  have : CompactSpace Canon.SphereThree :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  refine (Published2.Links.DehnSurgery.isDehnSurgery_ofCoprime_iff
    .of_chartedSpace_euclideanSpace ⟨τ, hτ.isOpenEmbedding, fun _ => rfl⟩ hpq).1 ?_
  refine Canon.isDehnSurgery_of_openGluing hτ.isOpenEmbedding hτ.range_core
    h.newTube_isOpenEmbedding h.contMDiffOn.continuousOn h.injOn h.image_compl
    (Canon.linearGluing p q e (-f) (by linear_combination hef)) (fun t r hr => ?_)
    (Canon.isRepresentedBy_linearGluing _ hpq)
  rw [hglue t.1 t.2 r hr]
  simp [Canon.linearGluing]

/-- The spaces that arise by official surgery along the unit solid torus of a zero-framed tube of a
knot in the three-sphere are the spaces homeomorphic to a manifold that a smooth open gluing along
this tube exhibits as the surgery with the same coefficients. -/
theorem isDehnSurgeryAlong_iff_exists_isRationalSurgeryGluing
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (h0 : T.IsZeroFramed) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    Manifold3.IsDehnSurgeryAlong (fun x : SolidTorus => T.circleTube 0 (x.1, x.2)) p q W ↔
      ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
        (_ : IsManifold (𝓡 3) ∞ N) (o : Canon.ManifoldOrientation (𝓡 3) N) (σ : Circle × ℂ → N)
        (ψ : Canon.SphereThree → N), T2Space N ∧
        Canon.IsRationalSurgeryGluing o K.carrier p q (T.circleTube 0) σ ψ ∧ Nonempty (W ≃ₜ N) := by
  constructor
  · intro h
    obtain ⟨N, _, _, _, oN, hN⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T hT
      (p := ![p]) (q := ![q]) fun i => by simpa using h.2.2.1
    obtain ⟨σ, ψ, h1, h2, h3, h4, h5, h6, h7⟩ := hN.exists_openGluing
    have hK : range (K 0) = K.carrier := Set.ext fun x => by
      simp [Knot.Link.carrier, Fin.exists_fin_one]
    have hg : Canon.IsRationalSurgeryGluing oN.toOther K.carrier p q (T.circleTube 0) σ ψ := by
      rw [← hK]
      refine ⟨?_, h1, h2, h3, h4, h5, fun x hx => ?_, h7⟩
      · rw [← Manifold.toOther_sphereOrientation]
        exact T.isSeifertFramedTube_circleTube hT h0 0
      · rw [← Manifold.toOther_sphereOrientation]
        exact h6 x hx
    have : T2Space N := hN.1
    exact ⟨N, _, _, _, oN.toOther, σ, ψ, this, hg, (isDehnSurgeryAlong_iff_nonempty_homeomorph
      (isDehnSurgeryAlong_of_isRationalSurgeryGluing hg)).1 h⟩
  · rintro ⟨N, _, _, _, o, σ, ψ, _, hg, he⟩
    exact (isDehnSurgeryAlong_iff_nonempty_homeomorph
      (isDehnSurgeryAlong_of_isRationalSurgeryGluing hg)).2 he

end Sphere

end Published3.Links
