/-
Seifert surfaces and their Seifert matrices under a smooth family of maps of Euclidean 3-space.
-/
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Knot.SeifertMatrix

/-!
# Seifert surfaces under an ambient isotopy

The image of a Seifert surface of a link under an orientation-preserving diffeomorphism `Φ` of
`ℝ³`, with the transported unit normal field, is a Seifert surface of the image link
(`Knot.IsSeifertMatrix.IsOrientedSurface.mapDiffeo`).  If `Φ` is the end of a smooth family of
injective maps starting at the identity, closed curves of the surface keep their linking numbers
with their push-offs (`Knot.IsSeifertMatrix.OfCurves.image_of_family`), so a matrix of the
Seifert form of the surface is a matrix of the Seifert form of the image (`Knot.IsSeifertMatrix.OnSurface.image_of_family`).  These are
the two halves of `Knot.exists_seifertSurface_of_isotopic` with the image surface and its normal
field named.
-/

open scoped Manifold ContDiff Topology

namespace Knot

namespace IsSeifertMatrix

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The image of a Seifert surface `F` of a link `L`, with positive unit normal field `ν`, under
a diffeomorphism `Φ` of `ℝ³` with positive Jacobian determinant is a Seifert surface of the
image link, with the transported unit normal field as positive normal. -/
theorem IsOrientedSurface.mapDiffeo (hF : IsOrientedSurface L F ν)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hdet : ∀ x, 0 < (fderiv ℝ Φ x).det) :
    IsOrientedSurface (L.mapDiffeo Φ) (Φ '' F) (transportUnitNormal Φ ν) := by
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, h1, ho⟩ := hF
  have hcar : (L.mapDiffeo Φ).carrier = Φ '' L.carrier := Link.carrier_mapDiffeo L Φ
  obtain ⟨e, -⟩ : ∃ e : F ≃ₜ Φ '' F, ∀ x : F, (e x : EuclideanSpace ℝ (Fin 3)) = Φ x :=
    ⟨Φ.toHomeomorph.image F, fun x => rfl⟩
  refine ⟨⟨g, hg.of_homeomorph e⟩, ?_, ?_, contDiff_transportUnitNormal Φ hν, ?_,
    transportUnitNormal_velocity Φ hdet hedge h1 ho⟩
  · rintro q ⟨⟨p, hp, rfl⟩, hq⟩
    refine (hint p ⟨hp, fun hpL => hq ?_⟩).image Φ le_rfl
    rw [hcar]
    exact Set.mem_image_of_mem _ hpL
  · intro q hq
    rw [hcar] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    exact (hedge p hp).image Φ le_rfl
  · rintro q ⟨p, hp, rfl⟩
    refine norm_transportUnitNormal Φ ?_
    rw [Φ.symm_apply_apply]
    exact h1 p hp

/-- Let `F` be a Seifert surface of a link with positive unit normal field `ν`, and let `Φ` be a
diffeomorphism of `ℝ³` with positive Jacobian determinant that is the end `ψ 1` of a smooth
family `ψ u` of injective maps of `ℝ³` starting at the identity.  The linking numbers of closed
curves of `F` with their push-offs along `ν` are those of the image curves with their push-offs
along the transported unit normal field. -/
theorem OfCurves.image_of_family {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2)
    (hψ0 : ∀ x, ψ 0 x = x) (hψinj : ∀ u, Function.Injective (ψ u))
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hΦ : ∀ x, ψ 1 x = Φ x) (hdet : ∀ x, 0 < (fderiv ℝ Φ x).det)
    (hF : IsOrientedSurface L F ν) {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    {a : Fin r → C(Circle, F)}
    (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hlk : OfCurves ν (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S) :
    OfCurves (transportUnitNormal Φ ν)
      (fun i t => Φ (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S := by
  have hψ1 : ψ 1 = Φ := funext hΦ
  obtain ⟨-, hint', hedge', hν', h1', ho'⟩ := hF.mapDiffeo Φ hdet
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, h1, ho⟩ := hF
  have hcomp : IsCompact F := isCompact_iff_compactSpace.2 hg.compactSpace
  have hunit : ∀ p ∈ F, ‖ν (Φ.symm (Φ p))‖ = 1 := fun p hp => by
    rw [Φ.symm_apply_apply]
    exact h1 p hp
  -- the transported normal is on the side of the image of the normal
  have hpos : ∀ p ∈ F, 0 < inner ℝ (transportUnitNormal Φ ν (ψ 1 p))
      (fderiv ℝ (ψ 1) p (ν p)) := by
    intro p hp
    rw [hψ1, transportUnitNormal_eq Φ (hunit p hp), inner_smul_left, inner_transportNormal,
      fderiv_diffeo_symm_comp, Φ.symm_apply_apply, real_inner_self_eq_norm_sq, h1 p hp]
    simpa using norm_pos_iff.2 (transportNormal_ne_zero Φ (hunit p hp))
  have hK : ∀ i j, ∀ᶠ ε' in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      linkingIntegral (fun s => ψ 1 (a i (Circle.exp s)))
        (fun t => ψ 1 (a j (Circle.exp t)) +
          ε' • transportUnitNormal Φ ν (ψ 1 (a j (Circle.exp t)))) =
        linkingIntegral (fun s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
          (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
            ε • ν (a j (Circle.exp t))) := fun i j =>
    eventually_linkingIntegral_image_eq hψ hψ0 hψinj hcomp hint hedge (by rw [hψ1]) hint' hedge'
      hν hν' h1 (fun γ w hγ hd => (ho γ w hγ hd).1) h1'
      (fun γ w hγ hd => (ho' γ w hγ hd).1) hpos (ha i) (ha j)
      (fun t => by simp only [Circle.periodic_exp t])
      (fun t => by simp only [Circle.periodic_exp t])
      (fun t => (a i (Circle.exp t)).2) (fun t => (a j (Circle.exp t)).2)
  have hall : ∀ᶠ ε' in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      linkingIntegral (fun s => ψ 1 (a i (Circle.exp s)))
        (fun t => ψ 1 (a j (Circle.exp t)) +
          ε' • transportUnitNormal Φ ν (ψ 1 (a j (Circle.exp t)))) =
        linkingIntegral (fun s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
          (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
            ε • ν (a j (Circle.exp t))) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hK i j
  filter_upwards [hall] with ε' hε' i j
  obtain ⟨ε, hε, hSε⟩ := ((hε' i j).and hlk).exists
  rw [hSε i j]
  unfold curveLinkingNumber pushOff
  rw [← hψ1, ← hε]

/-- Let `F` be a Seifert surface of a link with positive unit normal field `ν`, and let `Φ` be a
diffeomorphism of `ℝ³` with positive Jacobian determinant that is the end `ψ 1` of a smooth
family `ψ u` of injective maps of `ℝ³` starting at the identity.  A matrix of the Seifert form
of `F` pushed off along `ν` is a matrix of the Seifert form of the image `Φ '' F` pushed off
along the transported unit normal field: the images of the curves of a basis of the first
homology form a basis with the same linking numbers. -/
theorem OnSurface.image_of_family {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2)
    (hψ0 : ∀ x, ψ 0 x = x) (hψinj : ∀ u, Function.Injective (ψ u))
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hΦ : ∀ x, ψ 1 x = Φ x) (hdet : ∀ x, 0 < (fderiv ℝ Φ x).det)
    (hF : IsOrientedSurface L F ν) {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : OnSurface F ν S) : OnSurface (Φ '' F) (transportUnitNormal Φ ν) S := by
  obtain ⟨x₀, a, b, ha, hb, hlk⟩ := hS
  obtain ⟨e, he⟩ : ∃ e : F ≃ₜ Φ '' F, ∀ x : F, (e x : EuclideanSpace ℝ (Fin 3)) = Φ x :=
    ⟨Φ.toHomeomorph.image F, fun x => rfl⟩
  obtain ⟨b', hb'⟩ := FundamentalGroup.exists_basis_of_homeomorph e b a hb
  have hea : ∀ i (t : ℝ), (((e : C(F, Φ '' F)).comp (a i)) (Circle.exp t) :
      EuclideanSpace ℝ (Fin 3)) = Φ (a i (Circle.exp t)) := fun i t => he _
  refine ⟨e x₀, fun i => (e : C(F, Φ '' F)).comp (a i), b', fun i => ?_, hb', ?_⟩
  · simp only [hea]
    exact (contDiff_diffeo Φ).comp (ha i)
  · simp only [hea]
    exact hlk.image_of_family hψ hψ0 hψinj Φ hΦ hdet hF ha

/-- The image of a Seifert surface under the end of a smooth family of diffeomorphisms of `ℝ³`
starting at the identity is a Seifert surface of the image link. -/
theorem IsOrientedSurface.image_of_diffeomorph_family (hF : IsOrientedSurface L F ν)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2)
    (hψ0 : ψ 0 = Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞) :
    IsOrientedSurface (L.mapDiffeo (ψ 1)) (ψ 1 '' F) (transportUnitNormal (ψ 1) ν) :=
  hF.mapDiffeo (ψ 1) fun x => SmoothPerturbation.det_fderiv_pos_of_family hψ hψ0 1 x

/-- A matrix of the Seifert form of a Seifert surface is a matrix of the Seifert form of its
image under the end of a smooth family of diffeomorphisms of `ℝ³` starting at the identity. -/
theorem OnSurface.image_of_diffeomorph_family (hF : IsOrientedSurface L F ν)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2)
    (hψ0 : ψ 0 = Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞)
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (hS : OnSurface F ν S) :
    OnSurface (ψ 1 '' F) (transportUnitNormal (ψ 1) ν) S :=
  hS.image_of_family (ψ := fun u x => ψ u x) hψ (fun x => by rw [hψ0]; rfl)
    (fun u => (ψ u).injective) (ψ 1) (fun _ => rfl)
    (fun x => SmoothPerturbation.det_fderiv_pos_of_family hψ hψ0 1 x) hF

end IsSeifertMatrix

end Knot
