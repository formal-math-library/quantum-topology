import Canon.Lemmas.Homfly.FramedSkein.Sphere
import Canon.Lemmas.FurtherTheorems.MortonSamuelson.IteratedCable

/-!
# Evaluation at the unknot and coloured HOMFLYPT invariants in the 3-sphere

The library evaluates framed links in the skein of `ℝ³`. The inverse stereographic projection takes
them to the 3-sphere, whose skein gives the same values.

## Main results

* `Homfly.FramedAnnulus.isUnknotEvaluation_iff_sphere`: the evaluation at the 0-framed unknot.
* `FurtherTheorems.MortonSamuelson.isHomflyptInvariant_iff_sphere`: the coloured HOMFLYPT invariants
  of the iterated cables of the unknot.
-/

open Set Function Metric
open scoped Manifold ContDiff
open Skein Homfly Homfly.FramedAnnulus

noncomputable section

variable {K : Type*} [Field K] {v s : Kˣ}
  {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {ε : ℝ}

namespace Homfly.FramedAnnulus

/-- An embedding of the solid torus in `ℝ³`, followed by the inverse stereographic projection,
induces the composite of the maps of skeins. -/
theorem map_signedStereoInv_map (hε : ε * ε = 1)
    (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε)) {a z δ : K}
    {j : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : (thickenedOrientation annulusOrientation).Preserves (Manifold.Orientation.euclidean 3) j)
    (ho' : (thickenedOrientation annulusOrientation).Preserves o (signedStereoInv ε ∘ j))
    (x : FramedSkein (thickenedOrientation annulusOrientation) a z δ) :
    FramedSkein.map a z δ ((contMDiff_signedStereoInv ε).comp hj)
        ((signedStereoInv_injective hε).comp hinj) ho' x =
      FramedSkein.map a z δ (contMDiff_signedStereoInv ε) (signedStereoInv_injective hε) hεo
        (FramedSkein.map a z δ hj hinj ho x) :=
  LinearMap.congr_fun (g := (FramedSkein.map a z δ (contMDiff_signedStereoInv ε)
    (signedStereoInv_injective hε) hεo).comp (FramedSkein.map a z δ hj hinj ho))
    (FramedSkein.hom_ext fun n b hb => by
      rw [LinearMap.comp_apply, FramedSkein.map_mk, FramedSkein.map_mk, FramedSkein.map_mk]
      rfl) x

/-- The empty link goes to the empty link. -/
theorem map_signedStereoInv_empty (hε : ε * ε = 1)
    (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε)) (a z δ : K) :
    FramedSkein.map a z δ (contMDiff_signedStereoInv ε) (signedStereoInv_injective hε) hεo
        (FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)) =
      FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _) :=
  (FramedSkein.map_mk _ _ _ _ _ hεo _ _).trans (FramedSkein.mk_congr _ _ _ _
    (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0))

/-- **The evaluation at the unknot is that of the 3-sphere**: the solid torus is placed in the
3-sphere as a neighbourhood of the unknot, through the inverse stereographic projection, and a
linear functional on the skein of the 3-sphere takes the empty link to `1`. -/
theorem isUnknotEvaluation_iff_sphere (hε : ε * ε = 1)
    (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε))
    (ho : (thickenedOrientation annulusOrientation).Preserves o (signedStereoInv ε ∘ unknotTube))
    {ev : AnnulusAlgebra v s →ₗ[K] K} :
    IsUnknotEvaluation v s ev ↔ (s : K) ^ 2 ≠ 1 ∧ ∃ e : StandardSkein o v s →ₗ[K] K,
      e (FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)) = 1 ∧
        ev = e.comp (FramedSkein.map _ _ _ ((contMDiff_signedStereoInv ε).comp contMDiff_unknotTube)
          ((signedStereoInv_injective hε).comp injective_unknotTube) ho) := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨e, he, rfl⟩
    let L := LinearEquiv.ofBijective _ (FramedSkein.bijective_map_signedStereoInv (↑v⁻¹ : K)
      (s - ↑s⁻¹) ((↑v⁻¹ - v) / (s - ↑s⁻¹)) hε hεo)
    refine ⟨e.comp L.symm.toLinearMap, ?_, LinearMap.ext fun x => ?_⟩
    · rw [← he]
      exact congrArg e ((L.symm_apply_eq).2 (map_signedStereoInv_empty hε hεo _ _ _).symm)
    · exact congrArg e ((L.eq_symm_apply).2 (map_signedStereoInv_map hε hεo _ _ _ ho x).symm)
  · rintro ⟨e, he, rfl⟩
    refine ⟨e.comp (FramedSkein.map _ _ _ (contMDiff_signedStereoInv ε)
      (signedStereoInv_injective hε) hεo), ?_, LinearMap.ext fun x => ?_⟩
    · exact (congrArg e (map_signedStereoInv_empty hε hεo _ _ _)).trans he
    · exact congrArg e (map_signedStereoInv_map hε hεo _ _ _ ho x)

end Homfly.FramedAnnulus

namespace FurtherTheorems.MortonSamuelson

/-- **The coloured HOMFLYPT invariants are those of the 3-sphere**: the iterated cable and its
tubular neighbourhood are placed in the 3-sphere by the inverse stereographic projection. -/
theorem isHomflyptInvariant_iff_sphere (hε : ε * ε = 1)
    (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε))
    {xs : List (ℤ × ℤ)} {μ : YoungDiagram} {J : K} :
    IsHomflyptInvariant v s xs μ J ↔ (s : K) - ↑s⁻¹ ≠ 0 ∧
      ∃ (j : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3))
        (hj : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (signedStereoInv ε ∘ j))
        (hinj : Injective (signedStereoInv ε ∘ j))
        (ho : (thickenedOrientation annulusOrientation).Preserves o (signedStereoInv ε ∘ j))
        (Q : AnnulusAlgebra v s), IsIteratedCable xs j ∧ IsIdempotentClosure v s μ Q ∧
          FramedSkein.map _ _ _ hj hinj ho Q =
            J • FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _) := by
  refine and_congr_right fun _ => exists_congr fun j => ⟨?_, ?_⟩
  · rintro ⟨hj, hinj, ho, Q, hxs, hQ, h⟩
    have ho' : (thickenedOrientation annulusOrientation).Preserves o (signedStereoInv ε ∘ j) :=
      fun p => Manifold.Orientation.PreservesAt.comp (hεo (j p)) (ho p)
        ((contMDiff_signedStereoInv ε).mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
    refine ⟨(contMDiff_signedStereoInv ε).comp hj, (signedStereoInv_injective hε).comp hinj, ho', Q,
      hxs, hQ, (map_signedStereoInv_map hε hεo hj hinj ho ho' Q).trans ?_⟩
    rw [h, map_smul, map_signedStereoInv_empty hε]
  · rintro ⟨_, _, ho, Q, hxs, hQ, h⟩
    obtain ⟨hj, hinj, ho', -⟩ := hxs.exists_map_eq (v := v) (s := s)
    refine ⟨hj, hinj, ho', Q, hxs, hQ, (FramedSkein.bijective_map_signedStereoInv _ _ _ hε hεo).1
      ((map_signedStereoInv_map hε hεo hj hinj ho' ho Q).symm.trans (h.trans ?_))⟩
    rw [map_smul, map_signedStereoInv_empty hε]

end FurtherTheorems.MortonSamuelson
