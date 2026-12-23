/-
Isotopies of a surface given in planes round marked points.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.FurtherNotions.ColouredCylinder.PlaneSpread
import Canon.Surface.MappingClassGroup

/-!
# Isotopies in planes

Supported families of the plane which fix the origin, one for each marked point, make an isotopy of
the surface that fixes the marked points.

## Main results

* `FurtherNotions.ColouredCylinder.PlaneSystem.exists_planeFamily`
-/

open scoped Manifold ContDiff Topology
open BordismB Manifold Set Filter Metric

noncomputable section

namespace FurtherNotions.ColouredCylinder.PlaneSystem

variable {S : ClosedOrientedManifold 2} {M : Set S.carrier} (D : PlaneSystem S M)

/-- The map of the surface given by one stage of families of the plane. -/
def familyMap (Θ : S.carrier → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    S.carrier → S.carrier :=
  D.spread (fun p v => D.disc p (Θ p t v)) id

variable {Θ : S.carrier → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {R : ℝ}

/-- The map in the planes. -/
theorem familyMap_disc {p : S.carrier} (hp : p ∈ M) (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    D.familyMap Θ t (D.disc p v) = D.disc p (Θ p t v) := D.spread_disc hp v

/-- The map off the discs. -/
theorem familyMap_of_notMem (hΘ : ∀ p ∈ M, IsSupportedFamily (ball 0 R) (Θ p)) (t : ℝ)
    {x : S.carrier} (hx : x ∉ D.discs R) : D.familyMap Θ t x = x :=
  D.spread_of_notMem (B := id) (fun p hp v hv => by
    rw [(hΘ p hp).eq_of_notMem t (by simpa using hv)]; rfl) hx

/-- The maps depend smoothly on the time and the point. -/
theorem contMDiff_familyMap (hM : M.Finite) (hΘ : ∀ p ∈ M, IsSupportedFamily (ball 0 R) (Θ p)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × S.carrier => D.familyMap Θ q.1 q.2 := by
  rintro ⟨t, x⟩
  by_cases hx : x ∈ D.discs R
  · obtain ⟨p, hp, v, -, rfl⟩ := D.exists_of_mem_discs hx
    have h := D.isLocalDiffeomorph_disc p v
    have h1 : h.localInverse (D.disc p v) = v := h.localInverse_left_inv h.localInverse_mem_target
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        fun q : ℝ × EuclideanSpace ℝ (Fin 2) => Θ p q.1 q.2 := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (hΘ p hp).1.contMDiff
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun q : ℝ × S.carrier => (q.1, h.localInverse q.2)) (t, D.disc p v) :=
      contMDiffAt_fst.prodMk (h.localInverse_contMDiffAt.comp (t, D.disc p v) contMDiffAt_snd)
    have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × S.carrier => D.disc p (Θ p q.1 (h.localInverse q.2))) (t, D.disc p v) :=
      ((D.isLocalDiffeomorph_disc p).contMDiff.comp h2).contMDiffAt.comp (t, D.disc p v) h3
    refine h4.congr_of_eventuallyEq ?_
    have h5 : ∀ᶠ q in 𝓝 (t, D.disc p v), D.disc p (h.localInverse q.2) = q.2 :=
      (continuous_snd.tendsto (t, D.disc p v)).eventually h.localInverse_eventuallyEq_right
    filter_upwards [h5] with q hq
    rw [← D.familyMap_disc hp, hq]
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have h5 : ∀ᶠ q : ℝ × S.carrier in 𝓝 (t, x), q.2 ∉ D.discs R :=
      (continuous_snd.tendsto (t, x)).eventually ((D.isClosed_discs hM R).isOpen_compl.mem_nhds hx)
    filter_upwards [h5] with q hq
    exact D.familyMap_of_notMem hΘ q.1 hq

/-- The maps of two inverse families are inverse. -/
theorem familyMap_familyMap {Θ' : S.carrier → ℝ → EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2)} (hΘ : ∀ p ∈ M, IsSupportedFamily (ball 0 R) (Θ p))
    (hΘ' : ∀ p ∈ M, IsSupportedFamily (ball 0 R) (Θ' p)) {t : ℝ}
    (h : ∀ p ∈ M, ∀ v, Θ' p t (Θ p t v) = v) (x : S.carrier) :
    D.familyMap Θ' t (D.familyMap Θ t x) = x := by
  by_cases hx : x ∈ D.discs R
  · obtain ⟨p, hp, v, -, rfl⟩ := D.exists_of_mem_discs hx
    rw [D.familyMap_disc hp, D.familyMap_disc hp, h p hp]
  · rw [D.familyMap_of_notMem hΘ t hx, D.familyMap_of_notMem hΘ' t hx]

/-- **Isotopies in planes.**  Supported families of the plane fixing the origin make an isotopy of
the surface through diffeomorphisms that fix the marked points. -/
theorem exists_planeFamily (hM : M.Finite) (hΘ : ∀ p ∈ M, IsSupportedFamily (ball 0 R) (Θ p))
    (hc : ∀ p ∈ M, ∀ t, Θ p t 0 = 0) :
    ∃ P : ℝ → S.carrier ≃ₜ S.carrier, (∀ t, P t ∈ Surface.diffeoGroup S.orientation M) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S.carrier => P q.1 q.2) ∧ P 0 = 1 ∧
      ∀ p ∈ M, ∀ t v, P t (D.disc p v) = D.disc p (Θ p t v) := by
  have hex : ∀ p : S.carrier, ∃ T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      p ∈ M → IsSupportedFamily (ball 0 R) T ∧
        ∀ t x, T t (Θ p t x) = x ∧ Θ p t (T t x) = x := fun p => by
    by_cases hp : p ∈ M
    · obtain ⟨T, hT, h⟩ := (hΘ p hp).exists_inverse
      exact ⟨T, fun _ => ⟨hT, h⟩⟩
    · exact ⟨fun _ v => v, fun h => absurd h hp⟩
  choose Θ' hΘ' using hex
  have hs := D.contMDiff_familyMap hM hΘ
  have hs' := D.contMDiff_familyMap hM fun p hp => (hΘ' p hp).1
  have hslice : ∀ {F : ℝ → S.carrier → S.carrier},
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S.carrier => F q.1 q.2) →
        ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (F t) := fun hF t =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  let ψ : ℝ → S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier := fun t =>
    { toFun := D.familyMap Θ t
      invFun := D.familyMap Θ' t
      left_inv := D.familyMap_familyMap hΘ (fun p hp => (hΘ' p hp).1)
        fun p hp v => ((hΘ' p hp).2 t v).1
      right_inv := D.familyMap_familyMap (fun p hp => (hΘ' p hp).1) hΘ
        fun p hp v => ((hΘ' p hp).2 t v).2
      contMDiff_toFun := hslice hs t
      contMDiff_invFun := hslice hs' t }
  have h0 : ∀ x, ψ 0 x = x := fun x => by
    change D.familyMap Θ 0 x = x
    by_cases hx : x ∈ D.discs R
    · obtain ⟨p, hp, v, -, rfl⟩ := D.exists_of_mem_discs hx
      rw [D.familyMap_disc hp, (hΘ p hp).2.1]
    · exact D.familyMap_of_notMem hΘ 0 hx
  have ho : ∀ t, S.orientation.Preserves S.orientation (ψ t) :=
    Manifold.Orientation.preserves_of_diffeomorph_family S.orientation ψ hs (Diffeomorph.ext h0)
  have hfix : ∀ t, ∀ p ∈ M, ψ t p = p := fun t p hp => by
    have h1 : ψ t (D.disc p 0) = D.disc p (Θ p t 0) := D.familyMap_disc hp t 0
    rwa [hc p hp, D.disc_zero hp] at h1
  refine ⟨fun t => (ψ t).toHomeomorph, fun t => ⟨⟨⟨(ψ t).contMDiff, (ψ t).symm.contMDiff, ho t⟩,
    fun x hx => ?_⟩, ?_⟩, hs, Homeomorph.ext h0, fun p hp t v => D.familyMap_disc hp t v⟩
  · exact absurd hx ((𝓡 2).isInteriorPoint_iff_not_isBoundaryPoint x |>.1
      BoundarylessManifold.isInteriorPoint)
  · exact (image_congr (hfix t)).trans (image_id M)

end FurtherNotions.ColouredCylinder.PlaneSystem
