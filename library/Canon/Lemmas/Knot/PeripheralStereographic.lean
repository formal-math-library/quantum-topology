/-
The peripheral elements of a knot in Euclidean 3-space and of its image in the 3-sphere.
-/
import Canon.Knot.Peripheral
import Canon.Lemmas.Knot.OpenCore
import Canon.Lemmas.Knot.OpenTubeMeridian
import Canon.Lemmas.Knot.SphereComplementGroup
import Canon.Lemmas.Knot.TubeNeighbourhood

/-!
# Tubes in `ℝ³` read in the 3-sphere

The inverse stereographic projection carries a tube of a knot of `ℝ³` to a tube of the image knot,
and the isomorphism that it induces of knot groups carries meridian, parallel and longitude to
those of the image.

## Main results

* `Knot.IsTube.exists_mulEquiv_stereoInv`: the isomorphism of the peripheral systems.
-/

open Set Metric Topology

namespace Knot

/-- An isomorphism of knot groups that carries meridian and parallel to meridian and parallel
carries longitude to longitude. -/
theorem IsTube.map_longitude_of_mulEquiv {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {K : Set M} {L : Set N} {ν : Circle × closedBall (0 : ℂ) 1 → M}
    {ρ : Circle × closedBall (0 : ℂ) 1 → N} (h : IsTube K ν) (h' : IsTube L ρ)
    (p q : Circle × Circle)
    (e : FundamentalGroup ↥Kᶜ (h.boundaryTorus p) ≃* FundamentalGroup ↥Lᶜ (h'.boundaryTorus q))
    (hm : e (h.meridian p) = h'.meridian q) (hp : e (h.parallel p) = h'.parallel q) :
    e (h.longitude p) = h'.longitude q := by
  have key : (fun n : ℤ => Abelianization.of (h.parallel p * h.meridian p ^ n) = 1) =
      fun n : ℤ => Abelianization.of (h'.parallel q * h'.meridian q ^ n) = 1 := funext fun n => by
    rw [← hm, ← hp, ← map_zpow, ← map_mul]
    exact propext ((map_eq_one_iff _ e.abelianizationCongr.injective).symm.trans
      (by rw [abelianizationCongr_of]))
  unfold IsTube.longitude
  by_cases hn : ∃! n : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ n) = 1
  · have hn' : ∃! n : ℤ, Abelianization.of (h'.parallel q * h'.meridian q ^ n) = 1 := key ▸ hn
    rw [dif_pos hn, dif_pos hn', map_mul, map_zpow, hm, hp,
      hn.unique (Classical.choose_spec hn.exists)
        ((congrFun key _).symm ▸ Classical.choose_spec hn'.exists)]
  · have hn' : ¬ ∃! n : ℤ, Abelianization.of (h'.parallel q * h'.meridian q ^ n) = 1 :=
      fun hc => hn (key.symm ▸ hc)
    rw [dif_neg hn, dif_neg hn', map_one]

/-- The complement of the image in the sphere of a knot of `ℝ³` with a tube is path-connected. -/
theorem IsTube.isPathConnected_compl_stereoInv {K : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : Circle × closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)} (h : IsTube K ν) :
    IsCompact K ∧ IsPathConnected (stereoInv '' K)ᶜ := by
  obtain ⟨f, hf, hfK⟩ := h.exists_isOpenEmbedding_core
  have hK : K = f '' {p | p.2 = 0} := by
    rw [← hfK]
    ext x
    exact ⟨fun ⟨z, hz⟩ => ⟨(z, 0), rfl, hz⟩, fun ⟨⟨z, w⟩, hw, hx⟩ => ⟨z, by
      have hw0 : w = 0 := hw
      rw [← hx, hw0]⟩⟩
  have hc : IsCompact K := by
    rw [← hfK]
    exact isCompact_range (hf.continuous.comp (by fun_prop))
  exact ⟨hc, isPathConnected_compl_image_stereoInv hc (hK ▸ OpenTube.isPathConnected_compl_core hf)⟩

/-- A tube of a knot of `ℝ³` goes to a tube of the image knot in the sphere. -/
theorem IsTube.comp_stereoInv {K : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : Circle × closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)} (h : IsTube K ν) :
    IsTube (stereoInv '' K) (stereoInv ∘ ν) := by
  refine ⟨isEmbedding_stereoInv.comp h.1, by rw [image_comp, h.2.1], ?_⟩
  rw [range_comp]
  obtain ⟨O, hO, hKO, hOr⟩ := mem_nhdsSet_iff_exists.1 h.2.2
  exact mem_nhdsSet_iff_exists.2
    ⟨_, isOpenMap_stereoInv O hO, image_mono hKO, image_mono hOr⟩

/-- The inverse stereographic projection induces an isomorphism of knot groups that respects
meridian and longitude. -/
theorem IsTube.exists_mulEquiv_stereoInv {K : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : Circle × closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)} (h : IsTube K ν)
    (p : Circle × Circle) :
    ∃ e : FundamentalGroup ↥Kᶜ (h.boundaryTorus p) ≃*
        FundamentalGroup ↥(stereoInv '' K)ᶜ (h.comp_stereoInv.boundaryTorus p),
      e (h.meridian p) = h.comp_stereoInv.meridian p ∧
        e (h.longitude p) = h.comp_stereoInv.longitude p := by
  obtain ⟨hc, hconn⟩ := h.isPathConnected_compl_stereoInv
  have : PathConnectedSpace ↥(stereoInv '' K)ᶜ := isPathConnected_iff_pathConnectedSpace.1 hconn
  let ι : C(↥Kᶜ, ↥(stereoInv '' K)ᶜ) :=
    ⟨fun z => ⟨stereoInv z, fun ⟨w, hw, e⟩ => z.2 (stereoInv_injective e ▸ hw)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have hbij := map_bijective_of_coe_eq_stereoInv (hc.image continuous_stereoInv).isClosed
    (fun ⟨w, _, e⟩ => stereoInv_ne_spherePole w e)
    (fun y => ⟨fun ⟨w, hw, e⟩ => stereoInv_injective e ▸ hw, fun hy => ⟨y, hy, rfl⟩⟩)
    ι (fun _ => rfl) (h.boundaryTorus p)
  let e := MulEquiv.ofBijective (FundamentalGroup.map ι (h.boundaryTorus p)) hbij
  have hloop : ∀ γ : Path p p, FundamentalGroup.map ι (h.boundaryTorus p)
      (FundamentalGroup.map h.boundaryTorus p
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      FundamentalGroup.map h.comp_stereoInv.boundaryTorus p
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := fun _ => rfl
  exact ⟨e, hloop _, map_longitude_of_mulEquiv h h.comp_stereoInv p p e (hloop _) (hloop _)⟩

end Knot
