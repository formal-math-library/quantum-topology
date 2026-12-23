/-
A surface of space which is a plane outside a ball and parametrised by the plane is straightened.
-/
import Canon.Bridge.Proofs.Waldhausen.CrossingPairs
import Canon.Bridge.Proofs.Waldhausen.DiagonalPairs
import Canon.Lemmas.FloerApplications.Contact.Diagram.SpaceCoord
import Canon.Lemmas.FurtherTheory.FloerNaturality.Position.Proofs.SurfacesAtPoint
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.Proofs.SideIsotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.SphereIsotopy
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.PuncturedPlaneSphere

/-!
# Straightening a surface

If the zeros of a function, the third coordinate outside a ball, are a properly embedded plane, then
a diffeomorphism of space with compact support gives the function the signs of the third coordinate.
The cap of the surface is a sphere in the three-sphere, and any two of these are isotopic relative
to a neighbourhood of the pole in which they agree.

## Main results

* `FurtherProofs.StabilisationBall.IsFlatOutside.exists_straightening`.
* `FurtherProofs.StabilisationBall.IsFlatOutside.comp`: the diffeomorphism keeps such functions.
-/

noncomputable section

open Set Metric Filter Function Topology WaldhausenSphere FurtherTheory.FloerNaturality
open Canon.Chartwise (IsCompactSide)
open FarFloer.Contact (spaceCoord)
open scoped ContDiff Manifold

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The third coordinate is flat outside the unit ball. -/
theorem isFlatOutside_coord : IsFlatOutside (fun x => x 2) 1 where
  pos := one_pos
  contDiff := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  fderiv_ne_zero x _ h0 := by
    rw [show (fun x : Space => x 2) = EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) from rfl,
      ContinuousLinearMap.fderiv] at h0
    simpa using DFunLike.congr_fun h0 (EuclideanSpace.single 2 1)
  eq_coord _ _ := rfl

/-- The cap of the plane is the equator. -/
theorem cap_coord (y : S3) : cap (fun x => x 2) y = y.1 2 := by
  by_cases h3 : y.1 3 = 1
  · rw [eq_of_apply_three h3 pole_apply, cap_of_pole pole_apply]
    simp [pole]
  · rw [cap, Knot.stereoProj, PiLp.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ (sub_ne_zero.2 (Ne.symm h3))]
    rfl

variable {κ : Space → ℝ} {R : ℝ}

/-- The cap of a surface which the plane parametrises properly is a sphere. -/
theorem hasGenus_cap {c : ℂ → Space} (hc : Continuous c) (hinj : Injective c)
    (hr : range c = {x | κ x = 0}) (hlim : Tendsto c (cocompact ℂ) (cocompact Space)) :
    HasGenus (cap κ) 0 := by
  let j : OnePoint ℂ → Space := fun t => t.elim 0 c
  have hj : ∀ t ∈ ({OnePoint.infty}ᶜ : Set (OnePoint ℂ)), ∃ z : ℂ, (z : OnePoint ℂ) = t :=
    fun t ht => OnePoint.ne_infty_iff_exists.1 ht
  suffices h : Nonempty (OnePoint ℂ ≃ₜ {y : S3 // cap κ y = 0}) from
    Surface.isOfType_onePoint_complex.of_homeomorph h.some
  refine nonempty_homeomorph_cap (t₀ := OnePoint.infty) (j := j) (fun t ht => ?_)
    (fun t ht t' ht' h => ?_) ?_ ?_
  · obtain ⟨z, rfl⟩ := hj t ht
    exact ((OnePoint.continuousAt_coe (f := j)).2 hc.continuousAt).continuousWithinAt
  · obtain ⟨z, rfl⟩ := hj t ht
    obtain ⟨z', rfl⟩ := hj t' ht'
    exact congrArg _ (hinj h)
  · rw [OnePoint.compl_infty, ← range_comp, ← hr]
    rfl
  · rw [OnePoint.nhdsNE_infty_eq, coclosedCompact_eq_cocompact, tendsto_map'_iff]
    exact hlim

/-- The equator is a sphere. -/
theorem hasGenus_cap_coord : HasGenus (cap fun x => x 2) 0 := by
  have hi : IsClosedEmbedding fun z : ℂ => (z, (0 : ℝ)) :=
    .of_continuous_injective_isClosedMap (by fun_prop) (fun z z' h => congrArg Prod.fst h)
      (isClosedMap_prodMk_right _)
  refine hasGenus_cap (c := fun z => spaceCoord.symm (z, 0))
    (spaceCoord.symm.continuous.comp hi.continuous) (spaceCoord.symm.injective.comp hi.injective) ?_
    (spaceCoord.symm.toHomeomorph.isClosedEmbedding.comp hi).tendsto_cocompact
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro (hx : x 2 = 0)
    exact ⟨(spaceCoord x).1, spaceCoord.symm_apply_eq.2 (Prod.ext rfl hx.symm)⟩

/-- A sphere in the three-sphere has a diagonal system without curves. -/
private def diagonalSystemZero {h : S3 → ℝ} (hh : IsCompactSide h) (hg : HasGenus h 0) :
    DiagonalSystem h 0 :=
  diagonalSystemOfPairs hh.contMDiff hh.regular hh.isCompact_zeros hg Fin.elim0 Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    fun i => i.elim0

/-- The cap is a compact side. -/
theorem IsFlatOutside.isCompactSide_cap (h : IsFlatOutside κ R) : IsCompactSide (cap κ) where
  contMDiff := h.contMDiff_cap
  regular _ := h.mfderiv_cap_ne_zero
  isCompact := (isClosed_le continuous_const h.contMDiff_cap.continuous).isCompact

/-- Two spheres in the three-sphere are isotopic. -/
theorem exists_isotopy_of_hasGenus_zero {h k : S3 → ℝ} (hh : IsCompactSide h) (hhg : HasGenus h 0)
    (hk : IsCompactSide k) (hkg : HasGenus k 0) :
    ∃ Ψ : ℝ → S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, IsIsotopyOn univ ∅ Ψ ∧
      ∀ x, SignType.sign (k (Ψ 1 x)) = SignType.sign (h x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  -- the equator which does not meet the pole
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 2 3)
  let Φ : S3 ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ S3 := Manifold.sphereDiffeomorph (n := 3) A
  have hΦ : ∀ y, cap (fun x => x 2) (Φ y) = y.1 3 := fun y => (cap_coord _).trans <| by
    show A y.1 2 = y.1 3
    simp [A, LinearIsometryEquiv.piLpCongrLeft_apply]
  have hc := isFlatOutside_coord.isCompactSide_cap
  have hrs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => cap (fun x => x 2) (Φ y) :=
    hc.contMDiff.comp (Φ.contMDiff.of_le le_top)
  have hr : IsCompactSide fun y => cap (fun x => x 2) (Φ y) :=
    ⟨hrs, fun y hy h0 => by
      refine hc.regular _ hy ?_
      have h1 : cap (fun x => x 2) = (fun y => cap (fun x => x 2) (Φ y)) ∘ Φ.symm :=
        funext fun x => congrArg (cap _) (Φ.apply_symm_apply x).symm
      have h2 : Φ.symm (Φ y) = y := Φ.symm_apply_apply y
      rw [h1, mfderiv_comp (Φ y) (hrs.mdifferentiableAt (by simp))
        (Φ.symm.contMDiff.mdifferentiableAt (by simp)), h2, h0]
      exact ContinuousLinearMap.zero_comp _,
      (isClosed_le continuous_const hrs.continuous).isCompact⟩
  have hrg : HasGenus (fun y => cap (fun x => x 2) (Φ y)) 0 :=
    hasGenus_cap_coord.of_homeomorph (Φ.toHomeomorph.subtype fun _ => Iff.rfl).symm
  have key : ∀ {f : S3 → ℝ}, IsCompactSide f → HasGenus f 0 → ∃ F : S3 ≃ₜ S3,
      (∀ x, 0 < f x ↔ 0 < cap (fun x => x 2) (Φ (F x))) ∧
        ∀ x, f x = 0 ↔ cap (fun x => x 2) (Φ (F x)) = 0 := fun hf hfg => by
    obtain ⟨F, hF⟩ := exists_diffeomorph_of_diagonalSystem hf.contMDiff hf.regular hr.contMDiff
      hr.regular hfg hrg (diagonalSystemZero hf hfg) (diagonalSystemZero hr hrg)
    exact ⟨F.toHomeomorph, fun x => (hF x).1, fun x => (hF x).2⟩
  refine exists_isotopy_of_homeomorph hh hk hr (fun y => ?_) (fun y hy => ?_) (key hh hhg)
    (key hk hkg)
  · rw [hΦ, hΦ]
    have h3 : (Braid.reflectDiffeomorph y).1 = !₂[y.1 0, y.1 1, -y.1 2, y.1 3] :=
      Knot.reflectFour_apply y.1
    simp [h3]
  · rw [hΦ, hy]
    exact one_ne_zero

/-- A diffeomorphism with compact support gives the function the signs of the third coordinate. -/
theorem IsFlatOutside.exists_straightening (h : IsFlatOutside κ R) {c : ℂ → Space}
    (hc : Continuous c) (hinj : Injective c) (hr : range c = {x | κ x = 0})
    (hlim : Tendsto c (cocompact ℂ) (cocompact Space)) :
    ∃ (G : Space ≃ₘ[ℝ] Space) (r : ℝ), (∀ x, r ≤ ‖x‖ → G x = x) ∧
      ∀ x, (0 < κ (G x) ↔ 0 < x 2) ∧ (κ (G x) = 0 ↔ x 2 = 0) := by
  have hg : HasGenus (cap κ) 0 := hasGenus_cap hc hinj hr hlim
  have hconn : IsPreconnected {x | cap κ x = 0} :=
    isPreconnected_iff_preconnectedSpace.2 (Surface.IsOfType.connectedSpace hg).toPreconnectedSpace
  obtain ⟨Ψ₀, hΨ₀, hs₀⟩ := exists_isotopy_of_hasGenus_zero isFlatOutside_coord.isCompactSide_cap
    hasGenus_cap_coord h.isCompactSide_cap hg
  obtain ⟨Ψ, hΨ, hrest, hsign⟩ := hΨ₀.exists_atRest hs₀ h.contMDiff_cap
    (fun _ => h.mfderiv_cap_ne_zero) hconn (cap_of_pole pole_apply) (cap_of_pole pole_apply) (by
      filter_upwards [h.eventually_cap_eq pole_apply] with x hx
      rw [hx, cap_coord])
  have hp : Ψ 1 pole = pole := hΨ.eq_of_mem 1 _ rfl
  obtain ⟨r, -, hfar⟩ := hasBasis_cobounded_norm.eventually_iff.1
    (cobounded_eq_cocompact (α := Space) ▸ (tendsto_stereoInv pole_apply).eventually hrest)
  refine ⟨spaceDiffeo (Ψ 1) hp, r, fun x hx => ?_, fun x => ?_⟩
  · show spaceMap (Ψ 1) x = x
    rw [spaceMap, hfar hx 1, Knot.stereoProj_stereoInv]
  · show (0 < κ (spaceMap (Ψ 1) x) ↔ _) ∧ (κ (spaceMap (Ψ 1) x) = 0 ↔ _)
    have hs := hsign (Knot.stereoInv x)
    rw [← stereoInv_spaceMap _ hp] at hs
    rw [← cap_stereoInv_pos_iff, ← cap_stereoInv_eq_zero_iff, ← sign_eq_one_iff, ← sign_eq_zero_iff,
      hs, sign_eq_one_iff, sign_eq_zero_iff, cap_stereoInv_pos_iff, cap_stereoInv_eq_zero_iff]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- A diffeomorphism with compact support keeps the functions which are the third coordinate outside
a ball. -/
theorem IsFlatOutside.comp (h : IsFlatOutside κ R) (G : Space ≃ₘ[ℝ] Space) {r : ℝ}
    (hG : ∀ x, r ≤ ‖x‖ → G x = x) : IsFlatOutside (fun x => κ (G x)) (max r R) := by
  refine ⟨h.pos.trans_le (le_max_right _ _), h.contDiff.comp G.contDiff, fun x hx =>
    fderiv_comp_ne_zero h.contDiff G (h.fderiv_ne_zero _ hx), fun x hx => ?_⟩
  rw [hG x ((le_max_left _ _).trans hx), h.eq_coord x ((le_max_right _ _).trans hx)]

end FurtherProofs.StabilisationBall

end
