/-
Spheres in a four-manifold made transverse to a sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Making spheres transverse to a sphere

A translation of the fibres of a sphere tube, cut off far out, carries the core to a parallel.
By Sard's theorem a nearby parallel is transverse to finitely many other spheres, so an isotopy
with support near the core makes them transverse to the core.

## Main definitions

* `HandleCalculus.Wall.sphereCoords`: the coordinates of a point in a sphere tube.
* `HandleCalculus.Wall.IsTransverseAt`: the second sphere crosses the first transversally.

## Main results

* `HandleCalculus.Wall.exists_isotopy_transverse`: an isotopy near a sphere makes others
  transverse to it.
-/

open Set Function Filter Topology Metric MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- The coordinates of the points of a sphere tube. -/
def sphereCoords (F : SphereModel → M.carrier) : M.carrier → SphereModel :=
  Function.extend F id fun _ => (⟨EuclideanSpace.single 2 1, by simp⟩, 0)

/-- The coordinates of the point with given coordinates. -/
theorem IsSphereTube.sphereCoords_apply (hF : IsSphereTube M F) (q : SphereModel) :
    sphereCoords F (F q) = q :=
  hF.injective.extend_apply _ _ q

/-- The coordinates are smooth on the tube. -/
theorem IsSphereTube.contMDiffAt_sphereCoords (hF : IsSphereTube M F) {y : M.carrier}
    (hy : y ∈ range F) : ContMDiffAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ (sphereCoords F) y := by
  obtain ⟨q, rfl⟩ := hy
  have hd := hF.isLocalDiffeomorph q
  refine hd.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hd.localInverse_eventuallyEq_right] with x hx
  calc sphereCoords F x = sphereCoords F (F (hd.localInverse x)) := by
        exact congrArg (sphereCoords F) hx.symm
    _ = hd.localInverse x := hF.sphereCoords_apply _

/-- A point of a sphere tube is the point with its coordinates. -/
theorem IsSphereTube.apply_sphereCoords (hF : IsSphereTube M F) {y : M.carrier}
    (hy : y ∈ range F) : F (sphereCoords F y) = y := by
  obtain ⟨q, rfl⟩ := hy
  rw [hF.sphereCoords_apply]

/-- A point of a sphere tube is on the core exactly when its second coordinate vanishes. -/
theorem IsSphereTube.mem_core_iff_coords (hF : IsSphereTube M F) {y : M.carrier} :
    y ∈ sphereCore F ↔ y ∈ range F ∧ (sphereCoords F y).2 = 0 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨mem_range_self q, by rwa [hF.sphereCoords_apply]⟩
  · rintro ⟨⟨q, rfl⟩, h⟩
    rw [hF.sphereCoords_apply] at h
    exact hF.mem_core_iff.2 h

/-- The core of `F'` crosses that of `F` transversally at its point over `q`: there its normal
coordinate has bijective differential. -/
def IsTransverseAt (F F' : SphereModel → M.carrier) (q : S2) : Prop :=
  Bijective (mfderiv (𝓡 2) (𝓡 2) (fun x : S2 => (sphereCoords F (F' (x, 0))).2) q)

/-- The normal coordinate is smooth along a sphere in the tube. -/
theorem IsSphereTube.contMDiffAt_normalAlong (hF : IsSphereTube M F) {c : S2 → M.carrier}
    {q : S2} (hc : ContMDiffAt (𝓡 2) (𝓡∂ 4) ∞ c q) (hq : c q ∈ range F) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun x => (sphereCoords F (c x)).2) q :=
  contMDiffAt_snd.comp q ((hF.contMDiffAt_sphereCoords hq).comp q hc)

/-- The parametrised core of a sphere tube is smooth. -/
theorem IsSphereTube.contMDiff_core (hF : IsSphereTube M F) :
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ fun x : S2 => F (x, 0) :=
  hF.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- Near every vector some vector is a common regular value of finitely many smooth maps of open
sets of the sphere to the plane. -/
theorem exists_regularValue_sphere {ι : Type*} [Finite ι] {g : ι → S2 → R2} {D : ι → Set S2}
    (hD : ∀ j, IsOpen (D j)) (hg : ∀ j, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (g j) (D j)) {s : Set R2}
    (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ v ∈ s, ∀ j, ∀ q ∈ D j, g j q = v → Bijective (mfderiv (𝓡 2) (𝓡 2) (g j) q) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : S2 => (chartAt R2 x).source)
    (fun x => (chartAt R2 x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source R2 x⟩
  let G : ι → S2 → R2 → R2 := fun j x => g j ∘ (chartAt R2 x).symm
  let O : ι → S2 → Set R2 := fun j x => (chartAt R2 x).target ∩ (chartAt R2 x).symm ⁻¹' D j
  let B : ι → S2 → Set R2 := fun j x => {u ∈ O j x | (fderiv ℝ (G j x) u).det = 0}
  have hG : ∀ j x, ∀ u ∈ O j x, MDifferentiableAt (𝓡 2) (𝓡 2) (G j x) u := fun j x u hu =>
    (((hg j).contMDiffAt ((hD j).mem_nhds hu.2)).mdifferentiableAt (by simp)).comp u
      ((mdifferentiable_chart (I := 𝓡 2) x).mdifferentiableAt_symm hu.1)
  have hnull : volume (⋃ j, ⋃ x ∈ t, G j x '' B j x) = 0 :=
    measure_iUnion_null fun j => (measure_biUnion_null_iff t.countable_toSet).2 fun x _ =>
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (fun u hu => ((hG j x u hu.1).differentiableAt).hasFDerivAt.hasFDerivWithinAt)
        fun u hu => hu.2
  obtain ⟨v, hvs, hv⟩ : ∃ v ∈ s, v ∉ ⋃ j, ⋃ x ∈ t, G j x '' B j x := by
    by_contra h
    push Not at h
    exact (hs.measure_pos volume hne).ne' (measure_mono_null h hnull)
  refine ⟨v, hvs, fun j q hq hgq => ?_⟩
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (ht (mem_univ q))
  set χ := chartAt R2 x
  have hu : χ q ∈ O j x := ⟨χ.map_source hqx, by simpa [χ, χ.left_inv hqx] using hq⟩
  have hdet : (fderiv ℝ (G j x) (χ q)).det ≠ 0 := fun h => hv (mem_iUnion.2 ⟨j, mem_iUnion₂.2
    ⟨x, hx, χ q, ⟨hu, h⟩, by simp [G, χ, χ.left_inv hqx, hgq]⟩⟩)
  have hGb : Bijective (mfderiv (𝓡 2) (𝓡 2) (G j x) (χ q)) := by
    rw [mfderiv_eq_fderiv]
    exact (LinearMap.equivOfDetNeZero _ hdet).bijective
  have hgd : MDifferentiableAt (𝓡 2) (𝓡 2) (g j) q :=
    ((hg j).contMDiffAt ((hD j).mem_nhds hq)).mdifferentiableAt (by simp)
  have hχ := (mdifferentiable_chart (I := 𝓡 2) x).symm
  have hcomp : mfderiv (𝓡 2) (𝓡 2) (G j x) (χ q) =
      (mfderiv (𝓡 2) (𝓡 2) (g j) (χ.symm (χ q))).comp (mfderiv (𝓡 2) (𝓡 2) χ.symm (χ q)) :=
    mfderiv_comp (χ q) (by rwa [χ.left_inv hqx]) (hχ.mdifferentiableAt hu.1)
  rw [hcomp] at hGb
  have := (Bijective.of_comp_iff _ (hχ.mfderiv_bijective hu.1)).1 hGb
  rwa [χ.left_inv hqx] at this

/-- The translation of the fibres of the model tube by a vector. -/
private def shift (v : R2) : SphereModel ≃ₘ^∞⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ SphereModel :=
  (Diffeomorph.refl (𝓡 2) S2 ∞).prodCongr
    { toEquiv := Equiv.addRight v
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }

/-- **A family of spheres is made transverse** to a sphere by an ambient isotopy with support in
a given neighbourhood of that sphere. -/
theorem exists_isotopy_transverse (hF : IsSphereTube M F) {ι : Type*} [Finite ι]
    {F' : ι → SphereModel → M.carrier} (hF' : ∀ j, IsSphereTube M (F' j)) {U : Set M.carrier}
    (hU : IsOpen U) (hFU : sphereCore F ⊆ U) :
    ∃ Φ, IsAmbientIsotopy M U Φ ∧ ∀ j, ∀ q : S2, Φ 1 (F' j (q, 0)) ∈ sphereCore F →
      IsTransverseAt F (Φ 1 ∘ F' j) q := by
  obtain ⟨r, hr, hrU⟩ : ∃ r : ℝ, 0 < r ∧ ∀ p : S2, ∀ w : R2, ‖w‖ ≤ r → F (p, w) ∈ U := by
    have hc := hF.isOpenEmbedding.continuous
    obtain ⟨S, W, -, hW, hS, hW0, hsub⟩ := generalized_tube_lemma
      (isCompact_univ (X := S2)) (isCompact_singleton (x := (0 : R2))) (hU.preimage hc)
      fun z hz => hFU ⟨z, mem_singleton_iff.1 hz.2, rfl⟩
    obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds (hW0 rfl))
    exact ⟨r, hr, fun p w hw => hsub ⟨hS (mem_univ p), hrW (mem_closedBall_zero_iff.2 hw)⟩⟩
  let D : ι → Set S2 := fun j => (fun x => F' j (x, 0)) ⁻¹' range F
  have hD : ∀ j, IsOpen (D j) := fun j =>
    hF.isOpenEmbedding.isOpen_range.preimage (hF' j).contMDiff_core.continuous
  let g : ι → S2 → R2 := fun j x => (sphereCoords F (F' j (x, 0))).2
  have hg : ∀ j, ∀ q ∈ D j, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (g j) q := fun j q hq =>
    hF.contMDiffAt_normalAlong (hF' j).contMDiff_core.contMDiffAt hq
  obtain ⟨v, hv1, hv⟩ := exists_regularValue_sphere hD
    (fun j q hq => (hg j q hq).contMDiffWithinAt) isOpen_ball
    ⟨(0 : R2), mem_ball_self (half_pos hr)⟩
  rw [mem_ball_zero_iff] at hv1
  let G : ℝ × SphereModel → M.carrier := fun x => F (x.2.1, x.2.2 + x.1 • -v)
  have hG : ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) (𝓡∂ 4) ∞ G :=
    hF.isLocalDiffeomorph.contMDiff.comp ((contMDiff_fst.comp contMDiff_snd).prodMk
      ((contMDiff_snd.comp contMDiff_snd).add (contMDiff_fst.smul contMDiff_const)))
  obtain ⟨Φ, σ, hΦ, -, -, hσ1, -, hfol⟩ := exists_ambientIsotopy_of_family (N := univ) isOpen_univ
    hG.contMDiffOn (K := univ ×ˢ closedBall 0 (r / 2))
    (isCompact_univ.prod (isCompact_closedBall _ _)) (subset_univ _)
    (fun t _ => (hF.injective.comp (shift (t • -v)).injective).injOn)
    (fun t _ x _ => (IsLocalDiffeomorphAt.comp _ _ ((shift (t • -v)).isLocalDiffeomorph x)
      (hF.isLocalDiffeomorph _)).mfderivToContinuousLinearEquiv (by simp) |>.injective)
    hU fun t ht x hx => hrU _ _ <| (norm_add_le _ _).trans <| by
      have h1 : ‖x.2‖ ≤ r / 2 := mem_closedBall_zero_iff.1 hx.2
      have h2 : ‖t • -v‖ ≤ ‖v‖ := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg v) ht.2
      linarith
  have hmove : ∀ p : S2, ∀ w : R2, ‖w‖ ≤ r / 2 → Φ 1 (F (p, w)) = F (p, w - v) := fun p w hw => by
    have := hfol 1 (p, w) ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩
    simpa [G, hσ1, ← sub_eq_add_neg] using this
  refine ⟨Φ, hΦ, fun j q hq => ?_⟩
  obtain ⟨⟨p, w⟩, hw, hpw⟩ := hq
  obtain rfl : w = 0 := hw
  have hFv : F (p, v) = F' j (q, 0) := (Φ 1).injective
    (((hmove p v hv1.le).trans (by rw [sub_self])).trans hpw)
  have hqD : q ∈ D j := ⟨_, hFv⟩
  have hgq : g j q = v := by simp [g, ← hFv, hF.sphereCoords_apply]
  have hev : (fun x : S2 => (sphereCoords F ((Φ 1 ∘ F' j) (x, 0))).2) =ᶠ[𝓝 q]
      fun x => g j x - v := by
    filter_upwards [(hD j).mem_nhds hqD, (hg j q hqD).continuousAt.eventually_mem
      (isOpen_ball.mem_nhds (show g j q ∈ ball (0 : R2) (r / 2) from
        mem_ball_zero_iff.2 (hgq ▸ hv1)))] with x hx hxv
    obtain ⟨⟨p', u⟩, hu⟩ := hx
    simp only at hu
    have hgx : g j x = u := by simp [g, ← hu, hF.sphereCoords_apply]
    rw [hgx, mem_ball_zero_iff] at hxv
    simp only [Function.comp_apply, ← hu, hmove p' u hxv.le, hF.sphereCoords_apply, hgx]
  have hd := ((hg j q hqD).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) (fun u : R2 => u - v) (g j q)
      (ContinuousLinearMap.id ℝ R2) :=
    ((hasFDerivAt_id (g j q)).sub_const v).hasMFDerivAt
  unfold IsTransverseAt
  rw [hev.mfderiv_eq, show (fun x => g j x - v) = (fun u : R2 => u - v) ∘ g j from rfl,
    (h2.comp q hd).mfderiv]
  exact hv j q hqD hgq

end HandleCalculus.Wall
