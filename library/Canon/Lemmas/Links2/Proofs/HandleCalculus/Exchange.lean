import Canon.Lemmas.Links2.Proofs.HandleCalculus.CircleTube
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Manifold.Surgery

/-!
# Exchanges of tubes and surgeries along framed circles

In the proof of Wall's theorem a closed oriented four-manifold is exchanged for another along a tube
about a circle in the first and a tube about a sphere in the second.  This is surgery along the
framed circle of the first tube.

An exchange gives a surgery at once: the handle is the unit part of the tube about the sphere.
Conversely, the handle of a surgery is prolonged, beyond its boundary, by the image of the tube
about the circle.

## Main results

* `Published2.Links.HandleCalculus.isSurgery_framedCircle_iff`: the manifolds exchanged along a
  circle tube are the results of surgery along its framed circle.
-/

open Set Metric Function Filter Topology
open Manifold (FramedSphere)
open Manifold.CircleSurgery (circleVector norm_circleVector retraction_smul retraction_coe)
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HandleCalculus

variable {Z M : ClosedFour}

/-- An injective positive local diffeomorphism off a closed set has a positive inverse. -/
theorem exists_positiveInverse [Nonempty Z.carrier] {A : Set Z.carrier} (hA : IsClosed A)
    {h : Z.carrier → M.carrier} (hi : InjOn h Aᶜ)
    (hl : ∀ z ∈ Aᶜ, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h z)
    (ho : ∀ z ∈ Aᶜ, Z.orientation.PreservesAt M.orientation h z) :
    ∃ i : M.carrier → Z.carrier, ∀ z ∈ Aᶜ, i (h z) = z ∧
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ i (h z) ∧
      M.orientation.PreservesAt Z.orientation i (h z) := by
  refine ⟨invFunOn h Aᶜ, fun z hz => ?_⟩
  have h₁ : ∀ y ∈ Aᶜ, invFunOn h Aᶜ (h y) = y := fun y hy => hi.leftInvOn_invFunOn hy
  have h₂ := Manifold.isLocalDiffeomorphAt_invFunOn hA.isOpen_compl hi hz (hl z hz)
  refine ⟨h₁ z hz, h₂, Manifold.Orientation.PreservesAt.of_comp_right (ho z hz)
    ((Z.orientation.preservesAt_id z).congr_of_eventuallyEq ?_)
    (h₂.contMDiffAt.mdifferentiableAt (by simp))
    ((hl z hz).contMDiffAt.mdifferentiableAt (by simp))⟩
  exact eventually_of_mem (hA.isOpen_compl.mem_nhds hz) fun y hy => (h₁ y hy).symm

/-- The core of the framed circle of a tube. -/
theorem core_framedCircle {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T) :
    (framedCircle hT).core = circleCore T := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(0, circleEquiv u), rfl, rfl⟩
  · rintro ⟨⟨a, θ⟩, rfl, rfl⟩
    exact ⟨circleEquiv.symm θ, congrArg (fun φ => T (0, φ)) (circleEquiv.apply_symm_apply θ)⟩

/-- **An exchange of a circle tube is a surgery along its framed circle.** -/
theorem isSurgery_of_isExchange {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
    {h : Z.carrier → M.carrier} (e : IsExchange Z M T F h) :
    (framedCircle e.circleTube).IsSurgery M.orientation := by
  have : Nonempty Z.carrier := ⟨T (0, 1)⟩
  obtain ⟨i, hi⟩ := exists_positiveInverse e.circleTube.isClosed_core e.injOn
    e.isLocalDiffeomorphAt e.preservesAt
  have hl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ (F ∘ Prod.swap) := fun q =>
    IsLocalDiffeomorphAt.comp (𝓡∂ 4) M.carrier ((Diffeomorph.prodComm (𝓡 2) (𝓡 2)
      (EuclideanSpace ℝ (Fin 2)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).isLocalDiffeomorph q)
      (e.sphereTube.isLocalDiffeomorph _)
  have hex : ∀ y ∈ (sphereCore F)ᶜ, ∃ z ∈ (circleCore T)ᶜ, h z = y := fun y hy =>
    e.exists_apply_eq hy
  refine ⟨i, sphereCore F, ⟨F ∘ Prod.swap, ?_, hl.contMDiff.contMDiffOn, fun q _ =>
    ((hl q).mfderivToContinuousLinearEquiv (by simp)).bijective, ?_, fun u v w θ hθ hw => ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · exact (e.sphereTube.injective.comp Prod.swap_injective).injOn
  · ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.swap, ⟨hq, mem_univ _⟩, congrArg F q.swap_swap⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.swap, hq.1, rfl⟩
  · have hne : (w : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      rw [hw]
      exact smul_ne_zero hθ.1.ne' (ne_zero_of_mem_unit_sphere v)
    have h₁ := e.map_tube w hne (circleEquiv u)
    have h₂ : Schoenflies.sphereRetraction 2 (w : EuclideanSpace ℝ (Fin 3)) = v := by
      rw [hw, retraction_smul hθ.1 (ne_zero_of_mem_unit_sphere v), retraction_coe]
    have h₃ : ‖(w : EuclideanSpace ℝ (Fin 3))‖ = θ := by
      rw [hw, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hθ.1.le]
    rw [h₂, h₃, circleVector_circleEquiv] at h₁
    show i (F (v, θ • (u : EuclideanSpace ℝ (Fin 2)))) = T (w, circleEquiv u)
    rw [← h₁]
    exact (hi _ fun hc => hne (e.circleTube.mem_core_iff.1 hc)).1
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, rfl⟩ := hex y hy
    exact (hi z hz).2.1
  · intro y hy y' hy' hyy
    obtain ⟨z, hz, rfl⟩ := hex y hy
    obtain ⟨z', hz', rfl⟩ := hex y' hy'
    rw [(hi z hz).1, (hi z' hz').1] at hyy
    rw [hyy]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hex y hy
    exact (hi z hz).2.2
  · rw [core_framedCircle]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hex y hy
      rwa [(hi z hz).1]
    · exact fun hz => ⟨h z, e.apply_notMem hz, (hi z hz).1⟩

/-- The exchange of the meridians, from a tube about a circle to one about a sphere. -/
def meridianSwap (p : CircleModel) : SphereModel :=
  (Schoenflies.sphereRetraction 2 p.1, ‖p.1‖ • circleVector p.2)

/-- The inverse exchange of the meridians. -/
def meridianSwapBack (q : SphereModel) : CircleModel :=
  (‖q.2‖ • (q.1 : EuclideanSpace ℝ (Fin 3)), circleEquiv (Schoenflies.sphereRetraction 1 q.2))

/-- The exchange undoes its inverse off the sphere. -/
theorem meridianSwap_back {q : SphereModel} (hq : q.2 ≠ 0) :
    meridianSwap (meridianSwapBack q) = q := by
  refine Prod.ext ((retraction_smul (norm_pos_iff.2 hq) (ne_zero_of_mem_unit_sphere q.1)).trans
    (retraction_coe q.1)) ?_
  show ‖‖q.2‖ • (q.1 : EuclideanSpace ℝ (Fin 3))‖ • circleVector (circleEquiv _) = q.2
  rw [circleVector_circleEquiv, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one,
    Schoenflies.coe_sphereRetraction hq, smul_inv_smul₀ (norm_ne_zero_iff.2 hq)]

/-- The inverse undoes the exchange off the circle. -/
theorem meridianSwapBack_swap {p : CircleModel} (hp : p.1 ≠ 0) :
    meridianSwapBack (meridianSwap p) = p := by
  have h : ‖‖p.1‖ • circleVector p.2‖ = ‖p.1‖ := by
    rw [norm_smul, norm_norm, norm_circleVector, mul_one]
  have h₀ : ‖p.1‖ • circleVector p.2 ≠ 0 := by
    rw [← norm_ne_zero_iff, h]
    exact norm_ne_zero_iff.2 hp
  refine Prod.ext ?_ ?_
  · show ‖‖p.1‖ • circleVector p.2‖ • (Schoenflies.sphereRetraction 2 p.1).1 = p.1
    rw [h, Schoenflies.coe_sphereRetraction hp, smul_inv_smul₀ (norm_ne_zero_iff.2 hp)]
  · have h₁ : Schoenflies.sphereRetraction 1 (‖p.1‖ • circleVector p.2) = circleEquiv.symm p.2 :=
      Subtype.ext (by
        rw [Schoenflies.coe_sphereRetraction h₀, h, inv_smul_smul₀ (norm_ne_zero_iff.2 hp)]
        rfl)
    exact (congrArg circleEquiv h₁).trans (circleEquiv.apply_symm_apply _)

/-- The exchange of the meridians is a local diffeomorphism off the circle. -/
theorem isLocalDiffeomorphAt_meridianSwap {p : CircleModel} (hp : p.1 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) ∞ meridianSwap p := by
  refine (Manifold.preservesAt_meridianSwap hp).isLocalDiffeomorphAt
    (BoundarylessManifold.isInteriorPoint' _) ?_
  filter_upwards [(isOpen_compl_singleton.preimage continuous_fst).mem_nhds hp] with q hq
  exact ((Manifold.contMDiffAt_sphereRetraction hq).comp q contMDiffAt_fst).prodMk
    ((((contDiffAt_norm ℝ hq).contMDiffAt).comp q contMDiffAt_fst).smul
      (Manifold.CircleSurgery.contMDiff_circleVector.contMDiffAt.comp q contMDiffAt_snd))

/-- **A surgery along the framed circle of a tube is an exchange of the tube.** -/
theorem exists_isExchange {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T)
    (hS : (framedCircle hT).IsSurgery M.orientation) :
    ∃ (F : SphereModel → M.carrier) (h : Z.carrier → M.carrier), IsExchange Z M T F h := by
  classical
  obtain ⟨i, B, ⟨g, hgi, hgs, hgb, hB, hgt⟩, hil, hii, hio, him⟩ := hS
  rw [core_framedCircle] at him
  have ho : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := isOpen_ball.prod isOpen_univ
  have hball : ∀ {q : SphereModel}, ‖q.2‖ < 1 → q.swap ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := fun hq =>
    ⟨mem_ball_zero_iff.2 hq, mem_univ _⟩
  have : Nonempty M.carrier := ⟨g (0, Schoenflies.sphereRetraction 2 0)⟩
  have hBc : IsClosed B := by
    rw [hB]
    refine ((isCompact_singleton.prod isCompact_univ).image_of_continuousOn
      (hgs.continuousOn.mono (prod_mono_left ?_))).isClosed
    exact singleton_subset_iff.2 (mem_ball_self one_pos)
  -- the inverse of the identification off the cores
  obtain ⟨h, hh⟩ := exists_positiveInverse hBc hii (fun y hy => hil ⟨y, hy⟩) hio
  have hz : ∀ z ∈ (circleCore T)ᶜ, i (h z) = z ∧ h z ∈ Bᶜ ∧
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h z ∧ Z.orientation.PreservesAt M.orientation h z :=
    fun z hz => by
      obtain ⟨y, hy, rfl⟩ := him.symm.subset hz
      exact ⟨congrArg i (hh y hy).1, (hh y hy).1.symm ▸ hy, (hh y hy).2⟩
  have hTc : ∀ p : CircleModel, p.1 ≠ 0 → T p ∈ (circleCore T)ᶜ := fun p hp hc =>
    hp (hT.mem_core_iff.1 hc)
  have hbk : ∀ q : SphereModel, q.2 ≠ 0 → (meridianSwapBack q).1 ≠ 0 := fun q hq =>
    smul_ne_zero (norm_ne_zero_iff.2 hq) (ne_zero_of_mem_unit_sphere q.1)
  -- the tube about the sphere: the handle, prolonged by the tube about the circle
  let F : SphereModel → M.carrier := fun q =>
    if q.2 = 0 then g q.swap else h (T (meridianSwapBack q))
  have hF₀ : ∀ q : SphereModel, q.2 = 0 → F q = g q.swap := fun q hq => if_pos hq
  have hF₁ : ∀ q : SphereModel, q.2 ≠ 0 → F q = h (T (meridianSwapBack q)) := fun q hq => if_neg hq
  have hFμ : ∀ p : CircleModel, p.1 ≠ 0 → F (meridianSwap p) = h (T p) := fun p hp => by
    rw [hF₁ _ (smul_ne_zero (norm_ne_zero_iff.2 hp) (norm_ne_zero_iff.1
      ((norm_circleVector p.2).trans_ne one_ne_zero))), meridianSwapBack_swap hp]
  have hFB : sphereCore F = B := by
    rw [hB]
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.swap, ⟨hq, mem_univ _⟩, (hF₀ q hq).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.swap, hq.1, hF₀ q.swap hq.1⟩
  have hFg : ∀ q : SphereModel, ‖q.2‖ < 1 → F q = g q.swap := fun q hq => by
    by_cases hq₀ : q.2 = 0
    · exact hF₀ q hq₀
    have hB' : g q.swap ∈ Bᶜ := fun hc => by
      rw [hB] at hc
      obtain ⟨q', hq', he⟩ := hc
      have h₁ := hgi ⟨by rw [hq'.1]; exact mem_closedBall_self zero_le_one, mem_univ _⟩
        ⟨ball_subset_closedBall (hball hq).1, mem_univ _⟩ he
      exact hq₀ ((congrArg Prod.fst h₁).symm.trans hq'.1)
    have h₁ := hgt (Schoenflies.sphereRetraction 1 q.2) q.1
      ⟨‖q.2‖ • (q.1 : EuclideanSpace ℝ (Fin 3)), by
        rw [mem_closedBall_zero_iff, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
        exact hq.le⟩ ‖q.2‖ ⟨norm_pos_iff.2 hq₀, hq.le⟩ rfl
    rw [Schoenflies.coe_sphereRetraction hq₀, smul_inv_smul₀ (norm_ne_zero_iff.2 hq₀)] at h₁
    rw [hF₁ q hq₀, ← (hh _ hB').1]
    exact congrArg h h₁.symm
  have hev : ∀ p : CircleModel, p.1 ≠ 0 → F ∘ meridianSwap =ᶠ[𝓝 p] h ∘ T := fun p hp =>
    eventually_of_mem ((isOpen_compl_singleton.preimage continuous_fst).mem_nhds hp) hFμ
  have hhT : ∀ p : CircleModel, p.1 ≠ 0 →
      IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (h ∘ T) p := fun p hp =>
    IsLocalDiffeomorphAt.comp (𝓡∂ 4) M.carrier (hT.isLocalDiffeomorph p) (hz _ (hTc p hp)).2.2.1
  have hFl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F := fun q => by
    by_cases hq : q.2 = 0
    · have hq₁ : ‖q.2‖ < 1 := by
        rw [hq, norm_zero]
        exact one_pos
      have hg : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ g q.swap :=
        Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          (BoundarylessManifold.isInteriorPoint' _)
          (eventually_of_mem (ho.mem_nhds (hball hq₁)) fun y hy =>
            hgs.contMDiffAt (ho.mem_nhds hy)) (hgb _ (hball hq₁))
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡∂ 4)
        M.carrier ((Diffeomorph.prodComm (𝓡 2) (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (EuclideanSpace ℝ (Fin 2)) ∞).isLocalDiffeomorph q) hg) ?_
      exact eventually_of_mem ((isOpen_lt (continuous_snd.norm) continuous_const).mem_nhds hq₁)
        fun y hy => (hFg y hy).symm
    · have := Manifold.isLocalDiffeomorphAt_of_comp_right
        (isLocalDiffeomorphAt_meridianSwap (hbk q hq))
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hhT _ (hbk q hq))
          (hev _ (hbk q hq)).symm)
      rwa [meridianSwap_back hq] at this
  have hFo : ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
      M.orientation F := by
    have := Manifold.connectedSpace_sphere 2
    have hp : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by simp
    have h₁ : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt
        M.orientation (F ∘ meridianSwap) (EuclideanSpace.single 0 1, 1) :=
      Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        (Manifold.Orientation.PreservesAt.comp (hz _ (hTc _ hp)).2.2.2 (hT.preserves _)
          ((hz _ (hTc _ hp)).2.2.1.contMDiffAt.mdifferentiableAt (by simp))
          (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))) (hev _ hp).symm
    exact Manifold.Orientation.preserves_of_connected hFl
      (Manifold.Orientation.PreservesAt.of_comp_right (Manifold.preservesAt_meridianSwap hp) h₁
        (hFl.contMDiff.mdifferentiableAt (by simp))
        ((isLocalDiffeomorphAt_meridianSwap hp).contMDiffAt.mdifferentiableAt (by simp)))
  have hFi : Injective F := fun q q' h' => by
    have hmem : ∀ q : SphereModel, q.2 = 0 ↔ F q ∈ B := fun q => by
      refine ⟨fun hq => hFB.subset ⟨q, hq, rfl⟩, fun hc => ?_⟩
      by_contra hq
      rw [hF₁ q hq] at hc
      exact (hz _ (hTc _ (hbk q hq))).2.1 hc
    by_cases hq : q.2 = 0
    · have hq' : q'.2 = 0 := (hmem q').2 (h' ▸ (hmem q).1 hq)
      rw [hF₀ q hq, hF₀ q' hq'] at h'
      exact Prod.swap_injective (hgi ⟨by
        rw [Prod.fst_swap, hq]; exact mem_closedBall_self zero_le_one, mem_univ _⟩ ⟨by
        rw [Prod.fst_swap, hq']; exact mem_closedBall_self zero_le_one, mem_univ _⟩ h')
    · have hq' : q'.2 ≠ 0 := fun hq' => hq ((hmem q).2 (h' ▸ (hmem q').1 hq'))
      rw [hF₁ q hq, hF₁ q' hq'] at h'
      have h₁ := congrArg i h'
      rw [(hz _ (hTc _ (hbk q hq))).1, (hz _ (hTc _ (hbk q' hq'))).1] at h₁
      rw [← meridianSwap_back hq, hT.injective h₁, meridianSwap_back hq']
  refine ⟨F, h, hT, ⟨hFl, hFi, hFo⟩, fun z hc => (hz z hc).2.2.1, fun z hc => (hz z hc).2.2.2,
    fun z hc z' hc' h' => ?_, ?_, fun a ha θ => (hFμ (a, θ) ha).symm⟩
  · rw [← (hz z hc).1, h', (hz z' hc').1]
  · rw [hFB]
    ext y
    constructor
    · rintro ⟨z, hc, rfl⟩
      exact (hz z hc).2.1
    · exact fun hy => ⟨i y, him.subset ⟨y, hy, rfl⟩, (hh y hy).1⟩

/-- **The exchanges along a circle tube are the surgeries along its framed circle.** -/
theorem isSurgery_framedCircle_iff {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T) :
    (FramedSphere.sphere 1 3 finrank_euclideanSpace_fin.symm (framedCircle hT)).IsSurgery
        M.orientation ↔
      ∃ (F : SphereModel → M.carrier) (h : Z.carrier → M.carrier), IsExchange Z M T F h :=
  ⟨exists_isExchange hT, fun ⟨_, _, e⟩ => isSurgery_of_isExchange e⟩

end Published2.Links.HandleCalculus
