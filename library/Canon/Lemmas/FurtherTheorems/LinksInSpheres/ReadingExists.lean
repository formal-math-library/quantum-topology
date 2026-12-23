/-
A surface in a bordism of 3-spheres is read as a link cobordism of space.
-/
import Canon.Lemmas.Bordism.FlowLine
import Canon.Lemmas.FloerLinks.BallCoordinates.SlabCobordism
import Canon.Lemmas.FloerLinks.BallCoordinates.SurfacePairs
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SeenLink
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ShellChange
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SurfaceReading
import Canon.FurtherTheorems.LinksInSpheres.Cobordism

/-!
# Readings exist

In product coordinates of a link cobordism that are the collars near both ends, some point of the
sphere misses the surface at all heights, and for a chart of the sphere less such a point the
surface is read as a link cobordism of space between the links seen at the two ends.

## Main results

* `FurtherTheorems.LinksInSpheres.isOpen_off`, `FurtherTheorems.LinksInSpheres.dense_off`: the points
  that miss the surface at all heights.
* `FurtherTheorems.LinksInSpheres.exists_isReadIn`: the surface is read as a link cobordism.
-/

open BordismB FoamCat Set Manifold Function Metric Module FloerLinks FloerLinks.Ball
open Lasagna.GlTwo (R3)
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

section End

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]

/-- The differential of a collar at an end, in coordinates: the collar direction and the velocity
of a curve in the end. -/
theorem mfderiv_collar_read {c : EuclideanHalfSpace 1 × A → Z} {γ : ℝ → A} {s : ℝ}
    (hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c (halfLineMk 0, γ s))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ s) {J : Z → E₄}
    (hJ : MDifferentiable (𝓡∂ 4) (𝓡 4) J) {G : R3 × ℝ → E₄} {ℓ : ℝ → R3} {ℓ' : R3}
    (hℓ : HasDerivAt ℓ ℓ' s) {t₀ σ : ℝ} (hG : DifferentiableAt ℝ G (ℓ s, t₀)) {φ : ℝ → ℝ}
    {S : Set ℝ} (hφ : HasDerivWithinAt φ σ S t₀) (hφS : ∀ t ∈ S, 0 ≤ φ t) (ht₀ : t₀ ∈ S)
    (hφ₀ : φ t₀ = 0) (hu : UniqueDiffWithinAt ℝ S t₀)
    (hcol : ∀ t ∈ S, J (c (halfLineMk (φ t), γ s)) = G (ℓ s, t))
    (hcur : ∀ r, J (c (halfLineMk 0, γ r)) = G (ℓ r, t₀)) :
    (mfderiv (𝓡∂ 4) (𝓡 4) J (c (halfLineMk 0, γ s)) (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c
      (halfLineMk 0, γ s) (EuclideanSpace.single (0 : Fin 1) σ, (0 : EuclideanSpace ℝ (Fin 3)))) :
        E₄) = fderiv ℝ G (ℓ s, t₀) (0, 1) ∧
    (mfderiv (𝓡∂ 4) (𝓡 4) J (c (halfLineMk 0, γ s)) (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c
      (halfLineMk 0, γ s) ((0 : EuclideanSpace ℝ (Fin 1)), mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ))) :
        E₄) = fderiv ℝ G (ℓ s, t₀) (ℓ', 0) := by
  set D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] E₄ :=
    (mfderiv (𝓡∂ 4) (𝓡 4) J (c (halfLineMk 0, γ s))).comp
      (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c (halfLineMk 0, γ s)) with hD
  have hd : ∀ x : EuclideanHalfSpace 1 × A, x = (halfLineMk 0, γ s) →
      HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) (J ∘ c) x D := fun x hx => by
    rw [hx]
    exact (hJ _).hasMFDerivAt.comp _ hc.hasMFDerivAt
  constructor
  · have h1 := (hasMFDerivWithinAt_halfLineMk_comp hφ hφS ht₀).prodMk
      (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (γ s) S t₀)
    have h2 : HasFDerivWithinAt (fun t => J (c (halfLineMk (φ t), γ s)))
        (D.comp (((1 : ℝ →L[ℝ] ℝ).smulRight
          (σ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod 0)) S t₀ :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
        ((hd _ (by rw [hφ₀])).comp_hasMFDerivWithinAt t₀ h1)
    have h3 := (hG.hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_const t₀ (ℓ s)).prodMk (hasDerivAt_id t₀))).hasDerivWithinAt (s := S)
    have h4 := hu.eq_deriv _ ((HasFDerivWithinAt.hasDerivWithinAt (𝕜 := ℝ) (F := E₄)
      h2).congr_of_mem (fun t ht => (hcol t ht).symm) ht₀) h3
    have h5 : ((EuclideanSpace.single (0 : Fin 1) σ, 0) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) =
        (((1 : ℝ →L[ℝ] ℝ).smulRight (σ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod 0) 1 := by
      refine Prod.ext ?_ rfl
      ext i
      rw [Subsingleton.elim i 0]
      simp
    exact (congrArg D h5).trans h4
  · have h1 := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 1) (halfLineMk 0) s).prodMk
      hγ.hasMFDerivAt
    have h2 : HasFDerivAt (fun r => J (c (halfLineMk 0, γ r))) (D.comp
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s))) s :=
      hasMFDerivAt_iff_hasFDerivAt.1
        (HasMFDerivAt.comp (f := fun r => (halfLineMk 0, γ r)) s (hd _ rfl) h1)
    have h3 := hG.hasFDerivAt.comp_hasDerivAt s (hℓ.prodMk (hasDerivAt_const s t₀))
    exact ((HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := E₄) h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => (hcur r).symm)).unique h3

end End

/-- Stereographic projection is a chart of the sphere less the pole. -/
theorem isSphereChart_stereoInv : IsSphereChart Knot.spherePole Knot.stereoInv :=
  ⟨Knot.contMDiff_stereoInv, Knot.stereoInv_injective, Knot.range_stereoInv_eq_compl_pole,
    Knot.preserves_stereoInv⟩

/-- The chart of the sphere and the level as a chart of four-space. -/
def slabPolar {q : S₃} {τ : R3 → S₃} (hτ : IsSphereChart q τ) :
    OpenPartialHomeomorph (R3 × ℝ) E₄ where
  toFun v := polarPoint τ v.swap
  invFun y := (polarChart τ y).swap
  source := {v | -1 < v.2}
  target := polarDomain q
  map_source' v hv := polarPoint_mem_polarDomain (p := v.swap) hτ hv
  map_target' y hy := by
    have := norm_pos_iff.2 hy.1
    show -1 < 2 * ‖y‖ - 1
    linarith
  left_inv' v hv := congrArg Prod.swap (polarChart_polarPoint (p := v.swap) hτ hv)
  right_inv' y hy := polarPoint_polarChart hτ hy
  open_source := isOpen_lt continuous_const continuous_snd
  open_target := isOpen_polarDomain q
  continuousOn_toFun := ((contDiff_polarPoint hτ.1).continuous.comp continuous_swap).continuousOn
  continuousOn_invFun := continuous_swap.comp_continuousOn (contDiffOn_polarChart hτ).continuousOn

/-- This chart is differentiable. -/
theorem differentiable_slabPolar {q : S₃} {τ : R3 → S₃} (hτ : IsSphereChart q τ) :
    Differentiable ℝ (slabPolar hτ) := fun v =>
  ((contDiff_polarPoint hτ.1).differentiable (by simp) _).comp v
    (ContinuousLinearEquiv.prodComm ℝ R3 ℝ).differentiableAt

/-- This chart has bijective differentials. -/
theorem bijective_fderiv_slabPolar {q : S₃} {τ : R3 → S₃} (hτ : IsSphereChart q τ) {v : R3 × ℝ}
    (hv : -1 < v.2) : Bijective (fderiv ℝ (slabPolar hτ) v) := by
  let σ : (R3 × ℝ) ≃L[ℝ] ℝ × R3 := ContinuousLinearEquiv.prodComm ℝ R3 ℝ
  show Bijective (fderiv ℝ (polarPoint τ ∘ σ) v)
  rw [fderiv_comp v ((contDiff_polarPoint hτ.1).differentiable (by simp) _) σ.differentiableAt,
    σ.fderiv]
  exact (bijective_fderiv_polarPoint hτ (p := σ v) hv).comp σ.bijective

/-- The differential of a map into the slab, read in four-space. -/
theorem mfderiv_toShell_read {M N : ClosedOrientedManifold 3} {W : BordismB M N}
    {Θ : S₃ × ℝ → W.carrier} {Φ : W.carrier → S₃ × ℝ}
    (hΘ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ Icc 0 1))
    (hΦ : IsSlabInverse Θ Φ) {q : S₃} {τ : R3 → S₃} (hτ : IsSphereChart q τ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V → R3 × ℝ} {v : V}
    (hφ : DifferentiableAt ℝ φ v) (ht : (φ v).2 ∈ Ioo (0 : ℝ) 1) (u : V) :
    (mfderiv (𝓡∂ 4) (𝓡 4) (toShell Φ) (Θ (τ (φ v).1, (φ v).2))
      (mfderiv 𝓘(ℝ, V) (𝓡∂ 4) (fun w => Θ (τ (φ w).1, (φ w).2)) v u) : E₄) =
        fderiv ℝ (slabPolar hτ) (φ v) (fderiv ℝ φ v u) := by
  set G : V → W.carrier := fun w => Θ (τ (φ w).1, (φ w).2)
  have hG : MDifferentiableAt 𝓘(ℝ, V) (𝓡∂ 4) G v :=
    (mdifferentiableAt_slab hΘ hτ ht).comp v hφ.mdifferentiableAt
  have hev : toShell Φ ∘ G =ᶠ[𝓝 v] slabPolar hτ ∘ φ := by
    filter_upwards [hφ.continuousAt.preimage_mem_nhds
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds (show φ v ∈ Prod.snd ⁻¹' Ioo 0 1 from ht))]
      with w hw
    exact toShell_apply hΦ _ (Ioo_subset_Icc_self hw)
  have h : mfderiv 𝓘(ℝ, V) (𝓡 4) (toShell Φ ∘ G) v =
      (mfderiv (𝓡∂ 4) (𝓡 4) (toShell Φ) (G v)).comp (mfderiv 𝓘(ℝ, V) (𝓡∂ 4) G v) :=
    mfderiv_comp v ((contMDiff_toShell hΦ _).mdifferentiableAt (by simp)) hG
  rw [hev.mfderiv_eq, mfderiv_eq_fderiv, fderiv_comp v (differentiable_slabPolar hτ _) hφ] at h
  exact (DFunLike.congr_fun h u).symm

variable {X Y : LinkInSphere}

/-- A link seen in space has the seen points. -/
theorem IsLinkSeen.mem_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {T : Set (TangentBundle (𝓡 3) M)} {h : R3 → M}
    {n : ℕ} {L : Knot.Link (𝓡 3) R3 n}
    (hL : IsLinkSeen T h L) (hh : Injective h) (x : R3) :
    h x ∈ Bundle.TotalSpace.proj '' T ↔ x ∈ L.carrier := by
  rw [hL]
  constructor
  · rintro ⟨_, ⟨i, s, a, -, rfl⟩, e⟩
    exact mem_iUnion.2 ⟨i, s, hh e⟩
  · intro hx
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, ⟨i, s, 1, one_pos, rfl⟩, rfl⟩

/-- Points of the sphere near one that misses the surface at all heights miss it too. -/
theorem isOpen_off {M N : ClosedOrientedManifold 3} {W : BordismB M N}
    (C : OrientedSurface (𝓡∂ 4) W.carrier) {f : S₃ → M.carrier} {g : S₃ → N.carrier}
    {Θ : S₃ × ℝ → W.carrier} {Φ : W.carrier → S₃ × ℝ} (hΘ : IsSlabChart W f g Θ)
    (hΦ : IsSlabInverse Θ Φ) : IsOpen {q | ∀ t ∈ Icc (0 : ℝ) 1, Θ (q, t) ∉ C.carrier} := by
  obtain ⟨S, _, _, _, _, _, _, ι, hι, -, -, hcar, -, -⟩ := C.exists_parametrization'
  have hK : IsCompact ((fun w => (Φ w).1) '' C.carrier) :=
    (hcar ▸ isCompact_range hι.continuous : IsCompact C.carrier).image
      (continuous_fst.comp hΦ.contMDiff.continuous)
  convert hK.isClosed.isOpen_compl using 1
  ext q
  refine ⟨fun hq ⟨w, hw, hwq⟩ => ?_, fun hq t ht hw => hq ⟨_, hw, ?_⟩⟩
  · obtain ⟨⟨p, t⟩, hpt, rfl⟩ := hΘ.surjOn (mem_univ w)
    obtain rfl : p = q := (congrArg Prod.fst (hΦ.leftInvOn hpt)).symm.trans hwq
    exact hq t hpt.2 hw
  · exact congrArg Prod.fst (hΦ.leftInvOn ⟨mem_univ q, ht⟩)

/-- **Everywhere on the sphere some points miss the surface at all heights.** -/
theorem dense_off {M N : ClosedOrientedManifold 3} {W : BordismB M N}
    (C : OrientedSurface (𝓡∂ 4) W.carrier) {Θ : S₃ × ℝ → W.carrier} {Φ : W.carrier → S₃ × ℝ}
    (hΦ : IsSlabInverse Θ Φ) : Dense {q | ∀ t ∈ Icc (0 : ℝ) 1, Θ (q, t) ∉ C.carrier} := by
  obtain ⟨S, _, _, _, _, _, _, ι, hι, -, -, hcar, -, -⟩ := C.exists_parametrization'
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have : IsManifold ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 1 (S × ℝ) := IsManifold.of_le (n := ∞) (by simp)
  have hG : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 4) 1 fun q : S × ℝ => q.2 • toShell Φ (ι q.1) :=
    contMDiff_snd.smul ((((contMDiff_toShell hΦ).comp hι).of_le (by simp)).comp contMDiff_fst)
  refine dense_iff_inter_open.2 fun U hU ⟨p, hp⟩ => ?_
  obtain ⟨x, ⟨hx0, hxU⟩, hx⟩ := (dense_compl_image_of_contMDiffOn (isOpen_univ (X := S × ℝ))
    hG.contMDiffOn (by simp)).inter_open_nonempty ({0}ᶜ ∩ LinkedBall.radialDir ⁻¹' U)
    (LinkedBall.contMDiffOn_radialDir.continuousOn.isOpen_inter_preimage isOpen_compl_singleton hU)
    ⟨p, ne_zero_of_mem_unit_sphere p, by
      have h := LinkedBall.radialDir_smul p one_pos
      rw [one_smul] at h
      rwa [mem_preimage, h]⟩
  refine ⟨LinkedBall.radialDir x, hxU, fun t ht h => hx ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, ι s = Θ (LinkedBall.radialDir x, t) := (hcar ▸ h :)
  refine ⟨(s, ‖x‖ / (1 / 2 + 1 / 2 * t)), mem_univ _, ?_⟩
  show (‖x‖ / (1 / 2 + 1 / 2 * t)) • toShell Φ (ι s) = x
  have hr : 1 / 2 + 1 / 2 * t ≠ 0 := by linarith [ht.1]
  rw [hs, toShell_apply hΦ _ ht, shellAt, LinkedBall.coe_radialDir hx0, smul_smul, smul_smul,
    div_mul_cancel₀ _ hr, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0), one_smul]

/-- **Readings exist.** -/
theorem exists_isReadIn (C : OrientedCobordism X Y) {f : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ X.sphere.carrier}
    {g : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier} {Θ : S₃ × ℝ → C.space.carrier}
    {Φ : C.space.carrier → S₃ × ℝ} (hΘ : IsSlabChart C.space f g Θ)
    (hcol : IsCollaredChart C.space f g Θ) (hΦ : IsSlabInverse Θ Φ) {q : S₃} {τ : R3 → S₃}
    (hτ : IsSphereChart q τ) (hq : ∀ t ∈ Icc (0 : ℝ) 1, Θ (q, t) ∉ C.surface.carrier) {m n : ℕ}
    {K : Knot.Link (𝓡 3) R3 m} {K' : Knot.Link (𝓡 3) R3 n}
    (hK : IsLinkSeen X.link.tangents (fun x => f (τ x)) K)
    (hK' : IsLinkSeen Y.link.tangents (fun x => g (τ x)) K') :
    ∃ S : Knot.LinkCobordism K K', IsReadIn C.surface Θ τ S := by
  set J := toShell Φ
  have hJ := contMDiff_toShell hΦ
  have hJi := injective_toShell hΘ hΦ
  obtain ⟨F, B, P, hFc, hF, hB, hBF, hP, hpar⟩ := exists_readSurface C.surface hJ hJi
    (injective_mfderiv_toShell hΘ hΦ)
  have hMΘ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, slabPolar hτ (x, t) = J (Θ (τ x, t)) := fun x t ht =>
    (toShell_apply hΦ (τ x) ht).symm
  have hmem : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      (slabPolar hτ (x, t) ∈ F ↔ Θ (τ x, t) ∈ C.surface.carrier) := fun x t ht => by
    rw [hMΘ x t ht, hF]
    exact hJi.mem_set_image
  obtain ⟨ε₀, hε₀, hcol⟩ := hcol
  obtain ⟨ε₁, hε₁, hin⟩ := C.incoming'
  obtain ⟨ε₂, hε₂, hout⟩ := C.outgoing'
  set ε := min (min ε₀ (1 / 2)) (min ε₁ ε₂)
  have hε : 0 < ε := by positivity
  have hε' : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεc : ∀ {t : ℝ}, t < ε → t < ε₀ ∧ t < ε₁ ∧ t < ε₂ := fun ht =>
    ⟨ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hhalf : ∀ {t : ℝ}, 0 ≤ t → (halfLineMk t).1 0 = t := fun ht => halfLineCoord_mk_of_nonneg ht
  have hcov : ∀ z ∈ F, ∃ x, ∃ t ∈ Icc (0 : ℝ) 1, slabPolar hτ (x, t) = z := fun z hz => by
    rw [hF] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hΘ.surjOn (mem_univ y)
    obtain ⟨x, rfl⟩ : p ∈ range τ := by
      rw [hτ.2.2.1]
      exact fun h => hq t ht (by obtain rfl : p = q := h; exact hy)
    exact ⟨x, t, ht, hMΘ x t ht⟩
  have hBt : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, slabPolar hτ (x, t) ∉ B := fun x t ht h => by
    have hD : (τ x, t) ∈ (univ ×ˢ Icc 0 1 : Set (S₃ × ℝ)) := ⟨mem_univ _, Ioo_subset_Icc_self ht⟩
    rw [hMΘ x t (Ioo_subset_Icc_self ht), hB, hJi.mem_set_image, C.boundary_surface',
      C.space.boundary_eq, C.space.image_inCollar_zero, C.space.image_outCollar_zero] at h
    rcases h.2 with ⟨y, hy⟩ | ⟨y, hy⟩
    · have h0 := hΘ.bottom (f.symm y)
      rw [f.apply_symm_apply] at h0
      exact ht.1.ne (congrArg Prod.snd (hΘ.injOn ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩ hD
        (h0.trans hy)))
    · have h1 := hΘ.top (g.symm y)
      rw [g.apply_symm_apply] at h1
      exact ht.2.ne (congrArg Prod.snd (hΘ.injOn ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩ hD
        (h1.trans hy))).symm
  have hbot : ∀ x, ∀ t ∈ Ico 0 ε, (slabPolar hτ (x, t) ∈ F ↔ x ∈ K.carrier) := fun x t ht => by
    rw [hmem x t ⟨ht.1, by linarith [ht.2]⟩, (hcol (τ x) t ⟨ht.1, (hεc ht.2).1⟩).1,
      (hin _ ((hhalf ht.1).trans_lt (hεc ht.2).2.1)).1]
    exact hK.mem_iff (f.injective.comp hτ.2.1) x
  have htop : ∀ x, ∀ t ∈ Ioc (1 - ε) 1,
      (slabPolar hτ (x, t) ∈ F ↔ x ∈ K'.carrier) := fun x t ht => by
    have h0 : 0 ≤ 1 - t := by linarith [ht.2]
    have h1 : 1 - t < ε := by linarith [ht.1]
    have h := (hcol (τ x) (1 - t) ⟨h0, (hεc h1).1⟩).2
    rw [sub_sub_cancel] at h
    rw [hmem x t ⟨by linarith, ht.2⟩, h, (hout _ ((hhalf h0).trans_lt (hεc h1).2.2)).1]
    exact hK'.mem_iff (g.injective.comp hτ.2.1) x
  have hbot' : ∀ i s, (slabPolar hτ (K i s, 0), fderiv ℝ (slabPolar hτ) (K i s, 0) (0, 1),
      fderiv ℝ (slabPolar hτ) (K i s, 0) (deriv (K i) s, 0)) ∈ P := fun i s => by
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun r => f (τ (K i r))) s :=
      ((f.contMDiff.comp (hτ.1.comp (K.contMDiff i))) s).mdifferentiableAt (by simp)
    obtain ⟨h1, h2⟩ := mfderiv_collar_read (c := C.space.inCollar) (γ := fun r => f (τ (K i r)))
      (s := s) ((C.space.isLocalDiffeomorph_inCollar _).contMDiffAt.mdifferentiableAt (by simp)) hγ
      (hJ.mdifferentiable (by simp)) (((K.contDiff i).differentiable (by simp)) s).hasDerivAt
      (differentiable_slabPolar hτ _) (φ := id) (S := Ico 0 ε) (hasDerivWithinAt_id 0 _)
      (fun t ht => ht.1) ⟨le_rfl, hε⟩ rfl (uniqueDiffOn_Ico 0 ε 0 ⟨le_rfl, hε⟩)
      (fun t ht => by
        rw [hMΘ _ t ⟨ht.1, by linarith [ht.2]⟩, (hcol _ t ⟨ht.1, (hεc ht.2).1⟩).1]
        rfl) fun r => by rw [hMΘ _ 0 (left_mem_Icc.2 zero_le_one), hΘ.bottom]
    have h3 := (hin (halfLineMk 0) ((hhalf le_rfl).trans_lt hε₁)).2
      ⟨f (τ (K i s)), mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => f (τ (K i r))) s (1 : ℝ)⟩
      (hK ▸ ⟨i, s, 1, one_pos, by rw [one_smul]⟩)
    refine mem_of_eq_of_mem (Prod.ext ?_ (Prod.ext h1.symm h2.symm)) ((hP _ _ _).1 h3)
    rw [hMΘ _ 0 (left_mem_Icc.2 zero_le_one), hΘ.bottom]
  have htop' : ∀ i s, (slabPolar hτ (K' i s, 1), fderiv ℝ (slabPolar hτ) (K' i s, 1) (0, 1),
      fderiv ℝ (slabPolar hτ) (K' i s, 1) (deriv (K' i) s, 0)) ∈ P := fun i s => by
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun r => g (τ (K' i r))) s :=
      ((g.contMDiff.comp (hτ.1.comp (K'.contMDiff i))) s).mdifferentiableAt (by simp)
    obtain ⟨h1, h2⟩ := mfderiv_collar_read (c := C.space.outCollar) (γ := fun r => g (τ (K' i r)))
      (s := s) ((C.space.isLocalDiffeomorph_outCollar _).contMDiffAt.mdifferentiableAt (by simp)) hγ
      (hJ.mdifferentiable (by simp)) (((K'.contDiff i).differentiable (by simp)) s).hasDerivAt
      (differentiable_slabPolar hτ _) (φ := fun t => 1 - t) (σ := -1) (S := Ioc (1 - ε) 1)
      ((hasDerivAt_id (1 : ℝ)).const_sub 1).hasDerivWithinAt
      (fun t ht => sub_nonneg.2 ht.2) ⟨by linarith, le_rfl⟩ (sub_self 1)
      (uniqueDiffOn_Ioc (1 - ε) 1 1 ⟨by linarith, le_rfl⟩)
      (fun t ht => by
        have h := (hcol (τ (K' i s)) (1 - t) ⟨sub_nonneg.2 ht.2, (hεc (by linarith [ht.1])).1⟩).2
        rw [sub_sub_cancel] at h
        rw [hMΘ _ t ⟨by linarith [ht.1], ht.2⟩, h])
      fun r => by rw [hMΘ _ 1 (right_mem_Icc.2 zero_le_one), hΘ.top]
    have h3 := (hout (halfLineMk 0) ((hhalf le_rfl).trans_lt hε₂)).2
      ⟨g (τ (K' i s)), mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => g (τ (K' i r))) s (1 : ℝ)⟩
      (hK' ▸ ⟨i, s, 1, one_pos, by rw [one_smul]⟩)
    refine mem_of_eq_of_mem (Prod.ext ?_ (Prod.ext h1.symm h2.symm)) ((hP _ _ _).1 h3)
    rw [hMΘ _ 1 (right_mem_Icc.2 zero_le_one), hΘ.top]
  obtain ⟨S, hS, hSφ⟩ := LinkedBall.exists_linkCobordism_of_slab (M := slabPolar hτ) hpar
    ((contDiff_polarPoint hτ.1).comp (ContinuousLinearEquiv.prodComm ℝ R3 ℝ).contDiff).contDiffOn
    ((ContinuousLinearEquiv.prodComm ℝ ℝ R3).contDiff.comp_contDiffOn (contDiffOn_polarChart hτ))
    (fun v hv => bijective_fderiv_slabPolar hτ hv)
    (fun x t ht => show -1 < t by linarith [ht.1]) hFc hcov hBt hε hε' hbot htop hbot' htop'
  refine ⟨S, ⟨fun x t ht => (hS x t ht).trans (hmem x t ht), fun V φ hφ v hv ht => ?_⟩⟩
  have hd := mfderiv_toShell_read hΘ.contMDiffOn hΦ hτ (hφ.differentiableAt hv) ht
  exact (hP _ _ _).2 (mem_of_eq_of_mem (Prod.ext (hMΘ _ _ (Ioo_subset_Icc_self ht)).symm
    (Prod.ext (hd (0, 1)) (hd (1, 0)))) (hSφ V φ hφ v hv ht))

end FurtherTheorems.LinksInSpheres

end
