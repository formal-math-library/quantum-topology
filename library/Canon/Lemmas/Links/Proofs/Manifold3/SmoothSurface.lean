/-
Smooth surfaces of three-space, by slice charts and by parametrised patches.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Manifold3.WeakReducibility
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Smooth surfaces by slice charts and by patches

A smooth surface without boundary is defined twice in the library.  `Manifold3.IsSmoothSurface`
takes a subset of a smooth three-manifold and asks for charts of the manifold in which the subset
is the plane of the first two coordinates.  `Canon.IsSmoothSurface` takes a subset of a normed space
and asks for patches: injective immersions of the whole plane into the subset which carry open sets
to relatively open sets.  Both make sense for subsets of Euclidean three-space, where they agree.

## Main results

* `Published.Links.SmoothSurface.isSmoothSurface_iff`: the definitions agree in Euclidean
  three-space.
* `Published.Links.SmoothSurface.isSmoothSurface_iff_image`: the same in every three-dimensional
  normed space.
* `Published.Links.SmoothSurface.isSmoothSurface_iff_exists_chart`: in a three-manifold the surfaces
  are the subsets which are covered by charts that show a surface of three-space.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.SmoothSurface

/-- The first two coordinates of a point of space, as a complex number. -/
def planePart : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1))

/-- The inclusion of the plane in space as the plane of the first two coordinates. -/
def planeIncl : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM, 0])

/-- The inclusion of the plane keeps the first two coordinates. -/
theorem planePart_planeIncl (w : ℂ) : planePart (planeIncl w) = w := by
  apply Complex.ext <;> simp [planePart, planeIncl]

/-- The last coordinate vanishes on the included plane. -/
theorem planeIncl_apply_two (w : ℂ) : planeIncl w 2 = 0 := by
  simp [planeIncl]

/-- The model plane is where the last coordinate vanishes. -/
theorem mem_coordPlane_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ TopManifold.coordPlane 3 2 ↔ y 2 = 0 := by
  refine ⟨fun h => h 2 le_rfl, fun h i hi => ?_⟩
  obtain rfl : i = 2 := Fin.ext (by have := i.2; simp only [Fin.val_two]; omega)
  exact h

/-- A point of the model plane is recovered from its first two coordinates. -/
theorem planeIncl_planePart {y : EuclideanSpace ℝ (Fin 3)} (hy : y 2 = 0) :
    planeIncl (planePart y) = y := by
  ext i
  fin_cases i
  · simp [planePart, planeIncl]
  · simp [planePart, planeIncl]
  · exact (planeIncl_apply_two _).trans hy.symm

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- A chart of space in which a subset is the plane gives patches of the subset through each of
its points in the chart. -/
theorem exists_patch
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∞)
    (himg : Φ '' (Φ.source ∩ S) = Φ.target ∩ TopManifold.coordPlane 3 2)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Φ.source) (hxS : x ∈ S) : ∃ φ : Canon.SurfacePatch S, x ∈ range φ.toFun := by
  have hmem : Φ x ∈ Φ.target ∩ TopManifold.coordPlane 3 2 := himg.subset ⟨x, ⟨hx, hxS⟩, rfl⟩
  set c := planePart (Φ x) with hc
  have ha : planeIncl c = Φ x := planeIncl_planePart (mem_coordPlane_iff.1 hmem.2)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (Φ.open_target.preimage planeIncl.continuous) c
    (by rw [mem_preimage, ha]; exact hmem.1)
  have hχ := Canon.IsPlaneEmbedding.univBall c r
  set χ := OpenPartialHomeomorph.univBall c r
  have hχt : ∀ z, planeIncl (χ z) ∈ Φ.target := fun z => hball (by
    rw [← OpenPartialHomeomorph.univBall_target c hr]
    exact χ.map_source (by simp [χ]))
  have hright : ∀ z, Φ (Φ.symm (planeIncl (χ z))) = planeIncl (χ z) := fun z =>
    Φ.right_inv (hχt z)
  have hS : ∀ q ∈ Φ.target ∩ TopManifold.coordPlane 3 2, Φ.symm q ∈ Φ.source ∩ S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := himg.superset hq
    rwa [show Φ.symm (Φ p) = p from Φ.left_inv hp.1]
  have hplane : ∀ w, planeIncl w ∈ TopManifold.coordPlane 3 2 := fun w =>
    mem_coordPlane_iff.2 (planeIncl_apply_two w)
  have hsmooth : ContDiff ℝ ∞ fun z => Φ.symm (planeIncl (χ z)) :=
    contDiff_iff_contDiffAt.2 fun z =>
      ((Φ.contMDiffOn_invFun.contDiffOn).contDiffAt (Φ.open_target.mem_nhds (hχt z))).comp z
        (planeIncl.contDiff.comp hχ.contDiff).contDiffAt
  refine ⟨{ toFun := fun z => Φ.symm (planeIncl (χ z))
            contDiff := hsmooth
            injective := ?_
            injective_fderiv := fun z => ?_
            mem := fun z => (hS _ ⟨hχt z, hplane _⟩).2
            exists_open_image := fun U hU => ?_ }, 0, ?_⟩
  · intro z w h
    have h1 := congrArg Φ h
    simp only [hright] at h1
    have h2 := congrArg planePart h1
    rw [planePart_planeIncl, planePart_planeIncl] at h2
    exact hχ.injective h2
  · have hΦ : ContDiffAt ℝ ∞ Φ (Φ.symm (planeIncl (χ z))) :=
      (Φ.contMDiffOn_toFun.contDiffOn).contDiffAt
        (Φ.open_source.mem_nhds (hS _ ⟨hχt z, hplane _⟩).1)
    refine Canon.injective_fderiv_of_comp (g := planePart ∘ Φ) (h := χ)
      (hsmooth.differentiable (by simp) z)
      (planePart.differentiableAt.comp _ (hΦ.differentiableAt (by simp)))
      (Eventually.of_forall fun w => ?_) (hχ.injective_fderiv z)
    simp only [comp_apply, hright, planePart_planeIncl]
  · refine ⟨Φ.source ∩ Φ ⁻¹' (planePart ⁻¹' (χ '' U)),
      Φ.toOpenPartialHomeomorph.isOpen_inter_preimage
        ((hχ.isOpenMap U hU).preimage planePart.continuous), ?_⟩
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h := hS _ ⟨hχt z, hplane (χ z)⟩
      refine ⟨h.2, h.1, z, hz, ?_⟩
      rw [hright, planePart_planeIncl]
    · rintro ⟨hqS, hq, z, hz, hzq⟩
      refine ⟨z, hz, ?_⟩
      have h2 := mem_coordPlane_iff.1 (himg.subset ⟨q, ⟨hq, hqS⟩, rfl⟩).2
      simp only [hzq, planeIncl_planePart h2]
      exact Φ.left_inv hq
  · simp only [χ, OpenPartialHomeomorph.univBall_apply_zero, ha]
    exact Φ.left_inv hx

/-- A patch of a subset of space gives, at each of its points, a chart of space in which the
subset is the plane. -/
theorem exists_chart (φ : Canon.SurfacePatch S) (z : ℂ) :
    ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∞,
      φ z ∈ Φ.source ∧ Φ '' (Φ.source ∩ S) = Φ.target ∩ TopManifold.coordPlane 3 2 := by
  -- a vector transverse to the patch at the point
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), ∀ w, fderiv ℝ φ z w ≠ v := by
    by_contra! h
    have h1 := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ φ z : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) h
    rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex] at h1
    omega
  -- the patch, moved along the vector, parametrises space near the point
  set F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y => φ (planePart y) + y 2 • v with hF
  have hFc : ContDiff ℝ ∞ F := (φ.contDiff.comp planePart.contDiff).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.smul contDiff_const)
  have hFi : ∀ w, F (planeIncl w) = φ w := fun w => by
    simp only [hF, planePart_planeIncl, planeIncl_apply_two, zero_smul, add_zero]
  have hd : HasFDerivAt F ((fderiv ℝ φ z).comp planePart +
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight v) (planeIncl z) := by
    refine HasFDerivAt.add ?_
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.smul_const v)
    refine HasFDerivAt.comp _ ?_ planePart.hasFDerivAt
    rw [planePart_planeIncl]
    exact (φ.contDiff.differentiable (by simp) z).hasFDerivAt
  have hinj : Injective (fderiv ℝ F (planeIncl z)) := by
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have hy' : fderiv ℝ φ z (planePart y) + y 2 • v = 0 := hy
    have h2 : y 2 = 0 := by
      by_contra h
      refine hv (-(y 2)⁻¹ • planePart y) ?_
      rw [map_smul, eq_neg_of_add_eq_zero_left hy', neg_smul, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ h, one_smul]
    rw [h2, zero_smul, add_zero] at hy'
    rw [← planeIncl_planePart h2, φ.injective_fderiv z (hy'.trans (map_zero _).symm), map_zero]
  obtain ⟨Ψ, hzΨ, hΨ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓡 3) (J := 𝓡 3)
    (n := ∞) (f := F) (x := planeIncl z) (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => hFc.contMDiff y) (by
      rw [mfderiv_eq_fderiv]
      exact ⟨hinj, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ F (planeIncl z)).toLinearMap)).1 hinj⟩)
  -- near the point the subset is the patch
  obtain ⟨W, hW, hWS⟩ := φ.exists_open_image _ (Ψ.open_source.preimage planeIncl.continuous)
  obtain ⟨Θ, hs, ht, hΘ⟩ := Manifold.exists_partialDiffeomorph_of_injOn (I := 𝓡 3) (J := 𝓡 3)
    (n := ∞) (f := Ψ) (U := Ψ.source ∩ Ψ ⁻¹' W)
    (fun y hy => Ψ.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy.1) (Ψ.injOn.mono inter_subset_left)
    (Ψ.toOpenPartialHomeomorph.isOpen_inter_preimage hW)
  have hΨφ : ∀ w, planeIncl w ∈ Ψ.source → Ψ (planeIncl w) = φ w := fun w hw =>
    (hΨ hw).symm.trans (hFi w)
  have hmem : ∀ w, planeIncl w ∈ Ψ.source → planeIncl w ∈ Θ.source := fun w hw => by
    rw [hs]
    refine ⟨hw, ?_⟩
    rw [mem_preimage, hΨφ w hw]
    exact (hWS.subset (mem_image_of_mem φ hw)).2
  refine ⟨Θ.symm, ?_, ?_⟩
  · have h := Θ.map_source (hmem z hzΨ)
    rwa [show Θ (planeIncl z) = φ z by rw [hΘ, hΨφ z hzΨ]] at h
  · ext u
    constructor
    · rintro ⟨q, ⟨hq, hqS⟩, rfl⟩
      refine ⟨Θ.map_target hq, mem_coordPlane_iff.2 ?_⟩
      have hqW : q ∈ W := by
        obtain ⟨p, hp, rfl⟩ := ht.subset hq
        exact hp.2
      obtain ⟨w, hw, rfl⟩ := hWS.superset ⟨hqS, hqW⟩
      have h : Θ (planeIncl w) = φ w := by rw [hΘ, hΨφ w hw]
      rw [← h, show Θ.symm (Θ (planeIncl w)) = planeIncl w from Θ.left_inv (hmem w hw)]
      exact planeIncl_apply_two w
    · rintro ⟨hu, hup⟩
      have hu' : u ∈ Θ.source := hu
      have hp := planeIncl_planePart (mem_coordPlane_iff.1 hup)
      have hw : planeIncl (planePart u) ∈ Ψ.source := by
        rw [hp]
        exact (hs.subset hu').1
      refine ⟨Θ u, ⟨Θ.map_source hu', ?_⟩, Θ.left_inv hu'⟩
      rw [hΘ, ← hp, hΨφ _ hw]
      exact φ.mem _

/-- **The two definitions of a smooth surface agree in Euclidean three-space.**  A subset is a
surface in the sense of `Canon.IsSmoothSurface`, covered by patches, exactly when it is one in the
sense of `Manifold3.IsSmoothSurface`, a plane in suitable charts of space. -/
theorem isSmoothSurface_iff (S : Set (EuclideanSpace ℝ (Fin 3))) :
    Canon.IsSmoothSurface S ↔ Manifold3.IsSmoothSurface S := by
  constructor
  · intro h x hx
    obtain ⟨φ, z, rfl⟩ := h x hx
    exact exists_chart φ z
  · intro h x hx
    obtain ⟨Φ, hxΦ, himg⟩ := h x hx
    exact exists_patch Φ himg hxΦ hx

/-- A linear equivalence carries the patches of a subset to patches of the image. -/
theorem isSmoothSurface_image {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W) {S : Set V}
    (h : Canon.IsSmoothSurface S) : Canon.IsSmoothSurface (e '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨φ, z, rfl⟩ := h x hx
  refine ⟨{ toFun := e ∘ φ
            contDiff := e.contDiff.comp φ.contDiff
            injective := e.injective.comp φ.injective
            injective_fderiv := fun w => ?_
            mem := fun w => mem_image_of_mem e (φ.mem w)
            exists_open_image := fun U hU => ?_ }, z, rfl⟩
  · rw [e.comp_fderiv]
    exact e.injective.comp (φ.injective_fderiv w)
  · obtain ⟨W, hW, h⟩ := φ.exists_open_image U hU
    exact ⟨e '' W, e.toHomeomorph.isOpenMap W hW, by
      rw [image_comp, h, image_inter e.injective]⟩

/-- The two definitions of a smooth surface agree in every normed space `V` of dimension three:
a subset of `V` satisfies `Canon.IsSmoothSurface` exactly when its image in Euclidean three-space,
under any linear coordinates of `V`, satisfies `Manifold3.IsSmoothSurface`. -/
theorem isSmoothSurface_iff_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) (S : Set V) :
    Canon.IsSmoothSurface S ↔ Manifold3.IsSmoothSurface (e '' S) := by
  rw [← isSmoothSurface_iff]
  refine ⟨isSmoothSurface_image e, fun h => ?_⟩
  have := isSmoothSurface_image e.symm h
  rwa [← image_comp, e.symm_comp_self, image_id] at this

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- In a smooth three-manifold the two definitions agree chart by chart: a subset satisfies
`Manifold3.IsSmoothSurface` exactly when each of its points lies in a chart that shows a subset of
Euclidean three-space with `Canon.IsSmoothSurface`. -/
theorem isSmoothSurface_iff_exists_chart (S : Set M) :
    Manifold3.IsSmoothSurface S ↔ ∀ x ∈ S,
      ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) M (EuclideanSpace ℝ (Fin 3)) ∞,
        x ∈ Φ.source ∧ Canon.IsSmoothSurface (Φ '' (Φ.source ∩ S)) := by
  constructor
  · intro h x hx
    obtain ⟨Φ, hxΦ, himg⟩ := h x hx
    refine ⟨Φ, hxΦ, (isSmoothSurface_iff _).2 fun y hy => ?_⟩
    obtain ⟨Θ, hs, ht, hΘ⟩ := Manifold.exists_partialDiffeomorph_of_injOn (I := 𝓡 3) (J := 𝓡 3)
      (n := ∞) (f := id) (U := Φ.target)
      (fun y _ => (Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph y)
      injective_id.injOn Φ.open_target
    rw [himg] at hy ⊢
    refine ⟨Θ, hs ▸ hy.1, ?_⟩
    rw [hΘ, image_id, hs, ht, image_id, ← inter_assoc, inter_self]
  · intro h x hx
    obtain ⟨Φ, hxΦ, hΦ⟩ := h x hx
    obtain ⟨Ψ, hxΨ, himg⟩ := (isSmoothSurface_iff _).1 hΦ (Φ x) (mem_image_of_mem Φ ⟨hxΦ, hx⟩)
    have : Nonempty M := ⟨x⟩
    obtain ⟨Θ, hs, ht, hΘ⟩ := Manifold.exists_partialDiffeomorph_of_injOn (I := 𝓡 3) (J := 𝓡 3)
      (n := ∞) (f := Ψ ∘ Φ) (U := Φ.source ∩ Φ ⁻¹' Ψ.source)
      (fun y hy => IsLocalDiffeomorphAt.comp (𝓡 3) (EuclideanSpace ℝ (Fin 3))
        (Φ.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy.1) (Ψ.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy.2))
      (Ψ.injOn.comp (Φ.injOn.mono inter_subset_left) fun y hy => hy.2)
      (Φ.toOpenPartialHomeomorph.isOpen_inter_preimage Ψ.open_source)
    refine ⟨Θ, hs ▸ ⟨hxΦ, hxΨ⟩, ?_⟩
    rw [hs, ht, hΘ]
    ext y
    constructor
    · rintro ⟨u, ⟨hu, huS⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hu, (himg.subset
        ⟨Φ u, ⟨hu.2, mem_image_of_mem Φ ⟨hu.1, huS⟩⟩, rfl⟩).2⟩
    · rintro ⟨⟨u, hu, rfl⟩, hup⟩
      obtain ⟨_, ⟨hq, s, hs', rfl⟩, hqu⟩ := himg.superset ⟨Ψ.map_source hu.2, hup⟩
      obtain rfl : s = u := Φ.injOn hs'.1 hu.1 (Ψ.injOn hq hu.2 hqu)
      exact ⟨s, ⟨hu, hs'.2⟩, rfl⟩

end Published.Links.SmoothSurface
