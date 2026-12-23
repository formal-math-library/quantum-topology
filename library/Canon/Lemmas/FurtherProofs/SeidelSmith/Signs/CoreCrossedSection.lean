/-
The core of two subsets is a crossed section of a product with an orthonormal normal frame.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenSubsetReps
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Moved
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreDegrees
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CoreFrame
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.FactorSections
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OrthonormalFrame
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# The core as a crossed section

The core of two subsets of a manifold is contained in the product of the manifold with `ℂ^2`.  There
a frame of its normal spaces makes it a crossed section of the products of the two subsets with the
imaginary and the real vectors.  In this frame the product of the normal coordinates, with two
squares added, is a sum of squares.

## Main results

* `SeidelSmith.IsCoreFor.isCrossedSection`: the crossed section.
* `SeidelSmith.IsCoreFor.exists_isOrthonormalFor`: the frame is orthonormal.
* `SeidelSmith.IsCoreFor.exists_isCrossedSection`: both together.
-/

open Filter Set TopologicalSpace HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs
open FarFloer.Sutured (restrictPath inclMap mfderiv_opens_val tangentVectors_preimage_val)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {j : C(Z, X)} {π : X → Z} {a : X → ℂ}
  {V T Tα Tβ : Set X}

/-- The tangent vectors of a flattened subset are a linear subspace. -/
theorem exists_submodule_eq_tangentVectors (hT : GLUB.IsFlattened (d := d) T) {x : X}
    (hx : x ∈ T) : ∃ L : Submodule ℝ (Fin d → ℂ), (L : Set (Fin d → ℂ)) = tangentVectors T x := by
  obtain ⟨φ, hφ, hxφ, hφT⟩ := hT x hx
  exact ⟨(CR.realSubspace d).map (invDeriv φ (φ x)).toLinearMap,
    (tangentVectors_eq_of_isFlatIn hφ (L := CR.realSubspace d) hφT hxφ hx).symm⟩

/-- The differentials of the core and of the retraction. -/
theorem IsCoreRetraction.exists_hasMFDerivAt (h : IsCoreRetraction m d j π a V Tα Tβ) {ζ : Z}
    (hζ : j ζ ∈ V) : ∃ (D : (Fin m → ℂ) →L[ℝ] Fin d → ℂ) (P : (Fin d → ℂ) →L[ℝ] Fin m → ℂ),
      HasMFDerivAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ D ∧
      HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π (j ζ) P ∧ ∀ w, P (D w) = w :=
  ⟨_, _, ((h.isSmoothEmbedding.contMDiff ζ).mdifferentiableAt (by simp)).hasMFDerivAt,
    ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp)).hasMFDerivAt,
    h.mfderiv_mfderiv hζ⟩

/-- A sum of a tangent vector of the core and a normal one is tangent to a subset exactly when both
are. -/
theorem IsCoreRetraction.add_mem_tangentVectors_iff (h : IsCoreRetraction m d j π a V Tα Tβ)
    (hTV : T ⊆ V) (hjT : MapsTo (j ∘ π) T T) (hT : GLUB.IsFlattened (d := d) T) {ζ : Z}
    (hζ : j ζ ∈ T) {D : (Fin m → ℂ) →L[ℝ] Fin d → ℂ} {P : (Fin d → ℂ) →L[ℝ] Fin m → ℂ}
    (hD : HasMFDerivAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ D)
    (hP : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π (j ζ) P) (hPD : ∀ w, P (D w) = w)
    {w : Fin m → ℂ} {v : Fin d → ℂ} (hv : P v = 0) : D w + v ∈ tangentVectors T (j ζ) ↔
      w ∈ tangentVectors (j ⁻¹' T) ζ ∧ v ∈ tangentVectors T (j ζ) := by
  obtain ⟨L, hL⟩ := exists_submodule_eq_tangentVectors hT hζ
  have h1 : w ∈ tangentVectors (j ⁻¹' T) ζ → D w ∈ tangentVectors T (j ζ) := fun hw => by
    have h2 := mfderiv_mem_tangentVectors h.isSmoothEmbedding.contMDiff (S := T) (fun _ hz => hz) hw
    rwa [hD.mfderiv] at h2
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have h2 : P (D w + v) ∈ tangentVectors (j ⁻¹' T) (π (j ζ)) := by
      have h3 := mfderiv_mem_tangentVectors_of_contMDiffOn h.isOpen h.contMDiffOn hTV
        (S := j ⁻¹' T) hjT hs
      rwa [hP.mfderiv] at h3
    rw [map_add, hPD, hv, add_zero, h.apply_section ζ (hTV hζ)] at h2
    have h4 := h1 h2
    refine ⟨h2, ?_⟩
    rw [← hL] at hs h4 ⊢
    exact (L.add_mem_iff_right h4).1 hs
  · have h4 := h1 hs.1
    have h5 := hs.2
    rw [← hL] at h4 h5 ⊢
    exact L.add_mem h4 h5

variable {ν : Z → (Fin 4 → ℂ) →L[ℂ] (Fin d → ℂ) × (Fin 2 → ℂ)}

section Frame

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The sum of squares in the normal frame, in terms of any normal coordinates. -/
theorem IsCoreFrame.mulForm_add_sum (hν : IsCoreFrame m d j π a V Tα Tβ ν)
    (hc : IsCore m d j π a V Tα Tβ) {ζ : Z} (hζ : j ζ ∈ V) {f : X → ℂ × ℂ}
    {D : (Fin d → ℂ) →L[ℝ] ℂ × ℂ} (hf : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ × ℂ) f (j ζ) D)
    (hf0 : f (j ζ) = 0) (hfa : ∀ᶠ x in 𝓝 (j ζ), a x = mulForm (f x) (f x)) (w : Fin 4 → ℂ) :
    mulForm (D (ν ζ w).1) (D (ν ζ w).1) + ∑ k, (ν ζ w).2 k ^ 2 = ∑ k, w k ^ 2 := by
  obtain ⟨z, N, hzN, -, hz⟩ := hc.exists_coordinates ζ hζ
  obtain ⟨c, hc0, hc⟩ :=
    Manifold.exists_curve_hasMFDerivAt (I := 𝓘(ℝ, Fin d → ℂ)) (j ζ) (ν ζ w).1
  have h := tendsto_nhds_unique (tendsto_quadratic hf hf0 hfa hc0 hc)
    (tendsto_quadratic (B := mulForm) (hz.hasMFDerivAt hzN)
      ((hz.mem_range_iff _ hzN).1 (mem_range_self ζ))
      (eventually_of_mem (hz.isProductRegion.isOpen.mem_nhds hzN) hz.apply_eq) hc0 hc)
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] at h
  exact (congrArg (· + ∑ k, (ν ζ w).2 k ^ 2) h).trans (hν.apply_normal ζ hζ z N hzN hz w)

/-- The normal frame is injective. -/
theorem IsCoreFrame.eq_zero (hν : IsCoreFrame m d j π a V Tα Tβ ν) (hc : IsCore m d j π a V Tα Tβ)
    {ζ : Z} (hζ : j ζ ∈ V) {w : Fin 4 → ℂ} (hw : ν ζ w = 0) : w = 0 := by
  obtain ⟨z, N, hzN, -, hz⟩ := hc.exists_coordinates ζ hζ
  let D : (Fin d → ℂ) →L[ℝ] ℂ × ℂ := derivAt z (j ζ)
  have h := hν.mulForm_add_sum hc hζ (D := D) (hz.hasMFDerivAt hzN)
    ((hz.mem_range_iff _ hzN).1 (mem_range_self ζ))
    (eventually_of_mem (hz.isProductRegion.isOpen.mem_nhds hzN) hz.apply_eq)
  have h0 : ∑ k, w k ^ 2 = 0 := by
    rw [← h w, hw]
    simp
  funext k
  have h1 : ∑ i, (w + Pi.single k 1 : Fin 4 → ℂ) i ^ 2 =
      ∑ i, (Pi.single k 1 : Fin 4 → ℂ) i ^ 2 := by
    rw [← h, ← h, map_add, hw, zero_add]
  simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, h0, zero_add, add_eq_right] at h1
  simpa [Pi.single_apply, mul_ite] using h1

end Frame

/-- The normal frame of the core in the product with `ℂ^2`. -/
def coreNormal (ν : Z → (Fin 4 → ℂ) →L[ℂ] (Fin d → ℂ) × (Fin 2 → ℂ)) (ζ : Z) :
    (Fin 4 → ℂ) →L[ℝ] (Fin (d + 2) → ℂ) :=
  (joinEquiv d 2 : (Fin d → ℂ) × (Fin 2 → ℂ) →L[ℝ] Fin (d + 2) → ℂ).comp
    ((ν ζ).restrictScalars ℝ)

variable {W : Opens Z}

/-- The differential of the inclusion of an open part of the core. -/
theorem hasMFDerivAt_coreInclusion {ζ : W} {D : (Fin m → ℂ) →L[ℝ] Fin d → ℂ}
    (hD : HasMFDerivAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ D) :
    HasMFDerivAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (d + 2) → ℂ)
      ((fibreInclusion (0 : Fin 2 → ℂ)).comp (j.comp (inclMap W))) ζ
      ((joinSplitting d 2).inl.comp D) := by
  have h : HasMFDerivAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) (Subtype.val : W → Z) ζ
      (ContinuousLinearMap.id ℝ (Fin m → ℂ)) := by
    have h1 := ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin m → ℂ)) (n := ∞) ζ).mdifferentiableAt
      (by simp)).hasMFDerivAt
    rwa [mfderiv_opens_val] at h1
  exact HasMFDerivAt.comp (g := fibreInclusion (0 : Fin 2 → ℂ)) (f := j ∘ Subtype.val) ζ
    (hasMFDerivAt_fibreInclusion (0 : Fin 2 → ℂ) (j ζ)) (hD.comp ζ h)

/-- The tangent space of the product in the frame along the core. -/
theorem crossedFrame_coreInclusion (e : FibreSplitting m 4 (d + 2)) {ζ : W}
    {D : (Fin m → ℂ) →L[ℝ] Fin d → ℂ}
    (hD : HasMFDerivAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ D) (u : Fin (d + 2) → ℂ) :
    crossedFrame e ((fibreInclusion (0 : Fin 2 → ℂ)).comp (j.comp (inclMap W)))
      (fun ζ : W => coreNormal ν ζ) ζ u =
        joinEquiv d 2 (D (e.fst u) + (ν ζ (e.snd u)).1, (ν ζ (e.snd u)).2) := by
  have h : (D (e.fst u) + (ν ζ (e.snd u)).1, (ν ζ (e.snd u)).2) =
      (D (e.fst u), 0) + ν ζ (e.snd u) := Prod.ext rfl (zero_add _).symm
  rw [h, map_add]
  unfold crossedFrame
  rw [(hasMFDerivAt_coreInclusion hD).mfderiv]
  rfl

/-- The tangent vectors of the product of a subset with real or imaginary vectors, in the frame
along the core. -/
theorem IsCoreRetraction.tangentVectors_prod_eq (h : IsCoreRetraction m d j π a V Tα Tβ)
    (hTV : T ⊆ V) (hjT : MapsTo (j ∘ π) T T) (hT : GLUB.IsFlattened (d := d) T)
    (e : FibreSplitting m 4 (d + 2)) {ζ : W} (hζ : j ζ ∈ T) {R : Set (Fin 4 → ℂ)}
    {S : Set (Fin 2 → ℂ)} (hS : tangentVectors (d := 2) S (0 : Fin 2 → ℂ) = S)
    (hR : ν ζ '' R = {v : Fin d → ℂ | v ∈ tangentVectors T (j ζ) ∧
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π (j ζ) v : Fin m → ℂ) = 0} ×ˢ S) :
    tangentVectors (d := d + 2) (T ×ˢ S) (j ζ, (0 : Fin 2 → ℂ)) =
      crossedFrame e ((fibreInclusion (0 : Fin 2 → ℂ)).comp (j.comp (inclMap W)))
        (fun ζ : W => coreNormal ν ζ) ζ ''
          {u | e.fst u ∈ tangentVectors (((↑) : W → Z) ⁻¹' (j ⁻¹' T)) ζ ∧ e.snd u ∈ R} := by
  obtain ⟨D, P, hD, hP, hPD⟩ := h.exists_hasMFDerivAt (hTV hζ)
  have hadd := fun w v => h.add_mem_tangentVectors_iff (w := w) (v := v) hTV hjT hT hζ hD hP hPD
  rw [hP.mfderiv] at hR
  rw [tangentVectors_prod, hS, tangentVectors_preimage_val]
  ext V
  constructor
  · rintro ⟨⟨v, y⟩, ⟨hv, hy⟩, rfl⟩
    have h0 : P (v - D (P v)) = 0 := by rw [map_sub, hPD, sub_self]
    have h1 := (hadd (P v) (v - D (P v)) h0).1 (by rwa [add_sub_cancel])
    obtain ⟨r, hr, hνr⟩ : (v - D (P v), y) ∈ ν ζ '' R := by
      rw [hR]
      exact ⟨⟨h1.2, h0⟩, hy⟩
    refine ⟨e.inl (P v) + e.inr r, ⟨by simpa using h1.1, by simpa using hr⟩, ?_⟩
    rw [crossedFrame_coreInclusion e hD]
    simp [hνr]
  · rintro ⟨u, ⟨hu, hr⟩, rfl⟩
    rw [crossedFrame_coreInclusion e hD]
    have h1 : ν ζ (e.snd u) ∈ ν ζ '' R := mem_image_of_mem _ hr
    rw [hR] at h1
    exact mem_image_of_mem _ ⟨(hadd _ _ h1.1.2).2 ⟨hu, h1.1.1⟩, h1.2⟩

variable {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The product with `i` on a pair of tangent vectors. -/
theorem flatProduct_joinEquiv {n : ℕ} (s : ℝ) (p : X × (Fin n → ℂ)) (v : Fin d → ℂ)
    (w : Fin n → ℂ) : flatProduct n J s p (joinEquiv d n (v, w)) =
      joinEquiv d n (J s p.1 v, Complex.I • w) :=
  congrArg (fun q : (Fin d → ℂ) × (Fin n → ℂ) => joinEquiv d n (J s p.1 q.1, Complex.I • q.2))
    ((joinEquiv d n).symm_apply_apply (v, w))

/-- Zero is an imaginary and a real vector. -/
theorem zero_mem_vectors {n : ℕ} : (0 : Fin n → ℂ) ∈ imaginaryVectors n ∧ 0 ∈ realVectors n :=
  ⟨fun _ => by simp, fun _ => rfl⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **The part of the core near the two subsets is a crossed section** of the product with `ℂ^2`. -/
theorem IsCoreFor.isCrossedSection (h : IsCoreFor J' J j π a V Tα Tβ)
    (hc : IsCore m d j π a V Tα Tβ) (hν : IsCoreFrame m d j π a V Tα Tβ ν)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin d → ℂ),
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π x v : Fin m → ℂ) = 0 → J s x v = Complex.I • v)
    (hW : (W : Set Z) = j ⁻¹' V) (e : FibreSplitting m 4 (d + 2)) :
    IsCrossedSection e (fun _ => -(Real.pi / 2))
      ((fibreInclusion (0 : Fin 2 → ℂ)).comp (j.comp (inclMap W))) (fun ζ : W => coreNormal ν ζ)
      (restrictPath W J') (flatProduct 2 J) ((↑) ⁻¹' (j ⁻¹' Tα)) ((↑) ⁻¹' (j ⁻¹' Tβ))
      (Tα ×ˢ imaginaryVectors 2) (Tβ ×ˢ realVectors 2) where
  contMDiff := contMDiff_toJoined.comp
    ((h.isSmoothEmbedding.contMDiff.comp contMDiff_subtype_val).prodMk contMDiff_const)
  contMDiff_normal := by
    have h0 : MapsTo (fun p : W × (Fin 4 → ℂ) => ((p.1 : Z), p.2)) univ ((j ⁻¹' V) ×ˢ univ) :=
      fun p _ => ⟨hW.subset p.1.2, mem_univ _⟩
    have h1 : ContMDiffOn (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, Fin 4 → ℂ))
        (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, Fin 4 → ℂ)) ∞ (fun p : W × (Fin 4 → ℂ) => ((p.1 : Z), p.2))
        univ := ((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    exact contMDiff_joinTangent.comp ((contMDiffOn_univ.1 (hν.contMDiffOn_fst.comp h1 h0)).prodMk
      ((contMDiff_tangentAt (0 : Fin 2 → ℂ)).comp
        (contMDiffOn_univ.1 (hν.contMDiffOn_snd.comp h1 h0))))
  isUnit ζ := by
    have hζ : j ζ ∈ V := hW.subset ζ.2
    obtain ⟨D, P, hD, hP, hPD⟩ := h.exists_hasMFDerivAt hζ
    have hinj : Function.Injective (crossedFrame e
        ((fibreInclusion (0 : Fin 2 → ℂ)).comp (j.comp (inclMap W)))
        (fun ζ : W => coreNormal ν ζ) ζ) := (injective_iff_map_eq_zero _).2 fun u hu => by
      rw [crossedFrame_coreInclusion e hD] at hu
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 ((joinEquiv d 2).map_eq_zero_iff.1 hu)
      have h3 : P (ν ζ (e.snd u)).1 = 0 := by
        have h4 := hν.mfderiv_eq_zero ζ hζ (e.snd u)
        rwa [hP.mfderiv] at h4
      have h4 : e.fst u = 0 := by rw [← hPD (e.fst u), eq_neg_of_add_eq_zero_left h1, map_neg, h3,
        neg_zero]
      rw [h4, map_zero, zero_add] at h1
      have h5 := hν.eq_zero hc hζ (Prod.ext h1 h2)
      rw [← e.inl_add_inr u, h4, h5, map_zero, map_zero, add_zero]
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  isGeneric := isGeneric_corner 4
  mapsTo_fst ζ hζ := ⟨hζ, zero_mem_vectors.1⟩
  mapsTo_snd ζ hζ := ⟨hζ, zero_mem_vectors.2⟩
  intertwinesPaths s hs ζ v := by
    obtain ⟨D, -, hD, -⟩ := h.exists_hasMFDerivAt (hW.subset ζ.2)
    have h1 := h.intertwinesPaths s hs ζ v
    rw [hD.mfderiv] at h1
    rw [(hasMFDerivAt_coreInclusion hD).mfderiv]
    refine Eq.trans ?_ (flatProduct_joinEquiv s (j ζ, 0) (D v) 0).symm
    exact congrArg (joinEquiv d 2) (Prod.ext h1 (smul_zero Complex.I).symm)
  normal_smul_I s hs ζ w := by
    refine Eq.trans ?_ (flatProduct_joinEquiv s (j ζ, 0) (ν ζ w).1 (ν ζ w).2).symm
    refine congrArg (joinEquiv d 2) ((map_smul (ν ζ) Complex.I w).trans (Prod.ext ?_ rfl))
    exact (hJ s hs _ _ (hν.mfderiv_eq_zero ζ (hW.subset ζ.2) w)).symm
  tangent_fst ζ hζ := by
    rw [image_endRotation_corner]
    exact h.tangentVectors_prod_eq h.subset_fst h.mapsTo_fst hT.flattened_fst e hζ
      (tangentVectors_imaginaryVectors zero_mem_vectors.1) (hν.image_imaginaryVectors ζ hζ)
  tangent_snd ζ hζ := h.tangentVectors_prod_eq h.subset_snd h.mapsTo_snd hT.flattened_snd e hζ
    (tangentVectors_realVectors zero_mem_vectors.2) (hν.image_realVectors ζ hζ)

/-- The product of two numbers added to a sum of two squares. -/
def coreForm : ((ℂ × ℂ) × (Fin 2 → ℂ)) →L[ℂ] ((ℂ × ℂ) × (Fin 2 → ℂ)) →L[ℂ] ℂ :=
  mulForm.bilinearComp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (Fin 2 → ℂ))
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (Fin 2 → ℂ)) +
    ∑ k, (ContinuousLinearMap.mul ℂ ℂ).bilinearComp
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (Fin 2 → ℂ)))
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (Fin 2 → ℂ)))

/-- The values of this form on pairs of equal vectors. -/
theorem coreForm_apply (u : ℂ × ℂ) (w : Fin 2 → ℂ) :
    coreForm (u, w) (u, w) = mulForm u u + ∑ k, w k ^ 2 := by
  simp [coreForm, sq]

/-- **The normal frame is orthonormal.** -/
theorem IsCoreFor.exists_isOrthonormalFor (h : IsCoreFor J' J j π a V Tα Tβ)
    (hc : IsCore m d j π a V Tα Tβ) (hν : IsCoreFrame m d j π a V Tα Tβ ν)
    (hW : (W : Set Z) = j ⁻¹' V) (ζ : W) :
    ∃ (f : X × (Fin 2 → ℂ) → (ℂ × ℂ) × (Fin 2 → ℂ)) (O : Set (X × (Fin 2 → ℂ))), (j ζ, 0) ∈ O ∧
      IsOrthonormalFor (flatProduct 2 J)
        ((fibreInclusion (0 : Fin 2 → ℂ)).comp (j.comp (inclMap W))) (fun ζ : W => coreNormal ν ζ)
        coreForm f O := by
  obtain ⟨g, N, hζN, hg⟩ := h.exists_isNormalMap ζ (hW.subset ζ.2)
  have hd : ∀ (p : X × (Fin 2 → ℂ)) (D : (Fin d → ℂ) →L[ℝ] ℂ × ℂ),
      HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ × ℂ) g p.1 D →
      HasMFDerivAt 𝓘(ℝ, Fin (d + 2) → ℂ) 𝓘(ℝ, (ℂ × ℂ) × (Fin 2 → ℂ))
        (fun p : X × (Fin 2 → ℂ) => (g p.1, p.2)) p
        ((D.comp (joinSplitting d 2).fst).prod (joinSplitting d 2).snd) := fun p D hD => by
    have h1 := hD.comp p (hasMFDerivAt_joinFst (n := 2) p)
    have h2 := hasMFDerivAt_joinSnd (d := d) (n := 2) p
    exact ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  refine ⟨fun p => (g p.1, p.2), N ×ˢ univ, ⟨hζN, mem_univ _⟩, hg.isOpen.prod isOpen_univ,
    (hg.contMDiffOn.comp (contMDiff_fst.comp contMDiff_ofJoined).contMDiffOn
      fun p hp => hp.1).prodMk_space (contMDiff_snd.comp contMDiff_ofJoined).contMDiffOn,
    fun p hp => ?_, fun z hz => Prod.ext ((hg.mem_range_iff _ hz.1).1 (mem_range_self _)) rfl,
    fun z hz w => ?_⟩
  · obtain ⟨D, hD, hI⟩ := hg.isHolomorphicForOn p.1 hp.1
    refine ⟨_, hd p D hD, fun s hs v => ?_⟩
    obtain ⟨⟨v, y⟩, rfl⟩ := (joinEquiv d 2).surjective v
    have h1 : ∀ q : (Fin d → ℂ) × (Fin 2 → ℂ), ((D.comp (joinSplitting d 2).fst).prod
        (joinSplitting d 2).snd) (joinEquiv d 2 q) = (D q.1, q.2) := fun q =>
      congrArg (fun q : (Fin d → ℂ) × (Fin 2 → ℂ) => (D q.1, q.2))
        ((joinEquiv d 2).symm_apply_apply q)
    rw [flatProduct_joinEquiv, h1, h1]
    exact Prod.ext (hI s hs v) rfl
  · obtain ⟨D, hD⟩ : ∃ D : (Fin d → ℂ) →L[ℝ] ℂ × ℂ,
        HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ × ℂ) g (j z) D := ⟨_, hg.hasMFDerivAt hz.1⟩
    have h1 : (derivAt (fun p : X × (Fin 2 → ℂ) => (g p.1, p.2)) (j z, (0 : Fin 2 → ℂ))
        (coreNormal ν z w) : (ℂ × ℂ) × (Fin 2 → ℂ)) = (D (ν z w).1, (ν z w).2) := by
      rw [derivAt, (hd (j z, 0) D hD).mfderiv]
      exact congrArg (fun q : (Fin d → ℂ) × (Fin 2 → ℂ) => (D q.1, q.2))
        ((joinEquiv d 2).symm_apply_apply (ν z w))
    refine (congrArg (fun q => coreForm q q) h1).trans ((coreForm_apply _ _).trans ?_)
    exact hν.mulForm_add_sum hc (hW.subset z.2) hD ((hg.mem_range_iff _ hz.1).1 (mem_range_self _))
      (eventually_of_mem (hg.isOpen.mem_nhds hz.1) hg.apply_eq) w

/-- **The part of the core near the two subsets is a crossed section** of the product with `ℂ^2`,
with an orthonormal normal frame. -/
theorem IsCoreFor.exists_isCrossedSection (h : IsCoreFor J' J j π a V Tα Tβ)
    (hc : IsCore m d j π a V Tα Tβ) (hν : IsCoreFrame m d j π a V Tα Tβ ν)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin d → ℂ),
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π x v : Fin m → ℂ) = 0 → J s x v = Complex.I • v)
    (W : Opens Z) (hW : (W : Set Z) = j ⁻¹' V) (e : FibreSplitting m 4 (d + 2)) :
    ∃ (N : W → (Fin 4 → ℂ) →L[ℝ] (Fin (d + 2) → ℂ)),
      IsCrossedSection e (fun _ => -(Real.pi / 2))
        ((fibreInclusion (0 : Fin 2 → ℂ)).comp (j.comp (inclMap W))) N (restrictPath W J')
        (flatProduct 2 J) ((↑) ⁻¹' (j ⁻¹' Tα)) ((↑) ⁻¹' (j ⁻¹' Tβ)) (Tα ×ˢ imaginaryVectors 2)
        (Tβ ×ˢ realVectors 2) ∧
      ∃ B : ((ℂ × ℂ) × (Fin 2 → ℂ)) →L[ℂ] ((ℂ × ℂ) × (Fin 2 → ℂ)) →L[ℂ] ℂ, ∀ ζ : W,
        ∃ (f : X × (Fin 2 → ℂ) → (ℂ × ℂ) × (Fin 2 → ℂ)) (O : Set (X × (Fin 2 → ℂ))),
          (j ζ, 0) ∈ O ∧ IsOrthonormalFor (flatProduct 2 J)
            ((fibreInclusion (0 : Fin 2 → ℂ)).comp (j.comp (inclMap W))) N B f O :=
  ⟨_, h.isCrossedSection hc hν hT hJ hW e, coreForm, h.exists_isOrthonormalFor hc hν hW⟩

end SeidelSmith
