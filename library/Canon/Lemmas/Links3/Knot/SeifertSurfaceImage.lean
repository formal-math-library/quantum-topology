/-
Images of oriented Seifert surfaces under local diffeomorphisms and ambient isotopies of `ℝ³`.
-/
import Canon.Lemmas.Knot.OrientedSpanImage
import Canon.Lemmas.Knot.SeifertOpenTransport
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Lemmas.Links3.Topology.AmbientIsotopy
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Images of oriented Seifert surfaces

A diffeomorphism `φ` between open subsets of `ℝ³` whose derivative has positive determinant along an
oriented Seifert surface `F` of a link carries `F` to an oriented Seifert surface of the image link.
The positive unit normal of the image at `φ p` is the unit vector in the direction of the image of
the positive normal at `p` under the inverse transpose of the derivative of `φ`
(`Published3.SeifertImage.exists_isOrientedSurface`).  The diffeomorphisms of an ambient isotopy of
`ℝ³` have derivatives of positive determinant (`Published3.SeifertImage.det_stage_pos`).

Two examples are used to test the notions: the flat unit disc
(`Published3.SeifertImage.isOrientedSurface_planeDisc`) and the isotopy of the maps
`(x, y, z) ↦ (x, y, z + t x)` (`Published3.SeifertImage.shear`).
-/

open Set
open Published2 (AmbientIsotopy)
open scoped Manifold ContDiff Topology

noncomputable section

-- `ℝ³` is a manifold over itself in this way, not by way of the category of spaces.
attribute [local instance 2000] chartedSpaceSelf

namespace Published3.SeifertImage

variable {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}

/-- The image of the normal under the inverse transpose is not zero. -/
theorem adjoint_ne_zero (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {p v : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) (hv : ‖v‖ = 1) :
    ContinuousLinearMap.adjoint (fderiv ℝ φ.symm (φ p)) v ≠ 0 := by
  intro h0
  have h1 : inner ℝ (ContinuousLinearMap.adjoint (fderiv ℝ φ.symm (φ p)) v)
      (fderiv ℝ φ p v) = 1 := by
    rw [ContinuousLinearMap.adjoint_inner_left, Knot.fderiv_chart_symm_comp hφ hp,
      real_inner_self_eq_norm_sq, hv, one_pow]
  rw [h0, inner_zero_left] at h1
  exact zero_ne_one h1

/-- **The image of an oriented Seifert surface** under a diffeomorphism between open subsets of
`ℝ³` that preserves the orientation along the surface is an oriented Seifert surface of the image
link, with the image of the normal field as its normal field. -/
theorem exists_isOrientedSurface
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : ∀ i t, L' i t = φ (L i t))
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hS : Knot.IsSeifertMatrix.IsOrientedSurface L F ν) (hF : F ⊆ φ.source)
    (hdet : ∀ p ∈ F, 0 < (fderiv ℝ φ p).det) :
    ∃ ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Knot.IsSeifertMatrix.IsOrientedSurface L' (φ '' F) ν' ∧ ∀ q ∈ φ '' F,
        ν' q = NormedSpace.normalize
          (ContinuousLinearMap.adjoint (fderiv ℝ φ.symm q) (ν (φ.symm q))) := by
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, h1, ho⟩ := hS
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 hg.compactSpace
  have he : φ ∈ contDiffGroupoid ∞ (𝓡 3) := by
    simpa using (contDiffGroupoid ∞ (𝓡 3)).compatible_of_mem_maximalAtlas
      ((contDiffGroupoid ∞ (𝓡 3)).id_mem_maximalAtlas) hφ
  have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target := by
    have := contMDiffOn_symm_of_mem_maximalAtlas hφ
    rwa [contMDiffOn_iff_contDiffOn] at this
  have hLF : L.carrier ⊆ F := fun p hp => Knot.mem_of_isSurfaceWithEdgeAt (hedge p hp) hp
  have hcar : L'.carrier = φ '' L.carrier := by
    simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext (hL i))
  have hUF : φ.source ∩ F = F := inter_eq_right.2 hF
  have hUL : φ.source ∩ L.carrier = L.carrier := inter_eq_right.2 (hLF.trans hF)
  -- a smooth extension of the normal field of the image
  let N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    ContinuousLinearMap.adjoint (fderiv ℝ φ.symm q) (ν (φ.symm q))
  have hN : ContDiffOn ℝ ∞ N φ.target := by
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ φ.symm) φ.target :=
      hsymm.fderiv_of_isOpen φ.open_target (by simp)
    exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3))).toContinuousLinearEquiv.contDiff.comp_contDiffOn
        hd).clm_apply (hν.comp_contDiffOn hsymm)
  have hN0 : ∀ p ∈ F, N (φ p) ≠ 0 := fun p hp => by
    simp only [N, φ.left_inv (hF hp)]
    exact adjoint_ne_zero hφ (hF hp) (h1 p hp)
  have hV : IsOpen (φ.target ∩ N ⁻¹' {0}ᶜ) :=
    hN.continuousOn.isOpen_inter_preimage φ.open_target isOpen_compl_singleton
  have hFV : φ '' F ⊆ φ.target ∩ N ⁻¹' {0}ᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨φ.map_source (hF hp), hN0 p hp⟩
  have hsV : ContDiffOn ℝ ∞ (fun q => NormedSpace.normalize (N q)) (φ.target ∩ N ⁻¹' {0}ᶜ) :=
    (((hN.mono inter_subset_left).norm ℝ fun q hq => hq.2).inv fun q hq =>
      norm_ne_zero_iff.2 hq.2).smul (hN.mono inter_subset_left)
  obtain ⟨ν', hν', hνe⟩ := Knot.exists_contDiff_eventuallyEq hV
    (hFc.image_of_continuousOn (φ.continuousOn.mono hF)).isClosed hFV hsV
  have hval : ∀ q ∈ φ '' F, ν' q = NormedSpace.normalize (N q) := fun q hq =>
    hνe.self_of_nhdsSet q hq
  refine ⟨ν', ⟨⟨g, hg.of_homeomorph (φ.homeomorphOfImageSubsetSource hF rfl)⟩, ?_, ?_, hν',
    forall_mem_image.2 fun p hp => ?_, ?_⟩, hval⟩
  · rintro q ⟨⟨p, hp, rfl⟩, hq⟩
    have h' := (hint p ⟨hp, fun hL' => hq (hcar ▸ mem_image_of_mem φ hL')⟩).image_of_mem_groupoid
      he (hF hp)
    rwa [hUF] at h'
  · intro q hq
    rw [hcar] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    have h' := (hedge p hp).image_of_mem_groupoid he (hF (hLF hp))
    rwa [hUF, hUL] at h'
  · rw [hval _ (mem_image_of_mem φ hp)]
    exact NormedSpace.norm_normalize_eq_one_iff.2 (hN0 p hp)
  intro γ w hγ hd
  obtain ⟨p, hp, hpq⟩ := hγ 0 le_rfl
  have hps := hF hp
  have hγF : ∀ s, 0 ≤ s → φ.symm (γ s) ∈ F := fun s hs => by
    obtain ⟨x, hx, hxs⟩ := hγ s hs
    rw [← hxs, φ.left_inv (hF hx)]
    exact hx
  have hdg : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ p)) (γ 0) := by
    rw [← hpq]
    exact (Knot.differentiableAt_chart_symm hφ (φ.map_source hps)).hasFDerivAt
  obtain ⟨horth, hdetc⟩ := ho (fun s => φ.symm (γ s)) _ hγF (hdg.comp_hasDerivWithinAt 0 hd)
  have hg0 : φ.symm (γ 0) = p := by rw [← hpq, φ.left_inv hps]
  simp only [hg0] at horth hdetc
  have hNp : N (φ p) = ContinuousLinearMap.adjoint (fderiv ℝ φ.symm (φ p)) (ν p) := by
    simp only [N, φ.left_inv hps]
  have hNx : ∀ x, inner ℝ (N (φ p)) x = inner ℝ (ν p) (fderiv ℝ φ.symm (φ p) x) := fun x => by
    rw [hNp, ContinuousLinearMap.adjoint_inner_left]
  rw [← hpq, hval _ (mem_image_of_mem φ hp), NormedSpace.normalize]
  refine ⟨by rw [real_inner_smul_left, hNx, horth, mul_zero], fun i t hit => ?_⟩
  have hLi : L i t ∈ F := hLF (Knot.Link.mem_carrier.2 ⟨i, t, rfl⟩)
  have hpt : p = L i t := φ.injOn hps (hF hLi) (hit.trans (hL i t))
  have hℓ : inner ℝ (ν p) (deriv (L i) t) = 0 := by
    have hcd : HasDerivWithinAt (fun s : ℝ => L i (t + s)) (deriv (L i) t) (Ici 0) 0 := by
      have h3 : HasDerivAt (L i) (deriv (L i) t) (t + 0) := by
        rw [add_zero]
        exact ((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
      exact (HasDerivAt.comp_const_add t 0 h3).hasDerivWithinAt
    have h4 := (ho _ _ (fun s _ => hLF (Knot.Link.mem_carrier.2 ⟨i, t + s, rfl⟩)) hcd).1
    simpa [← hpt] using h4
  have hderiv : deriv (L' i) t = fderiv ℝ φ p (deriv (L i) t) := by
    rw [show (L' i : ℝ → EuclideanSpace ℝ (Fin 3)) = φ ∘ L i from funext (hL i)]
    have hD : HasFDerivAt φ (fderiv ℝ φ p) (L i t) := by
      rw [← hpt]
      exact (Knot.differentiableAt_chart hφ hps).hasFDerivAt
    exact (hD.comp_hasDerivAt t
      ((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt).deriv
  have key := Knot.det_transport_nonneg (fderiv ℝ φ p) (fderiv ℝ φ.symm (φ p))
    (Knot.fderiv_chart_comp_symm hφ hps) (hdet p hp) hNx (h1 p hp) horth hℓ (hdetc i t hpt)
  rw [Knot.fderiv_chart_comp_symm hφ hps] at key
  rw [hderiv, Knot.det_rows_smul_middle]
  exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) key

/-- A diffeomorphism of `ℝ³`, as a diffeomorphism between open subsets, is a chart of the smooth
structure of `ℝ³`. -/
theorem mem_maximalAtlas
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) :
    Φ.toHomeomorph.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) :=
  StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _
    (Knot.toOpenPartialHomeomorph_mem_contDiffGroupoid Φ.toHomeomorph (Knot.contDiff_diffeo Φ)
      (Knot.contDiff_diffeo_symm Φ))

/-- The derivative of a diffeomorphism of `ℝ³` has a determinant different from zero. -/
theorem det_fderiv_ne_zero
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) : (fderiv ℝ Φ p).det ≠ 0 := by
  have h : (fderiv ℝ Φ.symm (Φ p) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
      (fderiv ℝ Φ p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = LinearMap.id :=
    LinearMap.ext (Knot.fderiv_diffeo_symm_comp Φ p)
  have h2 := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_id] at h2
  exact right_ne_zero_of_mul_eq_one h2

/-- The diffeomorphisms of an ambient isotopy of `ℝ³` preserve the orientation: their derivatives
have positive determinant. -/
theorem det_stage_pos (ψ : AmbientIsotopy (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : 0 < (fderiv ℝ (ψ.stage t) p).det := by
  have hψ : ContDiff ℝ 1 (Function.uncurry fun (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) =>
      ψ.stage s x) := by
    have := ψ.contMDiff_stage
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiff.of_le (by exact_mod_cast le_top)
  have hc : Continuous fun s : ℝ => (fderiv ℝ (ψ.stage s) p).det :=
    ContinuousLinearMap.continuous_det.comp
      (ContDiff.fderiv (m := 1) (n := 0) hψ (contDiff_const (c := p)) (by simp)).continuous
  have h1 : (fderiv ℝ (ψ.stage 0) p).det = 1 := by
    rw [ψ.stage_zero]
    have : fderiv ℝ (Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞) p =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := fderiv_id
    rw [this]
    exact LinearMap.det_id
  by_contra hneg
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.1 hneg⟩
    ⟨0, h1.symm ▸ zero_le_one⟩
  exact det_fderiv_ne_zero (ψ.stage s) p hs

/-! ### Two examples -/

/-- The flat unit disc with the upward normal is an oriented Seifert surface of the unit circle. -/
theorem isOrientedSurface_planeDisc : Knot.IsSeifertMatrix.IsOrientedSurface Knot.unknot
    Knot.planeDisc fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  refine ⟨⟨0, Knot.planeDisc_isOfType⟩, fun p hp => ?_, fun p hp => ?_, contDiff_const,
    fun p _ => by simp, fun γ w hγ hw => ?_⟩
  · rw [Knot.carrier_unknot] at hp
    exact Knot.isSurfaceAt_planeDisc hp
  · rw [Knot.carrier_unknot] at hp ⊢
    exact Knot.isSurfaceWithEdgeAt_planeDisc hp
  · obtain ⟨h1, h2⟩ := Knot.planeDisc_velocity hγ hw 1
    refine ⟨h1, fun i t h0 => ?_⟩
    obtain ⟨d, hd, hdet⟩ := h2 i t h0
    rw [hdet, one_mul]
    exact hd

/-- The shear isotopy: at the time `t` it is the map `(x, y, z) ↦ (x, y, z + t x)`. -/
def shear : AmbientIsotopy (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  .ofContDiff (f := fun t p => p + (t * p 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (g := fun t p => p - (t * p 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (by fun_prop) (by fun_prop) (fun t p => by simp) (fun t p => by simp) fun p => by simp

/-- The stages of the shear isotopy. -/
theorem shear_apply (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shear.stage t p = p + (t * p 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl

/-- The inverses of the stages of the shear isotopy. -/
theorem shear_symm_apply (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (shear.stage t).symm p = p - (t * p 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl

/-- The derivative of the linear map `(x, y, z) ↦ (x, y, z + c x)` is the map itself. -/
theorem fderiv_shear (c : ℝ) (q w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
      p + (c * p 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) q w =
        w + (c * w 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have h : (fun p : EuclideanSpace ℝ (Fin 3) =>
      p + (c * p 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
        (ContinuousLinearMap.id ℝ _ + (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    funext fun p => by simp
  rw [h, ContinuousLinearMap.fderiv]
  simp

end Published3.SeifertImage
