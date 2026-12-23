/-
A smooth circle of the two-sphere is carried onto the equator by an isotopy.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.DehnLickorish.DiscChart
import Canon.Lemmas.FloerApplications.LensSpace.Integral.LevelCircle
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotNodeOfCharts.SurfaceDisc
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeCurves
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold.SphereCone

/-!
# Smooth circles of the sphere

A smooth function on the two-sphere with regular zeros which form one circle has, after an isotopy
of the sphere, the sign of the third coordinate or the opposite one.

## Main results

* `FloerNaturality.FlatBall.exists_isotopy_sign`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Metric Module Function Filter Topology

noncomputable section

namespace FloerNaturality.FlatBall

/-- Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The point of the sphere above the origin. -/
def pole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The height of a point of the plane carried to the sphere. -/
theorem sphereBall_pole_two (x : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.sphereBall pole x : EuclideanSpace ℝ (Fin 3)) 2 =
      (‖x‖ ^ 2 + 1)⁻¹ * (‖x‖ ^ 2 - 1) := by
  have h : ((Manifold.stereoIso pole).symm x : E3) 2 = 0 := by
    have := Submodule.mem_orthogonal_singleton_iff_inner_right.1
      ((Manifold.stereoIso pole).symm x).2
    simpa [pole, EuclideanSpace.inner_single_left] using this
  have hp : (pole : E3) 2 = 1 := by simp [pole]
  rw [Manifold.sphereBall_coe]
  simp [h, hp]

/-- An open hemisphere is connected. -/
theorem isPreconnected_hemisphere (f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    IsPreconnected {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < f x} := by
  have hne : ∀ z : E3, 0 < f z → z ≠ 0 := fun z hz h => by simp [h] at hz
  have h : {x : S2 | 0 < f x} = Manifold.SphereCone.radial pole '' {z : E3 | 0 < f z} := by
    ext x
    refine ⟨fun hx => ⟨x, hx, Manifold.SphereCone.radial_coe _ x⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    show 0 < f (Manifold.SphereCone.radial pole z : E3)
    rw [Manifold.SphereCone.coe_radial _ (hne z hz), map_smul]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hne z hz))) hz
  rw [h]
  exact ((convex_halfSpace_gt f.isLinear 0).isPreconnected).image _
    ((Manifold.SphereCone.continuousOn_radial pole).mono hne)

/-- A function on the sphere which vanishes on the equator only, and takes both signs, has the
sign of the height or the opposite one. -/
theorem sign_eq_or_of_equator {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hg : Continuous g)
    (hz : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      g x = 0 ↔ (x : EuclideanSpace ℝ (Fin 3)) 2 = 0)
    (hneg : ∃ x, g x < 0) (hpos : ∃ x, 0 < g x) :
    (∀ x, SignType.sign (g x) = SignType.sign ((x : EuclideanSpace ℝ (Fin 3)) 2)) ∨
      ∀ x, SignType.sign (g x) = -SignType.sign ((x : EuclideanSpace ℝ (Fin 3)) 2) := by
  -- the sign is constant on the hemispheres
  have key : ∀ f : E3 →L[ℝ] ℝ, (∀ x : S2, 0 < f x → g x ≠ 0) →
      (∀ x : S2, 0 < f x → 0 < g x) ∨ ∀ x : S2, 0 < f x → g x < 0 := fun f hf => by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨x, hx, hgx⟩, y, hy, hgy⟩ := hcon
    obtain ⟨c, hc, hc0⟩ := (isPreconnected_hemisphere f).intermediate_value hx hy
      hg.continuousOn (show (0 : ℝ) ∈ Icc (g x) (g y) from ⟨hgx, hgy⟩)
    exact hf c hc hc0
  have h1 := key (EuclideanSpace.proj (2 : Fin 3)) fun x hx h => hx.ne' ((hz x).1 h)
  have h2 := key (-EuclideanSpace.proj (2 : Fin 3)) fun x hx h => hx.ne' (by
    show -((x : E3) 2) = 0
    rw [(hz x).1 h, neg_zero])
  have h2' : (∀ x : S2, (x : E3) 2 < 0 → 0 < g x) ∨ ∀ x : S2, (x : E3) 2 < 0 → g x < 0 := by
    refine h2.imp (fun h x hx => h x ?_) fun h x hx => h x ?_ <;> exact neg_pos.2 hx
  have h1' : (∀ x : S2, 0 < (x : E3) 2 → 0 < g x) ∨ ∀ x : S2, 0 < (x : E3) 2 → g x < 0 := h1
  obtain ⟨a, ha⟩ := hneg
  obtain ⟨b, hb⟩ := hpos
  have ha0 : (a : E3) 2 ≠ 0 := fun h => ha.ne ((hz a).2 h)
  have hb0 : (b : E3) 2 ≠ 0 := fun h => hb.ne' ((hz b).2 h)
  rcases h1' with h1 | h1 <;> rcases h2' with h2 | h2
  · exact absurd ha (not_lt.2 (ha0.lt_or_gt.elim (fun h => (h2 a h).le) fun h => (h1 a h).le))
  · left
    intro x
    rcases lt_trichotomy ((x : E3) 2) 0 with h | h | h
    · rw [sign_neg h, sign_neg (h2 x h)]
    · rw [h, (hz x).2 h]
    · rw [sign_pos h, sign_pos (h1 x h)]
  · right
    intro x
    rcases lt_trichotomy ((x : E3) 2) 0 with h | h | h
    · rw [sign_neg h, sign_pos (h2 x h), neg_neg]
    · rw [h, (hz x).2 h, sign_zero, neg_zero]
    · rw [sign_pos h, sign_neg (h1 x h)]
  · exact absurd hb (not_lt.2 (hb0.lt_or_gt.elim (fun h => (h2 b h).le) fun h => (h1 b h).le))

/-- A smooth function on the sphere with a regular zero takes negative values. -/
theorem exists_neg_of_regular {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g) {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hp : g p = 0) (hreg : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g p ≠ 0) : ∃ x, g x < 0 := by
  by_contra hcon
  push Not at hcon
  set i := Manifold.sphereBall (n := 2) (-p)
  obtain ⟨w, hw⟩ : p ∈ range i := by
    rw [Manifold.range_sphereBall]
    exact fun h => ne_neg_of_mem_unit_sphere ℝ p h
  have hi := Manifold.isLocalDiffeomorph_sphereBall (n := 2) (-p) w
  have hbij : Bijective (mfderiv (𝓡 2) (𝓡 2) i w) :=
    (hi.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hmin : IsLocalMin (g ∘ i) w := Eventually.of_forall fun y => by
    show g (i w) ≤ g (i y)
    rw [hw, hp]
    exact hcon _
  have h0 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (g ∘ i) w = 0 := by
    rw [mfderiv_eq_fderiv]
    exact hmin.fderiv_eq_zero
  rw [mfderiv_comp w (hg.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))] at h0
  rw [← hw] at hreg
  refine hreg (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨u, rfl⟩ := hbij.2 v
  exact DFunLike.congr_fun h0 u

/-- **A smooth circle of the sphere is carried onto the equator by an isotopy.** -/
theorem exists_isotopy_sign {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x ≠ 0)
    {γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hγ : Continuous γ)
    (hinj : Injective γ) (hγf : ∀ x, f x = 0 ↔ x ∈ range γ) :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Manifold.IsSmoothlyIsotopicRefl φ ∧
      ((∀ x, SignType.sign (f (φ x)) = SignType.sign ((x : EuclideanSpace ℝ (Fin 3)) 2)) ∨
        ∀ x, SignType.sign (f (φ x)) = -SignType.sign ((x : EuclideanSpace ℝ (Fin 3)) 2)) := by
  have hγ1 : f (γ 1) = 0 := (hγf _).2 (mem_range_self 1)
  obtain ⟨p₀, hp₀⟩ := exists_neg_of_regular hf hγ1 (hreg _ hγ1)
  obtain ⟨p₁, hp₁⟩ := exists_neg_of_regular (g := -f) hf.neg
    (by rw [Pi.neg_apply, hγ1, neg_zero]) (by
      rw [mfderiv_neg]
      exact neg_ne_zero.2 (hreg _ hγ1))
  -- the plane off a point which is not on the circle
  set ℓ : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
  set ψ : ℂ → S2 := Manifold.sphereBall p₀ ∘ ℓ with hψdef
  have hψ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ := fun z =>
    (ℓ.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := S2)
      (Manifold.isLocalDiffeomorph_sphereBall p₀ (ℓ z))
  have hψi : Injective ψ := (Manifold.injective_sphereBall p₀).comp ℓ.injective
  have hψr : range ψ = {p₀}ᶜ := by
    rw [← Manifold.range_sphereBall (n := 2) p₀]
    exact ℓ.surjective.range_comp _
  have hemb : IsOpenEmbedding ψ :=
    .of_continuous_injective_isOpenMap hψ.contMDiff.continuous hψi hψ.isOpenMap
  -- the circle in the plane
  have hγr : ∀ ζ, ∃ z, ψ z = γ ζ := fun ζ => by
    have h : γ ζ ∈ range ψ := by
      rw [hψr]
      exact fun h => hp₀.ne ((hγf p₀).2 ⟨ζ, h⟩)
    exact h
  choose γ' hγ' using hγr
  have hγ'c : Continuous γ' := by
    rw [hemb.isEmbedding.continuous_iff]
    exact hγ.congr fun ζ => (hγ' ζ).symm
  have hγ'i : Injective γ' := fun a b h => hinj (by rw [← hγ' a, ← hγ' b, h])
  have hγ'0 : ∀ ζ, f (ψ (γ' ζ)) = 0 := fun ζ => (hγf _).2 ⟨ζ, (hγ' ζ).symm⟩
  -- a smooth parameter of it, and a plane whose unit circle it is
  obtain ⟨b, hb, hbr⟩ := FarFloer.LensSpace.exists_isSmoothEmbedding_of_level
    (hγ'c.isClosedEmbedding hγ'i).isEmbedding (hf.comp hψ.contMDiff) hγ'0 fun ζ h0 => by
      refine hreg _ (hγ'0 ζ) (ContinuousLinearMap.ext fun v => ?_)
      obtain ⟨u, rfl⟩ := ((hψ (γ' ζ)).bijective_mfderiv (by simp)).2 v
      rw [mfderiv_comp _ (hf.mdifferentiableAt (by simp))
        (hψ.contMDiff.mdifferentiableAt (by simp))] at h0
      exact DFunLike.congr_fun h0 u
  obtain ⟨c, hc⟩ := FloerAnalysis.MOV.exists_simpleClosedCurve (g := ψ ∘ b)
    (Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) (hψ.contMDiff.comp hb.contMDiff)
      (hψi.comp hb.isEmbedding.injective) fun u => by
        rw [mfderiv_comp u (hψ.contMDiff.mdifferentiableAt (by simp))
          (hb.contMDiff.mdifferentiableAt (by simp))]
        exact ((hψ (b u)).bijective_mfderiv (by simp)).1.comp
          (hb.isImmersion.injective_mfderiv (by simp) u))
  have hcγ : c.range = range γ := by
    rw [hc, range_comp, hbr, ← range_comp]
    exact congrArg range (funext hγ')
  have : ConnectedSpace S2 := Subtype.connectedSpace (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast) 0 zero_le_one)
  let M : Canon.ClosedOrientedManifold 2 :=
    { carrier := S2
      orientation := (Manifold.sphereOrientation 2).toOther }
  obtain ⟨g, hg, hgi, hgγ⟩ := Canon.SimpleClosedCurve.exists_planeChart_of_plane (S := M) c
    hemb.isOpen_range hemb.isEmbedding.toHomeomorph (hc.trans_subset (range_comp_subset_range b ψ))
  rw [hcγ] at hgγ
  have hj : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (g ∘ ℓ.symm) := fun v =>
    (ℓ.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓡 2) (P := S2)
      (hg (ℓ.symm v))
  obtain ⟨φ, L, hφ, hL, hφj⟩ := FloerAnalysis.MOV.exists_isotopy_disc
    (Manifold.isLocalDiffeomorph_sphereBall (n := 2) pole) (Manifold.injective_sphereBall pole) hj
    (hgi.comp ℓ.symm.injective)
  have hLn : ∀ v, ‖L v‖ = ‖v‖ := fun v => by
    rcases hL with rfl | rfl
    · rfl
    · simp [EuclideanSpace.norm_eq]
  have hball : ∀ v : E2, ‖v‖ = 1 → v ∈ closedBall (0 : E2) 2 := fun v hv => by
    rw [mem_closedBall_zero_iff, hv]
    norm_num
  have hzero : ∀ x : S2, f (φ x) = 0 ↔ (x : E3) 2 = 0 := fun x => by
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ : φ x ∈ g '' sphere 0 1 := hgγ ▸ (hγf _).1 hx
      rw [mem_sphere_zero_iff_norm] at hz
      have hv : ‖L.symm (ℓ z)‖ = 1 := by
        rw [← hLn, L.apply_symm_apply, ℓ.norm_map, hz]
      have h1 : φ (Manifold.sphereBall pole (L.symm (ℓ z))) = φ x := by
        rw [hφj _ (hball _ hv), L.apply_symm_apply, comp_apply, ℓ.symm_apply_apply, hzx]
      rw [← φ.injective h1, sphereBall_pole_two, hv]
      norm_num
    · intro hx
      obtain ⟨v, rfl⟩ : x ∈ range (Manifold.sphereBall (n := 2) pole) := by
        rw [Manifold.range_sphereBall]
        rintro rfl
        simp [pole] at hx
      rw [sphereBall_pole_two] at hx
      have hv : ‖v‖ = 1 := by
        have h1 : ‖v‖ ^ 2 - 1 = 0 := by
          rcases mul_eq_zero.1 hx with h | h
          · exact absurd h (inv_ne_zero (by positivity))
          · exact h
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 (sub_eq_zero.1 h1)
      rw [hφj _ (hball _ hv)]
      refine (hγf _).2 (hgγ ▸ ⟨ℓ.symm (L v), ?_, rfl⟩)
      rw [mem_sphere_zero_iff_norm, ℓ.symm.norm_map, hLn, hv]
  refine ⟨φ, hφ, sign_eq_or_of_equator (hf.continuous.comp φ.continuous) hzero
    ⟨φ.symm p₀, ?_⟩ ⟨φ.symm p₁, ?_⟩⟩
  · rwa [φ.apply_symm_apply]
  · rw [φ.apply_symm_apply]
    exact neg_neg_iff_pos.1 hp₁

end FloerNaturality.FlatBall

end
