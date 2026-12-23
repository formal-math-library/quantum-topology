/-
Exteriors of tubes and their boundary tori.
-/
import Canon.Lemmas.Knot.TubeAmbientSupport
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.ImmersionComposite
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.OpenImageInterior
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ExteriorBoundary
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SuturedDiffeo
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.TorusBands
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkPiece
import Canon.Lemmas.Sutured.BoundaryCoordinate

/-!
# Exteriors of tubes

The boundary of the exterior of a tube is a torus.  Isotopies of this torus extend to the manifold,
and the collars of meridional sutures are bands about meridians of it.

## Main definitions

* `InstantonKnot.IsTubeExterior γ T j`: by `j` the sutured manifold `γ` is the exterior of the tube
  `T` with two meridional sutures.

## Main results

* `InstantonKnot.exists_diffeomorph_of_torus`: isotopies of the boundary torus extend.
* `InstantonKnot.IsTubeExterior.exists_isMeridianPair`: the collars of the sutures as bands.
* `InstantonKnot.IsTubeExterior.exists_changeTube`: another tube has the same exterior.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open Canon (IsAnnularBand IsIsotopicToIdIn)
open SeibergWitten.TorsionSide (endModel punctMap punctMap_injective isLocalDiffeomorph_punctMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Extension

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1}

/-- **Isotopies of the boundary torus of a tube extend** to the manifold, with the knot and the
exterior of the tube of any radius `r` above one fixed. -/
theorem exists_diffeomorph_of_torus (T : Knot.Tube K) {g : Circle × Circle → Circle × Circle}
    (hg : IsIsotopicToIdIn (ModelWithCorners.prod (𝓡 1) (𝓡 1)) univ g) {r : ℝ} (hr : 1 < r) :
    ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, (∀ o : Manifold.Orientation (𝓡 3) M, o.Preserves o Ξ) ∧
      (∀ q, Ξ (punctMap T 0 (q, 0)) = punctMap T 0 (g q, 0)) ∧
        (∀ x, Ξ x ∈ T.exterior ↔ x ∈ T.exterior) ∧ (∀ t, Ξ (K 0 t) = K 0 t) ∧
          ∀ x, (∀ t w, ‖w‖ < r → x ≠ T 0 (t, w)) → Ξ x = x := by
  obtain ⟨Φ, h1, h2, h3, h4, -⟩ := hg
  have hlog : 0 < Real.log r := Real.log_pos hr
  let χ : ContDiffBump (0 : ℝ) := ⟨Real.log r / 2, Real.log r, half_pos hlog, half_lt_self hlog⟩
  have hχ : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * χ p.2 :=
    contDiff_fst.mul (χ.contDiff.comp contDiff_snd)
  let F : ℝ → (Circle × Circle) × ℝ → (Circle × Circle) × ℝ := fun u p => (Φ (u * χ p.2) p.1, p.2)
  have hF : ContMDiff (𝓘(ℝ).prod endModel) endModel ∞
      fun p : ℝ × (Circle × Circle) × ℝ => F p.1 p.2 :=
    (h1.comp ((hχ.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_snd.comp contMDiff_snd))).prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd)
  have hF' : ContMDiff (𝓘(ℝ).prod endModel) endModel ∞
      fun p : ℝ × (Circle × Circle) × ℝ => ((Φ (p.1 * χ p.2.2)).symm p.2.1, p.2.2) :=
    (h2.comp ((hχ.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_snd.comp contMDiff_snd))).prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd)
  let G : ℝ → ((Circle × Circle) × ℝ) ≃ₘ^∞⟮endModel, endModel⟯ ((Circle × Circle) × ℝ) :=
    fun u => ⟨⟨F u, fun p => ((Φ (u * χ p.2)).symm p.1, p.2),
      fun p => Prod.ext ((Φ (u * χ p.2)).symm_apply_apply p.1) rfl,
      fun p => Prod.ext ((Φ (u * χ p.2)).apply_symm_apply p.1) rfl⟩,
      hF.comp (contMDiff_const.prodMk contMDiff_id), hF'.comp (contMDiff_const.prodMk contMDiff_id)⟩
  have hF0 (u : ℝ) (p : (Circle × Circle) × ℝ) (hp : Real.log r ≤ dist p.2 0) : F u p = p := by
    have h0 : χ p.2 = 0 := χ.zero_of_le_dist hp
    exact Prod.ext (by simp only [F, h0, mul_zero, h3]) rfl
  have hd := isLocalDiffeomorph_punctMap T 0
  obtain ⟨Ψ, hΨ, hΨF, hΨ0, hΨC⟩ := Manifold.exists_diffeomorph_family_extend (ψ := punctMap T 0)
    (I := endModel) (J := 𝓡 3)
    (.of_continuous_injective_isOpenMap hd.contMDiff.continuous
      (fun p q h => (punctMap_injective T h).2) hd.isOpenMap) hd.contMDiff
    (fun p => (hd.mfderivToContinuousLinearEquiv (by simp) p).bijective) hF
    (fun u => (G u).bijective)
    (fun u p => ((G u).mfderivToContinuousLinearEquiv (by simp) p).bijective)
    (C := univ ×ˢ Metric.closedBall (0 : ℝ) (Real.log r))
    (isCompact_univ.prod (isCompact_closedBall _ _)) fun u p hp =>
      hF0 u p (le_of_lt (not_le.1 fun h => hp ⟨trivial, h⟩))
  have hfix (u : ℝ) (x : M) (hx : x ∉ range (punctMap T 0)) : Ψ u x = x :=
    hΨC u x fun h => hx (image_subset_range _ _ h)
  refine ⟨Ψ 1, fun o => o.preserves_of_diffeomorph_family Ψ hΨ ?_ 1, fun q => ?_, fun x => ?_,
    fun t => hfix 1 _ ?_, fun x hx => ?_⟩
  · exact Diffeomorph.ext fun x => hΨ0 0 (funext fun p => Prod.ext (by simp [F, h3]) rfl) x
  · rw [hΨF, ← h4]
    simp only [F, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), mul_one]
  · by_cases hx : x ∈ range (punctMap T 0)
    · obtain ⟨p, rfl⟩ := hx
      rw [hΨF, punctMap, punctMap, T.apply_mem_exterior_iff, T.apply_mem_exterior_iff,
        SeibergWitten.TorsionSide.norm_exp_smul, SeibergWitten.TorsionSide.norm_exp_smul]
    · rw [hfix 1 x hx]
  · rintro ⟨p, hp⟩
    exact (K.mem_complement _).1 (SeibergWitten.TorsionSide.punctMap_mem_complement T 0 p) 0 t
      hp.symm
  · by_cases h : x ∈ range (punctMap T 0)
    · obtain ⟨p, rfl⟩ := h
      rw [hΨF, hF0 1 p (le_of_not_gt fun hp => hx _ _ ?_ rfl)]
      rw [SeibergWitten.TorsionSide.norm_exp_smul, ← Real.lt_log_iff_exp_lt (by linarith)]
      rw [dist_zero_right, Real.norm_eq_abs] at hp
      linarith [neg_abs_le p.2]
    · exact hfix 1 x h

end Extension

section Exterior

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}

/-- By the map `j` the sutured manifold is the exterior of the tube `T` with two meridional
sutures.  Without `oZ` the 3-sphere is meant. -/
structure IsTubeExterior (γ : Sutured.SuturedManifold o) (T : Knot.Tube K) (j : M → Z)
    (oZ : Manifold.Orientation (𝓡 3) Z := by exact Manifold.sphereOrientation 3) : Prop where
  isEmbedding : IsEmbedding j
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j
  preserves : o.Preserves oZ j
  range_eq : range j = T.exterior
  numAnnuli : γ.numAnnuli = 2
  tori : γ.tori = ∅
  exists_suture : ∀ i, ∃ t₀ : ℝ, j '' range (γ.suture i) = T 0 '' ({t₀} ×ˢ Metric.sphere (0 : ℂ) 1)

/-- The covering of the cylinder by the plane, with period one. -/
def cylinderCover (q : ℝ × ℝ) : Circle × ℝ := (Circle.exp (2 * Real.pi * q.1), q.2)

theorem contMDiff_cylinderCover :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) ∞ cylinderCover :=
  (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
    contDiff_snd.contMDiff

theorem injective_mfderiv_cylinderCover (p : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) cylinderCover p) := by
  have hexp := Manifold.isLocalDiffeomorph_circleExp (n := ∞)
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun q : ℝ × ℝ => Circle.exp (2 * Real.pi * q.1)) p
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * Real.pi * p.1)).comp
        ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
    (hexp.mdifferentiable (by simp) _).hasMFDerivAt.comp p
      (hasFDerivAt_fst.const_mul _).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => q.2) p
      (ContinuousLinearMap.snd ℝ ℝ ℝ) := hasFDerivAt_snd.hasMFDerivAt
  rw [show cylinderCover = fun q => (Circle.exp (2 * Real.pi * q.1), q.2) from rfl,
    (h1.prodMk h2).mfderiv]
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  obtain ⟨hx, hy⟩ := Prod.ext_iff.1 h
  have hx' := (hexp.mfderivToContinuousLinearEquiv (by simp) (2 * Real.pi * p.1)).injective hx
  exact Prod.ext (mul_left_cancel₀ Real.two_pi_pos.ne' hx') hy

/-- The boundary torus of a tube. -/
def torusMap (T : Knot.Tube K) (q : Circle × Circle) : Z := punctMap T 0 (q, 0)

omit [IsManifold (𝓡 3) ∞ Z] in
theorem torusMap_injective (T : Knot.Tube K) : Injective (torusMap T) := fun _ _ h =>
  (Prod.ext_iff.1 (punctMap_injective T h).2).1

theorem contMDiff_torusMap (T : Knot.Tube K) :
    ContMDiff (ModelWithCorners.prod (𝓡 1) (𝓡 1)) (𝓡 3) ∞ (torusMap T) :=
  (isLocalDiffeomorph_punctMap T 0).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

theorem injective_mfderiv_torusMap (T : Knot.Tube K) (q : Circle × Circle) :
    Injective (mfderiv (ModelWithCorners.prod (𝓡 1) (𝓡 1)) (𝓡 3) (torusMap T) q) := by
  have h1 : HasMFDerivAt (ModelWithCorners.prod (𝓡 1) (𝓡 1)) endModel
    (fun q : Circle × Circle => (q, (0 : ℝ))) q _ :=
    (hasMFDerivAt_id q).prodMk (hasMFDerivAt_const (0 : ℝ) q)
  have hd := isLocalDiffeomorph_punctMap T 0
  have h2 := (hd.mdifferentiable (by simp) (q, 0)).hasMFDerivAt.comp q h1
  rw [show torusMap T = punctMap T 0 ∘ fun q => (q, 0) from rfl, h2.mfderiv]
  exact (hd.mfderivToContinuousLinearEquiv (by simp) (q, 0)).injective.comp
    fun v w h => (Prod.ext_iff.1 h).1

omit [IsManifold (𝓡 3) ∞ Z] in
theorem torusMap_exp (T : Knot.Tube K) (t : ℝ) (z : Circle) :
    torusMap T (Circle.exp t, z) = T 0 (t, z) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  exact T.apply_eq_iff.2 ⟨rfl, by simp, m, by linarith⟩

variable [T2Space Z]

omit [IsManifold (𝓡 3) ∞ Z] in
/-- The boundary torus is the frontier of the exterior. -/
theorem exists_torusMap_eq_iff (T : Knot.Tube K) (x : Z) :
    (∃ q, torusMap T q = x) ↔ x ∈ frontier T.exterior := by
  rw [T.frontier_exterior, mem_iUnion]
  constructor
  · rintro ⟨⟨z, z'⟩, rfl⟩
    rw [← Circle.exp_arg z, torusMap_exp]
    exact ⟨0, _, ⟨trivial, mem_sphere_zero_iff_norm.2 z'.norm_coe⟩, rfl⟩
  · rintro ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [Subsingleton.elim i 0]
    exact ⟨(Circle.exp t, ⟨w, hw⟩), torusMap_exp T t _⟩

namespace IsTubeExterior

variable {γ : Sutured.SuturedManifold o} {T : Knot.Tube K} {j : M → Z}

theorem mem_boundary_iff (h : IsTubeExterior γ T j oZ) (x : M) :
    x ∈ (𝓡∂ 3).boundary M ↔ ∃ q, torusMap T q = j x := by
  rw [exists_torusMap_eq_iff, ← h.range_eq]
  exact isBoundaryPoint_iff_mem_frontier h.isEmbedding h.contMDiff
    (bijective_mfderiv_of_preserves h.preserves) x

/-- A set of the boundary torus is open if the rest of the boundary is closed. -/
theorem isOpen_preimage (h : IsTubeExterior γ T j oZ) {S C : Set M} (hC : IsClosed C)
    (hSC : ∀ x ∈ (𝓡∂ 3).boundary M, x ∈ S ↔ x ∉ C) : IsOpen (torusMap T ⁻¹' (j '' S)) := by
  have h1 : torusMap T ⁻¹' (j '' S) = (torusMap T ⁻¹' (j '' C))ᶜ := by
    ext q
    obtain ⟨x, hx⟩ : torusMap T q ∈ range j := by
      rw [h.range_eq]
      exact T.isClosed_exterior.frontier_subset ((exists_torusMap_eq_iff T _).1 ⟨q, rfl⟩)
    rw [mem_compl_iff, mem_preimage, mem_preimage, ← hx, h.isEmbedding.injective.mem_set_image,
      h.isEmbedding.injective.mem_set_image]
    exact hSC x ((h.mem_boundary_iff x).2 ⟨q, hx.symm⟩)
  rw [h1]
  exact ((hC.isCompact.image h.isEmbedding.continuous).isClosed.preimage
    (contMDiff_torusMap T).continuous).isOpen_compl

/-- The collars of the sutures are bands about two meridians of the boundary torus. -/
theorem exists_isMeridianPair (h : IsTubeExterior γ T j oZ) :
    ∃ (c : Fin 2 → ℝ × ℝ → Circle × Circle) (a : Fin 2 → Circle),
      IsMeridianPair c a (torusMap T ⁻¹' (j '' aboveSutures γ))
        (torusMap T ⁻¹' (j '' belowSutures γ)) ∧
          ∀ i q, torusMap T (c i q) =
            j (γ.collar (finCongr h.numAnnuli.symm i) (cylinderCover q)) := by
  have hc (i) (p : Circle × ℝ) := (h.mem_boundary_iff (γ.collar i p)).1 (γ.collar_subset i ⟨p, rfl⟩)
  choose c₀ hc₀ using hc
  choose t ht using h.exists_suture
  set e := finCongr h.numAnnuli.symm
  have hj := h.isEmbedding.injective
  have hmem (S : Set M) (i) (p) : c₀ i p ∈ torusMap T ⁻¹' (j '' S) ↔ γ.collar i p ∈ S := by
    rw [mem_preimage, hc₀, hj.mem_set_image]
  have hcore (i) (q : Circle × Circle) : q.1 = Circle.exp (t i) ↔ ∃ z, c₀ i (z, 0) = q := by
    constructor
    · obtain ⟨z, z'⟩ := q
      rintro rfl
      obtain ⟨-, ⟨u, rfl⟩, hu⟩ := (ht i).symm.subset
        ⟨(t i, (z' : ℂ)), ⟨rfl, mem_sphere_zero_iff_norm.2 z'.norm_coe⟩, rfl⟩
      refine ⟨u, torusMap_injective T ?_⟩
      rw [hc₀, torusMap_exp]
      exact hu
    · rintro ⟨z, rfl⟩
      obtain ⟨⟨u, w⟩, ⟨rfl, hw⟩, he⟩ := (ht i).subset ⟨_, ⟨z, rfl⟩, rfl⟩
      have h1 : c₀ i (z, 0) = (Circle.exp (t i), ⟨w, hw⟩) := torusMap_injective T
        ((hc₀ i _).trans (he.symm.trans (torusMap_exp T (t i) ⟨w, hw⟩).symm))
      rw [h1]
  have hcol (i : Fin 2) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
      fun q => j (γ.collar (e i) (cylinderCover q)) :=
    (h.contMDiff.comp (γ.collar (e i)).contMDiff).comp contMDiff_cylinderCover
  have hsm (i : Fin 2) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (ModelWithCorners.prod (𝓡 1) (𝓡 1)) ∞ fun q =>
      c₀ (e i) (cylinderCover q) := by
    have h1 : (torusMap T ∘ fun q => c₀ (e i) (cylinderCover q)) =
      fun q => j (γ.collar (e i) (cylinderCover q)) := funext fun q => hc₀ _ _
    refine Manifold.contMDiff_of_comp_immersion (contMDiff_torusMap T)
      (injective_mfderiv_torusMap T) ?_ (h1 ▸ hcol i)
    exact ((contMDiff_torusMap T).continuous.isClosedEmbedding
      (torusMap_injective T)).isEmbedding.continuous_iff.2 (h1 ▸ (hcol i).continuous)
  refine ⟨fun i q => c₀ (e i) (cylinderCover q), fun i => Circle.exp (t (e i)),
    ⟨fun i => ⟨?_, ?_, ?_, ?_⟩, fun i k hij => ?_, fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun i q => hc₀ _ _⟩
  · exact hsm i
  · intro x s
    show c₀ (e i) (cylinderCover _) = c₀ (e i) (cylinderCover _)
    congr 1
    exact Prod.ext (by simp [cylinderCover, mul_add]) rfl
  · intro p q hpq
    have h1 := congrArg (torusMap T) hpq
    rw [hc₀, hc₀] at h1
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 ((γ.collar_isEmbedding _).injective (hj h1))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2.symm
    exact ⟨h3, m, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
  · intro q
    have h1 := mfderiv_comp q ((contMDiff_torusMap T).mdifferentiable (by simp) _)
      ((hsm i).mdifferentiable (by simp) q)
    rw [show (torusMap T ∘ fun q => c₀ (e i) (cylinderCover q)) =
      j ∘ γ.collar (e i) ∘ cylinderCover from funext fun q => hc₀ _ _,
      mfderiv_comp q (h.contMDiff.mdifferentiable (by simp) _)
        (((γ.collar (e i)).contMDiff.comp contMDiff_cylinderCover).mdifferentiable (by simp) q),
      mfderiv_comp q ((γ.collar (e i)).contMDiff.mdifferentiable (by simp) _)
        (contMDiff_cylinderCover.mdifferentiable (by simp) q)] at h1
    have h2 := (bijective_mfderiv_of_preserves h.preserves _).1.comp
      ((γ.injective_mfderiv_collar (e i) (cylinderCover q)).comp
        (injective_mfderiv_cylinderCover q))
    let D : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (ModelWithCorners.prod (𝓡 1) (𝓡 1))
        (fun q => c₀ (e i) (cylinderCover q)) q
    have h3 : Injective D := fun v w hvw => h2 ((DFunLike.congr_fun h1 v).trans
      ((congrArg (mfderiv (ModelWithCorners.prod (𝓡 1) (𝓡 1)) (𝓡 3) (torusMap T) _) hvw).trans
      (DFunLike.congr_fun h1 w).symm))
    exact ⟨h3, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).1 h3⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h1 := congrArg (torusMap T) hq
    rw [hc₀, hc₀] at h1
    exact hij (e.injective (collar_eq_collar (hj h1)).1).symm
  · ext q
    rw [mem_prod, mem_singleton_iff, and_iff_left (mem_univ _), hcore]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨z, rfl⟩
      refine ⟨Complex.arg z / (2 * Real.pi), congrArg (c₀ (e i)) (Prod.ext ?_ rfl)⟩
      show Circle.exp (2 * Real.pi * (Complex.arg z / (2 * Real.pi))) = z
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  · refine h.isOpen_preimage (isClosed_below_or_on (γ := γ)) fun x hx => ⟨fun h1 => ?_, fun h1 =>
      ((mem_boundary_iff_sutures h.tori).1 hx).resolve_right h1⟩
    rintro (h2 | ⟨i, z, rfl⟩)
    · exact disjoint_left.1 disjoint_sutures h1 h2
    · exact lt_irrefl _ (collar_mem_aboveSutures.1 h1)
  · refine h.isOpen_preimage (isClosed_above_or_on (γ := γ))
      fun x hx => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rintro (h2 | ⟨i, z, rfl⟩)
      · exact disjoint_left.1 disjoint_sutures h2 h1
      · exact lt_irrefl _ (collar_mem_belowSutures.1 h1)
    · rcases (mem_boundary_iff_sutures h.tori).1 hx with h2 | h2 | h2
      exacts [absurd (Or.inl h2) h1, h2, absurd (Or.inr h2) h1]
  · exact (disjoint_image_iff hj |>.2 disjoint_sutures).preimage _
  · ext q
    obtain ⟨x, hx⟩ : torusMap T q ∈ range j := by
      rw [h.range_eq]
      exact T.isClosed_exterior.frontier_subset ((exists_torusMap_eq_iff T _).1 ⟨q, rfl⟩)
    have h1 := (mem_boundary_iff_sutures h.tori).1 ((h.mem_boundary_iff x).2 ⟨q, hx.symm⟩)
    rw [mem_union, mem_preimage, mem_preimage, ← hx, hj.mem_set_image, hj.mem_set_image]
    constructor
    · rintro h2 i hi
      obtain ⟨z, rfl⟩ := (hcore (e i) q).1 hi
      rw [hc₀] at hx
      obtain rfl := hj hx
      rw [collar_mem_aboveSutures, collar_mem_belowSutures] at h2
      exact h2.elim (lt_irrefl _) (lt_irrefl _)
    · intro h2
      refine (or_assoc.2 h1).resolve_right ?_
      rintro ⟨i, z, rfl⟩
      refine h2 (e.symm i) ((hcore _ q).2 ⟨z, torusMap_injective T ?_⟩)
      rw [hc₀, e.apply_symm_apply, hx]
  · exact fun i x s hs => (hmem _ _ _).2 (collar_mem_aboveSutures.2 hs)
  · exact fun i x s hs => (hmem _ _ _).2 (collar_mem_belowSutures.2 hs)

/-- Another tube of the knot has the same exterior, up to a diffeomorphism that fixes the knot and
every point outside the two tubes, and that is homotopic to the identity off the knot. -/
theorem exists_changeTube (h : IsTubeExterior γ T j oZ) (T' : Knot.Tube K) :
    ∃ Ξ : Z ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Z, (∀ o : Manifold.Orientation (𝓡 3) Z, o.Preserves o Ξ) ∧
      (∀ t, Ξ (K 0 t) = K 0 t) ∧ IsTubeExterior γ T' (Ξ ∘ j) oZ ∧
        (∀ x, (∀ p, T 0 p ≠ x) → (∀ p, T' 0 p ≠ x) → Ξ x = x) ∧
          ∃ f : C(K.complement, K.complement), (∀ x, (f x : Z) = Ξ x) ∧ f.Homotopic (.id _) := by
  obtain ⟨Ξ, ho, hΞ, hs, hf⟩ := T.exists_diffeomorph_meridians T'
  have hball : Metric.ball (0 : ℂ) 1 = norm ⁻¹' Iio 1 := ext fun _ => mem_ball_zero_iff
  have hsph (r : ℝ) : Metric.sphere (0 : ℂ) r = norm ⁻¹' {r} :=
    ext fun _ => mem_sphere_zero_iff_norm
  refine ⟨Ξ, ho, fun t => ?_, ⟨Ξ.toHomeomorph.isEmbedding.comp h.isEmbedding,
    Ξ.contMDiff.comp h.contMDiff, ?_, ?_, h.numAnnuli, h.tori, fun i => ?_⟩, fun x hx hx' => ?_, hf⟩
  · have h1 := hΞ 0 {t} {0} (singleton_subset_iff.2 (mem_Iic.2 zero_le_one))
    rw [← hsph, Metric.sphere_zero, singleton_prod_singleton, image_singleton, image_singleton,
      image_singleton, T.core, T'.core] at h1
    exact singleton_injective h1
  · exact fun x => (ho _ (j x)).comp (h.preserves x) (Ξ.contMDiff.mdifferentiable (by simp) _)
      (h.contMDiff.mdifferentiable (by simp) x)
  · rw [range_comp, h.range_eq, Knot.Tube.exterior, Knot.Tube.exterior,
      image_compl_eq (f := Ξ) Ξ.toEquiv.bijective, Knot.Tube.openTube, Knot.Tube.openTube,
      image_iUnion]
    refine congrArg _ (iUnion_congr fun i => ?_)
    rw [hball, hΞ _ _ _ Iio_subset_Iic_self]
  · obtain ⟨t₀, ht₀⟩ := h.exists_suture i
    exact ⟨t₀, by rw [image_comp, ht₀, hsph, hΞ _ _ _ (singleton_subset_iff.2 self_mem_Iic)]⟩
  · exact hs x (fun i => Subsingleton.elim 0 i ▸ hx) fun i => Subsingleton.elim 0 i ▸ hx'

omit [T2Space Z] in
/-- Only the exterior of the tube and the meridians on its boundary matter. -/
theorem congr (h : IsTubeExterior γ T j oZ) {S : Knot.Tube K} (hE : S.exterior = T.exterior)
    (hS : ∀ t : ℝ, S 0 '' ({t} ×ˢ Metric.sphere (0 : ℂ) 1) =
      T 0 '' ({t} ×ˢ Metric.sphere (0 : ℂ) 1)) : IsTubeExterior γ S j oZ :=
  { h with
    range_eq := h.range_eq.trans hE.symm
    exists_suture := fun i => (h.exists_suture i).imp fun t ht => ht.trans (hS t).symm }

end IsTubeExterior

end Exterior

end FurtherProofs.InstantonKnot
