import Canon.Lemmas.Export.Waldhausen.SmoothSphere
import Canon.Lemmas.Export.Waldhausen.SurfaceInOpen
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Manifold3.SmoothIrreducible
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelPlane
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.PictureSpace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spheres that bound balls, and smooth irreducibility

In the proofs about the sides of regular levels a sphere is the regular zero set of a function on an
open set, and a ball is the closed unit ball of a chart onto the whole of space.  Officially a
smooth sphere is a smooth surface homeomorphic to the round sphere, and a ball is a smooth
handlebody of genus zero.  These agree, so `Canon.Chartwise.SpheresBoundBalls O` says, for an open
set `O`, that the manifold `O` is smoothly irreducible.

## Main results

All in the namespace `Published3.Links.SmoothIrreducible`.

* `boundsSmoothBallIn_iff`: the balls agree.
* `spheresBoundBalls_iff`: the property of an arbitrary set in official terms.
* `spheresBoundBalls_opens_iff`, `spheresBoundBalls_univ_iff`: for open sets and for the whole
  manifold it is smooth irreducibility.
-/

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Published3.Links.SmoothIrreducible

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The regular zeros of a smooth function on an open set form a smooth surface. -/
theorem isSmoothSurface_regularZeros {U : Set N} {f : N → ℝ} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U)
    (hreg : ∀ x ∈ U, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) :
    Manifold3.IsSmoothSurface {x | x ∈ U ∧ f x = 0} := by
  rintro x ⟨hxU, hx⟩
  obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) := by
    by_contra hc
    push Not at hc
    exact hreg x hxU hx (ContinuousLinearMap.ext hc)
  obtain ⟨ψ, hxψ, hψU, hψf, hψ, hψ'⟩ := Canon.Chartwise.exists_levelCoordinates hU hf hxU hv
  let L := Canon.FourPuncturedSphere.pictureEquiv
  let φ := ψ.transHomeomorph L.toHomeomorph
  have hlast (q : ℂ × ℝ) : L q 2 = q.2 := by simp [L]
  refine ⟨⟨φ.toPartialEquiv, φ.open_source, φ.open_target,
    L.contDiff.contMDiff.comp_contMDiffOn hψ,
    hψ'.comp L.symm.contDiff.contMDiff.contMDiffOn fun y hy => hy⟩, hxψ, ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, ⟨hys, -, hy⟩, rfl⟩
    refine ⟨φ.map_source hys, fun i hi => ?_⟩
    obtain rfl : i = 2 := by omega
    show L (ψ y) 2 = 0
    rw [hlast, hψf y hys, hy]
  · rintro p ⟨hp, hp2⟩
    have hys : φ.symm p ∈ ψ.source := φ.map_target hp
    refine ⟨φ.symm p, ⟨hys, hψU hys, ?_⟩, φ.right_inv hp⟩
    rw [← hψf _ hys, ← hlast]
    have h2 := hp2 (2 : Fin 3) le_rfl
    rwa [← show φ (φ.symm p) = p from φ.right_inv hp] at h2

/-- A diffeomorphism of the space onto an open ball of radius greater than one that keeps the unit
ball and its sphere. -/
theorem exists_chart_ball {r : ℝ} (hr : 1 < r) :
    ∃ h : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      h.source = univ ∧ h.target = ball 0 r ∧ ContDiff ℝ ∞ h ∧ ContDiffOn ℝ ∞ h.symm (ball 0 r) ∧
        h '' sphere 0 1 = sphere 0 1 ∧ h '' closedBall 0 1 = closedBall 0 1 := by
  have hr0 : 0 < r := one_pos.trans hr
  have hr1 : 0 < r ^ 2 - 1 := by nlinarith
  set s : ℝ := (√(r ^ 2 - 1))⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 (Real.sqrt_pos.2 hr1)
  have hs2 : s ^ 2 * (r ^ 2 - 1) = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt hr1.le, inv_mul_cancel₀ hr1.ne']
  let b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r
  let h := (Homeomorph.smulOfNeZero s hs0.ne').transOpenPartialHomeomorph b
  have hsrc : h.source = univ := by simp [h, b]
  have htgt : h.target = ball 0 r := by simp [h, b, OpenPartialHomeomorph.univBall_target _ hr0]
  have hb (y : EuclideanSpace ℝ (Fin 3)) : b y = r • (√(1 + ‖y‖ ^ 2))⁻¹ • y := by
    show OpenPartialHomeomorph.univBall 0 r y = _
    rw [OpenPartialHomeomorph.univBall, dif_pos hr0]
    exact add_zero _
  have hnorm (x : EuclideanSpace ℝ (Fin 3)) :
      ‖h x‖ ^ 2 - 1 = (‖x‖ ^ 2 - 1) / (1 + s ^ 2 * ‖x‖ ^ 2) := by
    have h0 : 0 < 1 + s ^ 2 * ‖x‖ ^ 2 := by positivity
    rw [show h x = b (s • x) from rfl, hb, norm_smul, norm_smul, norm_smul, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hr0.le,
      Real.norm_of_nonneg hs0.le, mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt h0.le]
    field_simp
    linear_combination ‖x‖ ^ 2 * hs2
  have h0 (x : EuclideanSpace ℝ (Fin 3)) : 0 < 1 + s ^ 2 * ‖x‖ ^ 2 := by positivity
  have himg {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : ∀ x, h x ∈ A ↔ x ∈ A)
      (hA1 : A ⊆ closedBall 0 1) : h '' A = A := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => (hA x).2 hx) fun y hy => ?_
    have hy' : h (h.symm y) = y := h.right_inv (htgt ▸ closedBall_subset_ball hr (hA1 hy))
    exact ⟨h.symm y, (hA _).1 (hy'.symm ▸ hy), hy'⟩
  refine ⟨h, hsrc, htgt, OpenPartialHomeomorph.contDiff_univBall.comp (contDiff_const_smul s),
    (contDiff_const_smul s⁻¹).comp_contDiffOn OpenPartialHomeomorph.contDiffOn_univBall_symm,
    himg (fun x => ?_) sphere_subset_closedBall, himg (fun x => ?_) Subset.rfl⟩
  · rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← sub_eq_zero, hnorm, div_eq_zero_iff,
      or_iff_left (h0 x).ne', sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  · rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _),
      ← sub_nonpos, hnorm, div_le_iff₀ (h0 x), zero_mul, sub_nonpos, sq_le_one_iff₀ (norm_nonneg _)]

/-- A set bounds a smooth ball in the sense of the proofs exactly when it is the frontier of a
smooth handlebody of genus zero. -/
theorem boundsSmoothBallIn_iff [T2Space N] {O S : Set N} :
    Canon.BoundsSmoothBallIn O S ↔
      ∃ B : Set N, Manifold3.IsSmoothHandlebody 0 B ∧ B ⊆ O ∧ frontier B = S := by
  constructor
  · rintro ⟨Φ, h1, h2, h3, rfl, h5⟩
    obtain ⟨hball, hfr⟩ := Export.isSmoothHandlebody_closedBall_of_chart Φ h1 h2 h3
    exact ⟨_, hball, h5, hfr⟩
  · rintro ⟨B, ⟨f, hf, hfi, rfl⟩, hBO, rfl⟩
    rw [Manifold3.smoothHandlebody_zero] at hf hfi hBO ⊢
    -- the map is an embedding of a larger ball
    obtain ⟨t, ht, hti⟩ := hfi.exists_mem_nhdsSet (isCompact_closedBall 0 1)
      (fun q hq => (hf ⟨q, hq⟩).contMDiffAt.continuousAt) fun q hq => by
        obtain ⟨Φ, hqΦ, he⟩ := hf ⟨q, hq⟩
        exact ⟨Φ.source, Φ.open_source.mem_nhds hqΦ, Φ.toPartialEquiv.injOn.congr he.symm⟩
    have hW : {q | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f q} ∈ 𝓝ˢ (closedBall 0 1) :=
      mem_nhdsSet_iff_forall.2 fun q hq => by
        obtain ⟨Φ, hqΦ, he⟩ := hf ⟨q, hq⟩
        exact Filter.mem_of_superset (Φ.open_source.mem_nhds hqΦ) fun p hp => ⟨Φ, hp, he⟩
    obtain ⟨V, hV, hKV, hVt⟩ := mem_nhdsSet_iff_exists.1 (Filter.inter_mem ht hW)
    obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall 0 1).exists_thickening_subset_open hV hKV
    rw [thickening_closedBall hδ zero_le_one] at hδV
    obtain ⟨P, hPs, -, hPf⟩ := Manifold.exists_partialDiffeomorph_of_injOn (f := f)
      (fun q hq => (hVt (hδV hq)).2) (hti.mono fun q hq => (hVt (hδV hq)).1) isOpen_ball
    obtain ⟨h, hhs, hht, hh, hh', hsph, hball⟩ := exists_chart_ball (lt_add_of_pos_left 1 hδ)
    let Ψ := h.trans P.toOpenPartialHomeomorph
    have hPs' : P.toOpenPartialHomeomorph.source = ball 0 (δ + 1) := hPs
    have hΨs : Ψ.source = univ := eq_univ_of_forall fun q => by
      have hq : q ∈ h.source := hhs ▸ mem_univ q
      exact ⟨hq, hPs'.symm ▸ hht ▸ h.map_source hq⟩
    have hΨ : Ψ '' closedBall 0 1 = f '' closedBall 0 1 := by
      rw [show (Ψ : EuclideanSpace ℝ (Fin 3) → N) = f ∘ h from congrArg (· ∘ h) hPf, image_comp,
        hball]
    have h1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ.symm Ψ.target :=
      hh'.contMDiffOn.comp (P.contMDiffOn_invFun.mono inter_subset_left) fun y hy => hht ▸ hy.2
    have h2 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ Ψ.source :=
      P.contMDiffOn_toFun.comp hh.contMDiff.contMDiffOn fun q hq => hq.2
    refine ⟨Ψ.symm, h1, h2, hΨs, ?_, hΨ.trans_subset hBO⟩
    rw [← hΨ]
    exact (Export.isSmoothHandlebody_closedBall_of_chart Ψ.symm h1 h2 hΨs).2

/-- Smooth spheres in a set bound balls there in the sense of the proofs exactly when every smoothly
embedded sphere in the set is the frontier of a smooth ball in the set. -/
theorem spheresBoundBalls_iff [T2Space N] {O : Set N} :
    Canon.Chartwise.SpheresBoundBalls O ↔ ∀ S ⊆ O, Manifold3.IsSmoothlyEmbeddedSphere S →
      ∃ B : Set N, Manifold3.IsSmoothHandlebody 0 B ∧ B ⊆ O ∧ frontier B = S := by
  constructor
  · rintro h S hSO ⟨hS, ⟨e⟩⟩
    obtain ⟨U, f, hU, hf, hreg, rfl⟩ := Export.exists_regularFunction_of_isSmoothSurface hS e
    exact boundsSmoothBallIn_iff.1 (h U f hU hf hreg hSO ⟨e⟩)
  · exact fun h U f hU hf hreg hO he => boundsSmoothBallIn_iff.2
      (h _ hO ⟨isSmoothSurface_regularZeros hU hf hreg, he⟩)

/-- Smooth spheres of a manifold bound balls in the sense of the proofs exactly when the manifold is
smoothly irreducible. -/
theorem spheresBoundBalls_univ_iff [T2Space N] :
    Canon.Chartwise.SpheresBoundBalls (univ : Set N) ↔ Manifold3.IsSmoothlyIrreducible N := by
  simp only [spheresBoundBalls_iff, subset_univ, forall_const, true_and]
  rfl

omit [IsManifold (𝓡 3) ∞ N] in
/-- The inclusion of a nonempty open submanifold is a partial diffeomorphism. -/
theorem exists_partialDiffeomorph_val (O : Opens N) (hO : Nonempty O) :
    ∃ P : PartialDiffeomorph (𝓡 3) (𝓡 3) O N ∞, P.source = univ ∧ P.target = O ∧
      (P : O → N) = Subtype.val := by
  let g := O.openPartialHomeomorphSubtypeCoe hO
  exact ⟨⟨g.toPartialEquiv, g.open_source, g.open_target, contMDiff_subtype_val.contMDiffOn,
    fun y hy => (ContMDiffWithinAt.subtypeVal_comp_iff O _ _ y).mp
      (contMDiffWithinAt_id.congr (fun _ hz => g.right_inv hz) (g.right_inv hy))⟩, rfl,
    O.openPartialHomeomorphSubtypeCoe_target hO, rfl⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A smooth surface of an open submanifold is one of the manifold. -/
theorem isSmoothSurface_image_val {O : Opens N} {S : Set O} (hS : Manifold3.IsSmoothSurface S) :
    Manifold3.IsSmoothSurface (Subtype.val '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, himg⟩ := hS x hx
  obtain ⟨P, hPs, hPt, hP⟩ := exists_partialDiffeomorph_val O ⟨x⟩
  have hP' (z : O) : P.symm (z : N) = z := by
    have := P.left_inv' (x := z) (hPs ▸ mem_univ z)
    rwa [show P.toFun z = z from congrFun hP z] at this
  refine ⟨P.symm.trans Φ, ⟨hPt ▸ x.2, ?_⟩, Subset.antisymm ?_ ?_⟩
  · show P.symm (x : N) ∈ Φ.source
    rwa [hP']
  · rintro _ ⟨_, ⟨⟨-, hy⟩, z, hz, rfl⟩, rfl⟩
    have hzΦ : z ∈ Φ.source := by
      have hy' : P.symm (z : N) ∈ Φ.source := hy
      rwa [hP'] at hy'
    show Φ (P.symm (z : N)) ∈ _
    rw [hP']
    exact ⟨⟨Φ.map_source' hzΦ, hPs.superset (mem_univ _)⟩, (himg.subset ⟨z, ⟨hzΦ, hz⟩, rfl⟩).2⟩
  · rintro p ⟨⟨hp, -⟩, hp2⟩
    obtain ⟨z, ⟨hzΦ, hz⟩, rfl⟩ := himg.superset ⟨hp, hp2⟩
    refine ⟨z, ⟨⟨hPt ▸ z.2, ?_⟩, mem_image_of_mem _ hz⟩, ?_⟩
    · show P.symm (z : N) ∈ Φ.source
      rwa [hP']
    · show Φ (P.symm (z : N)) = _
      rw [hP']

/-- For an open set the notion of the proofs is smooth irreducibility of the open submanifold. -/
theorem spheresBoundBalls_opens_iff [T2Space N] (O : Opens N) :
    Canon.Chartwise.SpheresBoundBalls (O : Set N) ↔ Manifold3.IsSmoothlyIrreducible O := by
  rw [spheresBoundBalls_iff]
  constructor
  · rintro h S ⟨hS, ⟨e⟩⟩
    obtain ⟨B, ⟨f, hf, hfi, rfl⟩, hBO, hfr⟩ := h (Subtype.val '' S)
      (image_subset_iff.2 fun x _ => x.2) ⟨isSmoothSurface_image_val hS,
      ⟨(IsEmbedding.subtypeVal.homeomorphImage S).symm.trans e⟩⟩
    obtain ⟨P, hPs, hPt, hP⟩ :=
      exists_partialDiffeomorph_val O ⟨(e.symm ⟨EuclideanSpace.single 0 1, by simp⟩ : O)⟩
    have hP' {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Manifold3.smoothHandlebody 0) :
        (P.symm (f q) : N) = f q := by
      have := P.right_inv' (x := f q) (hPt ▸ hBO (mem_image_of_mem f hq))
      rwa [show P.toFun = Subtype.val from hP] at this
    refine ⟨Subtype.val ⁻¹' (f '' Manifold3.smoothHandlebody 0), ⟨P.symm ∘ f, ?_, ?_, ?_⟩, ?_⟩
    · exact fun q => (hf q).comp _ _ ⟨P.symm,
        hPt.superset (hBO (mem_image_of_mem f q.2)), fun _ _ => rfl⟩
    · exact fun a ha b hb hab => hfi ha hb (by rw [← hP' ha, ← hP' hb]; exact congrArg _ hab)
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, hq, rfl⟩
        exact ⟨q, hq, (hP' hq).symm⟩
      · rintro y ⟨q, hq, hqy⟩
        exact ⟨q, hq, Subtype.ext ((hP' hq).trans hqy)⟩
    · refine (O.isOpen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
        continuous_subtype_val _).symm.trans ?_
      rw [hfr]
      exact preimage_image_eq S Subtype.val_injective
  · exact fun h S hSO hS => Export.bounds_of_bounds_opens O (fun T hT he => h T ⟨hT, he⟩) hSO hS.1
      hS.2

end Published3.Links.SmoothIrreducible
