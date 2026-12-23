/-
Surfaces under the maps that glue a cylinder to an end.
-/
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.NearEnd
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SendsFrames

/-!
# Cylinders glued to an end

The two maps that glue a cylinder to an end of a thickened 3-sphere respect the surfaces that are
products in the collar of this end.

## Main results

* `FurtherTheorems.LinksInSpheres.sendsFrames_collarTwist`: the push along the collar.
* `FurtherTheorems.LinksInSpheres.sendsFrames_cylinder`: the map of the cylinder into the collar.
-/

open scoped Manifold ContDiff EuclideanSpace Topology
open Set Function Metric Manifold FoamCat Lasagna BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {S W : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [IsManifold (𝓡 3) ∞ S] [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]
  [IsManifold (𝓡∂ (3 + 1)) ∞ W] {K : OrientedFramedLink (𝓡 3) S}
  {c : EuclideanHalfSpace 1 × S → W} {s : ℝ} {F : OrientedSurface (𝓡∂ (3 + 1)) W}

omit [IsManifold (𝓡 3) ∞ S] [IsManifold (𝓡∂ (3 + 1)) ∞ W] in
/-- Tangent vectors in a collar under the push along the collar. -/
theorem tangentMap_collarTwist [T2Space W] [CompactSpace S]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ c) (hinj : Injective c) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t) {R : ℝ} (hR : ∀ t, R ≤ t → φ t = t)
    (t : EuclideanHalfSpace 1) (x : S) (u : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) (t, x)) :
    tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (collarTwist c φ)
        (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c ⟨(t, x), u⟩) =
      tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c ⟨(halfLineMap φ t, x),
        (EuclideanSpace.single (0 : Fin 1) (u.1 0 * deriv φ (halfLineCoord t)), u.2)⟩ := by
  have hg := (contMDiff_collarTwist hc hinj hφ h0 hR).mdifferentiable (n := ∞) (by simp)
  have hcd := hc.contMDiff.mdifferentiable (n := ∞) (by simp)
  rw [← tangentMap_comp_at _ (hg _) (hcd _), show collarTwist c φ ∘ c = fun q =>
    c (halfLineMap φ q.1, q.2) from funext fun q => collarTwist_apply hinj φ q]
  exact tangentMap_halfLineMap hcd hφ h0 t x u

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] [IsManifold (𝓡 3) ∞ S]
  [IsManifold (𝓡∂ (3 + 1)) ∞ W] in
/-- Outside the collar the push along the collar does not move tangent vectors. -/
theorem tangentMap_collarTwist_of_notMem_range [T2Space W] [CompactSpace S] (hc : Continuous c)
    (hinj : Injective c) {φ : ℝ → ℝ} {R : ℝ} (hR : ∀ t, R ≤ t → φ t = t) {w : W} (hw : w ∉ range c)
    (u : TangentSpace (𝓡∂ (3 + 1)) w) :
    tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (collarTwist c φ) ⟨w, u⟩ = ⟨w, u⟩ := by
  have he : collarTwist c φ =ᶠ[𝓝 w] id := by
    filter_upwards [(isClosed_image_halfLineCoord_le hc R).isOpen_compl.mem_nhds
      fun ⟨q, _, hq⟩ => hw ⟨q, hq⟩] with w' hw'
    exact collarTwist_of_notMem_image hinj hR hw'
  exact Bundle.TotalSpace.ext he.eq_of_nhds
    (heq_of_eq (by rw [tangentMap, he.mfderiv_eq, mfderiv_id]; rfl))

/-- The push along a collar respects a surface that is a product in the collar. -/
theorem sendsFrames_collarTwist [T2Space W] [CompactSpace S] (h : IsProductInCollar K c s F)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ c) (hinj : Injective c) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t) (hd : ∀ t, 0 < deriv φ t) {R : ℝ}
    (hR : ∀ t, R ≤ t → φ t = t) : SendsFrames (collarTwist c φ) F F := by
  intro w hw
  by_cases hr : w ∈ range c
  · obtain ⟨⟨t, x⟩, rfl⟩ := hr
    obtain ⟨v, hv, rfl⟩ := (h.1 _).1 hw
    have key := tangentMap_collarTwist hc hinj hφ h0 hR t v.proj
    refine ⟨_, _, h.2 t v hv, mem_of_eq_of_mem (Prod.ext
      ((key (EuclideanSpace.single (0 : Fin 1) s, (0 : EuclideanSpace ℝ (Fin 3)))).trans ?_)
      ((key ((0 : EuclideanSpace ℝ (Fin 1)), v.2)).trans ?_))
      (scale_frame (h.2 (halfLineMap φ t) v hv) (hd (halfLineCoord t)))⟩
    · simp [mul_comm]
    · simp [single_zero]
  · obtain ⟨u, v, huv⟩ := exists_mem_frames F hw
    have key := tangentMap_collarTwist_of_notMem_range hc.contMDiff.continuous hinj hR hr
    refine ⟨u, v, huv, mem_of_eq_of_mem (Prod.ext ?_ ?_) huv⟩
    · exact key u
    · exact key v

/-- The push along a collar keeps the points of a surface that is a product in the collar. -/
theorem collarTwist_mem_iff (h : IsProductInCollar K c s F) (hinj : Injective c) (φ : ℝ → ℝ)
    (w : W) : collarTwist c φ w ∈ F.carrier ↔ w ∈ F.carrier := by
  by_cases hr : w ∈ range c
  · obtain ⟨q, rfl⟩ := hr
    rw [collarTwist_apply hinj, h.1, h.1]
  · rw [collarTwist_of_notMem_range hr]

section Cylinder

variable {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace (3 + 1)) V]
  [IsManifold (𝓡∂ (3 + 1)) ∞ V] (e : V ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × S))

omit [IsManifold (𝓡 3) ∞ S] [IsManifold (𝓡∂ (3 + 1)) ∞ W] [IsManifold (𝓡∂ (3 + 1)) ∞ V] in
/-- Tangent vectors under the map of a thickened 3-sphere into a collar that moves the height by `γ`
and keeps the points of the 3-sphere. -/
theorem tangentMap_toCollar (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c) {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ γ t) (w : V)
    (z : TangentSpace (𝓡∂ (3 + 1)) w) :
    tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (fun w => c (halfLineMk (γ (height e w)), foot e w))
        ⟨w, z⟩ = tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c
      ⟨(halfLineMk (γ (height e w)), foot e w), (EuclideanSpace.single (0 : Fin 1)
        (mvfderiv (𝓡∂ (3 + 1)) (height e) w z * deriv γ (height e w)),
          mfderiv (𝓡∂ (3 + 1)) (𝓡 3) (foot e) w z)⟩ := by
  have hnn : ∀ y, 0 ≤ γ (height e y) := fun y => h0 _ (e y).1.2
  have h1 : MDifferentiableAt (𝓡∂ (3 + 1)) (𝓡∂ 1) (fun y => halfLineMk (γ (height e y))) w :=
    (contMDiff_halfLineMk_comp (hγ.contMDiff.comp (contMDiff_height e)) hnn w).mdifferentiableAt
      (by simp)
  have h2 : HasMFDerivAt (𝓡∂ (3 + 1)) 𝓘(ℝ, ℝ)
      (fun y => halfLineCoord (halfLineMk (γ (height e y)))) w _ :=
    (HasMFDerivAt.comp w (hγ.differentiable (by simp) _).hasDerivAt.hasFDerivAt.hasMFDerivAt
      ((contMDiff_height e w).mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => halfLineCoord_mk_of_nonneg (hnn y))
  have h3 := h1.hasMFDerivAt.prodMk
    ((contMDiff_foot e w).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt
  refine (tangentMap_comp_at (⟨w, z⟩ : TangentBundle (𝓡∂ (3 + 1)) V) (hc _)
    h3.mdifferentiableAt).trans ?_
  congr 1
  refine congrArg (Bundle.TotalSpace.mk (halfLineMk (γ (height e w)), foot e w)) ?_
  refine (DFunLike.congr_fun h3.mfderiv z).trans ?_
  exact Prod.ext (mfderiv_halfLine h1 h2 z) rfl

/-- The map of a thickened 3-sphere into a collar that moves the height by `γ` and keeps the points
of the 3-sphere respects the surfaces that are products. -/
theorem sendsFrames_cylinder (ν : S ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1)
    {P : OrientedSurface (𝓡∂ (3 + 1)) V} (hP : IsProductSurface e K P)
    (h : IsProductInCollar K c s F) (hs : s * s = 1)
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ γ t) (hd : ∀ t, 0 < s * deriv γ t) :
    SendsFrames (fun w => c (halfLineMk (γ (height e w)), foot e w)) P F := by
  intro w hw
  obtain ⟨⟨x, ξ⟩, hv, hx⟩ := (hP.1 w).1 hw
  obtain rfl : x = foot e w := hx
  obtain ⟨u, hu, hu'⟩ := exists_tangent e ν w 1 0
  obtain ⟨v, hv₀, hv'⟩ := exists_tangent e ν w 0 ξ
  have key := tangentMap_toCollar e hc hγ h0 w
  refine ⟨u, v, hP.2.2 w u v hu' (hu ▸ one_pos) hv₀ (hv' ▸ hv),
    mem_of_eq_of_mem (Prod.ext ((key u).trans ?_) ((key v).trans ?_))
      (scale_frame (h.2 (halfLineMk (γ (height e w))) _ hv) (hd (height e w)))⟩
  · rw [hu, hu', one_mul, mul_right_comm, hs, one_mul]
    rfl
  · rw [hv₀, hv', zero_mul, single_zero]

end Cylinder

end FurtherTheorems.LinksInSpheres

end
