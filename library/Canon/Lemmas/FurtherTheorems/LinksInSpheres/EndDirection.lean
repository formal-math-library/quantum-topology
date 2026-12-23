/-
The direction of a surface at an end of a thickened 3-sphere.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CollarChange

/-!
# Direction of a surface at an end

In product coordinates of a thickened 3-sphere that are the identity at an end, the height moves
away from that of the end along the collar.  So at the upper end the direction into the manifold
followed by that of the link is a negative basis of the product surface over a link.

## Main results

* `FurtherTheorems.LinksInSpheres.pos_mvfderiv_height_collar`: the height along the half line.
* `FurtherTheorems.LinksInSpheres.tangent_end`: tangent vectors of the end.
* `FurtherTheorems.LinksInSpheres.exists_smul_of_frames`: the direction of the link from a basis.
* `FurtherTheorems.LinksInSpheres.IsProductSurface.notMem_frames`: the upper end.
-/

open scoped Manifold ContDiff EuclideanSpace
open Module Set Function Metric Manifold FoamCat Lasagna

noncomputable section

namespace FurtherTheorems.LinksInSpheres

section Height

variable {W N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × N)} {a : Icc (0 : ℝ) 1}
  {c : EuclideanHalfSpace 1 × N → W}

/-- The tangent vectors of an end keep the height and are read by the projection. -/
theorem tangent_end (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c)
    (h0 : ∀ x, e (c (halfLineMk 0, x)) = (a, x)) (x : N) (v : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡∂ 4) (height e) (c (halfLineMk 0, x)) (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c
      (halfLineMk 0, x) ((0 : EuclideanSpace ℝ (Fin 1)), v)) = 0 ∧
    tangentMap (𝓡∂ 4) (𝓡 3) (foot e) (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c
      ⟨(halfLineMk 0, x), ((0 : EuclideanSpace ℝ (Fin 1)), v)⟩) = ⟨x, v⟩ := by
  have hd : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c :=
    hc.contMDiff.mdifferentiable (by simp)
  have h1 : HasMFDerivAt (𝓡 3) ((𝓡∂ 1).prod (𝓡 3)) (fun y : N => (halfLineMk 0, y)) x _ :=
    (hasMFDerivAt_const (halfLineMk 0) x).prodMk (hasMFDerivAt_id x)
  have h2 := (hd (halfLineMk 0, x)).hasMFDerivAt.comp x h1
  constructor
  · have h3 := ((contMDiff_height e _).mdifferentiableAt (by simp)).hasMFDerivAt.comp x h2
    have h4 : height e ∘ c ∘ (fun y : N => (halfLineMk 0, y)) = fun _ => (a : ℝ) :=
      funext fun y => congrArg (fun z => (z.1 : ℝ)) (h0 y)
    rw [h4] at h3
    exact DFunLike.congr_fun (hasMFDerivAt_unique h3 (hasMFDerivAt_const (a : ℝ) x)) v
  · have h4 : foot e ∘ c ∘ (fun y : N => (halfLineMk 0, y)) = id :=
      funext fun y => congrArg Prod.snd (h0 y)
    have h5 : tangentMap (𝓡∂ 4) (𝓡 3) (foot e) (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c
        (tangentMap (𝓡 3) ((𝓡∂ 1).prod (𝓡 3)) (fun y : N => (halfLineMk 0, y)) ⟨x, v⟩)) =
          ⟨x, v⟩ := by
      rw [← tangentMap_comp_at _ (hd _) h1.mdifferentiableAt,
        ← tangentMap_comp_at _ ((contMDiff_foot e _).mdifferentiableAt (by simp))
          h2.mdifferentiableAt, h4, tangentMap_id]
      rfl
    have h6 : tangentMap (𝓡 3) ((𝓡∂ 1).prod (𝓡 3)) (fun y : N => (halfLineMk 0, y)) ⟨x, v⟩ =
        ⟨(halfLineMk 0, x), ((0 : EuclideanSpace ℝ (Fin 1)), v)⟩ :=
      congrArg (Bundle.TotalSpace.mk (halfLineMk 0, x)) (DFunLike.congr_fun h1.mfderiv v)
    exact h6 ▸ h5

/-- Along the collar of an end at height `a` the height moves away from `a`. -/
theorem pos_mvfderiv_height_collar (ν : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {s : ℝ} (hs : s ≠ 0) (ha : ∀ t : Icc (0 : ℝ) 1, 0 ≤ s * ((t : ℝ) - a))
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c)
    (h0 : ∀ x, e (c (halfLineMk 0, x)) = (a, x)) (x : N) :
    0 < s * mvfderiv (𝓡∂ 4) (height e) (c (halfLineMk 0, x)) (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c
      (halfLineMk 0, x) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin 3)))) := by
  have hd : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c :=
    hc.contMDiff.mdifferentiable (by simp)
  set z : TangentSpace (𝓡∂ 4) (c (halfLineMk 0, x)) := mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c
    (halfLineMk 0, x) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
    with hz
  refine lt_of_le_of_ne ?_ (Ne.symm (mul_ne_zero hs fun h => ?_))
  · have h1 : HasMFDerivAt (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 3)) (fun t : EuclideanHalfSpace 1 => (t, x))
        (halfLineMk 0) _ := (hasMFDerivAt_id (halfLineMk 0)).prodMk (hasMFDerivAt_const x _)
    have h2 := ((contMDiff_height e _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (halfLineMk 0)
      ((hd (halfLineMk 0, x)).hasMFDerivAt.comp (halfLineMk 0) h1)
    have hmin : IsLocalMinOn (fun v => s * writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (halfLineMk 0)
        (height e ∘ c ∘ fun t : EuclideanHalfSpace 1 => (t, x)) v) (range (𝓡∂ 1))
        (extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0)) := by
      refine IsMinOn.localize fun v _ => ?_
      have h3 := ha (e (c ((extChartAt (𝓡∂ 1) (halfLineMk 0)).symm v, x))).1
      have h4 : height e (c ((extChartAt (𝓡∂ 1) (halfLineMk 0)).symm
          (extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0)), x)) = a := by
        rw [extChartAt_to_inv]
        exact congrArg (fun z => (z.1 : ℝ)) (h0 x)
      rw [← h4, mul_sub] at h3
      exact sub_nonneg.1 h3
    have h3 := hmin.hasFDerivWithinAt_nonneg (h2.2.const_mul s)
      (y := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (mem_posTangentConeAt_of_segment_subset ?_)
    · exact h3
    · refine (𝓡∂ 1).convex_range.segment_subset (mem_range_self _) ?_
      exact ⟨⟨_, add_nonneg (halfLineMk 0).2 (by simp)⟩, rfl⟩
  · let ξ : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡∂ 4) (𝓡 3) (foot e) (c (halfLineMk 0, x)) z
    obtain ⟨h1, h2⟩ := tangent_end hc h0 x ξ
    have h3 := tangent_ext e ν (h.trans h1.symm) (eq_of_heq (Bundle.TotalSpace.mk.inj h2).2).symm
    have h4 := ((hc _).mfderivToContinuousLinearEquiv (by simp)).injective h3
    have h5 := congrArg (fun v => v.1 0) h4
    simp at h5

end Height

/-- The second vector of a basis is not zero. -/
theorem snd_ne_zero_of_mem_frames {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] {S : OrientedSurface I W} {x : W} {u v : TangentSpace I x}
    (h : ((⟨x, u⟩, ⟨x, v⟩) : TangentBundle I W × TangentBundle I W) ∈ S.frames) : v ≠ 0 := by
  obtain ⟨T, _, _, _, _, _, o, i, -, -, hd, -, -, hf⟩ := S.exists_parametrization'
  rw [hf] at h
  obtain ⟨s, b, -, hp⟩ := h
  obtain ⟨-, h2⟩ := Prod.ext_iff.1 hp
  obtain rfl : x = i s := congrArg Bundle.TotalSpace.proj h2
  obtain rfl : v = mfderiv (𝓡∂ 2) I i s (b 1) := eq_of_heq (Bundle.TotalSpace.mk.inj h2).2
  exact fun h => b.ne_zero 1 (hd s (h.trans (map_zero _).symm))

variable {W N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The direction of a link is known from a positive basis of the surface over it. -/
theorem exists_smul_of_frames {c : EuclideanHalfSpace 1 × N → W} {F : OrientedSurface (𝓡∂ 4) W}
    {t : EuclideanHalfSpace 1} {x : N}
    (hc : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c (t, x))) {s s' : ℝ} (hs : s ≠ 0)
    {v v' : TangentSpace (𝓡 3) x} (h : collarFrame c t s ⟨x, v⟩ ∈ F.frames)
    (h' : collarFrame c t s' ⟨x, v'⟩ ∈ F.frames) : ∃ d : ℝ, 0 < s * s' * d ∧ v' = d • v := by
  obtain ⟨a, b, a', d, hpos, h1, h2⟩ := (mem_frames_iff h).1 h'
  rw [← map_smul, ← map_smul, ← map_add] at h1 h2
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) => p.1 0) (hc h1)
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) => p.1 0) (hc h2)
  have e3 := congrArg (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) => p.2) (hc h2)
  change EuclideanSpace.single (0 : Fin 1) s' 0 =
    a * EuclideanSpace.single (0 : Fin 1) s 0 + b * 0 at e1
  change (0 : ℝ) = a' * EuclideanSpace.single (0 : Fin 1) s 0 + d * 0 at e2
  change v' = a' • (0 : TangentSpace (𝓡 3) x) + d • v at e3
  simp only [PiLp.single_apply, if_pos, mul_zero, add_zero] at e1 e2
  obtain rfl : a' = 0 := (mul_eq_zero.1 e2.symm).resolve_right hs
  refine ⟨d, ?_, by rw [e3, zero_smul, zero_add]⟩
  rw [e1, show s * (a * s) * d = s ^ 2 * (a * d - b * 0) by ring]
  positivity

variable [IsManifold (𝓡 3) ∞ N]

/-- At the upper end of a thickened 3-sphere, the direction into the manifold followed by that of
the link is no positive basis of the product surface. -/
theorem IsProductSurface.notMem_frames
    {e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × N)}
    (ν : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {K : OrientedFramedLink (𝓡 3) N} {P : OrientedSurface (𝓡∂ 4) W} (hP : IsProductSurface e K P)
    {c : EuclideanHalfSpace 1 × N → W} (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c)
    (hend : ∀ x, e (c (halfLineMk 0, x)) = (1, x)) {v : TangentBundle (𝓡 3) N}
    (hv : v ∈ K.tangents) : collarFrame c (halfLineMk 0) 1 v ∉ P.frames := by
  intro h
  obtain ⟨x, v⟩ := v
  have h1 := pos_mvfderiv_height_collar ν (neg_ne_zero.2 one_ne_zero)
    (fun t => by simpa using t.2.2) hc hend x
  obtain ⟨h2, h3⟩ := tangent_end hc hend x v
  obtain ⟨u, hu, hu'⟩ := exists_tangent e ν (c (halfLineMk 0, x)) 1 0
  obtain ⟨a, b, a', d, hpos, e1, e2⟩ := (mem_frames_iff
    (hP.2.2 (c (halfLineMk 0, x)) u _ hu' (hu ▸ one_pos) h2 (mem_of_eq_of_mem h3 hv))).1 h
  have e3 := congrArg (mvfderiv (𝓡∂ 4) (height e) (c (halfLineMk 0, x))) e1
  have e4 := congrArg (mvfderiv (𝓡∂ 4) (height e) (c (halfLineMk 0, x))) e2
  rw [map_add, map_smul, map_smul, hu, h2, smul_zero, add_zero, smul_eq_mul, mul_one] at e3 e4
  obtain rfl : a' = 0 := e4.symm
  rw [zero_smul, zero_add] at e2
  obtain rfl : d = 1 := smul_left_injective ℝ (snd_ne_zero_of_mem_frames h)
    (e2.symm.trans (one_smul ℝ _).symm)
  rw [mul_zero, sub_zero, mul_one, ← e3] at hpos
  linarith

end FurtherTheorems.LinksInSpheres

end
