/-
2-handles attached to the ball give the 2-handlebody of a framed link.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BallTubes
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.SameCore

/-!
# The framed link of half tubes in the ball

A family of disjoint half tubes in the closed 4-ball meets the boundary sphere in tubes about the
components of a link, and the linking numbers of the parallels frame that link. The 4-manifold got
by attaching 2-handles along the half tubes is the 2-handlebody of this framed link.

## Main results

* `IsHalfTubeFamily.exists_tube`: the half tubes extend a tube of a link in the 3-sphere.
* `IsTwoHandleAttachment.exists_isTwoHandlebody`: attaching 2-handles to the ball gives the
  2-handlebody of a framed link.
-/

open Function Metric Module FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {n : ℕ} {T : Fin n → Circle × EuclideanHalfSpace 3 → UnitBall.Pt}

/-- The half tubes lie over a tube of a link. -/
theorem IsHalfTubeFamily.exists_tube (hT : IsHalfTubeFamily T) :
    ∃ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (S : Knot.Tube K),
      ∀ i u z, T i (u, floorPoint z) = UnitBall.retract (S i (Complex.arg u, z)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 (i) (q : ℝ × ℂ) :
      UnitBall.val (tubeFace (T i) (Circle.exp q.1, q.2)) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, ← UnitBall.isBoundaryPoint_iff]
    exact (isBoundaryPoint_halfTube_iff (hT.isLocalDiffeomorph i) _).2 rfl
  let g (i) (q : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨_, h1 i q⟩
  have h2 (i) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (g i) := by
    refine ContMDiff.codRestrict_sphere ?_ (h1 i)
    exact UnitBall.contMDiff_val.comp ((contMDiff_tubeFace (hT.isLocalDiffeomorph i)).comp
      ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd))
  have h3 (i) (q : ℝ × ℂ) : Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (g i) q) := by
    have h5 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (fun q : ℝ × ℂ => (Circle.exp q.1, q.2)) q :=
      (Manifold.isLocalDiffeomorph_circleExp q.1).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph q.2)
    have h6 := (contMDiff_tubeFace (hT.isLocalDiffeomorph i)).mdifferentiable (by simp)
    have h7 := UnitBall.contMDiff_val.mdifferentiable (by simp)
    have h8 : Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (UnitBall.val ∘ tubeFace (T i) ∘
        fun q : ℝ × ℂ => (Circle.exp q.1, q.2)) q) := by
      rw [mfderiv_comp q (h7 _) ((h6 _).comp q (h5.mdifferentiableAt (by simp))),
        mfderiv_comp q (h6 _) (h5.mdifferentiableAt (by simp))]
      exact (UnitBall.bijective_mfderiv_val _).1.comp
        ((injective_mfderiv_tubeFace (hT.isLocalDiffeomorph i) _).comp
          (h5.mfderivToContinuousLinearEquiv (by simp)).injective)
    have h9 : UnitBall.val ∘ tubeFace (T i) ∘ (fun q : ℝ × ℂ => (Circle.exp q.1, q.2)) =
      Subtype.val ∘ g i := rfl
    rw [h9, mfderiv_comp q (contMDiff_coe_sphere.mdifferentiable one_ne_zero _)
      ((h2 i).mdifferentiable (by simp) q)] at h8
    exact Injective.of_comp h8
  have h4 (i j) (s t : ℝ) (w w' : ℂ) (h : g i (s, w) = g j (t, w')) :
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    have h5 : UnitBall.val (tubeFace (T i) (Circle.exp s, w)) =
        UnitBall.val (tubeFace (T j) (Circle.exp t, w')) :=
      congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1) h
    obtain ⟨rfl, h6⟩ := hT.injective i j _ _ (UnitBall.val_injective h5)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h6)
    exact ⟨rfl, congrArg (fun p : Circle × EuclideanHalfSpace 3 => floorCoord p.2) h6, k,
      sub_eq_iff_eq_add'.2 hk⟩
  refine ⟨⟨fun i t => g i (t, 0), fun i => ?_, fun i t => ?_, fun i t => ?_, fun i j s t h => ?_⟩,
    ⟨g, h2, fun i t w => ?_, h3, h4, fun i t => rfl⟩, fun i u z => ?_⟩
  · exact (h2 i).comp (contMDiff_id.prodMk contMDiff_const)
  · exact Subtype.ext (congrArg (fun u => UnitBall.val (tubeFace (T i) (u, 0)))
      (Circle.periodic_exp t))
  · intro h
    have h5 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => g i (t, 0)) t = _ :=
      mfderiv_comp t ((h2 i).mdifferentiable (by simp) _)
        (contMDiff_id.prodMk contMDiff_const |>.mdifferentiable one_ne_zero t)
    have h6 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun t : ℝ => (t, (0 : ℂ))) t = _ :=
      mfderiv_prod_left
    have h7 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (g i) (t, 0) ((1 : ℝ), (0 : ℂ)) = 0 := by
      have h8 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) (h5.symm.trans h)
      have h9 := congrArg (fun L : ℝ →L[ℝ] ℝ × ℂ => L 1) h6
      exact (congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (g i) (t, 0)) h9.symm).trans h8
    exact one_ne_zero (congrArg Prod.fst (h3 i (t, 0) (h7.trans (map_zero _).symm)))
  · exact ⟨(h4 i j s t 0 0 h).1, (h4 i j s t 0 0 h).2.2⟩
  · exact Subtype.ext (congrArg (fun u => UnitBall.val (tubeFace (T i) (u, w)))
      (Circle.periodic_exp t))
  · refine UnitBall.val_injective ?_
    rw [UnitBall.coe_retract (norm_eq_of_mem_sphere _).le]
    show _ = UnitBall.val (tubeFace (T i) (Circle.exp (Complex.arg u), z))
    rw [Circle.exp_arg]
    rfl

/-- **Every 4-manifold that arises from the closed ball by attaching 2-handles is the 2-handlebody
of a framed link**: the cores of the half tubes, framed by the linking numbers of their
parallels. -/
theorem IsTwoHandleAttachment.exists_isTwoHandlebody {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) 1 X]
    [T2Space X] {oX : Manifold.Orientation (𝓡∂ 4) X} {f : UnitBall.Pt → X}
    {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X} (hT : IsHalfTubeFamily T)
    (hX : IsTwoHandleAttachment T f h)
    (ho : ∀ x ∉ attachingCircles T, UnitBall.orientation.PreservesAt oX f x) :
    ∃ (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (S : Knot.Tube L.toLink), Kirby.IsTwoHandlebody L X oX ∧
        (∀ i, (S.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
        ∀ i u z, T i (u, floorPoint z) = UnitBall.retract (S i (Complex.arg u, z)) := by
  obtain ⟨K, S, hS⟩ := hT.exists_tube
  exact ⟨⟨K, fun i => (S.corePair i).sphereLinkingNumber 0 1⟩, S,
    hX.isTwoHandlebody hT ho (fun _ => rfl) fun i u z => hS i u z, fun _ => rfl, hS⟩

end FurtherNotions.RelativeHandlebody

end
