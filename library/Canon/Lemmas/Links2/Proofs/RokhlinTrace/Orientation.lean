/-
The interior of the trace of surgery lies in the trace with its orientation.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.CrossingMinimum
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceBordism

/-!
# The orientation of the trace of surgery

The trace of surgery on a link in the three-sphere, as a filling of the surgered manifold, gets the
orientation for which the collar of its boundary is oriented as the surgered manifold times the
half-line, the half-line pointing inwards.  On the interior this is the orientation that the trace
has from four-space: a positive frame of the sphere followed by the inward normal is positive in
four-space.

## Main results

* `preservesOrientation_inward`: a tangent frame of the three-sphere followed by the inward normal;
* `isOrientationPreserving_intoTrace`: the inclusion of the interior in the trace preserves
  orientation.
-/

open Canon Canon.Manifold Canon.RokhlinTrace Canon.SpinBall Function Module Set
open scoped Manifold ContDiff Topology

namespace Published2.Links.RokhlinTrace

/-- **A tangent frame followed by the inward normal.**  At a point `x` of the three-sphere the map
that takes a tangent vector `w` and a number `s` to `w - s x` preserves orientation, the tangent
space first. -/
theorem preservesOrientation_inward (x : UnitSphere 3) :
    PreservesOrientation ((sphereNormalMap x).toLinearMap ∘ₗ
        (-LinearMap.snd ℝ _ ℝ).prod (LinearMap.fst ℝ _ ℝ))
      (prodOrientation (sphereTangentOrientation x) realOrientation) (euclideanOrientation 4) := by
  have hb : Bijective ((sphereNormalMap x).toLinearMap ∘ₗ
      (-LinearMap.snd ℝ _ ℝ).prod (LinearMap.fst ℝ _ ℝ)) :=
    (bijective_sphereNormalMap x).comp
      ⟨fun p q h => Prod.ext (congrArg Prod.snd h) (neg_injective (congrArg Prod.fst h)),
        fun p => ⟨(p.2, -p.1), Prod.ext (neg_neg _) rfl⟩⟩
  refine (preservesOrientation_or_neg hb _ _).resolve_right fun ⟨h, hn⟩ => ?_
  obtain ⟨e, hu, y, h3, hy, hp⟩ := exists_isPositiveTangentFrame orientedSphereThree.orientation x
  obtain rfl : x = y := (hu 0).symm.trans (hy 0)
  have hone : IsPositiveFrame realOrientation (fun _ => (1 : ℝ)) := by
    unfold realOrientation
    rw [Basis.isPositiveFrame_orientation, Basis.det_reindex]
    simp [Basis.det_apply, Basis.toMatrix_apply]
  have h1 := (hn _).1 ((isPositiveFrame_prodOrientation_iff _ _ _ fun _ => (1 : ℝ)).2
    (Or.inl ⟨hp, hone⟩))
  refine (isPositiveFrame_sphereThree_inward x hp).not_neg ?_
  convert h1 using 1
  funext k
  have h4 : finrank ℝ V = 4 := finrank_euclideanSpace_fin
  obtain ⟨k, rfl⟩ := (finCongr h4).symm.surjective k
  simp only [frameMap, prodFrame, comp_apply]
  refine Fin.lastCases ?_ (fun i => ?_) k
  · have hl : Fin.cast h ((finCongr h4).symm (Fin.last 3)) =
        prodFrameEquiv _ ℝ (Sum.inr (Fin.cast (finrank_self ℝ).symm 0)) :=
      Fin.ext (by simp [prodFrameEquiv])
    rw [hl, Equiv.symm_apply_apply]
    exact (Fin.snoc_last (α := fun _ => V) _ _).trans (by simp [sphereNormalMap])
  · have hr : Fin.cast h ((finCongr h4).symm i.castSucc) =
        prodFrameEquiv _ ℝ (Sum.inl (Fin.cast finrank_euclideanSpace_fin.symm i)) :=
      Fin.ext (by simp [prodFrameEquiv])
    rw [hr, Equiv.symm_apply_apply]
    simp [sphereNormalMap]

/-- **Coming in from infinity.**  The map that takes a point `u` of the three-sphere and a number
`t` to `exp (1/t) u` preserves orientation where `t` is one, the sphere first. -/
theorem preservesOrientationAt_polarChart_inv (u : UnitSphere 3) :
    PreservesOrientationAt ((ManifoldOrientation.sphere 3).prod ManifoldOrientation.real)
      (standardOrientation 4) (polarChart ∘ Prod.map id Inv.inv) (u, 1) := by
  have : Fact (finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hr : HasDerivAt (fun t : ℝ => Real.exp t⁻¹) (-Real.exp 1) 1 := by
    simpa using (hasDerivAt_inv (one_ne_zero (α := ℝ))).exp
  have h₁ := hr.hasFDerivAt.hasMFDerivAt.comp ((u, 1) : UnitSphere 3 × ℝ)
    (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ)) (u, 1))
  have h₂ := (((contMDiff_coe_sphere (m := 1) (E := V) (n := 3)) u).mdifferentiableAt
    one_ne_zero).hasMFDerivAt.comp ((u, 1) : UnitSphere 3 × ℝ)
    (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ)) (u, 1))
  have h₃ : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × V)
      (fun q : UnitSphere 3 × ℝ => (Real.exp q.2⁻¹, (q.1 : V))) (u, 1) _ :=
    ⟨h₁.1.prodMk h₂.1, h₁.2.prodMk h₂.2⟩
  have h := (hasFDerivAt_fst.fun_smul hasFDerivAt_snd :
    HasFDerivAt (fun q : ℝ × V => q.1 • q.2) _ (Real.exp (1 : ℝ)⁻¹, (u : V))).hasMFDerivAt.comp
      ((u, 1) : UnitSphere 3 × ℝ) h₃
  have hL : PreservesOrientation (Real.exp 1 • (LinearMap.id : V →ₗ[ℝ] V))
      (euclideanOrientation 4) (euclideanOrientation 4) := by
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos (Real.exp_pos _) _
  refine (congrArg (fun A => PreservesOrientation A _ _) (LinearMap.ext fun p => ?_)).mpr
    ((preservesOrientation_inward u).comp hL)
  refine (DFunLike.congr_fun h.mfderiv p).trans ?_
  obtain ⟨w, s⟩ := p
  show Real.exp (1 : ℝ)⁻¹ • differential (𝓡 3) (𝓡 4) (Subtype.val : UnitSphere 3 → V) u w +
      (s • -Real.exp 1) • (u : V) = Real.exp 1 • ((-s) • (u : V) +
        differential (𝓡 3) (𝓡 4) (Subtype.val : UnitSphere 3 → V) u w)
  rw [inv_one, smul_add, smul_smul, add_comm, smul_eq_mul]
  congr 2
  ring

/-- The inverse of `preservesOrientationAt_polarChart_inv`: a point of four-space goes to its
direction and the inverse of the logarithm of its norm. -/
theorem preservesOrientationAt_inv_polarChart_symm (u : UnitSphere 3) :
    (Prod.map id Inv.inv ∘ polarChart.symm) (polarChart (u, 1)) = (u, 1) ∧
      MDifferentiableAt 𝓘(ℝ, V) ((𝓡 3).prod 𝓘(ℝ)) (Prod.map id Inv.inv ∘ polarChart.symm)
        (polarChart (u, 1)) ∧
      PreservesOrientationAt (standardOrientation 4)
        ((ManifoldOrientation.sphere 3).prod ManifoldOrientation.real)
        (Prod.map id Inv.inv ∘ polarChart.symm) (polarChart (u, 1)) := by
  have hι : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ))
      (Prod.map id Inv.inv : SphereThree × ℝ → SphereThree × ℝ) (u, 1) :=
    mdifferentiableAt_id.prodMap (differentiableAt_inv one_ne_zero).mdifferentiableAt
  have hp : polarChart (u, 1) ∈ polarChart.target := polarChart.map_source (mem_univ _)
  have hl : polarChart.symm (polarChart (u, 1)) = (u, 1) := polarChart.left_inv (mem_univ _)
  have he : (Prod.map id Inv.inv ∘ polarChart.symm) (polarChart (u, 1)) = (u, 1) := by
    rw [comp_apply, hl]
    exact Prod.ext rfl inv_one
  have hs : IsLocalDiffeomorphAt 𝓘(ℝ, V) ((𝓡 3).prod 𝓘(ℝ)) ∞ polarChart.symm
      (polarChart (u, 1)) := ⟨polarChart.symm, hp, fun _ _ => rfl⟩
  have hd := MDifferentiableAt.comp (polarChart (u, 1)) (g := Prod.map id Inv.inv)
    (hl.symm ▸ hι) (hs.mdifferentiableAt (by simp))
  refine ⟨he, hd, PreservesOrientationAt.of_comp_left (g := polarChart ∘ Prod.map id Inv.inv)
    (o'' := standardOrientation 4) (he.symm ▸ preservesOrientationAt_polarChart_inv u)
    ((preservesOrientationAt_id _).congr ?_) ?_ hd⟩
  · filter_upwards [polarChart.open_target.mem_nhds hp] with v hv
    have hi : ∀ q : SphereThree × ℝ, Prod.map id Inv.inv (Prod.map id Inv.inv q) = q := fun q =>
      Prod.ext rfl (inv_inv _)
    simp only [comp_apply, hi]
    exact polarChart.right_inv hv
  · rw [he]
    exact MDifferentiableAt.comp (u, 1) (IsLocalDiffeomorphAt.mdifferentiableAt (n := ∞)
      ⟨polarChart, mem_univ _, fun _ _ => rfl⟩ (by simp)) hι

/-- Off its end the half-line has the orientation of the line. -/
theorem preservesOrientationAt_halfLineMk {t : ℝ} (ht : 0 < t) :
    PreservesOrientationAt ManifoldOrientation.real (ManifoldOrientation.halfSpace 1)
      halfLineMk t :=
  PreservesOrientationAt.of_comp_left (isOrientationPreserving_halfLineCoord _)
    ((preservesOrientationAt_id t).congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht)
      fun s (hs : 0 < s) => max_eq_left hs.le))
    (contMDiff_halfLineCoord.mdifferentiableAt (n := 1) one_ne_zero)
    ((isLocalDiffeomorphAt_halfLineMk (n := ∞) ht).mdifferentiableAt (by simp))

variable {L : Link} [NeZero L.numComponents] {M : ClosedOrientedManifold 3}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → M.carrier}

/-- **The interior of the trace of surgery lies in the trace with its orientation.**  The interior
is oriented by four-space, the trace by the surgered manifold, which is its incoming boundary. -/
theorem isOrientationPreserving_intoTrace (g : L.IsSurgeryGluing M.orientation τ ψ σ) :
    IsOrientationPreserving (traceOrientation g.tubes) (traceBordism g).orientation
      (intoTrace g) := by
  -- it suffices to look at one point `a`, which lies in the collar and in four-space
  refine (intoTrace_preserves_or_reverses g).resolve_right fun hrev => ?_
  have hu := L.northPole_notMem_sphereImage
  set u := SphereThree.northPole
  let a : ballPart L := ⟨polarChart (u, 1), polarChart_mem_ballPart.2 (.inr hu)⟩
  obtain ⟨he, hqd, hq⟩ := preservesOrientationAt_inv_polarChart_symm u
  have hvd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : ballPart L → V) a :=
    ((ballPart L).isLocalDiffeomorph_val (n := ∞) a).mdifferentiableAt (by simp)
  have hQ := PreservesOrientationAt.comp (f := (Subtype.val : ballPart L → V)) (x := a) hq
    ((standardOrientation 4).isOrientationPreserving_restrict (ballPart L) a) hqd hvd
  have hQd := hqd.comp a hvd
  replace he : ((Prod.map id Inv.inv ∘ polarChart.symm) ∘ Subtype.val) a = (u, 1) := he
  -- the sphere times the line goes to the collar by the exterior map
  have hψd := (g.exterior_localDiffeomorph u hu).mdifferentiableAt (by simp)
  have hmd := (isLocalDiffeomorphAt_halfLineMk (n := ∞) one_pos).mdifferentiableAt (by simp)
  have hR : PreservesOrientationAt ((ManifoldOrientation.sphere 3).prod ManifoldOrientation.real)
      M.collarOrientation (Prod.map ψ halfLineMk) (u, 1) :=
    (g.preservesOrientationAt_exterior hu L.isClosed_sphereImage).prodMap
      (preservesOrientationAt_halfLineMk one_pos) hψd hmd
  have hRd := he.symm ▸ hψd.prodMap hmd
  have h₁ := PreservesOrientationAt.comp ((traceBordism g).isOrientationPreserving_inCollar _)
    (PreservesOrientationAt.comp (he.symm ▸ hR) hQ hRd hQd)
    (((traceBordism g).isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
    (MDifferentiableAt.comp a hRd hQd)
  -- near `a` the collar is the interior
  have hc : intoTrace g ∘ OpenGluing.left (gluingMap g.tubes) =ᶠ[𝓝 a] (traceBordism g).inCollar ∘
      Prod.map ψ halfLineMk ∘ (Prod.map id Inv.inv ∘ polarChart.symm) ∘ Subtype.val := by
    have h1 : 1 < ‖(a : V)‖ := by
      rw [norm_polarChart]
      exact Real.one_lt_exp_iff.2 one_pos
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp
      continuous_subtype_val)).mem_nhds h1] with b hb
    obtain ⟨hs, he⟩ := collarGluing_eq g (x := OpenGluing.left _ b) hb
    exact ((OpenGluing.right_of_mem hs).trans (congrArg _ he)).symm
  exact (h₁.congr hc).not_neg (PreservesOrientationAt.comp (hrev _)
    (OpenGluing.isOrientationPreserving_left (preservesOrientationAt_gluingMap g.tubes) a)
    ((isLocalDiffeomorph_intoTrace g _).mdifferentiableAt (by simp))
    ((OpenGluing.isLocalDiffeomorph_left a).mdifferentiableAt (by simp)))

end Published2.Links.RokhlinTrace
