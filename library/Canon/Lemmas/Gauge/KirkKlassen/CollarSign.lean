/-
The orientation of a collar of a knot exterior.
-/
import Canon.Knot.Tube
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.Lemmas.Gauge.KirkKlassen.Collar
import Canon.Lemmas.Gauge.KirkKlassen.FrameSign
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# The orientation of a collar of a knot exterior

For a collar of the boundary of the exterior of a knot whose first circle is the meridian and
whose second circle is the reversed parallel of an orientation preserving tube, the frame
(inward, meridian, longitude) is negative: the pair (meridian, longitude) is positive on the
boundary, outward normal first.

* `Gauge.frameSign_mfderiv_collarMap`: this sign at every interior point of the collar.
-/

open Set Filter Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge

/-- The standard basis of Euclidean space, indexed by the dimension. -/
def collarBasis :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)

/-- The vectors of the standard basis. -/
theorem collarBasis_apply (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :
    collarBasis i =
      EuclideanSpace.single (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i) (1 : ℝ) := by
  simp [collarBasis]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}

/-- A map of the half space into the exterior of a tube whose two horizontal axes are the
meridian and the reversed parallel through `T (0, 1)` sends the standard frame at the origin, if
its differential there is injective, to a negative frame. -/
theorem frameSign_halfSpace_exterior (T : Knot.Tube K) (hT : T.PreservesOrientation oY)
    {f : EuclideanSpace ℝ (Fin 3) → Y}
    (hf : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) f (range (𝓡∂ 3)) 0)
    (hext : ∀ z ∈ range (𝓡∂ 3), f z ∈ T.exterior)
    (hinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) f (range (𝓡∂ 3)) 0))
    (h1 : ∀ x : ℝ, f (x • EuclideanSpace.single 1 1) =
      T 0 (0, Complex.exp (2 * Real.pi * x * Complex.I)))
    (h2 : ∀ y : ℝ, f (y • EuclideanSpace.single 2 1) = T 0 (-(2 * Real.pi * y), 1)) :
    frameSign (oY.toFun (f 0)) (fun i =>
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) f (range (𝓡∂ 3)) 0 (collarBasis i)) =
      -1 := by
  set s := range (𝓡∂ 3) with hs
  have hs0 : s = {z | 0 ≤ z 0} := range_modelWithCornersEuclideanHalfSpace 3
  have h0s : (0 : EuclideanSpace ℝ (Fin 3)) ∈ s := by rw [hs0]; exact le_refl (0 : ℝ)
  have hu : UniqueDiffWithinAt ℝ s (0 : EuclideanSpace ℝ (Fin 3)) :=
    (𝓡∂ 3).uniqueDiffOn 0 h0s
  have hf0 : f 0 = T 0 (0, 1) := by
    have := h2 0
    simpa using this
  have hTs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact T.contMDiff' 0
  obtain ⟨A, hA, hAo⟩ := hT 0 (0, 1)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (0, 1)) := by
    convert A.bijective using 1
    exact funext fun v => (hA v).symm
  obtain ⟨Φ, hmem, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun p => hTs p) hbij
  have hf0t : f 0 ∈ Φ.target := by
    rw [hf0, hΦ hmem]
    exact Φ.map_source hmem
  set R : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := Φ.invFun ∘ f with hR
  have hS : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Φ.invFun (f 0) :=
    ((Φ.contMDiffOn_invFun _ hf0t).contMDiffAt (Φ.open_target.mem_nhds hf0t)).mdifferentiableAt
      (by simp)
  have hR0 : R 0 = (0, 1) := by
    show Φ.invFun (f 0) = _
    rw [hf0, hΦ hmem]
    exact Φ.left_inv hmem
  obtain ⟨R', hR'⟩ : ∃ R' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ, HasFDerivWithinAt R R' s 0 :=
    ⟨_, hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      (hS.hasMFDerivAt.comp_hasMFDerivWithinAt 0 hf.hasMFDerivWithinAt)⟩
  have hev : ∀ᶠ z in 𝓝[s] 0, T 0 (R z) = f z := by
    filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin (Φ.open_target.mem_nhds hf0t)]
      with z hz
    exact (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
  -- the radial component is nonnegative
  have hnonneg : 0 ≤ (R' (EuclideanSpace.single 0 1)).2.re := by
    have hmin : IsLocalMinOn (fun z => (R z).2.re * (R z).2.re + (R z).2.im * (R z).2.im) s 0 := by
      filter_upwards [hev, self_mem_nhdsWithin] with z hz hzs
      rw [hR0]
      simp only [Complex.one_re, Complex.one_im, mul_zero, add_zero, mul_one]
      by_contra hlt
      refine hext z hzs ?_
      rw [← hz]
      refine mem_iUnion.2 ⟨0, R z, ⟨mem_univ _, ?_⟩, rfl⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_def, Real.sqrt_lt' one_pos,
        Complex.normSq_apply, one_pow]
      exact not_le.1 hlt
    set P : (ℝ × ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
    set Q : (ℝ × ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
    have hd := ((P.hasFDerivAt.comp_hasFDerivWithinAt 0 hR').mul
      (P.hasFDerivAt.comp_hasFDerivWithinAt 0 hR')).add
      ((Q.hasFDerivAt.comp_hasFDerivWithinAt 0 hR').mul
      (Q.hasFDerivAt.comp_hasFDerivWithinAt 0 hR'))
    have hcone : EuclideanSpace.single 0 (1 : ℝ) ∈
        posTangentConeAt s (0 : EuclideanSpace ℝ (Fin 3)) := by
      refine mem_posTangentConeAt_of_segment_subset
        (((𝓡∂ 3).convex_range).segment_subset h0s ?_)
      rw [zero_add, range_modelWithCornersEuclideanHalfSpace]
      show (0 : ℝ) ≤ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0
      simp
    have := hmin.hasFDerivWithinAt_nonneg hd hcone
    simp [P, Q, hR0] at this
    linarith
  -- the horizontal components
  have hcurve : ∀ (i : Fin 3) (γ : ℝ → ℝ × ℂ) (γ' : ℝ × ℂ), i ≠ 0 →
      (∀ x : ℝ, f (x • EuclideanSpace.single i 1) = T 0 (γ x)) → HasDerivAt γ γ' 0 →
      γ 0 = (0, 1) → R' (EuclideanSpace.single i 1) = γ' := by
    intro i γ γ' hi hγ hγd hγ0
    have hmaps : MapsTo (fun x : ℝ => x • EuclideanSpace.single i (1 : ℝ)) univ s := fun x _ => by
      rw [hs0]
      show (0 : ℝ) ≤ (x • EuclideanSpace.single i (1 : ℝ)) 0
      simp [hi.symm]
    have hlin : HasDerivWithinAt (fun x : ℝ => x • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) univ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).hasDerivWithinAt (s := univ)
    have h := hR'.comp_hasDerivWithinAt_of_eq (0 : ℝ) hlin hmaps (by simp)
    rw [hasDerivWithinAt_univ] at h
    refine (h.congr_of_eventuallyEq ?_).unique hγd
    filter_upwards [hγd.continuousAt.preimage_mem_nhds
      (Φ.open_source.mem_nhds (by rw [hγ0]; exact hmem))] with x hx
    show γ x = Φ.invFun (f (x • EuclideanSpace.single i 1))
    rw [hγ x, hΦ hx]
    exact (Φ.left_inv hx).symm
  have he1 : R' (EuclideanSpace.single 1 1) = ((0 : ℝ), 2 * Real.pi * Complex.I) := by
    refine hcurve 1 _ _ (by decide) h1 ?_ (by simp)
    have h := (((hasDerivAt_id (0 : ℂ)).const_mul (2 * Real.pi * Complex.I)).cexp).comp_ofReal
      (z := 0)
    have h' : HasDerivAt (fun x : ℝ => Complex.exp (2 * Real.pi * x * Complex.I))
        (2 * Real.pi * Complex.I) 0 := by
      convert h using 1
      · funext x
        simp only [id]
        ring_nf
      · simp
    exact (hasDerivAt_const 0 (0 : ℝ)).prodMk h'
  have he2 : R' (EuclideanSpace.single 2 1) = (-(2 * Real.pi), (0 : ℂ)) := by
    refine hcurve 2 _ _ (by decide) h2 ?_ (by simp)
    have h : HasDerivAt (fun y : ℝ => -(2 * Real.pi * y)) (-(2 * Real.pi)) 0 := by
      simpa [neg_mul] using (hasDerivAt_id (0 : ℝ)).const_mul (-(2 * Real.pi))
    exact h.prodMk (hasDerivAt_const 0 (1 : ℂ))
  -- the differential factors through that of the tube
  have hfac : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) f s 0 =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (0, 1)).comp R' := by
    have h := HasMFDerivAt.comp_hasMFDerivWithinAt (0 : EuclideanSpace ℝ (Fin 3))
      ((hTs (R 0)).mdifferentiableAt (by simp)).hasMFDerivAt hR'.hasMFDerivWithinAt
    rw [hR0] at h
    exact (h.congr_of_eventuallyEq (hev.mono fun z hz => hz.symm)
      (by simp [Function.comp_apply, hR0, hf0])).mfderivWithin hu.uniqueMDiffWithinAt
  have hR'inj : Function.Injective R' := fun v w hvw => by
    refine hinj ?_
    rw [hfac]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (0, 1)) hvw
  set w := R' (EuclideanSpace.single 0 1) with hw
  set v : Fin 3 → ℝ × ℂ := fun j => R' (EuclideanSpace.single j 1)
  have hdetv : Manifold3.realComplexBasis.det v = -(4 * Real.pi ^ 2) * w.2.re := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp only [Basis.toMatrix_apply, v, he1, he2, ← hw,
      Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
      Manifold3.realComplexBasis_repr_two]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hne : Manifold3.realComplexBasis.det v ≠ 0 := by
    have hli : LinearIndependent ℝ v :=
      by
        have hv : v = ⇑R'.toLinearMap ∘ ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
          funext j
          simp [v]
        rw [hv]
        exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.map'
          R'.toLinearMap (LinearMap.ker_eq_bot.2 hR'inj)
    have hspan : ⊤ ≤ Submodule.span ℝ (range v) :=
      (hli.span_eq_top_of_card_eq_finrank' (by
        rw [Fintype.card_fin, Manifold3.finrank_real_prod_complex])).ge
    exact (Basis.isUnit_det _ (Basis.mk hli hspan)).ne_zero |> fun h => by
      rwa [Basis.coe_mk] at h
  have hneg : Manifold3.realComplexBasis.det v < 0 := by
    refine lt_of_le_of_ne ?_ hne
    rw [hdetv]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hnonneg
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ (ℝ × ℂ) := by
    rw [finrank_euclideanSpace_fin, Manifold3.finrank_real_prod_complex]
  have hsign := frameSign_mfderiv_of_preservesAt (hT 0 (0, 1)) hn
    (fun i => v (Fin.cast Manifold3.finrank_real_prod_complex i))
  rw [← hf0] at hsign
  refine Eq.trans ?_ (hsign.trans
    (Manifold3.frameSign_stdOrientationRealComplex Manifold3.finrank_real_prod_complex hneg))
  congr 1
  funext i
  rw [hfac]
  show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (0, 1) (R' (collarBasis i)) = _
  rw [collarBasis_apply]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M}

/-- **The orientation of the collar.**  The frame of the collar at an interior point below height
`1 / 2` is negative. -/
theorem frameSign_mfderiv_collarMap (T : Knot.Tube K) (hT : T.PreservesOrientation oY)
    (oM : Manifold.Orientation (𝓡∂ 3) M) {ι : M → Y} (hι : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ι)
    (hιr : range ι = T.exterior) (hιo : oM.Preserves oY ι)
    (hc : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ c)
    (hcd : ∀ p, Function.Injective (mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) c p))
    (hcμ : ∀ x : ℝ, ι (c ((x, 0), ⟨0, by simp⟩)) =
      T 0 (0, Complex.exp (2 * Real.pi * x * Complex.I)))
    (hcl : ∀ y : ℝ, ι (c ((0, y), ⟨0, by simp⟩)) = T 0 (-(2 * Real.pi * y), 1))
    {z : EuclideanSpace ℝ (Fin 3)} (h0 : 0 < z 0) (h : z 0 < 1 / 2) :
    frameSign (oM.toFun (collarMap c z)) (fun i =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z (collarBasis i)) = -1 := by
  set g := collarMap c ∘ (𝓡∂ 3)
  set u₀ : EuclideanHalfSpace 3 := ⟨0, le_refl (0 : ℝ)⟩
  set D := mfderivWithin 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (𝓡∂ 3) (collarMap c) (range (𝓡∂ 3))
  -- the sign at the origin
  have hz0 : ((0 : (EuclideanSpace ℝ (Fin 3)))) ∈ range (𝓡∂ 3) := ⟨u₀, rfl⟩
  have hfd := (contMDiffOn_collarMap hc 0 hz0).mdifferentiableWithinAt (by simp)
  have hcomp : mfderivWithin 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (𝓡 3) (ι ∘ collarMap c)
      (range (𝓡∂ 3)) 0 =
      (mfderiv (𝓡∂ 3) (𝓡 3) ι (collarMap c 0)).comp (D 0) :=
    (((hι _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt 0
      hfd.hasMFDerivWithinAt).mfderivWithin
      ((𝓡∂ 3).uniqueDiffOn 0 hz0).uniqueMDiffWithinAt
  obtain ⟨A, hA, -⟩ := hιo (collarMap c 0)
  have hD0 : Function.Bijective (D 0) :=
    bijective_mfderivWithin_collarMap hc hcd (le_refl (0 : ℝ)) (by norm_num)
  have hzero : ∀ (i : Fin 3) (x : ℝ), i ≠ 0 → collarMap c (x • EuclideanSpace.single i (1 : ℝ)) =
      c (((x • EuclideanSpace.single i (1 : ℝ)) 1, (x • EuclideanSpace.single i (1 : ℝ)) 2),
        ⟨0, by simp⟩) := fun i x hi =>
    collarMap_eq_of_snd_eq (by simp [hi.symm]) (by norm_num)
  have hbase : frameSign (oM.toFun (collarMap c 0)) (fun i => D 0 (collarBasis i)) = -1 := by
    have h1 := frameSign_halfSpace_exterior T hT (f := ι ∘ collarMap c)
      (((hι _).mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt 0 hfd)
      (fun y _ => hιr ▸ mem_range_self _) ?_ (fun x => ?_) (fun y => ?_)
    · have h2 := frameSign_mfderiv_of_preservesAt (hιo (collarMap c 0)) rfl
        (fun i => D 0 (collarBasis i))
      refine (h2.symm.trans ?_).trans h1
      rw [hcomp]
      rfl
    · rw [hcomp]
      intro v w hvw
      refine hD0.1 (A.injective ?_)
      rw [hA, hA]
      exact hvw
    · show ι (collarMap c _) = _
      rw [hzero 1 x (by decide)]
      simpa using hcμ x
    · show ι (collarMap c _) = _
      rw [hzero 2 y (by decide)]
      simpa using hcl y
  -- propagation
  set U : Set (EuclideanHalfSpace 3) := {u | ((𝓡∂ 3) u) 0 < 1 / 2}
  have hconn : IsPreconnected U := by
    have hU : U = (𝓡∂ 3).symm '' (range (𝓡∂ 3) ∩ {y | y 0 < 1 / 2}) := by
      ext u
      refine ⟨fun hu => ⟨(𝓡∂ 3) u, ⟨mem_range_self u, hu⟩, (𝓡∂ 3).left_inv u⟩, ?_⟩
      rintro ⟨y, ⟨⟨u', rfl⟩, hy⟩, rfl⟩
      rw [(𝓡∂ 3).left_inv]
      exact hy
    rw [hU]
    refine IsPreconnected.image ?_ _ (𝓡∂ 3).continuous_symm.continuousOn
    exact ((𝓡∂ 3).convex_range.inter (convex_halfSpace_lt
      (EuclideanSpace.proj (0 : Fin 3)).toLinearMap.isLinear _)).isPreconnected
  set oH : Manifold.Orientation (𝓡∂ 3) (EuclideanHalfSpace 3) :=
    Manifold.Orientation.ofModel (𝓡∂ 3) collarBasis.orientation
  have hbij : ∀ u ∈ U, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) g u) := fun u hu =>
    bijective_mfderiv_collarMap_model hc hcd hu
  have hsign : ∀ o' : Manifold.Orientation (𝓡∂ 3) M, oH.PreservesAt o' g u₀ →
      ∀ u ∈ U, frameSign (o'.toFun (g u)) (fun i => D ((𝓡∂ 3) u) (collarBasis i)) = 1 := by
    intro o' hp u hu
    have hp' := hp.of_isPreconnected hconn
      (fun y _ => (contMDiff_collarMap_model hc y).of_le (by simp)) hbij
      (show ((𝓡∂ 3) u₀) 0 < 1 / 2 by show (0 : ℝ) < 1 / 2; norm_num) hu
    have h1 := frameSign_mfderiv_of_preservesAt hp' rfl (fun i => collarBasis i)
    refine (Eq.trans ?_ h1).trans (frameSign_basis_of_eq rfl)
    congr 1
    funext i
    exact (mfderiv_collarMap_model hc u _).symm
  have hu : (⟨z, h0.le⟩ : EuclideanHalfSpace 3) ∈ U := h
  have hrange : range (𝓡∂ 3) ∈ 𝓝 z := by
    rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
    exact h0
  rw [← mfderivWithin_of_mem_nhds hrange]
  rcases Orientation.preservesAt_or_neg oH oM
    (hbij u₀ (show ((𝓡∂ 3) u₀) 0 < 1 / 2 by show (0 : ℝ) < 1 / 2; norm_num)) with hp | hp
  · exact absurd ((hsign oM hp u₀ (by show (0 : ℝ) < 1 / 2; norm_num)).symm.trans hbase)
      (by norm_num)
  · have h1 := hsign (-oM) hp _ hu
    have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 3) (collarMap c z)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    let B : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡∂ 3) (collarMap c z)) :=
      collarBasis.map (LinearEquiv.ofBijective (D z).toLinearMap
        (bijective_mfderivWithin_collarMap hc hcd h0.le h))
    have h2 := frameSign_neg_basis (oM.toFun (collarMap c z)) B
    have h3 : frameSign ((-oM).toFun (collarMap c z)) B = 1 := h1
    show frameSign (oM.toFun (collarMap c z)) B = -1
    rw [show (-oM).toFun (collarMap c z) = -(oM.toFun (collarMap c z)) from rfl, h2] at h3
    linarith

end Gauge
