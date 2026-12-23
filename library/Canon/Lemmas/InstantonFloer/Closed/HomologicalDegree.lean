/-
The degree of a gauge transformation as the degree of a map to the three-sphere.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.Integral.FrameVolume
import Canon.Lemmas.Manifold.Integral.SmoothFundamentalCycle
import Canon.Lemmas.Manifold.RealFundamentalClass.Basic
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame

/-!
# The degree of a gauge transformation as a degree of maps

The integrand of the degree of `g : M → S³` is the value on the frame of the pull-back of the volume
form of the sphere.  Over a smooth fundamental cycle of `M` that is the integral of the volume form
over its image, a multiple of a fundamental cycle of the sphere up to a smooth boundary.

## Main results

* `InstantonFloer.Closed.gaugeDegree_eq_iff_exists_boundary`: the degree is the integer `n` with
  `g_* [M] = n [S³]`.
-/

open AlgebraicTopology Manifold MeasureTheory Metric Module Set
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace InstantonFloer.Closed

/-- The coframe of the sphere in quaternions. -/
theorem inner_quatMul_single (q v : ℍ[ℝ]) :
    ⟪quatMul (Quaternion.linearIsometryEquivTuple q) (EuclideanSpace.single 0 1),
        Quaternion.linearIsometryEquivTuple v⟫ = (star q * v).imI ∧
      ⟪quatMul (Quaternion.linearIsometryEquivTuple q) (EuclideanSpace.single 1 1),
        Quaternion.linearIsometryEquivTuple v⟫ = (star q * v).imJ ∧
      ⟪quatMul (Quaternion.linearIsometryEquivTuple q) (EuclideanSpace.single 2 1),
        Quaternion.linearIsometryEquivTuple v⟫ = (star q * v).imK := by
  have h : ∀ p : ℍ[ℝ], Quaternion.linearIsometryEquivTuple p 0 = p.re ∧
      Quaternion.linearIsometryEquivTuple p 1 = p.imI ∧
      Quaternion.linearIsometryEquivTuple p 2 = p.imJ ∧
      Quaternion.linearIsometryEquivTuple p 3 = p.imK := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
      quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three, h]
    simp
    ring

/-- The triple product of imaginary quaternions is the determinant of their coordinates. -/
theorem inner_mul_of_re_eq_zero {u v w : ℍ[ℝ]} (hu : u.re = 0) (hv : v.re = 0) (hw : w.re = 0) :
    ⟪u, v * w⟫ = u.imI * (v.imJ * w.imK - w.imJ * v.imK) -
      v.imI * (u.imJ * w.imK - w.imJ * u.imK) + w.imI * (u.imJ * v.imK - v.imJ * u.imK) := by
  simp [Quaternion.inner_def, hu, hv, hw]
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **The integrand of the degree** is the pull-back of the volume form of the sphere. -/
theorem pullback_quatVolume_eq {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    {f : M → RoundThree} (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hf : ∀ x, (f x : EuclideanSpace ℝ (Fin 4)) = Quaternion.linearIsometryEquivTuple (g x))
    (x : M) :
    pullback (𝓡 3) (𝓡 3) f quatVolume x ![e.toFun 0 x, e.toFun 1 x, e.toFun 2 x] =
      ⟪(g x)⁻¹ * e.deriv 0 g x, ((g x)⁻¹ * e.deriv 1 g x) * ((g x)⁻¹ * e.deriv 2 g x)⟫ := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hd : ∀ a, mvfderiv (𝓡 3) (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x (e.toFun a x)) =
        Quaternion.linearIsometryEquivTuple (e.deriv a g x) := fun a => by
    let L : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv
    refine Eq.trans ?_ (frameDeriv_clm_apply e.toFun a L (mdifferentiableAt_of_mem_gaugeGroup hg x))
    have h2 : (fun y => L (g y)) = (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) ∘ f :=
      funext fun y => (hf y).symm
    have h3 := mfderiv_comp x (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      ((contMDiff_coe_sphere (f x)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      ((hs x).mdifferentiableAt (by simp))
    rw [h2]
    exact (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
      L (e.toFun a x)) h3).symm
  have hc := fun a => inner_quatMul_single (g x) (e.deriv a g x)
  have hr := re_star_mul_deriv e hg
  rw [pullback_apply]
  have hv : (fun i => mfderiv (𝓡 3) (𝓡 3) f x (![e.toFun 0 x, e.toFun 1 x, e.toFun 2 x] i)) =
      ![mfderiv (𝓡 3) (𝓡 3) f x (e.toFun 0 x), mfderiv (𝓡 3) (𝓡 3) f x (e.toFun 1 x),
        mfderiv (𝓡 3) (𝓡 3) f x (e.toFun 2 x)] := by
    funext i
    fin_cases i <;> rfl
  refine (congrArg (quatVolume (f x)) hv).trans ?_
  rw [quatVolume, wedgeOne_apply_two]
  simp only [wedgeOne_apply_one, quatCoform_apply, hd, hf, hc]
  rw [inv_eq_star_of_mem_gaugeGroup hg, inner_mul_of_re_eq_zero (hr 0 x) (hr 1 x) (hr 2 x)]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- The image of a fundamental cycle is homologous to the degree times one of the sphere. -/
theorem exists_int_gaugeDegree_eq_boundary {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    {f : C(M, RoundThree)}
    (hf : ∀ x, (f x : EuclideanSpace ℝ (Fin 4)) = Quaternion.linearIsometryEquivTuple (g x))
    {z : singularChain M 3} (hz : IsFundamentalCycle o z)
    {w : singularChain RoundThree 3} (hw : IsFundamentalCycle (sphereOrientation 3) w) :
    ∃ n : ℤ, gaugeDegree e g = n ∧
      ∃ b, singularChainBoundary RoundThree 4 b = singularChainPush 3 f z - n • w := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  rcases isEmpty_or_nonempty M with hM | hM
  · have hz0 : z = 0 := Finsupp.ext fun σ =>
      (hM.false (SingularSimplex.toMap σ (stdSimplex.vertex 0))).elim
    refine ⟨0, ?_, 0, by rw [hz0]; simp⟩
    rw [gaugeDegree, Measure.eq_zero_of_isEmpty (frameVolume e.toFun)]
    simp
  have : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by simp)
  have : ConnectedSpace RoundThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ f := by
    refine ContMDiff.codRestrict_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4))
      (f := fun x => (f x : EuclideanSpace ℝ (Fin 4))) ?_ fun x => (f x).2
    simp only [hf]
    exact Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.comp_contMDiff hg.1
  obtain ⟨z₀, hz₀, hz₀f, hint⟩ := exists_isFundamentalCycle_integral_eq o
  obtain ⟨w₀, -, hw₀f, hintw⟩ := exists_isFundamentalCycle_integral_eq (sphereOrientation 3)
  have hp : toSingularChain 3 (pushChain hs 3 z₀) = singularChainPush 3 f (toSingularChain 3 z₀) :=
    toSingularChain_pushChain hs 3 z₀
  obtain ⟨n, b, hb⟩ := hw₀f.exists_boundary_eq_sub_zsmul
    (c := toSingularChain 3 (pushChain hs 3 z₀)) (by
      rw [hp, singularChainBoundary_singularChainPush, singularChainBoundary_toSingularChain, hz₀,
        map_zero, map_zero])
  obtain ⟨N₀, ι, V, r, hι, hV, hr, hmem, hrι⟩ := exists_smooth_retraction (n := 3) (M := RoundThree)
  obtain ⟨v, hv⟩ := exists_chainBoundary_eq_of_singularChainBoundary_eq hι hV hr hmem hrι
    (c := pushChain hs 3 z₀ - n • w₀) (w := b) (by rw [hb, map_sub, map_zsmul])
  have h1 := chainIntegral_chainBoundary_eq_zero_of_closed isSmoothForm_quatVolume
    (form_eq_zero_of_finrank_lt (by simp) _) v
  rw [hv, map_sub, map_zsmul, sub_eq_zero, chainIntegral_pushChain,
    ← hint _ (isSmoothForm_quatVolume.pullback hs), ← hintw _ isSmoothForm_quatVolume,
    integral_quatVolume] at h1
  obtain ⟨b₁, hb₁⟩ := hz₀f.exists_boundary_eq_sub hz
  obtain ⟨b₂, hb₂⟩ := hw₀f.exists_boundary_eq_sub hw
  refine ⟨n, ?_, b + singularChainPush 4 f b₁ - n • b₂, ?_⟩
  · rw [integral_eq_integral_frameVolume_three (𝓡 3) o e.isFrame e.positive
      (isSmoothForm_quatVolume.pullback hs).continuousInCharts] at h1
    simp only [pullback_quatVolume_eq e hg hs hf] at h1
    rw [gaugeDegree, h1, zsmul_eq_mul]
    field_simp
  · rw [map_sub, map_add, map_zsmul, hb, hb₂]
    rw [show singularChainBoundary RoundThree 4 (singularChainPush 4 f b₁) =
      singularChainPush 3 f (z - toSingularChain 3 z₀) from
      (singularChainBoundary_singularChainPush 4 f b₁).trans (congrArg _ hb₁), hp, map_sub]
    module

/-- **The degree of a gauge transformation is the degree of the map to the three-sphere.**  On a
closed oriented three-manifold with the fundamental cycle `z` a gauge transformation `g`, read as a
map `f` to the unit sphere of `ℝ⁴`, has the degree `n` exactly when `f_* z` is homologous to `n w`,
for a fundamental cycle `w` of the sphere. -/
theorem gaugeDegree_eq_iff_exists_boundary {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    {f : C(M, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hf : ∀ x, (f x : EuclideanSpace ℝ (Fin 4)) = !₂[(g x).re, (g x).imI, (g x).imJ, (g x).imK])
    {z : singularChain M 3} (hz : IsFundamentalCycle o z)
    {w : singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (hw : IsFundamentalCycle (sphereOrientation 3) w) (n : ℤ) :
    gaugeDegree e g = n ↔
      ∃ b, singularChainBoundary _ 4 b = singularChainPush 3 f z - n • w := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have : Nonempty RoundThree := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨m, hm, b, hb⟩ := exists_int_gaugeDegree_eq_boundary e hg hf hz hw
  refine ⟨fun h => ?_, fun ⟨b', hb'⟩ => ?_⟩
  · rw [hm, Int.cast_inj] at h
    exact ⟨b, h ▸ hb⟩
  · rw [hm, Int.cast_inj]
    by_contra hne
    refine hw.zsmul_ne_boundary (sub_ne_zero.2 hne) (b' - b) ?_
    rw [map_sub, hb', hb]
    module

end InstantonFloer.Closed
