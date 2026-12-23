/-
The Hopf link with its singular flat bundle as an object with singular bundle data.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Lemmas.InstantonFloer.GreatCircle
import Canon.Lemmas.InstantonFloer.HopfSingular.NonIntegral
import Canon.Lemmas.Manifold3.Moebius

/-!
# The Hopf link with singular bundle data

The three-sphere with the Hopf link and the singular flat bundle of its two complex coordinates is a
closed oriented three-manifold with a link and singular bundle data that satisfy the non-integral
condition.  The double cover of the link is connected over each of its two circles, as for the
bundle that belongs to an arc from one circle to the other.

* `InstantonFloer.HopfSingular.isSmoothLink_hopfLink`: the Hopf link is a smooth link.
* `InstantonFloer.hopfSingularLink`: the object.
* `InstantonFloer.HopfSingular.not_exists_section_cover`: the double cover has no section over a
  circle of the link.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer

namespace HopfSingular

/-- The Hopf link is a smooth link with two components. -/
theorem isSmoothLink_hopfLink : IsSmoothLink hopfLink := by
  refine ⟨2, ![GreatCircle.map (GreatCircle.plane 0 1 (by decide)),
    GreatCircle.map (GreatCircle.plane 2 3 (by decide))], fun i => ?_, fun i j hij => ?_, ?_⟩
  · fin_cases i
    · exact GreatCircle.isSmoothEmbedding_map _
    · exact GreatCircle.isSmoothEmbedding_map _
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact GreatCircle.disjoint_range_map_plane
    · exact GreatCircle.disjoint_range_map_plane.symm
    · exact absurd rfl hij
  · rw [hopfLink, ← GreatCircle.range_map_plane_zero_one, ← GreatCircle.range_map_plane_two_three]
    ext x
    simp [Fin.exists_fin_two]

/-- **The standard form.**  On a manifold, where the two functions are smooth and have differentials
onto `ℂ` at their zeros, they are normal coordinates for the standard form. -/
theorem Coordinates.isStandardAlong_data {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y] (I : ModelWithCorners ℝ E H)
    {K : Set Y} (Z : Coordinates K) (hZ : Z.HasCharts)
    (hz : ∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (Z.z i))
    (hs : ∀ i y, Z.z i y = 0 → Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) (Z.z i) y)) :
    AdditionalLemmas.IsStandardAlong I (Z.data hZ).bundle (Z.data hZ).reduction := by
  intro x hx
  obtain ⟨φ, ⟨i, hi⟩, hφo, hφ0, hφK, s, -, hs0, hss, τ, hτ, hp, he, hr, hc⟩ := Z.localForm hZ hx
  let e := hφo.toIsEmbedding.toHomeomorph
  have he' : ∀ y : range φ, φ (e.symm y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply y)
  have h0 : ∀ q, φ q ∈ K ↔ Z.z i (φ q) = 0 := fun q => by
    obtain ⟨c, hc, hcq⟩ := hi q
    rw [hφK, hcq, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.2 hc.ne')]
  refine ⟨range φ, Z.z i, hφo.isOpen_range, ⟨0, hφ0⟩, (hz i).contMDiffOn, ?_, ?_,
    fun b q => τ b (e.symm q.1, q.2), fun b => ?_, fun b y g => ?_, fun y hy hyy => ?_,
    fun b y g k => he b _ g k, fun b y g => hr b _ g, fun y g hy => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact h0 q
  · rintro _ ⟨⟨q, rfl⟩, hq⟩
    exact hs i _ ((h0 q).1 hq)
  · exact (hτ b).comp (e.symm.prodCongr (.refl SO3)).isOpenEmbedding
  · exact (congrArg NonHausdorffDouble.proj (hp b (e.symm y) g)).trans
      ((proj_sheetChart (hss b) _).trans (he' y))
  · have hq : (e.symm y).2 = 0 := (hφK _).1 ((he' y).symm ▸ hy)
    have h1 := congrArg NonHausdorffDouble.toSum
      ((hp true _ 1).symm.trans (hyy.trans (hp false _ 1)))
    rw [sheetChart_toSum_of_eq hq, sheetChart_toSum_of_eq hq] at h1
    exact hs0 _ (Sum.inr_injective h1)
  · obtain ⟨c, hc0, hcq⟩ := hi (e.symm y)
    have hq : (e.symm y).2 ≠ 0 := fun h => hy ((he' y) ▸ (hφK _).2 h)
    have h1 : clutchingMap (e.symm y).2 = clutchingMap (Z.z i y) := by
      rw [← he' y, hcq, clutchingMap_eq_axisRotation_mul, clutchingMap_eq_axisRotation_mul (c * _),
        phase_ofReal_mul hc0]
    exact (hc _ g hq).trans (congrArg (fun k => τ true (e.symm y, k * g)) h1)

/-- The complex coordinate of a point of `ℝ⁴` is linear. -/
def coordL (i : Bool) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := coord i
      map_add' := fun x y => by cases i <;> exact Complex.ext rfl rfl
      map_smul' := fun c x => by cases i <;> simp [coord, Complex.ext_iff] }

section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The complex coordinates of the three-sphere are smooth. -/
theorem contMDiff_coord (i : Bool) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (sphereCoordinates.z i) :=
  (coordL i).contDiff.contMDiff.comp contMDiff_coe_sphere

/-- The differentials of the complex coordinates of the three-sphere are onto at their zeros. -/
theorem surjective_mfderiv_coord (i : Bool) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hy : sphereCoordinates.z i y = 0) :
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (sphereCoordinates.z i) y) := by
  intro w
  let w' : ℂ := w
  have hw : ofCoord (fun j => if j = i then w' else 0) ∈
      (ℝ ∙ (y : EuclideanSpace ℝ (Fin 4)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change coord i y = 0 at hy
    cases i <;> rw [coord, Complex.ext_iff] at hy <;>
      simp_all [ofCoord, PiLp.inner_apply, Fin.sum_univ_four]
  rw [← range_mvfderiv_subtypeVal (n := 3) y] at hw
  obtain ⟨u, hu⟩ := hw
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) (sphereCoordinates.z i) y ((coordL i).comp
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) y)) :=
    (coordL i).hasFDerivAt.hasMFDerivAt.comp y
      ((contMDiff_coe_sphere (n := 3) (m := 1)).mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨u, ?_⟩
  rw [h1.mfderiv]
  exact (congrArg (coord i) hu).trans (by rw [coord_ofCoord, if_pos rfl])

end

/-- **The double cover is connected over each circle of the link**: it has no section over the zeros
of one of the coordinates. -/
theorem not_exists_section_cover (i : Bool) :
    ¬ ∃ s : {k : hopfLink | sphereCoordinates.z i k = 0} → hopfData.E, Continuous s ∧
      ∀ k, hopfData.cover (s k) = k := by
  rintro ⟨s, hs, hsc⟩
  have h0 : ∀ v : Circle, sphereCoordinates.z i (solidTorus i (v, 0)) = 0 := fun v =>
    (coord_solidTorus i (v, 0)).trans (mul_zero _)
  have hk : Continuous fun v : Circle => solidTorus i (v, 0) :=
    (isOpenEmbedding_solidTorus i).continuous.comp (continuous_id.prodMk continuous_const)
  let k : Circle → {k : hopfLink | sphereCoordinates.z i k = 0} := fun v =>
    ⟨⟨solidTorus i (v, 0), (sphereCoordinates.mem_iff _).2 ⟨i, h0 v⟩⟩, h0 v⟩
  let e : Circle → sphereCoordinates.CoverSpace := fun v => s (k v)
  have he : ∀ v, (e v).1.1 = (k v).1 := fun v => hsc (k v)
  refine Manifold3.not_exists_continuous_circle_sqrt ⟨fun v => (e v).1.2,
    continuous_snd.comp (continuous_subtype_val.comp (hs.comp ((hk.subtype_mk _).subtype_mk _))),
    fun v => ?_⟩
  have h1 := (e v).2
  rw [he, sphereCoordinates.dir_of_eq_zero (h0 v)] at h1
  rw [← h1]
  refine (congrArg phase (coord_not_solidTorus i (v, 0))).trans ?_
  rw [phase_ofReal_mul (inv_pos.2 (sqrt_one_add_pos _)), phase_coe]

end HopfSingular

/-- **The Hopf link with its singular flat bundle**: the three-sphere with the Hopf link and
singular bundle data that satisfy the non-integral condition on the Clifford torus. -/
def hopfSingularLink : SingularLink where
  toOrientedThreeManifold := ThreeSphere.manifold
  link := HopfSingular.hopfLink
  isSmoothLink := HopfSingular.isSmoothLink_hopfLink
  bundleData := HopfSingular.hopfData
  isStandard := HopfSingular.sphereCoordinates.isStandardAlong_data (𝓡 3) _
    HopfSingular.contMDiff_coord HopfSingular.surjective_mfderiv_coord
  nonIntegral := HopfSingular.nonIntegralCondition_hopfData

end InstantonFloer
