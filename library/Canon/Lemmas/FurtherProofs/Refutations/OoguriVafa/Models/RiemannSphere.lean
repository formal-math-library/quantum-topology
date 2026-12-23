/-
The Riemann sphere as a closed holomorphic curve in the resolved conifold.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Lemmas.Bordism.SumEulerCharacteristic
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.DbarLine
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.Basic
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ZeroSectionCurve
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereGenerator

/-!
# The Riemann sphere in the resolved conifold

The parametrisation of the zero section by the Riemann sphere is a holomorphic immersion.  Its class
as a map of a closed surface is its class as a sphere.

## Main results

* `FurtherProofs.OoguriVafa.contMDiff_sphereVector`,
  `FurtherProofs.OoguriVafa.mvfderiv_sphereVector_turn`: the parametrisation is holomorphic.
* `FurtherProofs.OoguriVafa.hasClass_sphere`,
  `FurtherProofs.OoguriVafa.eulerCharacteristic_of_isIsomorphic`: class and Euler characteristic.
* `FurtherProofs.OoguriVafa.isHolomorphic_sphereCurve`: the curve in the conifold.
-/

open AlgebraicTopology ConifoldTransition ContactCurves.SkeinScheme Function JHolomorphic Set
open SkeinCount hiding planeEquiv planeEquiv_apply
open SkeinsOnBranes.Disc (planeEquiv)
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace FurtherProofs.OoguriVafa

attribute [local instance] SphereSurface.charts SphereSurface.surface

/-! ### The parametrisation of the unit sphere -/

/-- The derivative of the unit vector of the line of `(z, 1)` is injective. -/
theorem injective_fderiv_lineVector (z : ℂ) : Injective (fderiv ℝ lineVector z) := by
  have h := (((contDiffAt_lineCoord_halfTurn (lineVector_two_ne z)).differentiableAt
    (by simp)).hasFDerivAt.comp z
      (contDiff_lineVector.differentiable (by simp) z).hasFDerivAt).fderiv
  rw [show (fun a => lineCoord (halfTurn a)) ∘ lineVector = id from
    funext lineCoord_halfTurn_lineVector, fderiv_id] at h
  exact LeftInverse.injective fun w => (DFunLike.congr_fun h w).symm

/-- The unit vector of the line of `(z, 1)` depends holomorphically on `z`. -/
theorem exists_fderiv_lineVector (z : ℂ) : ∃ v, fderiv ℝ lineVector z 1 = v ∧
    fderiv ℝ lineVector z Complex.I = lineVector z ⨯₃ v := by
  have hc (w : ℂ) :
      HasDerivAt (fun t : ℝ => lineVector (z + t * w)) (fderiv ℝ lineVector z w) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => z + t * w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w).const_add z
    exact (contDiff_lineVector.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2
      (by simp)
  obtain ⟨v, hv, hv'⟩ := exists_hasDerivAt_lineVector z
  exact ⟨v, (hc 1).unique (by simpa using hv), (hc Complex.I).unique hv'⟩

/-- The half turn of the sphere, for the coordinate `1 / z` of the Riemann sphere. -/
def turnVector (b : Bool) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  cond b halfTurn (.id ℝ _)

/-- The unit vector of a point of the Riemann sphere in terms of either coordinate. -/
theorem sphereVector_param (b : Bool) (z : ℂ) :
    sphereVector (SphereSurface.param b z) = turnVector b (lineVector z) := by
  cases b
  · rfl
  refine Eq.trans ?_ (halfTurn_apply _).symm
  rcases eq_or_ne z 0 with rfl | hz
  · show sphereVector (Canon.Models.RiemannSphereOnePoint.sphereInv ((0 : ℂ) : OnePoint ℂ)) = _
    rw [Canon.Models.RiemannSphereOnePoint.sphereInv_zero]
    ext i
    fin_cases i <;> simp [lineVector, sphereVector]
  · show sphereVector (Canon.Models.RiemannSphereOnePoint.sphereInv (z : OnePoint ℂ)) = _
    rw [Canon.Models.RiemannSphereOnePoint.sphereInv_coe_of_ne hz, ← lineVector_inv hz]
    rfl

/-- The unit vector in a chart of the Riemann sphere. -/
theorem sphereVector_extChartAt_symm (p : OnePoint ℂ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ range (𝓡∂ 2)) : sphereVector ((extChartAt (𝓡∂ 2) p).symm u) =
      turnVector (SphereSurface.index p) (lineVector (planeEquiv u - SphereSurface.lift)) := by
  have h : (extChartAt (𝓡∂ 2) p).symm u = SphereSurface.param (SphereSurface.index p)
      (planeEquiv u - SphereSurface.lift) := by
    rw [← SphereSurface.coord_symm, ← (BorderedRiemannSurface.toComplex_symm (y := u) (by
      rwa [range_modelWithCornersEuclideanHalfSpace] at hu)).1]
    rfl
  rw [h, sphereVector_param]

/-- The parametrisation of the unit sphere is smooth. -/
theorem contMDiff_sphereVector : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ sphereVector := fun p => by
  have h := ((turnVector (SphereSurface.index p)).contDiff.comp (contDiff_lineVector.comp
    (planeEquiv.contDiff.sub (contDiff_const (c := SphereSurface.lift))))).contDiffWithinAt
      (s := range (𝓡∂ 2)) (x := extChartAt (𝓡∂ 2) p p)
  exact contMDiffAt_iff.2 ⟨continuous_sphereVector.continuousAt, h.congr
    (fun u hu => sphereVector_extChartAt_symm p hu)
    (sphereVector_extChartAt_symm p (mem_range_self _))⟩

/-- The derivative of the parametrisation of the unit sphere. -/
theorem exists_mvfderiv_sphereVector (p : OnePoint ℂ) : ∃ z, sphereVector p =
    turnVector (SphereSurface.index p) (lineVector z) ∧ ∀ v : EuclideanSpace ℝ (Fin 2),
      mvfderiv (𝓡∂ 2) sphereVector p v = turnVector (SphereSurface.index p)
        (fderiv ℝ lineVector z (planeEquiv v)) := by
  set u := extChartAt (𝓡∂ 2) p p
  refine ⟨planeEquiv u - SphereSurface.lift, ?_, fun v => ?_⟩
  · exact (congrArg sphereVector (extChartAt_to_inv p).symm).trans
      (sphereVector_extChartAt_symm p (mem_range_self _))
  have h1 := ((turnVector (SphereSurface.index p)).hasFDerivAt.comp u
    ((contDiff_lineVector.differentiable (by simp) _).hasFDerivAt.comp u
      ((planeEquiv.hasFDerivAt (x := u)).sub_const SphereSurface.lift))).hasFDerivWithinAt
        (s := range (𝓡∂ 2))
  have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) sphereVector p _ :=
    ⟨continuous_sphereVector.continuousAt, h1.congr (fun w hw => sphereVector_extChartAt_symm p hw)
      (sphereVector_extChartAt_symm p (mem_range_self _))⟩
  exact DFunLike.congr_fun h2.mfderiv v

/-- The parametrisation of the unit sphere is an immersion. -/
theorem injective_mvfderiv_sphereVector (p : OnePoint ℂ) :
    Injective (mvfderiv (𝓡∂ 2) sphereVector p) := by
  obtain ⟨z, -, hz⟩ := exists_mvfderiv_sphereVector p
  have h : Injective (turnVector (SphereSurface.index p)) := by
    cases SphereSurface.index p
    exacts [injective_id, involutive_halfTurn.injective]
  exact fun v w hvw => planeEquiv.injective (injective_fderiv_lineVector z (h
    ((hz v).symm.trans (hvw.trans (hz w)))))

/-- The parametrisation of the unit sphere is holomorphic. -/
theorem mvfderiv_sphereVector_turn (p : OnePoint ℂ) (v : EuclideanSpace ℝ (Fin 2)) :
    mvfderiv (𝓡∂ 2) sphereVector p (turn v) =
      sphereVector p ⨯₃ mvfderiv (𝓡∂ 2) sphereVector p v := by
  obtain ⟨z, hp, hz⟩ := exists_mvfderiv_sphereVector p
  obtain ⟨a, h1, hI⟩ := exists_fderiv_lineVector z
  set T := turnVector (SphereSurface.index p) with hT
  have hc : ∀ b c : Fin 3 → ℝ, T (b ⨯₃ c) = T b ⨯₃ T c := by
    rw [hT]
    cases SphereSurface.index p
    exacts [fun b c => rfl, halfTurn_cross]
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℝ := mvfderiv (𝓡∂ 2) sphereVector p
  set s : EuclideanSpace ℝ (Fin 2) := planeEquiv.symm 1 with hs
  have hs1 : planeEquiv s = 1 := planeEquiv.apply_symm_apply 1
  have h2 : D (turn s) = sphereVector p ⨯₃ D s := by
    refine (hz _).trans ?_
    rw [planeEquiv_turn, hs1, mul_one, hI, hc, ← hp, ← h1]
    exact congrArg (sphereVector p ⨯₃ ·) ((hz s).trans (by rw [hs1])).symm
  have h3 : sphereVector p ⨯₃ D (turn s) = D (turn (turn s)) := by
    have hD : sphereVector p ⬝ᵥ D s = 0 := dotProduct_mvfderiv contMDiff_sphereVector
      (fun q => (sphereVector_mem q).1.1) p s
    have ht : turn (turn s) = -s := by
      ext i
      fin_cases i <;> simp [turn]
    rw [h2, cross_cross_eq_smul_sub_smul', hD, (sphereVector_mem p).1.1, ht, map_neg, zero_smul,
      one_smul, zero_sub]
  obtain ⟨b, c, rfl⟩ := exists_eq_add_turn (e := s) (fun h => by
    rw [h, map_zero] at hs1
    exact zero_ne_one hs1) v
  show D (turn (b • s + c • turn s)) = sphereVector p ⨯₃ D (b • s + c • turn s)
  simp only [map_add, map_smul, h2, ← h3]

/-! ### The class of the sphere -/

/-- A complex linear map of the plane preserves the complex orientations. -/
theorem det_basisOneI_pos {D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)} (h0 : D 1 ≠ 0)
    (hI : D Complex.I = turn (D 1)) : 0 < ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (Equiv.swap 0 1)).det fun i => D (Complex.basisOneI i) := by
  have ha : 0 < ‖D 1‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at ha
  rw [Module.Basis.det_apply, Matrix.det_fin_two, Complex.coe_basisOneI]
  refine lt_of_lt_of_eq ha ?_
  simp [Module.Basis.toMatrix_apply, hI, turn]
  ring

/-- The inclusion of the plane in the Riemann sphere preserves the complex orientations. -/
theorem preservesAt_coe (z : ℂ) : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ((↑) : ℂ → OnePoint ℂ) z ∧
    planeOrientation.PreservesAt (BorderedRiemannSurface.orientation (OnePoint ℂ)) (↑) z := by
  have hi : Injective sphereVector := fun a b h =>
    bijective_sphereVector.1 (Subtype.ext (Prod.ext h rfl))
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ((↑) : ℂ → OnePoint ℂ) :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv contMDiff_sphereVector hi
      injective_mvfderiv_sphereVector contDiff_lineVector.contMDiff fun _ => rfl
  have h := mfderiv_turn contMDiff_sphereVector injective_mvfderiv_sphereVector
    mvfderiv_sphereVector_turn hs (fun _ => rfl) z
  have hb : planeBasis = ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (Equiv.swap 0 1)).reindex (finCongr finrank_euclideanSpace_fin.symm) :=
    Module.Basis.eq_of_apply_eq fun i => by simp only [planeBasis, Module.Basis.reindex_apply]; rfl
  exact ⟨(hs z).mdifferentiableAt (by simp), Manifold.Orientation.preservesAt_of_basis_det_pos
    Complex.finrank_real_complex finrank_euclideanSpace_fin Complex.basisOneI
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1)) rfl
    (congrArg Module.Basis.orientation hb) (det_basisOneI_pos h.1 h.2)⟩

/-- The class of the Riemann sphere is that of its identity. -/
theorem hasClass_id : HasClass (∅ : Set (OnePoint ℂ)) id (sphereClass id) := by
  have hb := SphereSurface.boundary_eq_empty
  obtain ⟨B, hB, -⟩ := existsUnique_hasClass (S := OnePoint ℂ) (L := ∅) continuous_id
    (by rw [hb]; exact mapsTo_empty _ _)
  obtain ⟨k, rfl⟩ := bijective_zsmul_sphereClass.2 B
  let q : OnePoint ℂ := ((0 : ℂ) : OnePoint ℂ)
  have hq : (𝓡∂ 2).IsInteriorPoint q := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun h => notMem_empty q (hb ▸ h)
  let j : C(ℂ, OnePoint ℂ) := ⟨(↑), OnePoint.continuous_coe⟩
  let μ := singularChainPush 2 j
    (Finsupp.single (SingularSimplex.ofMap ⟨discSimplex, continuous_discSimplex⟩) 1)
  have hμ : Manifold.IsLocalCycleAt (BorderedRiemannSurface.orientation (OnePoint ℂ)) μ q :=
    isLocalCycleAt_discSimplex.push Complex.finrank_real_complex j
      BoundarylessManifold.isInteriorPoint hq (preservesAt_coe 0).1 (preservesAt_coe 0).2
      fun _ h => OnePoint.coe_injective h
  have hj : MapsTo j {0}ᶜ {q}ᶜ := fun z hz h => hz (OnePoint.coe_injective h)
  have hμb : singularChainBoundary (OnePoint ℂ) 2 μ ∈ singularChainsIn (OnePoint ℂ) {q}ᶜ 1 := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ j (T := {q}ᶜ) (fun z hz => hj hz)
      singularChainBoundary_discSimplex
  have hD : (relativeHomology.map ℤ (ContinuousMap.id (OnePoint ℂ)) (subset_univ ∅)
      (subset_univ {q}ᶜ) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass id) =
      relChainClass {q}ᶜ 2 μ := by
    refine (map_sphereClass_eq_discClass (L := {q}ᶜ) continuous_id (fun z hz h => one_pos.not_ge
      (by rwa [OnePoint.coe_injective h, norm_zero] at hz)) (OnePoint.infty_ne_coe 0)).trans ?_
    refine (map_discClass j hj (u := fun z => z) continuousOn_id fun z hz =>
      Metric.ne_of_mem_sphere hz one_ne_zero).symm.trans ?_
    rw [discClass_eq]
    exact map_relChainClass (n := 2) j hj singularChainBoundary_discSimplex
  -- the class at zero
  have h1 := hB.map (ContinuousMap.id _) (mapsTo_empty _ {q}ᶜ)
  rw [map_zsmul, hD] at h1
  obtain ⟨_, -, z, hz, hzk⟩ := hasClass_iff.1 h1
  have hid : singularChainPush 2 (ContinuousMap.id (OnePoint ℂ)) z = z := by
    have h : singularSimplexMap 2 (ContinuousMap.id (OnePoint ℂ)) = id :=
      funext fun s => SingularSimplex.ext_toMap fun _ => rfl
    rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
  have h2 : k • relChainClass {q}ᶜ 2 μ = relChainClass {q}ᶜ 2 μ :=
    hzk.trans (relChainClass_eq_of_homologousRel (n := 2) hμb (hμ.homologousRel
      finrank_euclideanSpace_fin hq (hid.symm ▸ hz.2.2 q hq))).symm
  have : IsManifold (𝓡∂ 2) ∞ (OnePoint ℂ) := inferInstance
  by_contra hk
  have hk' : k - 1 ≠ 0 := fun h => hk (by simpa [sub_eq_zero.1 h] using hB)
  refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero finrank_euclideanSpace_fin hq hμ hk'
    (homologousRel_of_relChainClass_eq (by rw [map_zsmul]; exact Submodule.smul_mem _ _ hμb)
      (by rw [map_zero]; exact Submodule.zero_mem _) ?_)
  rw [relChainClass_zero, relChainClass_zsmul (n := 2) hμb]
  refine (sub_zsmul _ k 1).trans ?_
  rw [one_zsmul]
  exact add_neg_eq_zero.2 h2

variable {X : Type} [TopologicalSpace X]

/-- The class of a sphere as a map of a closed surface. -/
theorem hasClass_sphere (L : Set X) (P : C(OnePoint ℂ, X)) :
    HasClass L P (relativeSphereClass L P) := by
  have h := hasClass_id.map P (mapsTo_empty P ∅)
  rw [map_sphereClass P continuous_id] at h
  exact h.map (ContinuousMap.id X) (mapsTo_empty _ L)

/-- The Euler characteristic of the sphere. -/
theorem eulerCharacteristic_of_isIsomorphic {L : Set X} {P : C(OnePoint ℂ, X)} (hinj : Injective P)
    {u : BareMap L} (hu : u.IsIsomorphic (sphereCurve L P hinj)) :
    eulerCharacteristic u.carrier = 2 := by
  obtain ⟨φ, -⟩ := hu
  rw [eulerCharacteristic_eq_of_homeomorph φ.toHomeomorph]
  refine (eulerCharacteristic_eq_of_homeomorph
    (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp))).trans ?_
  rw [eulerCharacteristic_unitSphere]
  norm_num

/-! ### The sphere in the conifold -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {L : Set X}

/-- The parametrisation of the zero section is holomorphic. -/
theorem isHolomorphic_sphereCurve (h : IsComplexConifold e J) {P : C(OnePoint ℂ, X)}
    (hP : ∀ z, e (P z) = (sphereVector z, 0)) (hinj : Injective P) :
    (sphereCurve L P hinj).IsHolomorphic fun _ => J := by
  have he := h.isSmoothEmbedding
  have hz : ∀ z, e (P z) ∈ zeroSection := fun z => hP z ▸ sphereVector_mem z
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ P := fun z => by
    refine Manifold.contMDiffAt_of_immersion_comp he.contMDiff he.isEmbedding.isInducing
      (he.isImmersion.injective_mfderiv (by simp) _) ?_
    rw [show e ∘ P = fun z => (sphereVector z, 0) from funext hP]
    exact (contMDiff_sphereVector.prodMk_space contMDiff_const) z
  refine ⟨hs, fun z : OnePoint ℂ => he.isImmersion.injective_mfderiv (by simp) _ ?_⟩
  have hd := mvfderiv_curveDeriv he.contMDiff hs hz z
  have hn : (fun z => (e (P z)).1) = sphereVector := funext fun z => congrArg Prod.fst (hP z)
  rw [hn] at hd
  have ht : turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [turn]
  refine Eq.trans ?_ (h.mfderiv_apply _ _).symm
  refine (congrArg (fun v => mvfderiv 𝓘(ℝ, E) e (P z) (curveDeriv (E := E) P z v)) ht.symm).trans
    ((hd _).trans (Eq.trans ?_ (congrArg (complexStructure (e (P z))) (hd _)).symm))
  rw [hP]
  exact Prod.ext (mvfderiv_sphereVector_turn z _) (smul_zero Complex.I).symm

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
