/-
The solid tori of framed circles with the orientation of a tube of a knot.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.CommonOrientation
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TraceSphere
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.Topology.LowSpheres

/-!
# The solid tori of framed circles

The interior of a framed circle in a three-manifold, with the disc conjugated, is an embedded open
solid torus `S¹ × ℂ`.  Near the closed solid torus of radius one it has the orientation of every
positively oriented tube of a knot.

## Main definitions

* `FloerTheory.CobordismDegree.discSqueeze`: the plane as the open disc.
* `FloerTheory.CobordismDegree.framedTube`, `FloerTheory.CobordismDegree.knotTube`: the solid tori.

## Main results

* `FloerTheory.CobordismDegree.isLocalCycleAt_push_framedTube`: the orientation.
-/

open Set Metric Function Module AlgebraicTopology FloerAnalysis
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerTheory.CobordismDegree

/-- The plane as the open unit disc: division by three on the disc of radius two. -/
def discSqueeze (z : ℂ) : ℂ := (max 3 (1 + ‖z‖))⁻¹ • z

/-- The squeeze on the disc of radius two. -/
theorem discSqueeze_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 2) : discSqueeze z = (3 : ℝ)⁻¹ • z := by
  rw [discSqueeze, max_eq_left (by linarith)]

/-- The norm of a squeezed point. -/
theorem norm_discSqueeze (z : ℂ) : ‖discSqueeze z‖ = ‖z‖ / max 3 (1 + ‖z‖) := by
  rw [discSqueeze, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]

/-- A squeezed point is in the open disc. -/
theorem norm_discSqueeze_lt (z : ℂ) : ‖discSqueeze z‖ < 1 := by
  rw [norm_discSqueeze, div_lt_one (by positivity)]
  exact (lt_one_add _).trans_le (le_max_right _ _)

/-- The squeeze is continuous. -/
theorem continuous_discSqueeze : Continuous discSqueeze :=
  ((continuous_const.max (continuous_const.add continuous_norm)).inv₀ fun z => by positivity).smul
    continuous_id

/-- The squeeze is injective. -/
theorem injective_discSqueeze : Injective discSqueeze := by
  have hlt : ∀ z w : ℂ, ‖z‖ < ‖w‖ → ‖discSqueeze z‖ < ‖discSqueeze w‖ := fun z w h => by
    rw [norm_discSqueeze, norm_discSqueeze, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 := le_max_left 3 (1 + ‖z‖)
    have h2 := le_max_right 3 (1 + ‖z‖)
    have hw := norm_nonneg w
    rcases max_choice 3 (1 + ‖w‖) with h3 | h3 <;> rw [h3] <;> nlinarith [norm_nonneg z]
  intro z w h
  have hn : ‖z‖ = ‖w‖ := by
    rcases lt_trichotomy ‖z‖ ‖w‖ with h1 | h1 | h1
    exacts [absurd (congrArg norm h) (hlt z w h1).ne, h1, absurd (congrArg norm h) (hlt w z h1).ne']
  rw [discSqueeze, discSqueeze, hn] at h
  exact smul_right_injective ℂ (inv_ne_zero (by positivity : max 3 (1 + ‖w‖) ≠ 0)) h

/-- A point of the complex plane as a point of the open unit disc, with the disc conjugated. -/
def conjSqueeze (z : ℂ) : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨planeIso.symm (conj (discSqueeze z)), by simpa using (norm_discSqueeze_lt z).le⟩

/-- The conjugated squeeze is continuous. -/
theorem continuous_conjSqueeze : Continuous conjSqueeze :=
  (planeIso.symm.continuous.comp
    (Complex.continuous_conj.comp continuous_discSqueeze)).subtype_mk _

/-- The conjugated squeeze is injective. -/
theorem injective_conjSqueeze : Injective conjSqueeze := fun _ _ h =>
  injective_discSqueeze ((starRingEnd ℂ).injective
    (planeIso.symm.injective (congrArg Subtype.val h)))

/-- The norm of a conjugated squeezed point. -/
theorem norm_conjSqueeze (z : ℂ) :
    ‖(conjSqueeze z : EuclideanSpace ℝ (Fin 2))‖ = ‖discSqueeze z‖ := by
  simp [conjSqueeze]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The map of a framed circle is continuous. -/
theorem continuous_framedSphere (S : Manifold.FramedSphere.Embedding o 1 2) :
    Continuous S.toFun := by
  obtain ⟨F, hF, hFS, -⟩ := S.exists_extension'
  exact (hF.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).congr hFS

/-- The open solid torus of a framed circle, with the disc conjugated. -/
def framedTube (S : Manifold.FramedSphere.Embedding o 1 2) : C(Circle × ℂ, M) :=
  ⟨fun p => S.toFun (Circle.homeomorphSphere p.1, conjSqueeze p.2), (continuous_framedSphere S).comp
    ((Circle.homeomorphSphere.continuous.comp continuous_fst).prodMk
      (continuous_conjSqueeze.comp continuous_snd))⟩

/-- The open solid torus of a framed circle is embedded. -/
theorem injective_framedTube (S : Manifold.FramedSphere.Embedding o 1 2) :
    Injective (framedTube S) := fun p q h => by
  have h1 := S.injective' h
  exact Prod.ext (Circle.homeomorphSphere.injective (congrArg Prod.fst h1))
    (injective_conjSqueeze (congrArg Prod.snd h1))

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The open solid torus of a tube of a knot. -/
def knotTube {K : Knot.Link (𝓡 3) M 1} (U : Knot.Tube K) : C(Circle × ℂ, M) :=
  ⟨fun p => U 0 (Complex.arg (p.1 : ℂ), p.2), U.isOpenEmbedding_apply_arg.continuous⟩

/-- The cover of the solid torus by the angle and the conjugated disc, scaled by three. -/
def tubeCover : C(EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2), Circle × ℂ) :=
  ⟨fun p => (Circle.exp (p.1 0), (3 : ℝ) • conj (planeIso p.2)), by
    have h : Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) =>
        conj (planeIso p.2) :=
      Complex.continuous_conj.comp (planeIso.continuous.comp continuous_snd)
    fun_prop⟩

/-- **The orientation of the solid torus of a framed circle** is, on the closed solid torus, that of
each positively oriented tube of a knot. -/
theorem isLocalCycleAt_push_framedTube (S : Manifold.FramedSphere.Embedding o 1 2)
    {K : Knot.Link (𝓡 3) M 1} {U : Knot.Tube K} (hU : U.PreservesOrientation o)
    {y : Circle × ℂ} (hy : y ∈ (univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)
    {c : singularChain (Circle × ℂ) 3}
    (hc : pullbackOrientation (knotTube U)
      (fun (c : singularChain M 3) x => Manifold.IsLocalCycleAt (-o) c x) c y) :
    Manifold.IsLocalCycleAt (-o) (singularChainPush 3 (framedTube S) c) (framedTube S y) := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨x, hx, rfl⟩ : ∃ x : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2),
      ‖x.2‖ ≤ 3⁻¹ ∧ tubeCover x = y := by
    refine ⟨(EuclideanSpace.single 0 (Complex.arg (y.1 : ℂ)),
      planeIso.symm (conj ((3 : ℝ)⁻¹ • y.2))), ?_, Prod.ext ?_ ?_⟩
    · rw [LinearIsometryEquiv.norm_map, Complex.norm_conj, norm_smul, norm_inv,
        Real.norm_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) (mem_closedBall_zero_iff.1 hy.2)
    · simp [tubeCover, Circle.exp_arg]
    · show (3 : ℝ) • conj (planeIso (planeIso.symm (conj ((3 : ℝ)⁻¹ • y.2)))) = y.2
      rw [LinearIsometryEquiv.apply_symm_apply, Complex.conj_conj, smul_inv_smul₀ (by norm_num)]
  obtain ⟨F, hF, hFS, hFo⟩ := S.exists_extension'
  have hang : MDifferentiableAt (𝓡 1) (𝓡 1) Manifold.anglePoint x.1 :=
    (Manifold.contMDiff_anglePoint x.1).mdifferentiableAt (by simp)
  have hid : MDifferentiableAt (𝓡 2) (𝓡 2) (id : EuclideanSpace ℝ (Fin 2) → _) x.2 :=
    mdifferentiableAt_id
  -- near the point the solid torus of the framed circle is its smooth extension
  have hev : F ∘ Prod.map Manifold.anglePoint id =ᶠ[𝓝 x] framedTube S ∘ tubeCover := by
    filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (show ‖x.2‖ < 2 / 3 by linarith)] with p hp
    have hp' : ‖(3 : ℝ) • conj (planeIso p.2)‖ ≤ 2 := by
      rw [norm_smul, Complex.norm_conj, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by simp)]
      linarith [show ‖p.2‖ < 2 / 3 from hp]
    refine (hFS (Manifold.anglePoint p.1, ⟨p.2, mem_closedBall_zero_iff.2
      (by linarith [show ‖p.2‖ < 2 / 3 from hp])⟩)).trans
        (congrArg S.toFun (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · refine planeIso.injective (((planeIso_eq_exp (t := p.1 0) rfl rfl).trans
        (Circle.coe_exp _).symm).trans ?_)
      exact (planeIso.apply_symm_apply _).symm
    · refine planeIso.injective (Eq.trans ?_ (planeIso.apply_symm_apply _).symm)
      show planeIso p.2 = conj (discSqueeze ((3 : ℝ) • conj (planeIso p.2)))
      rw [discSqueeze_of_norm_le hp', inv_smul_smul₀ (by norm_num), Complex.conj_conj]
  -- the tube of the knot in the same coordinates
  let scale : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hνe : knotTube U ∘ tubeCover = U 0 ∘ scale ∘ angleCoord :=
    funext fun p => U.apply_arg_exp 0 (p.1 0) _
  have hscd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) scale (angleCoord x) :=
    scale.differentiableAt.mdifferentiableAt
  have hcoord : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℂ) angleCoord x := by
    have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
    have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => conj (planeIso x) :=
      Complex.conjCLE.contDiff.comp planeIso.toContinuousLinearEquiv.contDiff
    exact ((h1.contMDiff.comp contMDiff_fst).prodMk_space
      (h2.contMDiff.comp contMDiff_snd)).mdifferentiableAt (n := ∞) (by simp)
  refine isLocalCycleAt_push_of_pullback
    (o := (Manifold.Orientation.euclidean 1).prod (Manifold.Orientation.euclidean 2))
    (I := (𝓡 1).prod (𝓡 2)) (ν := knotTube U)
    (by decide) (by simp) (by simp) (fun _ => BoundarylessManifold.isInteriorPoint)
    (fun _ => BoundarylessManifold.isInteriorPoint) (injective_framedTube S)
    U.isOpenEmbedding_apply_arg (W := {p | |p.1 0 - x.1 0| < Real.pi}) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hc
  · exact isOpen_lt (by fun_prop) continuous_const
  · simp [Real.pi_pos]
  · rintro p hp p' hp' h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    have h1 := abs_lt.1 (mem_ofPred.1 hp)
    have h2 := abs_lt.1 (mem_ofPred.1 hp')
    have hm0 : m = 0 := by
      have hm1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have hm2 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
      have := Int.cast_lt.1 (hm1.trans_eq Int.cast_one.symm)
      have := Int.cast_lt.1 ((by push_cast; rfl : (((-1 : ℤ) : ℝ)) = -1).trans_lt hm2)
      omega
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    refine Prod.ext (PiLp.ext fun i => by rwa [Subsingleton.elim i 0]) (planeIso.injective ?_)
    exact (starRingEnd ℂ).injective
      (smul_right_injective ℂ (by norm_num : (3 : ℝ) ≠ 0) (congrArg Prod.snd h))
  · exact ((hF.mdifferentiableAt (by simp)).comp x
      (hang.prodMap hid)).congr_of_eventuallyEq hev.symm
  · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev
    have h1 := hFo (Manifold.anglePoint x.1, ⟨x.2, mem_closedBall_zero_iff.2 (by linarith)⟩)
    exact Manifold.Orientation.PreservesAt.comp (f := Prod.map Manifold.anglePoint id) (x := x) h1
      (Manifold.Orientation.PreservesAt.prodMap (Manifold.preservesAt_anglePoint x.1)
        (Manifold.Orientation.preservesAt_id _ x.2) hang hid) (hF.mdifferentiableAt (by simp))
      (hang.prodMap hid)
  · rw [hνe]
    exact ((U.contMDiff_self 0).mdifferentiableAt (by simp)).comp x (hscd.comp x hcoord)
  · rw [hνe]
    refine Manifold.Orientation.PreservesAt.comp (hU 0 _).neg ?_
      ((U.contMDiff_self 0).mdifferentiableAt (by simp)) (hscd.comp x hcoord)
    refine Manifold.Orientation.PreservesAt.comp ?_ (preservesAt_neg_angleCoord x) hscd hcoord
    refine (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_).neg
    rw [scale.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
    simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
      Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, scale]

end FloerTheory.CobordismDegree

end
