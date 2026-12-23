/-
The numbers of the product of a sphere and a torus near the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PlaneSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneCharts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PointNumber
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SphereBivector

/-!
# The numbers near the wall

Let the area of a torus be a little smaller than that of a sphere.  Over the product of the sphere
and the torus the anti-self-dual connections are a bundle of spheres over a torus, for the bundle
which is the sum of a trivial and of a non-trivial line bundle on both factors.  So the number of a
point is `-2`, and the number of two copies of the sphere is `2`.

## Main result

* `FurtherProofs.InstantonKnot.exists_hasNumbers_wallLine`: the numbers.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {r ε : ℝ}
  {a : ℂ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}

/-- **The anti-self-dual connections** over the product of the round sphere and a torus are compact
up to gauge equivalence. -/
private theorem isProperAt_wallLine (r : ℝ) :
    ((0 : Perturbation (wallLine r).toQuaternionBundle).family Unit).IsProperAt () := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  refine Family.isProperAt_of_charge_lt (fun _ => Perturbation.family_term _ _)
    (isOddTorus_wallLine (x := Classical.arbitrary _)).source_ne_univ ?_ ()
  rw [integral_chargeDensity_wallLine (wallLine r).toQuaternionBundle.isConnection_zero]
  linarith [sq_pos_of_pos pi_pos]

namespace IsPlaneFamily

variable (h : IsPlaneFamily r ε a)

/-- **Almost all solutions** belong to the family over one period. -/
private theorem volume_compl_eq_zero (hr : 0 < r) (hpos : ∀ {a} (h : IsPlaneFamily r ε a) (s t : ℝ),
    IsOrbitChart (wallLine r).toQuaternionBundle.boundedGaugeGroup edist (Problem.coordinates 4)
      {p | p 0 ∈ Ioo s (s + 2) ∧ p 1 ∈ Ioo t (t + 2)} h.solution)
    (o : ((0 : Perturbation (wallLine r).toQuaternionBundle).family Unit).Signs univ) :
    (0 : Perturbation (wallLine r).toQuaternionBundle).problem.volume univ 4
      ((fun p => (OrbitSpace.mk (h.solution p) :
        OrbitSpace (wallLine r).toQuaternionBundle.boundedGaugeGroup _)) ''
          {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2})ᶜ = 0 := by
  let γ (i : Bool × ℤ × ℤ) := bif i.1 then h.comp_swap.solution else h.solution
  let V (i : Bool × ℤ × ℤ) : Set (EuclideanSpace ℝ (Fin 4)) :=
    {p | p 0 ∈ Ioo (i.2.1 : ℝ) (i.2.1 + 2) ∧ p 1 ∈ Ioo (i.2.2 : ℝ) (i.2.2 + 2)}
  refine Family.volume_eq_zero_of_subset (QuaternionBundle.exists_isPositiveFamily_of_isRegularPoint
    (fun _ => exists_hasGap_and_isRegularPoint hr) o) (fun z => (exists_hasGap_and_isRegularPoint hr
      (Perturbation.isSolution_of_problem z.isSolution)).1) (V := V)
    (A := fun i => V i ∩ {p | p 0 = 0 ∨ p 1 = 0 ∨ planePart p = 0}) (γ := γ) (fun i => ?_)
    (fun i => inter_subset_left) (fun i => ?_) fun q hq => ?_
  · rcases i with ⟨_ | _, m, n⟩
    · exact hpos h m n
    · exact hpos h.comp_swap m n
  · have h1 (i : Fin 4) : volume {p : EuclideanSpace ℝ (Fin 4) | p i = 0} = 0 :=
      Measure.addHaar_submodule volume
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).ker fun h => by
          simpa using h.ge (mem_univ (EuclideanSpace.single i (1 : ℝ)))
    refine measure_mono_null (t := {p | p 0 = 0} ∪ ({p | p 1 = 0} ∪ {p | p 2 = 0})) ?_
      (measure_union_null (h1 0) (measure_union_null (h1 1) (h1 2)))
    rintro p ⟨-, hp | hp | hp⟩
    exacts [.inl hp, .inr (.inl hp), .inr (.inr (congrArg Complex.re hp))]
  · obtain ⟨z, rfl⟩ := q.exists_mk_eq
    obtain ⟨p, hp0, hp1, h1⟩ := h.exists_isGaugeEquivalent_planeTranslate
      (Perturbation.isSolution_of_problem z.isSolution) 0 0
    have h2 (b : Bool) : p ∈ V (b, ⌈p 0⌉ - 1, ⌈p 1⌉ - 1) := by
      have h3 := Int.ceil_lt_add_one (p 0)
      have h4 := Int.ceil_lt_add_one (p 1)
      have h5 := Int.le_ceil (p 0)
      have h6 := Int.le_ceil (p 1)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> linarith
    rw [zero_add] at hp0 hp1
    rcases h1 with h1 | ⟨h0, h1⟩
    · have h3 : OrbitSpace.mk z = OrbitSpace.mk (h.solution p) :=
        OrbitSpace.mk_eq_iff.2 (Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, h1⟩)
      refine mem_iUnion.2 ⟨(false, ⌈p 0⌉ - 1, ⌈p 1⌉ - 1), p, ⟨h2 _, ?_⟩, h3.symm⟩
      by_contra h4
      exact hq ⟨p, ⟨⟨hp0.1.lt_of_ne' fun h => h4 (.inl h), hp0.2⟩,
        hp1.1.lt_of_ne' fun h => h4 (.inr (.inl h)), hp1.2⟩, h3.symm⟩
    · have h3 : OrbitSpace.mk z = OrbitSpace.mk (h.comp_swap.solution p) :=
        OrbitSpace.mk_eq_iff.2 (Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, h1⟩)
      exact mem_iUnion.2 ⟨(true, ⌈p 0⌉ - 1, ⌈p 1⌉ - 1), p, ⟨h2 _, .inr (.inr h0)⟩, h3.symm⟩

end IsPlaneFamily

/-- The gauge transformations of the periods. -/
private def phases (k : Fin 2) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) : ℂ :=
  ![((AddCircle.toCircle (T := (1 : ℝ)) (x.2 1))⁻¹ : Circle),
    AddCircle.toCircle (T := (1 : ℝ)) (x.2 0)] k

private theorem isSmooth_phases (k : Fin 2) :
    (wallLine r).toQuaternionBundle.IsSmooth fun x => (phases k x : ℍ[ℝ]) := by
  fin_cases k
  · have h := (wallTranslate_add_single_zero r 0 0).1.1
    simpa [phases] using h
  · exact (wallTranslate_add_single_one r 0 0).1.1

private theorem norm_phases (k : Fin 2)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) : ‖phases k x‖ = 1 := by
  fin_cases k <;> exact Circle.norm_coe _

private theorem sum_deriv_phases (r c : ℝ) (k : Fin 2)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) (j : Fin 4) :
    ∑ i, surfaceBivector c i j •
      (wallLine r).toQuaternionBundle.deriv i (fun x => (phases k x : ℍ[ℝ])) x = 0 := by
  have h (i : Fin 2) : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun q : FlatTorus 2 =>
      (AddCircle.toCircle (T := (1 : ℝ)) (q i) : ℂ) := by
    have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => 2 * π * y i :=
      contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have h2 : (fun q : FlatTorus 2 => (AddCircle.toCircle (T := (1 : ℝ)) (q i) : ℂ)) ∘
        FlatTorus.proj = fun y => Complex.exp ((2 * π * y i : ℝ) * Complex.I) :=
      funext fun y => (congrArg _ (toCircle_proj i y)).trans (Circle.coe_exp _)
    refine FlatTorus.contMDiff_of_comp_proj ?_
    rw [h2]
    exact ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const).cexp.contMDiff
  fin_cases k
  · refine sum_surfaceBivector_deriv r c (w := fun q =>
      ((AddCircle.toCircle (T := (1 : ℝ)) (q 1))⁻¹ : Circle)) ?_ x j
    simp only [Circle.coe_inv_eq_conj]
    exact Complex.conjCLE.contDiff.contMDiff.comp (h 1)
  · exact sum_surfaceBivector_deriv r c (h 0) x j

namespace IsPlaneFamily

variable (h : IsPlaneFamily r ε a) (hr : 0 < r)
include h hr

/-- The connections of the family are irreducible. -/
private theorem planeTranslate_mem_irreducibles (p : EuclideanSpace ℝ (Fin 4)) :
    planeTranslate r a p ∈ (wallLine r).toQuaternionBundle.irreducibles :=
  (exists_hasGap_and_isRegularPoint hr (h.isSolution_planeTranslate p)).2.mem_irreducibles
    (h.isSolution_planeTranslate p).isConnection

/-- **The integral of the four-form of a point** over the solutions. -/
private theorem setIntegral_fourForm
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    ∫ p in {p : EuclideanSpace ℝ (Fin 4) | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2},
      ((wallLine r).toQuaternionBundle.horizontalConnection x).fourForm.pullback
        (planeTranslate r a) p (fun i => EuclideanSpace.single i 1) = 4 * π ^ 2 :=
  (LineBundle.setIntegral_fourForm ((wallLine r).toQuaternionBundle.horizontalConnection x)
    (B := planeTranslate r a) (B' := planeTranslate r fun v => a v.swap) (v := phases)
    h.isSmoothFamily_planeTranslate (fun p => (h.isSolution_planeTranslate p).isConnection)
    (h.planeTranslate_mem_irreducibles hr) h.comp_swap.isSmoothFamily_planeTranslate
    (fun p => (h.comp_swap.isSolution_planeTranslate p).isConnection)
    (h.comp_swap.planeTranslate_mem_irreducibles hr) isSmooth_phases norm_phases
    (planeTranslate_add_single_zero r a) (planeTranslate_add_single_one r a)
    fun _ => h.exists_planeTranslate_eq).2

/-- **The integral of the square of the two-form of a surface** over the solutions. -/
private theorem setIntegral_wedge_surfaceForm {c : ℝ} (hc : c ≠ 0) :
    ∫ p in {p : EuclideanSpace ℝ (Fin 4) | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2},
      (((wallLine r).toQuaternionBundle.surfaceForm fun _ => surfaceBivector c).wedge
        ((wallLine r).toQuaternionBundle.surfaceForm fun _ => surfaceBivector c)).pullback
          (planeTranslate r a) p (fun i => EuclideanSpace.single i 1) =
            8 * (π * (2 * c * (π / exp r) ^ 2)) ^ 2 := by
  have h1 := surfaceDegree_wallLine r c
  rw [← h1]
  exact (LineBundle.setIntegral_wedge_surfaceForm ((hasPlaneFactor_wallMetric r).isClosedBivector c)
    (h1.trans_ne (by positivity)) h.isSmoothFamily_planeTranslate
    (h.planeTranslate_mem_irreducibles hr) h.comp_swap.isSmoothFamily_planeTranslate
    (h.comp_swap.planeTranslate_mem_irreducibles hr) isSmooth_phases norm_phases
    (sum_deriv_phases r c) (planeTranslate_add_single_zero r a) (planeTranslate_add_single_one r a)
    fun _ => h.exists_planeTranslate_eq).2

/-- **The numbers near the wall** from the family of the solutions. -/
private theorem hasNumbers {K : ℝ≥0} (hK : IsWallBound r K) (hr1 : r ≤ 1) (hε0 : 0 < ε)
    (hε : 100000 * (K + 2) ^ 2 * (3 * ε) ≤ 1) : (wallLine r).toQuaternionBundle.HasNumbers
      (fun _ => surfaceBivector (exp r ^ 2 / π)) (-2) 2 := by
  obtain ⟨o, ho⟩ := (hasPlaneFactor_wallMetric r).exists_isInvariant
    (0 : Perturbation (wallLine r).toQuaternionBundle) univ
  obtain ⟨σ, hσ⟩ := h.exists_isPositiveFamily hK hr hr1 hε0 hε o 0 0
  rw [zero_add] at hσ
  have ho' : (σ • o).IsInvariant := fun g z z' hz hz' _ _ _ hL hi =>
    congrArg ((σ : ℤ) * ·) (ho g z z' hz hz' hL hi)
  have h0 := h.volume_compl_eq_zero hr (fun h s t =>
    (h.exists_isPositiveFamily hK hr hr1 hε0 hε o s t).choose_spec.isOrbitChart) (σ • o)
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) := inferInstance
  have h1 := QuaternionBundle.hasNumbers_of_isPositiveFamily
    (fun _ => exists_hasGap_and_isRegularPoint hr) (isProperAt_wallLine r) ho' hσ h0
      ((hasPlaneFactor_wallMetric r).isClosedBivector (exp r ^ 2 / π)) x
  have h2 : ⇑(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis =
      fun i => EuclideanSpace.single i (1 : ℝ) := funext fun i => by simp
  have h3 : (fun p => (h.solution p).field) = planeTranslate r a := rfl
  rw [h2, h3, h.setIntegral_fourForm hr x, h.setIntegral_wedge_surfaceForm hr (by positivity)] at h1
  convert h1 using 1
  · field_simp
    norm_num
  · field_simp
    norm_num

end IsPlaneFamily

/-- **The numbers near the wall**: if the area of the torus is a little smaller than that of the
sphere, then the number of a point is `-2`, and that of two copies of the sphere is `2`. -/
theorem exists_hasNumbers_wallLine : ∃ δ > 0, ∀ r ∈ Ioo 0 δ,
    (wallLine r).toQuaternionBundle.HasNumbers (fun _ => surfaceBivector (exp r ^ 2 / π))
      (-2) 2 := by
  obtain ⟨K, hK⟩ := exists_isWallBound
  have hK0 : (0 : ℝ) < 100000 * (K + 2) ^ 2 * 3 := by positivity
  obtain ⟨δ, hδ, h⟩ := exists_isPlaneFamily K (inv_pos.2 hK0)
  refine ⟨min δ 1, lt_min hδ one_pos, fun r hr => ?_⟩
  have hr1 : r ≤ 1 := (hr.2.trans_le (min_le_right _ _)).le
  have hrK := hK r ⟨hr.1.le, hr1⟩
  obtain ⟨a, ha⟩ := h r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ hrK
  refine ha.hasNumbers hr.1 hrK hr1 (inv_pos.2 hK0) ?_
  rw [← mul_assoc, mul_inv_cancel₀ hK0.ne']

end FurtherProofs.InstantonKnot
