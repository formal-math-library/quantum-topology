/-
The phases of the tangent planes of the link of a conormal torus and a fibre sphere.
-/
import Canon.KnotContact.LinkChord.Grading
import Canon.Lemmas.KnotContact.ChordGrading
import Canon.Lemmas.KnotContact.LinkGrading.LinkTangents
import Canon.Lemmas.KnotContact.LinkGrading.TurnedPlanes
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Phases on the link and along connecting paths

The squared phases of the tangent planes of the projected link have a standard lift to the real
numbers on each of its components, unique up to an integer.  A path that connects the components
compares the two lifts, and the integer by which they differ along it is its shift.

## Main definitions

* `KnotContact.fibrePhase`: the lift on the fibre sphere; that on the torus is `liftPhase`.
* `KnotContact.ConnectingPath.HasShift δ d`: the shift of the connecting path `δ` is `d`.

## Main results

* `KnotContact.ConnectingPath.exists_hasShift`, `KnotContact.ConnectingPath.exists_isGrading`: every
  connecting path has a shift, and gradings.
* `KnotContact.ConnectingPath.IsGrading.exists_int`: a grading for a connecting path is the standard
  lift on each component up to an integer.
-/

open EmbeddedKahler Set
open scoped RealInnerProductSpace Topology

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- The Lagrangian projection of a tangent vector in the contact hyperplane. -/
theorem complexVector_fderiv {x v : Phase} (hx : ‖x.2‖ = 1) (h1 : ⟪x.2, v.1⟫ = 0)
    (h2 : ⟪x.2, v.2⟫ = 0) : complexVector x.2 (fderiv ℝ lagrangianProjection x v) =
      realVector v.2 + Complex.I • realVector (v.1 - ⟪x.1, x.2⟫ • v.2) := by
  have d1 : HasFDerivAt (fun y : Phase => y.1) (.fst ℝ Space Space) x := hasFDerivAt_fst
  have d2 : HasFDerivAt (fun y : Phase => y.2) (.snd ℝ Space Space) x := hasFDerivAt_snd
  have d : HasFDerivAt lagrangianProjection _ x := d2.prodMk (d1.sub ((d1.inner ℝ d2).smul d2))
  have h3 : ⟪x.2, x.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [real_inner_comm] at h1 h2
  have e : v.1 - (⟪x.1, x.2⟫ • v.2 + (⟪x.1, v.2⟫ + ⟪v.1, x.2⟫) • x.2) -
      ⟪v.1 - (⟪x.1, x.2⟫ • v.2 + (⟪x.1, v.2⟫ + ⟪v.1, x.2⟫) • x.2), x.2⟫ • x.2 =
        v.1 - ⟪x.1, x.2⟫ • v.2 := by
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, h1, h2, h3]
    module
  rw [d.fderiv]
  ext j
  apply Complex.ext
  · simp [complexVector, realVector]
  · simpa [complexVector, realVector] using congrArg (fun w : Space => w j) e

/-- The tangent plane of the Lagrangian projection of the fibre sphere. -/
theorem projectedSpan_unitFibre {x : Phase} (hx : x ∈ unitFibre p) {T : Space} (hT : ‖T‖ = 1)
    (hxT : ⟪x.2, T⟫ = 0) : projectedSpan x (tangentConeAt ℝ (unitFibre p) x) =
      turnedPlane x.2 T (-Real.arctan ⟪x.1, x.2⟫) (-Real.arctan ⟪x.1, x.2⟫) := by
  obtain ⟨q, u⟩ := x
  obtain ⟨rfl, hu⟩ : q = p ∧ ‖u‖ = 1 := hx
  set z : ℝ := ⟪q, u⟫
  have hr : √(1 + z ^ 2) ≠ 0 := by positivity
  have key {v : Phase} : v ∈ tangentConeAt ℝ (unitFibre q) (q, u) ↔
      v.1 = 0 ∧ ⟪u, v.2⟫ = 0 := Checks.LagrangianProjection.mem_tangentConeAt_unitFibre hu
  have hv {w : Space} (hw : ⟪u, w⟫ = 0) : complexVector u (fderiv ℝ lagrangianProjection (q, u)
      ((0, w) : Phase)) = (1 - z * Complex.I : ℂ) • realVector w := by
    rw [complexVector_fderiv (x := (q, u)) (v := (0, w)) hu (inner_zero_right _) hw]
    ext j
    simp [realVector, z]
    ring
  have hc : cross T u = -cross u T := by
    ext i
    fin_cases i <;> simp [cross, crossProduct, mul_comm]
  have hTu : ⟪u, cross T u⟫ = 0 := (inner_self_cross T u).2
  rw [← turnedPlane_eq_of_eq_smul hr hr (one_sub_mul_I z) (one_sub_mul_I z), projectedSpan]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨a, w⟩, h, rfl⟩
    obtain ⟨rfl, hw⟩ : a = 0 ∧ ⟪u, w⟫ = 0 := key.1 h
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, w = a • T + b • cross u T :=
      ⟨_, _, eq_smul_add_smul_of_inner_eq_zero ⟨hu, hT, (real_inner_comm _ _).trans hxT⟩
        ((real_inner_comm _ _).trans hw)⟩
    refine SetLike.mem_coe.2 ((Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨![a, -b], ?_⟩)
    refine Eq.trans ?_ (hv hw).symm
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc]
    ext j
    simp [realVector]
    ring
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨_, key.2 ⟨rfl, hxT⟩, hv hxT⟩
    · exact Submodule.subset_span ⟨_, key.2 ⟨rfl, hTu⟩, hv hTu⟩

/-- For a point off the knot the tangent plane of the link at a point of the torus is that of the
torus. -/
theorem linkPlane_eq_liftPlane (hp : ∀ s, K 0 s ≠ p) {x : Phase} (hx : x ∈ unitConormal K) :
    linkPlane K p x = liftPlane K x := by
  rw [linkPlane, tangentConeAt_link_torus hp hx, ← projectedPlane_eq hx]
  rfl

/-- For a point off the knot the tangent plane of the link at a point of the fibre sphere is that of
the sphere. -/
theorem linkPlane_eq_turnedPlane (hp : ∀ s, K 0 s ≠ p) {x : Phase} (hx : x ∈ unitFibre p)
    {T : Space} (hT : ‖T‖ = 1) (hxT : ⟪x.2, T⟫ = 0) : linkPlane K p x =
      turnedPlane x.2 T (-Real.arctan ⟪x.1, x.2⟫) (-Real.arctan ⟪x.1, x.2⟫) := by
  rw [linkPlane, tangentConeAt_link_fibre hp hx, projectedSpan_unitFibre hx hT hxT]

/-- A continuous lift of the squared phases of the tangent planes of the fibre sphere. -/
def fibrePhase (x : Phase) : ℝ :=
  -2 * Real.arctan ⟪x.1, x.2⟫ / Real.pi

/-- There is a unit vector orthogonal to a given one. -/
theorem exists_unit_tangent (u : Space) : ∃ T : Space, ‖T‖ = 1 ∧ ⟪u, T⟫ = 0 := by
  have h : (Submodule.span ℝ {u})ᗮ ≠ ⊥ := fun h => by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
    have h2 := finrank_span_le_card (R := ℝ) ({u} : Set Space)
    rw [h, finrank_bot, finrank_euclideanSpace, Fintype.card_fin] at h1
    simp at h2
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  · rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv, mul_zero]

theorem hasSquaredPhase_linkPlane_fibre (hp : ∀ s, K 0 s ≠ p) {x : Phase} (hx : x ∈ unitFibre p) :
    HasSquaredPhase (sphereVolume x.2) (linkPlane K p x)
      (Circle.exp (2 * Real.pi * fibrePhase x)) := by
  obtain ⟨T, hT, hxT⟩ := exists_unit_tangent x.2
  rw [linkPlane_eq_turnedPlane hp hx hT hxT, fibrePhase]
  convert hasSquaredPhase_turnedPlane hx.2 hT hxT _ _ using 5
  ring

theorem hasSquaredPhase_linkPlane_torus (hp : ∀ s, K 0 s ≠ p) {x : Phase}
    (hx : x ∈ unitConormal K) : HasSquaredPhase (sphereVolume x.2) (linkPlane K p x)
      (Circle.exp (2 * Real.pi * liftPhase K x)) := by
  rw [linkPlane_eq_liftPlane hp hx]
  exact hasSquaredPhase_liftPlane hx

theorem continuous_fibrePhase : Continuous fibrePhase := by
  unfold fibrePhase
  fun_prop

theorem isPreconnected_unitFibre (p : Space) : IsPreconnected (unitFibre p) := by
  have h : unitFibre p = (fun v => ((p, v) : Phase)) '' Metric.sphere 0 1 := by
    ext ⟨q, v⟩
    simp [unitFibre, and_comm, eq_comm]
  rw [h]
  refine (isPreconnected_sphere ?_ 0 1).image _ (by fun_prop)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
  norm_num

namespace ConnectingPath

variable (δ : ConnectingPath K p)

/-- The numbers `φ t` lift the squared phases of the planes along the connecting path. -/
def IsLift (φ : C(unitInterval, ℝ)) : Prop :=
  ∀ t, HasSquaredPhase (sphereVolume (δ.point t).2)
    (projectedSpan (δ.point t) (range (δ.frame t))) (Circle.exp (2 * Real.pi * φ t))

/-- The number by which the connecting path raises the degrees of the chords to the torus. -/
def HasShift (d : ℤ) : Prop :=
  ∃ φ : C(unitInterval, ℝ), δ.IsLift φ ∧
    φ 1 - fibrePhase (δ.point 1) = φ 0 - liftPhase K (δ.point 0) + d

variable {δ}

theorem IsLift.sub_eq {φ φ' : C(unitInterval, ℝ)} (h : δ.IsLift φ) (h' : δ.IsLift φ') :
    φ 0 - φ' 0 = φ 1 - φ' 1 := by
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq isPreconnected_univ φ.continuous.continuousOn
    φ'.continuous.continuousOn fun t _ =>
      FurtherTheory.SymplecticKhovanov.phase_unique (h t) (h' t)
  rw [hm 0 trivial, hm 1 trivial]
  ring

end ConnectingPath

/-- The projected vectors of a Legendrian frame. -/
def projectedFrame (x : Phase) (v : Fin 2 → Phase) (i : Fin 2) : EuclideanSpace ℂ (Fin 3) :=
  realVector (v i).2 + Complex.I • realVector ((v i).1 - ⟪x.1, x.2⟫ • (v i).2)

theorem projectedSpan_eq_span {x : Phase} {v : Fin 2 → Phase} (h : IsLegendrianFrame x v) :
    projectedSpan x (range v) = Submodule.span ℝ (range (projectedFrame x v)) := by
  rw [projectedSpan, ← range_comp]
  congr 2
  funext i
  exact complexVector_fderiv h.norm_eq (h.contact i) (h.tangent i)

/-- The area form does not vanish on a Legendrian plane. -/
theorem IsLegendrianFrame.volume_ne_zero {x : Phase} {v : Fin 2 → Phase}
    (h : IsLegendrianFrame x v) : LinearIndependent ℝ (projectedFrame x v) ∧
      sphereVolume x.2 (projectedFrame x v) ≠ 0 := by
  have hl : LinearIndependent ℝ (projectedFrame x v) := by
    have h1 := h.linearIndependent
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro c hc
    refine h1 c ?_
    simp only [projectedFrame, Fin.sum_univ_two] at hc ⊢
    have h2 : realVector (c 0 • (v 0).2 + c 1 • (v 1).2) + Complex.I • realVector
        (c 0 • ((v 0).1 - ⟪x.1, x.2⟫ • (v 0).2) + c 1 • ((v 1).1 - ⟪x.1, x.2⟫ • (v 1).2)) =
          realVector 0 + Complex.I • realVector 0 := by
      refine Eq.trans ?_ (hc.trans ?_)
      · ext j
        simp [realVector]
        ring
      · ext j
        simp [realVector]
    obtain ⟨h3, h4⟩ := realVector_add_I_smul_inj.1 h2
    refine Prod.ext ?_ h3
    have h5 : c 0 • (v 0).1 + c 1 • (v 1).1 = ⟪x.1, x.2⟫ • (c 0 • (v 0).2 + c 1 • (v 1).2) := by
      linear_combination (norm := module) h4
    rw [h3, smul_zero] at h5
    exact h5
  refine ⟨hl, ?_⟩
  have hx := h.norm_eq
  have hT (i : Fin 2) : ⟪x.2, (v i).1 - ⟪x.1, x.2⟫ • (v i).2⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, h.contact, h.tangent, mul_zero, sub_zero]
  have : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hΛ : Submodule.span ℝ (range (projectedFrame x v)) ≤
      (Submodule.span ℂ {realVector x.2})ᗮ.restrictScalars ℝ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
    rw [projectedFrame, inner_add_right, inner_smul_right, inner_realVector, inner_realVector,
      h.tangent, hT]
    simp
  have hω : ∀ a ∈ Submodule.span ℝ (range (projectedFrame x v)),
      ∀ b ∈ Submodule.span ℝ (range (projectedFrame x v)), (inner ℂ a b).im = 0 := by
    have h1 (i j : Fin 2) : ⟪(v i).2, (v j).1⟫ = ⟪(v i).1, (v j).2⟫ := by
      have h2 := h.isotropic
      fin_cases i <;> fin_cases j
      exacts [real_inner_comm _ _, (real_inner_comm _ _).trans h2.symm,
        (real_inner_comm _ _).trans h2, real_inner_comm _ _]
    have h2 (i j : Fin 2) : (inner ℂ (projectedFrame x v i) (projectedFrame x v j)).im = 0 := by
      simp only [projectedFrame, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, inner_realVector]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h1]
      simp
    have hr (r : ℝ) (ζ : EuclideanSpace ℂ (Fin 3)) : r • ζ = (r : ℂ) • ζ := rfl
    intro a ha b hb
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ha
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hb
    simp only [Fin.sum_univ_two, hr, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right]
    simp [h2, -inner_self_eq_norm_sq_to_K]
  obtain ⟨e, he, hes, heΛ⟩ :=
    FurtherTheory.SymplecticKhovanov.exists_orthonormal_basis_of_isotropic
      (Submodule.finrank_orthogonal_span_singleton (n := 2) (realVector_ne_zero hx)) hΛ
      ((finrank_span_eq_card hl).trans (Fintype.card_fin 2)) hω
  have hc : Orthonormal ℂ (Fin.cons (realVector x.2) e : Fin 3 → EuclideanSpace ℂ (Fin 3)) := by
    have h1 (i : Fin 2) : inner ℂ (realVector x.2) (e i) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1
        (hes ▸ Submodule.subset_span ⟨i, rfl⟩)
    have h2 : inner ℂ (realVector x.2) (realVector x.2) = (1 : ℂ) := by
      rw [inner_realVector, real_inner_self_eq_norm_sq, hx]
      simp
    rw [orthonormal_iff_ite] at he ⊢
    intro i j
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · simpa using h2
    · simpa [Fin.succ_ne_zero, eq_comm] using h1 j
    · simpa [Fin.succ_ne_zero, eq_comm] using inner_eq_zero_symm.1 (h1 i)
    · simpa using he i j
  have hη : sphereVolume x.2 e ≠ 0 := by
    have h1 := (Module.Basis.is_basis_iff_det
      (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis).1 ⟨hc.linearIndependent,
        hc.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)⟩
    exact h1.ne_zero
  obtain ⟨z, hz, -⟩ := FurtherTheory.SymplecticKhovanov.exists_phase
    (he.linearIndependent.restrict_scalars' ℝ) hη
  exact (FurtherTheory.SymplecticKhovanov.phase_eq_of_basis hz hl heΛ.symm).1

/-- The area form of the sphere in coordinates. -/
theorem sphereVolume_apply (u : Space) (ζ : Fin 2 → EuclideanSpace ℂ (Fin 3)) :
    sphereVolume u ζ = u 0 * (ζ 0 1 * ζ 1 2 - ζ 0 2 * ζ 1 1) -
      u 1 * (ζ 0 0 * ζ 1 2 - ζ 0 2 * ζ 1 0) + u 2 * (ζ 0 0 * ζ 1 1 - ζ 0 1 * ζ 1 0) := by
  rw [sphereVolume, AlternatingMap.curryLeft_apply_apply, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply]
  ring

namespace ConnectingPath

variable (δ : ConnectingPath K p)

theorem continuous_volume : Continuous fun t =>
    sphereVolume (δ.point t).2 (projectedFrame (δ.point t) (δ.frame t)) := by
  have h1 := δ.point.continuous
  have h2 (i : Fin 2) : Continuous fun t => δ.frame t i :=
    (continuous_apply i).comp δ.frame.continuous
  simp only [sphereVolume_apply, projectedFrame, realVector]
  fun_prop

/-- The planes along a connecting path have phases with a continuous lift. -/
theorem exists_isLift : ∃ φ, δ.IsLift φ := by
  obtain ⟨f, hf⟩ := FurtherTheory.SymplecticKhovanov.exists_continuousMap_phase
    (Λ := fun t => projectedSpan (δ.point t) (range (δ.frame t)))
    (η := fun t => sphereVolume (δ.point t).2) fun t =>
      ⟨fun t => projectedFrame (δ.point t) (δ.frame t), δ.continuous_volume.continuousAt,
        .of_forall fun t => ⟨(δ.isLegendrianFrame t).volume_ne_zero.2,
          (δ.isLegendrianFrame t).volume_ne_zero.1,
          (projectedSpan_eq_span (δ.isLegendrianFrame t)).symm⟩⟩
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨φ, hφ⟩ := FurtherTheory.SymplecticKhovanov.exists_lift f
  exact ⟨φ, fun t => hφ t ▸ hf t⟩

variable {δ}

/-- At the ends of the path a lift is the standard lift of the link up to an integer. -/
theorem IsLift.exists_int (hp : ∀ s, K 0 s ≠ p) {φ : C(unitInterval, ℝ)} (h : δ.IsLift φ) :
    (∃ m : ℤ, φ 0 = liftPhase K (δ.point 0) + m) ∧
      ∃ n : ℤ, φ 1 = fibrePhase (δ.point 1) + n := by
  have key {t : unitInterval} {a : ℝ} (ht : ∀ i, δ.frame t i ∈
      tangentConeAt ℝ (unitConormal K ∪ unitFibre p) (δ.point t))
      (ha : HasSquaredPhase (sphereVolume (δ.point t).2) (linkPlane K p (δ.point t))
        (Circle.exp (2 * Real.pi * a))) : ∃ m : ℤ, φ t = a + m := by
    have h1 : projectedSpan (δ.point t) (range (δ.frame t)) = linkPlane K p (δ.point t) := by
      obtain ⟨b, -⟩ := id ha
      have := b.finiteDimensional_of_finite
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_mono (image_mono (range_subset_iff.2 ht))) ?_
      rw [Module.finrank_eq_card_basis b, projectedSpan_eq_span (δ.isLegendrianFrame t),
        finrank_span_eq_card (δ.isLegendrianFrame t).volume_ne_zero.1]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (FurtherTheory.SymplecticKhovanov.phase_unique (h1 ▸ h t) ha)
    refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    linear_combination hm
  exact ⟨key (fun i => tangentConeAt_mono subset_union_left (δ.source_tangent i))
      (hasSquaredPhase_linkPlane_torus hp δ.source_mem),
    key (fun i => tangentConeAt_mono subset_union_right (δ.target_tangent i))
      (hasSquaredPhase_linkPlane_fibre hp δ.target_mem)⟩

variable (δ) in
/-- Every connecting path has a shift. -/
theorem exists_hasShift (hp : ∀ s, K 0 s ≠ p) : ∃ d, δ.HasShift d := by
  obtain ⟨φ, hφ⟩ := δ.exists_isLift
  obtain ⟨⟨m, hm⟩, n, hn⟩ := hφ.exists_int hp
  exact ⟨n - m, φ, hφ, by rw [hm, hn]; push_cast; ring⟩

variable {d : ℤ}

/-- A grading for the connecting path is the standard lift on each component up to an integer. -/
theorem IsGrading.exists_int (hp : ∀ s, K 0 s ≠ p) (hd : δ.HasShift d) {θ : Phase → ℝ}
    (h : δ.IsGrading θ) : ∃ m : ℤ, (∀ x ∈ unitConormal K, θ x = liftPhase K x + m) ∧
      ∀ x ∈ unitFibre p, θ x = fibrePhase x + (m + d : ℤ) := by
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq (isPathConnected_unitConormal K).isConnected.isPreconnected
    (h.continuousOn.mono subset_union_left) continuousOn_liftPhase fun x hx =>
      FurtherTheory.SymplecticKhovanov.phase_unique (h.hasSquaredPhase x (.inl hx))
        (hasSquaredPhase_linkPlane_torus hp hx)
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq (isPreconnected_unitFibre p)
    (h.continuousOn.mono subset_union_right) continuous_fibrePhase.continuousOn fun x hx =>
      FurtherTheory.SymplecticKhovanov.phase_unique (h.hasSquaredPhase x (.inr hx))
        (hasSquaredPhase_linkPlane_fibre hp hx)
  obtain ⟨φ, h0, h1, hφ⟩ := h.exists_path
  obtain ⟨φ', hφ', h2⟩ := hd
  have h3 := IsLift.sub_eq hφ hφ'
  rw [h0, h1, hm _ δ.source_mem, hn _ δ.target_mem] at h3
  obtain rfl : n = m + d := by
    have : (n : ℝ) = m + d := by linarith
    exact_mod_cast this
  exact ⟨m, hm, hn⟩

/-- Gradings for a connecting path exist. -/
theorem exists_isGrading (hp : ∀ s, K 0 s ≠ p) (δ : ConnectingPath K p) :
    ∃ θ, δ.IsGrading θ := by
  classical
  obtain ⟨φ, hφ⟩ := δ.exists_isLift
  obtain ⟨⟨m, hm⟩, n, hn⟩ := hφ.exists_int hp
  let θ (x : Phase) : ℝ := if x.1 = p then fibrePhase x + n else liftPhase K x + m
  have h1 {x : Phase} (hx : x ∈ unitConormal K) : x.1 ≠ p := fun h => by
    obtain ⟨s, hs, -⟩ := hx
    exact hp s (hs.trans h)
  have h2 {x : Phase} (hx : x ∈ unitConormal K) : θ x = liftPhase K x + m := if_neg (h1 hx)
  have h3 {x : Phase} (hx : x ∈ unitFibre p) : θ x = fibrePhase x + n := if_pos hx.1
  have h4 {a : ℝ} {l : ℤ} : Circle.exp (2 * Real.pi * (a + l)) = Circle.exp (2 * Real.pi * a) :=
    Circle.exp_eq_exp.2 ⟨l, by ring⟩
  have hc : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous
    Real.two_pi_pos.ne' (K.contDiff 0).continuous).isClosed
  refine ⟨θ, ?_, ?_, φ, hm.trans (h2 δ.source_mem).symm, hn.trans (h3 δ.target_mem).symm, hφ⟩
  · rintro x (hx | hx)
    · have h5 : unitConormal K ∈ 𝓝[unitConormal K ∪ unitFibre p] x := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_compl_singleton.preimage continuous_fst).mem_nhds (h1 hx))] with y hy hy'
        exact hy.resolve_right fun h => hy' h.1
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ h5
      exact ((continuousOn_liftPhase x hx).add_const _).congr (fun y hy => h2 hy) (h2 hx)
    · have h5 : unitFibre p ∈ 𝓝[unitConormal K ∪ unitFibre p] x := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((hc.isOpen_compl.preimage continuous_fst).mem_nhds
            (fun ⟨s, hs⟩ => hp s (hs.trans hx.1)))] with y hy hy'
        exact hy.resolve_left fun ⟨s, hs, _⟩ => hy' ⟨s, hs⟩
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ h5
      exact (continuous_fibrePhase.continuousWithinAt.add_const _).congr (fun y hy => h3 hy) (h3 hx)
  · rintro x (hx | hx)
    · rw [h2 hx, h4]
      exact hasSquaredPhase_linkPlane_torus hp hx
    · rw [h3 hx, h4]
      exact hasSquaredPhase_linkPlane_fibre hp hx

end ConnectingPath

end KnotContact

end
