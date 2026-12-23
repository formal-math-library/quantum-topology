/-
Representations of a surface group in the circle by their angles.
-/
import Canon.Lemmas.Goldman.Symplectic.InvariantForm
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherTheorems.PickrellXia.Coordinates

/-!
# Representations of a surface group in the circle

A representation in the circle has arbitrary values at the generators, so it is given by their
angles.  These are coordinates on countably many boxes, and every representation is nonsingular.

## Main definitions

* `FurtherTheorems.PickrellXia.character θ`: the representation with the angles `θ`.
* `FurtherTheorems.PickrellXia.angleParam a`: the representations with angles near `a`.

## Main results

* `FurtherTheorems.PickrellXia.isLocalParametrization_angleParam`: angles are coordinates.
* `FurtherTheorems.PickrellXia.isSmoothPoint_circle`: every representation is nonsingular.
* `FurtherTheorems.PickrellXia.volume_angles_eq_zero`: sets of angles are null if they are so in boxes.
-/

open Set TopologicalSpace MeasureTheory Goldman
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace FurtherTheorems.PickrellXia

variable {g : ℕ}

/-- The representation of the surface group in the circle with the angles `θ` at the generators. -/
def character (θ : Fin g ⊕ Fin g → ℝ) : SurfaceGroup g →* Circle :=
  PresentedGroup.toGroup (f := fun i => Circle.exp (θ i)) fun r hr => by
    rw [mem_singleton_iff.1 hr, SurfaceGroup.relator, map_list_prod]
    refine List.prod_eq_one fun c hc => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hd
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

@[simp] theorem character_of (θ : Fin g ⊕ Fin g → ℝ) (i : Fin g ⊕ Fin g) :
    character θ (PresentedGroup.of i) = Circle.exp (θ i) := by
  simp [character]

/-- Every representation in the circle has angles. -/
theorem character_arg (φ : SurfaceGroup g →* Circle) :
    character (fun i => Complex.arg (φ (PresentedGroup.of i))) = φ :=
  PresentedGroup.ext fun i => by simp [Circle.exp_arg]

/-- The values depend smoothly on the angles. -/
theorem contMDiff_character (γ : SurfaceGroup g) {n : ℕ} (e : Fin g ⊕ Fin g → Fin n) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 1) ∞
      fun x : EuclideanSpace ℝ (Fin n) => character (fun i => x (e i)) γ := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  induction w using FreeGroup.induction_on with
  | C1 => simpa using contMDiff_const
  | of i =>
    exact (contMDiff_circleExp.comp (EuclideanSpace.proj (𝕜 := ℝ) (e i)).contDiff.contMDiff).congr
      fun x => character_of _ i
  | inv_of i hi => simp only [map_inv]; exact hi.inv
  | mul v w hv hw => simp only [map_mul]; exact hv.mul hw

/-- The parameters that differ from `a` by less than `π` in every coordinate. -/
def box {n : ℕ} (a : Fin n → ℝ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨{x | ∀ j, x j - a j ∈ Ioo (-Real.pi) Real.pi}, by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const)⟩

/-- Countably many boxes cover the space. -/
theorem exists_mem_box {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ k : Fin n → ℤ, x ∈ box fun j => k j * Real.pi := by
  refine ⟨fun j => round (x j / Real.pi), fun j => abs_lt.1 ?_⟩
  have h : x j - round (x j / Real.pi) * Real.pi =
      (x j / Real.pi - round (x j / Real.pi)) * Real.pi := by
    rw [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [h, abs_mul, abs_of_pos Real.pi_pos]
  nlinarith [abs_sub_round (x j / Real.pi), Real.pi_pos]

/-- The representations with angles in a box. -/
def angleParam (a : Fin (g + g) → ℝ) (x : box a) : SurfaceGroup g →* Circle :=
  character fun i => x.1 (finSumFinEquiv i)

/-- The representations with angles in a box are those whose values avoid the opposite points. -/
theorem range_angleParam (a : Fin (g + g) → ℝ) :
    range (angleParam a) = {φ | ∀ j, ((φ (PresentedGroup.of (finSumFinEquiv.symm j)) *
      Circle.exp (-a j) : Circle) : ℂ) ∈ Complex.slitPlane} := by
  ext φ
  simp only [Complex.mem_slitPlane_iff_arg, mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩ j
    rw [angleParam, character_of, Equiv.apply_symm_apply, ← Circle.exp_add, ← sub_eq_add_neg,
      Circle.arg_exp (x.2 j).1 (x.2 j).2.le]
    exact ⟨(x.2 j).2.ne, Circle.coe_ne_zero _⟩
  · intro h
    refine ⟨⟨WithLp.toLp 2 fun j => Complex.arg ((φ (PresentedGroup.of (finSumFinEquiv.symm j)) *
      Circle.exp (-a j) : Circle) : ℂ) + a j, fun j => ?_⟩, PresentedGroup.ext fun i => ?_⟩
    · simp only [add_sub_cancel_right]
      exact ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne (h j).1⟩
    · rw [angleParam, character_of]
      simp only [Equiv.symm_apply_apply]
      rw [Circle.exp_add, Circle.exp_arg, mul_assoc, ← Circle.exp_add, neg_add_cancel,
        Circle.exp_zero, mul_one]

/-- **Angles are coordinates.** -/
theorem isLocalParametrization_angleParam (a : Fin (g + g) → ℝ) :
    IsLocalParametrization (𝓡 1) (angleParam a) := by
  have hmem : ∀ (x : box a) j, ((angleParam a x (PresentedGroup.of (finSumFinEquiv.symm j)) *
      Circle.exp (-a j) : Circle) : ℂ) ∈ Complex.slitPlane := fun x =>
    (range_angleParam a).subset (mem_range_self x)
  refine isLocalParametrization_of_coordinates
    (fun γ => (contMDiff_character γ finSumFinEquiv).comp contMDiff_subtype_val) ?_
    (fun j => PresentedGroup.of (finSumFinEquiv.symm j))
    (fun j z => Complex.arg ((z * Circle.exp (-a j) : Circle) : ℂ) + a j) (fun x j => ?_)
    fun x j => ?_
  · let _ := homTopology (SurfaceGroup g) Circle
    rw [range_angleParam, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => Complex.isOpen_slitPlane.preimage <|
      (Manifold.contMDiff_circle_coe (n := 0)).continuous.comp <|
        ((continuous_apply (A := fun _ : SurfaceGroup g => Circle) _).comp
          continuous_induced_dom).mul continuous_const
  · have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => ((z * Circle.exp (-a j) : Circle) : ℂ))
      (angleParam a x (PresentedGroup.of (finSumFinEquiv.symm j))) :=
      (Manifold.contMDiff_circle_coe.comp (contMDiff_id.mul contMDiff_const)).contMDiffAt
    exact ((ContMDiffAt.comp (g := Complex.arg)
      (f := fun z : Circle => ((z * Circle.exp (-a j) : Circle) : ℂ)) _
      (Manifold.contDiffAt_arg (n := ∞) (hmem x j)).contMDiffAt h1).add
      contMDiffAt_const).mdifferentiableAt (by simp)
  · simp only [angleParam, character_of, Equiv.apply_symm_apply]
    rw [← Circle.exp_add, ← sub_eq_add_neg, Circle.arg_exp (x.2 j).1 (x.2 j).2.le, sub_add_cancel]

/-- In a commutative Lie group the adjoint representation is trivial. -/
theorem adRepresentation_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] (k : G) (X : GroupLieAlgebra I G) :
    LieGroup.adRepresentation I G k X = X := by
  show mfderiv I I (fun x : G => k * x * k⁻¹) 1 X = X
  rw [show (fun x : G => k * x * k⁻¹) = id from funext fun x => mul_inv_cancel_comm k x, mfderiv_id]
  rfl

/-- Every representation of a surface group in the circle is nonsingular. -/
theorem isSmoothPoint_circle (φ : SurfaceGroup g →* Circle) : IsSmoothPoint (𝓡 1) φ := by
  obtain ⟨B, hB, hsym, hdef⟩ := LieGroup.exists_invariant_posDef (EuclideanSpace ℝ (Fin 1)) Circle
  exact isSmoothPoint_of_mem_minimal (MulEquiv.refl _) B hB hsym (fun a ha => hdef a (ha a))
    fun X => iff_of_true (fun _ => adRepresentation_eq_self _ X)
      fun _ => adRepresentation_eq_self _ X

/-- The angles at the generators may be measured in the coordinates of a Euclidean space. -/
theorem volume_setOf_character_mem (A : Set (SurfaceGroup g →* Circle)) :
    volume {x : EuclideanSpace ℝ (Fin (g + g)) | character (fun i => x (finSumFinEquiv i)) ∈ A} =
      volume {θ : Fin g ⊕ Fin g → ℝ | character θ ∈ A} :=
  MeasurePreserving.measure_preimage_equiv
    (f := (MeasurableEquiv.toLp 2 (Fin (g + g) → ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm)
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm)
    {θ | character θ ∈ A}

/-- A set of angles is null if its parts in countably many boxes are. -/
theorem volume_angles_eq_zero {A : Set (SurfaceGroup g →* Circle)} (h : ∀ k : Fin (g + g) → ℤ,
    volume (Subtype.val '' (angleParam (fun j => k j * Real.pi) ⁻¹' A)) = 0) :
    volume {θ : Fin g ⊕ Fin g → ℝ | character θ ∈ A} = 0 := by
  rw [← volume_setOf_character_mem]
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null h)
  obtain ⟨k, hk⟩ := exists_mem_box x
  exact mem_iUnion.2 ⟨k, ⟨x, hk⟩, hx, rfl⟩

/-- Representations with a null set of angles have a null set of parameters in every
parametrisation. -/
theorem volume_preimage_eq_zero_of_angles {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : V → (SurfaceGroup g →* Circle)} (hψ : IsLocalParametrization (𝓡 1) ψ)
    {A : Set (SurfaceGroup g →* Circle)}
    (h : volume {θ : Fin g ⊕ Fin g → ℝ | character θ ∈ A} = 0) :
    volume (Subtype.val '' (ψ ⁻¹' A)) = 0 := by
  refine volume_preimage_eq_zero_of_forall
    (fun k : Fin (g + g) → ℤ => isLocalParametrization_angleParam fun j => k j * Real.pi) hψ
    (fun y _ => ?_) fun k => measure_mono_null ?_ ((volume_setOf_character_mem A).trans h)
  · obtain ⟨k, hk⟩ := exists_mem_box (WithLp.toLp 2 fun j : Fin (g + g) =>
      Complex.arg (ψ y (PresentedGroup.of (finSumFinEquiv.symm j))))
    refine ⟨k, ⟨_, hk⟩, Eq.trans ?_ (character_arg (ψ y))⟩
    simp only [angleParam, Equiv.symm_apply_apply]
  · rintro _ ⟨x, hx, rfl⟩
    exact hx

end FurtherTheorems.PickrellXia
