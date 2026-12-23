/-
A cone point of order four among the classes of representations.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Goldman.LieGroup.FlipGroup
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Instances.ZMod

/-!
# A cone point of order four

The motions `z ↦ i ^ r z + b` of the complex plane form a Lie group of dimension two with four
components and trivial centre.  Send both generators of the free group on two letters to the
quarter turn: the centraliser of this representation consists of the four turns, its first
cohomology is the plane, and the nearby classes are the plane modulo the turns, a cone point of
order four.  The action by the inverse turns and a family of maps that is no action, both with the
same orbits, are given as well.

## Main results

* `Goldman.ConePoint.mk_rep_eq_iff`: two parameters have one class when a turn relates them.
* `Goldman.ConePoint.isOpen_image_mk_rep`: open sets of parameters have open sets of classes.
* `Goldman.ConePoint.existsUnique_velocity_rep`,
  `Goldman.ConePoint.velocity_equivariant_rep`: the plane is the first cohomology, equivariantly.
-/

open CharacterVariety (HomConj)
open Goldman.FlipGroup (E₀ uniqueModel)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.ConePoint

/-! ### The group -/

/-- The turns by multiples of a right angle. -/
abbrev Rot : Type := Multiplicative (ZMod 4)

/-- The turn by a right angle. -/
abbrev rot : Rot := Multiplicative.ofAdd (1 : ZMod 4)

/-- The complex number by which a turn multiplies. -/
def turn : Rot →* ℂ where
  toFun r := Complex.I ^ (Multiplicative.toAdd r).val
  map_one' := by simp
  map_mul' r s := by
    rw [← pow_add, toAdd_mul, ZMod.val_add]
    conv_rhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd r).val +
      (Multiplicative.toAdd s).val) 4]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

theorem turn_rot : turn rot = Complex.I := by
  show Complex.I ^ ((1 : ZMod 4).val) = Complex.I
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]

theorem norm_turn (r : Rot) : ‖turn r‖ = 1 := by
  show ‖Complex.I ^ (Multiplicative.toAdd r).val‖ = 1
  simp

theorem turn_mul_inv (r : Rot) : turn r * turn r⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- The motions `z ↦ i ^ r z + b` of the plane, as pairs `(b, r)`. -/
def Motion : Type := ℂ × Rot

instance : Group Motion where
  mul a b := (a.1 + turn a.2 * b.1, a.2 * b.2)
  one := ((0 : ℂ), (1 : Rot))
  inv a := (-(turn a.2⁻¹ * a.1), a.2⁻¹)
  mul_assoc a b c := by
    refine Prod.ext ?_ (mul_assoc a.2 b.2 c.2)
    show a.1 + turn a.2 * b.1 + turn (a.2 * b.2) * c.1 =
      a.1 + turn a.2 * (b.1 + turn b.2 * c.1)
    rw [map_mul]
    ring
  one_mul a := Prod.ext (show (0 : ℂ) + turn 1 * a.1 = a.1 by simp) (one_mul a.2)
  mul_one a := Prod.ext (show a.1 + turn a.2 * 0 = a.1 by simp) (mul_one a.2)
  inv_mul_cancel a := Prod.ext
    (show -(turn a.2⁻¹ * a.1) + turn a.2⁻¹ * a.1 = 0 by ring) (inv_mul_cancel a.2)

/-- The motion with translation part `b` and turn `r`. -/
def mk (b : ℂ) (r : Rot) : Motion := (b, r)

@[simp] theorem mk_fst (b : ℂ) (r : Rot) : (mk b r).1 = b := rfl

@[simp] theorem mk_snd (b : ℂ) (r : Rot) : (mk b r).2 = r := rfl

theorem ext_parts {a b : Motion} (h : a.1 = b.1) (h' : a.2 = b.2) : a = b := Prod.ext h h'

theorem conj_eq (h g : Motion) :
    h * g * h⁻¹ = mk (h.1 + turn h.2 * g.1 - turn g.2 * h.1) g.2 := by
  refine Prod.ext ?_ (show h.2 * g.2 * h.2⁻¹ = g.2 by rw [mul_comm h.2, mul_inv_cancel_right])
  show h.1 + turn h.2 * g.1 + turn (h.2 * g.2) * -(turn h.2⁻¹ * h.1) =
    h.1 + turn h.2 * g.1 - turn g.2 * h.1
  rw [map_mul]
  linear_combination (-(turn g.2) * h.1) * turn_mul_inv h.2

instance : TopologicalSpace Motion := inferInstanceAs (TopologicalSpace (ℂ × Rot))

instance : ChartedSpace (ModelProd ℂ E₀) Motion :=
  letI : Unique E₀ := uniqueModel
  letI : ChartedSpace E₀ Rot := ChartedSpace.ofDiscreteTopology
  inferInstanceAs (ChartedSpace (ModelProd ℂ E₀) (ℂ × Rot))

/-- The model of the group. -/
abbrev model : ModelWithCorners ℝ (ℂ × E₀) (ModelProd ℂ E₀) := (𝓘(ℝ, ℂ)).prod 𝓘(ℝ, E₀)

instance : IsManifold model ∞ Motion :=
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ Rot := ChartedSpace.ofDiscreteTopology
  haveI : IsManifold 𝓘(ℝ, E₀) ∞ Rot := IsManifold.of_discreteTopology _
  inferInstanceAs (IsManifold model ∞ (ℂ × Rot))

theorem contMDiff_translationPart : ContMDiff model 𝓘(ℝ, ℂ) ∞ fun a : Motion => a.1 := by
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ Rot := ChartedSpace.ofDiscreteTopology
  exact contMDiff_fst

theorem continuous_rotationPart : Continuous fun a : Motion => a.2 :=
  continuous_snd (X := ℂ) (Y := Rot)

section MkPart

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {W : Type*} [TopologicalSpace W] [ChartedSpace K W]

theorem contMDiffAt_mk {f : W → ℂ} {w : W} (r : Rot) (hf : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f w) :
    ContMDiffAt J model ∞ (fun w => mk (f w) r) w := by
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ Rot := ChartedSpace.ofDiscreteTopology
  exact hf.prodMk contMDiffAt_const

theorem mfderiv_mk {f : W → ℂ} {w : W} (r : Rot) (hf : MDifferentiableAt J 𝓘(ℝ, ℂ) f w)
    (v : TangentSpace J w) :
    @id (ℂ × E₀) (mfderiv J model (fun w => mk (f w) r) w v) =
      (@id ℂ (mfderiv J 𝓘(ℝ, ℂ) f w v), 0) := by
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ Rot := ChartedSpace.ofDiscreteTopology
  have hc : MDifferentiableAt J 𝓘(ℝ, E₀) (fun _ : W => r) w := mdifferentiableAt_const
  refine (congrArg (fun L => @id (ℂ × E₀) (L v)) (hf.mfderiv_prod hc)).trans ?_
  exact Prod.ext rfl (Subsingleton.elim (α := E₀) _ _)

end MkPart

instance : LieGroup model ∞ Motion := by
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ Rot := ChartedSpace.ofDiscreteTopology
  have hx : ContMDiff model 𝓘(ℝ, ℂ) ∞ fun a : Motion => a.1 := contMDiff_fst
  have he : ContMDiff model 𝓘(ℝ, E₀) ∞ fun a : Motion => a.2 := contMDiff_snd
  have hmul : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.1 * z.2 := contDiff_mul
  have hs : ContMDiff model 𝓘(ℝ, ℂ) ∞ fun a : Motion => turn a.2 :=
    (contMDiff_of_discreteTopology (f := fun e : Rot => turn e)).comp he
  have hs' : ContMDiff model 𝓘(ℝ, ℂ) ∞ fun a : Motion => turn a.2⁻¹ :=
    (contMDiff_of_discreteTopology (f := fun e : Rot => turn e⁻¹)).comp he
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · have h1 : ContMDiff (model.prod model) model ∞ fun p : Motion × Motion =>
        ((p.1.1 + turn p.1.2 * p.2.1, p.1.2 * p.2.2) : ℂ × Rot) :=
      ((hx.comp contMDiff_fst).add
        (hmul.comp_contMDiff ((hs.comp contMDiff_fst).prodMk_space (hx.comp contMDiff_snd)))).prodMk
        ((contMDiff_of_discreteTopology (I := (𝓘(ℝ, E₀)).prod 𝓘(ℝ, E₀))
          (f := fun q : Rot × Rot => q.1 * q.2)).comp
          ((he.comp contMDiff_fst).prodMk (he.comp contMDiff_snd)))
    exact h1
  · exact ((hmul.comp_contMDiff (hs'.prodMk_space hx)).neg).prodMk ((contMDiff_of_discreteTopology (I := 𝓘(ℝ, E₀))
      (f := fun e : Rot => e⁻¹)).comp he)

/-- The Lie algebra of the group. -/
abbrev lieAlgebra : Type := GroupLieAlgebra model Motion

/-- A vector of the Lie algebra from its translation part. -/
def vector (x : ℂ) : lieAlgebra := (x, (0 : E₀))

/-- The translation part of a vector of the Lie algebra. -/
def part (X : lieAlgebra) : ℂ := (@id (ℂ × E₀) X).1

theorem vector_part (X : lieAlgebra) : vector (part X) = X :=
  Prod.ext rfl (Subsingleton.elim (α := E₀) _ _)

theorem part_vector (x : ℂ) : part (vector x) = x := rfl

theorem part_injective : Function.Injective part := fun X Y h => by
  rw [← vector_part X, ← vector_part Y, h]

theorem part_add (X Y : lieAlgebra) : part (X + Y) = part X + part Y := rfl

theorem part_sub (X Y : lieAlgebra) : part (X - Y) = part X - part Y := rfl

/-- The adjoint action is by the turn. -/
theorem part_ad (g : Motion) (X : lieAlgebra) :
    part (LieGroup.adRepresentation model Motion g X) = turn g.2 * part X := by
  have hid : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z) 0 := mdifferentiableAt_id
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (turn g.2)
  have hL : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => turn g.2 * z) (0 : ℂ) L :=
    L.hasFDerivAt.hasMFDerivAt
  have hu : ∀ x : ℂ,
      @id (ℂ × E₀) (mfderiv 𝓘(ℝ, ℂ) model (fun z => mk z 1) 0 x) = (x, 0) := fun x => by
    refine (mfderiv_mk 1 hid x).trans ?_
    rw [show (fun z : ℂ => z) = id from rfl, mfderiv_id]
    rfl
  have hm : ContMDiff model model ∞ fun a : Motion => g * a * g⁻¹ :=
    contMDiff_mul_right.comp contMDiff_mul_left
  have hcomp := mfderiv_comp_apply (I' := model) (I'' := model) (0 : ℂ)
    (g := fun a : Motion => g * a * g⁻¹) (f := fun z : ℂ => mk z 1)
    (hm.mdifferentiable (by simp) _)
    ((contMDiffAt_mk 1 contMDiffAt_id).mdifferentiableAt (by simp)) (part X)
  rw [show (fun a : Motion => g * a * g⁻¹) ∘ (fun z : ℂ => mk z 1) =
    fun z => mk (turn g.2 * z) 1 from funext fun z => by
      rw [Function.comp_apply, conj_eq]
      exact ext_parts (by simp) rfl] at hcomp
  have e : @id (ℂ × E₀) (LieGroup.adRepresentation model Motion g X) =
      (turn g.2 * part X, 0) := by
    refine Eq.trans ?_ (hcomp.symm.trans ((mfderiv_mk 1 hL.mdifferentiableAt (part X)).trans ?_))
    · exact congrArg (fun Y => @id (ℂ × E₀) (mfderiv model model (fun a : Motion => g * a * g⁻¹)
        (mk 0 1) Y)) ((vector_part X).symm.trans (hu (part X)).symm)
    · rw [hL.mfderiv]
      rfl
  exact congrArg Prod.fst e

/-! ### The representations -/

/-- The free group on two letters. -/
abbrev FreeTwo : Type := FreeGroup Bool

/-- Two real parameters. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 2)

/-- The parameters as complex numbers. -/
def coord : Space ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

theorem norm_coord (q : Space) : ‖coord q‖ = ‖q‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map q

/-- One letter goes to the quarter turn about the origin, the other to that about `w`. -/
def repC (w : ℂ) : FreeTwo →* Motion :=
  FreeGroup.lift fun b => mk (if b then w else 0) rot

/-- The scaling of the translation parts, an endomorphism of the group. -/
def scale (w : ℂ) : Motion →* Motion where
  toFun a := mk (w * a.1) a.2
  map_one' := Prod.ext (mul_zero w) rfl
  map_mul' a b := Prod.ext (show w * (a.1 + turn a.2 * b.1) = w * a.1 + turn a.2 * (w * b.1) by
    ring) rfl

/-- The translation part of the value at `γ` for the unit parameter. -/
def weight (γ : FreeTwo) : ℂ := (repC 1 γ).1

/-- The turn of the value at `γ`. -/
def rotation (γ : FreeTwo) : Rot := (repC 1 γ).2

theorem repC_apply (w : ℂ) (γ : FreeTwo) : repC w γ = mk (w * weight γ) (rotation γ) := by
  have h : repC w = (scale w).comp (repC 1) := FreeGroup.ext_hom _ _ fun b => by
    rw [MonoidHom.comp_apply, repC, repC, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    cases b
    · exact ext_parts (mul_zero w).symm rfl
    · exact ext_parts (mul_one w).symm rfl
  exact DFunLike.congr_fun h γ

/-- The family of representations. -/
def rep (q : Space) : FreeTwo →* Motion := repC (coord q)

theorem rep_false (q : Space) : rep q (FreeGroup.of false) = mk 0 rot := by simp [rep, repC]

theorem rep_true (q : Space) : rep q (FreeGroup.of true) = mk (coord q) rot := by simp [rep, repC]

/-- The centre of the cone: both letters go to one quarter turn. -/
abbrev apex : FreeTwo →* Motion := rep 0

theorem contMDiff_rep (γ : FreeTwo) :
    ContMDiff 𝓘(ℝ, Space) model ∞ fun q => rep q γ := fun q => by
  have h : ContMDiffAt 𝓘(ℝ, Space) 𝓘(ℝ, ℂ) ∞ (fun q => coord q * weight γ) q :=
    (coord.contDiff.mul contDiff_const).contMDiff q
  exact (contMDiffAt_mk (rotation γ) h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => repC_apply _ γ)

theorem I_sub_one_ne : Complex.I - 1 ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

theorem one_sub_I_ne : (1 : ℂ) - Complex.I ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

/-- The centraliser of the centre of the cone is the four turns about the origin. -/
theorem conj_comp_apex_iff (h : Motion) :
    (MulAut.conj h).toMonoidHom.comp apex = apex ↔ h.1 = 0 := by
  constructor
  · intro e
    have e' : h * apex (FreeGroup.of false) * h⁻¹ = apex (FreeGroup.of false) :=
      DFunLike.congr_fun e _
    rw [rep_false, conj_eq] at e'
    have e'' : h.1 + turn h.2 * 0 - turn rot * h.1 = 0 := congrArg Prod.fst e'
    rw [turn_rot, mul_zero, add_zero] at e''
    exact (mul_eq_zero.1 (show (1 - Complex.I) * h.1 = 0 by linear_combination e'')).resolve_left
      one_sub_I_ne
  · intro e
    refine FreeGroup.ext_hom _ _ fun b => ?_
    show h * apex (FreeGroup.of b) * h⁻¹ = apex (FreeGroup.of b)
    cases b <;> simp only [rep_false, rep_true, conj_eq] <;> refine ext_parts ?_ rfl <;> simp [e]

/-- The centre of the group is trivial. -/
theorem eq_one_of_mem_center {h : Motion} (hh : h ∈ Subgroup.center Motion) : h = 1 := by
  have hc := Subgroup.mem_center_iff.1 hh
  have e : h.1 + turn h.2 * 0 = 0 + turn rot * h.1 := congrArg Prod.fst (hc (mk 0 rot)).symm
  rw [turn_rot, mul_zero, add_zero, zero_add] at e
  have h1 : h.1 = 0 := (mul_eq_zero.1
    (show (1 - Complex.I) * h.1 = 0 by linear_combination e)).resolve_left one_sub_I_ne
  have e' : h.1 + turn h.2 * 1 = 1 + turn 1 * h.1 := congrArg Prod.fst (hc (mk 1 1)).symm
  rw [h1, mul_one, zero_add, mul_zero, add_zero] at e'
  refine Prod.ext h1 ?_
  have key : ∀ r : ZMod 4, Complex.I ^ r.val = 1 → r = 0 := by
    intro r hr
    have hi := congrArg Complex.re hr
    have him := congrArg Complex.im hr
    fin_cases r
    · rfl
    all_goals norm_num [ZMod.val, pow_succ] at hi
  exact key h.2.toAdd e'

/-- The turn `r` of the parameters. -/
def rotate (r : Rot) : Space →L[ℝ] Space :=
  (coord.symm : ℂ →L[ℝ] Space).comp
    ((ContinuousLinearMap.mul ℝ ℂ (turn r)).comp (coord : Space →L[ℝ] ℂ))

theorem coord_rotate (r : Rot) (q : Space) : coord (rotate r q) = turn r * coord q := by
  simp [rotate]

theorem rotate_one (q : Space) : rotate 1 q = q := coord.injective (by simp [coord_rotate])

theorem rotate_mul (r s : Rot) (q : Space) : rotate (r * s) q = rotate r (rotate s q) :=
  coord.injective (by simp [coord_rotate, mul_assoc])

theorem norm_rotate (r : Rot) (q : Space) : ‖rotate r q‖ = ‖q‖ := by
  rw [← norm_coord, coord_rotate, norm_mul, norm_turn, one_mul, norm_coord]

/-- The action of a motion on the parameters: by its turn. -/
def act (h : Motion) : Space → Space := rotate h.2

theorem fderiv_act (h : Motion) (x v : Space) : fderiv ℝ (act h) x v = act h v := by
  rw [act, ContinuousLinearMap.fderiv]

/-- The parameter of a representation with both turns a quarter. -/
def param (ψ : FreeTwo →* Motion) : Space :=
  coord.symm ((ψ (FreeGroup.of true)).1 - (ψ (FreeGroup.of false)).1)

theorem coord_param (ψ : FreeTwo →* Motion) :
    coord (param ψ) = (ψ (FreeGroup.of true)).1 - (ψ (FreeGroup.of false)).1 :=
  coord.apply_symm_apply _

/-- The classes: one class exactly when both turns are quarters and a turn relates the
parameters. -/
theorem mk_eq_mk_rep_iff (ψ : FreeTwo →* Motion) (q : Space) :
    HomConj.mk ψ = HomConj.mk (rep q) ↔ (∀ b, (ψ (FreeGroup.of b)).2 = rot) ∧
      ∃ r, rotate r (param ψ) = q := by
  constructor
  · intro e
    obtain ⟨g, hg⟩ := Quotient.exact e
    have hb : ∀ b, rep q (FreeGroup.of b) = g * ψ (FreeGroup.of b) * g⁻¹ :=
      fun b => DFunLike.congr_fun hg _
    have ht := hb true
    have hf := hb false
    rw [rep_true, conj_eq] at ht
    rw [rep_false, conj_eq] at hf
    have r2 : ∀ b, (ψ (FreeGroup.of b)).2 = rot := fun b => by
      cases b
      · exact (congrArg Prod.snd hf).symm
      · exact (congrArg Prod.snd ht).symm
    refine ⟨r2, g.2, coord.injective ?_⟩
    have t1 : coord q = g.1 + turn g.2 * (ψ (FreeGroup.of true)).1 -
        turn (ψ (FreeGroup.of true)).2 * g.1 := congrArg Prod.fst ht
    have f1 : 0 = g.1 + turn g.2 * (ψ (FreeGroup.of false)).1 -
        turn (ψ (FreeGroup.of false)).2 * g.1 := congrArg Prod.fst hf
    simp only [r2, turn_rot] at t1 f1
    rw [coord_rotate, coord_param]
    linear_combination f1 - t1
  · rintro ⟨h2, r, rfl⟩
    let z : ℂ := -(turn r * (ψ (FreeGroup.of false)).1) / (1 - Complex.I)
    have hz : (1 - Complex.I) * z = -(turn r * (ψ (FreeGroup.of false)).1) := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ one_sub_I_ne
    refine Quotient.sound ⟨mk z r, FreeGroup.ext_hom _ _ fun b => ?_⟩
    show rep _ (FreeGroup.of b) = mk z r * ψ (FreeGroup.of b) * (mk z r)⁻¹
    rw [conj_eq]
    cases b
    · rw [rep_false]
      refine Prod.ext ?_ (h2 false).symm
      show (0 : ℂ) = z + turn r * _ - turn (ψ (FreeGroup.of false)).2 * z
      rw [h2 false, turn_rot]
      linear_combination -hz
    · rw [rep_true]
      refine Prod.ext ?_ (h2 true).symm
      show coord _ = z + turn r * _ - turn (ψ (FreeGroup.of true)).2 * z
      rw [h2 true, turn_rot, coord_rotate, coord_param]
      linear_combination -hz

theorem param_rep (q : Space) : param (rep q) = q := by
  simp [param, rep_true, rep_false]

/-- Two parameters have one class exactly when a turn relates them. -/
theorem mk_rep_eq_iff (q q' : Space) :
    HomConj.mk (rep q) = HomConj.mk (rep q') ↔ ∃ r, rotate r q = q' := by
  rw [mk_eq_mk_rep_iff, param_rep]
  exact and_iff_right fun b => by cases b <;> simp [rep_true, rep_false]

theorem continuous_value (γ : FreeTwo) :
    Continuous[homTopology FreeTwo Motion, _] fun ψ : FreeTwo →* Motion => ψ γ := by
  let _ := homTopology FreeTwo Motion
  exact (continuous_apply (A := fun _ : FreeTwo => Motion) γ).comp
    (continuous_induced_dom (f := fun ψ : FreeTwo →* Motion => (ψ : FreeTwo → Motion)))

/-- Open sets of parameters have open sets of classes. -/
theorem isOpen_image_mk_rep {O : Set Space} (hO : IsOpen O) :
    IsOpen[homConjTopology FreeTwo Motion] ((fun q => HomConj.mk (rep q)) '' O) := by
  let _ := homTopology FreeTwo Motion
  refine isOpen_coinduced.2 ?_
  have key : HomConj.mk ⁻¹' ((fun q => HomConj.mk (rep q)) '' O) =
      (⋂ b, (fun ψ : FreeTwo →* Motion => (ψ (FreeGroup.of b)).2) ⁻¹' {rot}) ∩
        ⋃ r, (fun ψ => rotate r (param ψ)) ⁻¹' O := by
    ext ψ
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨h2, r, rfl⟩ := (mk_eq_mk_rep_iff ψ q).1 e.symm
      exact ⟨h2, r, hq⟩
    · rintro ⟨h2, r, hr⟩
      exact ⟨_, hr, ((mk_eq_mk_rep_iff ψ _).2 ⟨h2, r, rfl⟩).symm⟩
  rw [key]
  refine (isOpen_iInter_of_finite fun b => (isOpen_discrete {rot}).preimage
    (continuous_rotationPart.comp (continuous_value _))).inter
    (isOpen_iUnion fun r => hO.preimage ((rotate r).continuous.comp (coord.symm.continuous.comp ?_)))
  exact (contMDiff_translationPart.continuous.comp (continuous_value _)).sub
    (contMDiff_translationPart.continuous.comp (continuous_value _))

/-- Smooth families lift through every parameter of their class. -/
theorem exists_lift_rep {d : ℕ} (τ : EuclideanSpace ℝ (Fin d) → (FreeTwo →* Motion))
    (y : EuclideanSpace ℝ (Fin d))
    (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) model ∞ (fun w => τ w γ) y)
    {q : Space} (e : HomConj.mk (τ y) = HomConj.mk (rep q)) :
    ∃ s : EuclideanSpace ℝ (Fin d) → Space, ContDiffAt ℝ ∞ s y ∧ s y = q ∧
      ∀ᶠ w in 𝓝 y, HomConj.mk (τ w) = HomConj.mk (rep (s w)) := by
  obtain ⟨h2, r, rfl⟩ := (mk_eq_mk_rep_iff _ q).1 e
  have hv : ∀ γ, ContDiffAt ℝ ∞ (fun w => (τ w γ).1) y := fun γ =>
    (contMDiff_translationPart.contMDiffAt.comp y (hτ γ)).contDiffAt
  refine ⟨fun w => rotate r (param (τ w)), (rotate r).contDiff.contDiffAt.comp y
    (coord.symm.contDiff.contDiffAt.comp y ((hv _).sub (hv _))), rfl, ?_⟩
  have hev : ∀ b, ∀ᶠ w in 𝓝 y, (τ w (FreeGroup.of b)).2 = rot := fun b =>
    (continuous_rotationPart.continuousAt.comp (hτ _).continuousAt).eventually_mem
      ((isOpen_discrete {rot}).mem_nhds (h2 b))
  filter_upwards [hev false, hev true] with w hf ht
  exact (mk_eq_mk_rep_iff _ _).2 ⟨fun b => by cases b <;> assumption, r, rfl⟩

/-- The velocity at `γ` along `v`. -/
theorem part_velocity (v : Space) (γ : FreeTwo) :
    part (velocity model (fun t : ℝ => rep (t • v)) γ) = coord v * weight γ := by
  have e : (fun t : ℝ => rep (t • v) γ * (rep ((0 : ℝ) • v) γ)⁻¹) =
      fun t : ℝ => mk (t • (coord v * weight γ)) 1 := funext fun t => by
    show repC (coord (t • v)) γ * (repC (coord ((0 : ℝ) • v)) γ)⁻¹ = _
    rw [repC_apply, repC_apply, map_smul, map_smul]
    refine ext_parts ?_ (mul_inv_cancel (rotation γ))
    show t • coord v * weight γ + turn (rotation γ) * -(turn (rotation γ)⁻¹ *
      ((0 : ℝ) • coord v * weight γ)) = _
    simp [mul_assoc]
  have hd : HasFDerivAt (fun t : ℝ => t • (coord v * weight γ))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (coord v * weight γ)) (0 : ℝ) :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight (coord v * weight γ)).hasFDerivAt
  show (@id (ℂ × E₀) (mfderiv 𝓘(ℝ, ℝ) model _ 0 (1 : ℝ))).1 = _
  rw [e]
  refine (congrArg Prod.fst
    (mfderiv_mk 1 hd.hasMFDerivAt.mdifferentiableAt (1 : ℝ))).trans ?_
  rw [hd.hasMFDerivAt.mfderiv]
  exact one_smul ℝ _

/-- The coboundary of `X` at the centre of the cone, by translation parts. -/
theorem part_coboundary (X : lieAlgebra) (γ : FreeTwo) :
    part (LieGroup.adRepresentation model Motion (apex γ) X - X) =
      turn (rotation γ) * part X - part X := by
  rw [part_sub, part_ad]
  show turn (repC (coord 0) γ).2 * part X - part X = _
  rw [repC_apply]
  rfl

/-- The velocities identify the parameters with the first cohomology. -/
theorem existsUnique_velocity_rep (u : groupCohomology.cocycles₁
      (Rep.of ((LieGroup.adRepresentation model Motion).comp apex))) :
    ∃! v, ∃ X, ∀ γ, u γ = velocity model (fun t : ℝ => rep (t • v)) γ +
      (LieGroup.adRepresentation model Motion (apex γ) X - X) := by
  let uC : FreeTwo → ℂ := fun γ => part (u γ)
  let Φ : FreeTwo →* Motion := MonoidHom.mk' (fun γ => mk (uC γ) (rotation γ)) fun γ δ => by
    refine ext_parts ?_ (show rotation (γ * δ) = rotation γ * rotation δ from
      congrArg Prod.snd (map_mul (repC 1) γ δ))
    show uC (γ * δ) = uC γ + turn (rotation γ) * uC δ
    have h := (groupCohomology.mem_cocycles₁_iff (u : FreeTwo → _)).1 u.2 γ δ
    refine (congrArg part h).trans ((part_add _ _).trans ?_)
    refine (add_comm _ _).trans (congrArg (uC γ + ·) ((part_ad (apex γ) _).trans ?_))
    show turn (repC (coord 0) γ).2 * uC δ = _
    rw [repC_apply]
    rfl
  let w : ℂ := uC (FreeGroup.of true) - uC (FreeGroup.of false)
  let x : ℂ := uC (FreeGroup.of false) / (Complex.I - 1)
  have hx : (Complex.I - 1) * x = uC (FreeGroup.of false) := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ I_sub_one_ne
  have hgen : ∀ b, rotation (FreeGroup.of b) = rot ∧
      weight (FreeGroup.of b) = if b then 1 else 0 := fun b => by
    rw [rotation, weight, repC, FreeGroup.lift_apply_of]
    exact ⟨rfl, rfl⟩
  have hΦ : Φ = (MulAut.conj (mk (-x) 1)).toMonoidHom.comp (repC w) :=
    FreeGroup.ext_hom _ _ fun b => by
      show mk (uC (FreeGroup.of b)) (rotation (FreeGroup.of b)) =
        mk (-x) 1 * repC w (FreeGroup.of b) * (mk (-x) 1)⁻¹
      rw [conj_eq, repC_apply, (hgen b).1, (hgen b).2]
      refine Prod.ext ?_ rfl
      show uC (FreeGroup.of b) = -x + turn 1 * (w * _) - turn rot * -x
      cases b <;> simp only [map_one, turn_rot, if_true, if_false, Bool.false_eq_true, w] <;>
        linear_combination -hx
  refine ⟨coord.symm w, ⟨vector x, fun γ => part_injective ?_⟩, fun v ⟨X, hX⟩ => ?_⟩
  · rw [part_add, part_velocity, part_coboundary, part_vector, coord.apply_symm_apply]
    have h := congrArg (fun g => Prod.fst (g γ)) hΦ
    simp only [MonoidHom.comp_apply] at h
    refine Eq.trans (show uC γ = _ from h.trans (congrArg Prod.fst (conj_eq _ (repC w γ)))) ?_
    rw [repC_apply]
    show -x + turn 1 * (w * weight γ) - turn (rotation γ) * -x = _
    rw [map_one]
    ring
  · have e : ∀ b, uC (FreeGroup.of b) = coord v * (if b then 1 else 0) +
        (Complex.I * part X - part X) := fun b => by
      have h := congrArg part (hX (FreeGroup.of b))
      rw [part_add, part_velocity, part_coboundary, (hgen b).1, (hgen b).2, turn_rot] at h
      exact h
    refine coord.injective ?_
    rw [coord.apply_symm_apply]
    have ht := e true
    have hf := e false
    simp only [if_true, if_false, Bool.false_eq_true] at ht hf
    linear_combination hf - ht

/-- With the turns the velocities are equivariant. -/
theorem velocity_equivariant_rep (h : Motion) (v : Space) : ∃ X, ∀ γ,
    LieGroup.adRepresentation model Motion h (velocity model (fun t : ℝ => rep (t • v)) γ) =
      velocity model (fun t : ℝ => rep (t • act h v)) γ +
        (LieGroup.adRepresentation model Motion (apex γ) X - X) := by
  refine ⟨0, fun γ => part_injective ?_⟩
  rw [map_zero, sub_zero, add_zero, part_ad, part_velocity, part_velocity, act, coord_rotate,
    mul_assoc]

/-! ### Other maps with the same orbits -/

/-- The action by the inverse turn. -/
def twist (h : Motion) : Space → Space := rotate h.2⁻¹

theorem twist_mul (h k : Motion) (q : Space) : twist (h * k) q = twist h (twist k q) := by
  rw [twist, twist, twist, ← rotate_mul, ← mul_inv]
  rfl

/-- The parameters near the origin and far from it. -/
def twoPieces : TopologicalSpace.Opens Space :=
  ⟨{q | ‖q‖ < 1 ∨ 2 < ‖q‖},
    (isOpen_lt continuous_norm continuous_const).union (isOpen_lt continuous_const continuous_norm)⟩

theorem zero_mem_twoPieces : (0 : Space) ∈ twoPieces :=
  Or.inl (show ‖(0 : Space)‖ < 1 by simp)

theorem rotate_mem_twoPieces (r : Rot) {q : Space} (hq : q ∈ twoPieces) :
    rotate r q ∈ twoPieces := by
  show ‖rotate r q‖ < 1 ∨ 2 < ‖rotate r q‖
  rw [norm_rotate]
  exact hq

/-- Maps of the parameters, one for each motion, that are no action: at norm less than one a motion
acts by its turn, elsewhere the motions with the quarter turn act by the half turn and those with
the half turn by the quarter turn.  The orbits are those of `act`. -/
def bend (h : Motion) (q : Space) : Space :=
  if ‖q‖ < 1 then rotate h.2 q
  else rotate (Equiv.swap rot (rot * rot) h.2) q

theorem bend_mem (h : Motion) {q : Space} (hq : q ∈ twoPieces) : bend h q ∈ twoPieces := by
  rw [bend]
  split <;> exact rotate_mem_twoPieces _ hq

theorem bend_one (q : Space) : bend 1 q = q := by
  rw [bend]
  have h : Equiv.swap rot (rot * rot) (1 : Motion).2 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  split
  · exact rotate_one q
  · rw [h]
    exact rotate_one q

theorem bend_eventually (h : Motion) : bend h =ᶠ[𝓝 0] rotate h.2 := by
  have h0 : {q : Space | ‖q‖ < 1} ∈ 𝓝 (0 : Space) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖(0 : Space)‖ < 1 by simp)
  filter_upwards [h0] with q hq using if_pos hq

theorem contDiffOn_bend (h : Motion) : ContDiffOn ℝ ∞ (bend h) (twoPieces : Set Space) := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  rcases hq with hq | hq
  · exact (rotate _).contDiff.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hq)
        fun p hp => if_pos hp)
  · exact (rotate _).contDiff.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hq)
        fun p hp => if_neg (by linarith [show 2 < ‖p‖ from hp]))

theorem exists_bend (q : Space) (r : Rot) : ∃ h : Motion, h.1 = 0 ∧ bend h q = rotate r q := by
  by_cases hq : ‖q‖ < 1
  · exact ⟨mk 0 r, rfl, if_pos hq⟩
  · refine ⟨mk 0 (Equiv.swap rot (rot * rot) r), rfl, ?_⟩
    rw [bend, if_neg hq]
    show rotate (Equiv.swap _ _ (Equiv.swap _ _ r)) q = _
    rw [Equiv.swap_apply_self]

theorem exists_rotate_eq_bend (h : Motion) (q : Space) : ∃ r, rotate r q = bend h q := by
  rw [bend]
  split <;> exact ⟨_, rfl⟩

end Goldman.ConePoint

end
