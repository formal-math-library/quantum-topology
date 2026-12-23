/-
The complex of the empty three-manifold: one class, no trajectories of index one.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.InstantonFloer.ConstantCylinder
import Canon.Lemmas.InstantonFloer.ModelTubes

/-!
# The empty manifold

On the empty manifold every connection is `0`, which is then irreducible and critical, so the
complex has one generator and differential zero.  It isolates the algebra of the complex.

* `InstantonFloer.Closed.emptyModel`, `InstantonFloer.Closed.emptyFamily`: the frame and a family.
* `InstantonFloer.Closed.emptyOrientationData`: orientation data for it.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

/-- The empty three-manifold. -/
def EmptyThreeManifold : Type := Empty

instance : IsEmpty EmptyThreeManifold := inferInstanceAs (IsEmpty Empty)

instance : TopologicalSpace EmptyThreeManifold := ⊥

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) EmptyThreeManifold := ChartedSpace.empty _ _

instance : IsManifold (𝓡 3) ∞ EmptyThreeManifold := IsManifold.empty ∞

instance : MeasurableSpace EmptyThreeManifold := borel _

instance : BorelSpace EmptyThreeManifold := ⟨rfl⟩

/-- The orientation of the empty manifold. -/
def emptyOrientation : Manifold.Orientation (𝓡 3) EmptyThreeManifold where
  toFun x := isEmptyElim x
  locally_const x := isEmptyElim x

/-- The frame of the empty manifold. -/
def emptyModel : OrientedFrame emptyOrientation where
  toFun _ x := isEmptyElim x
  isFrame :=
    { linearIndependent := fun {x} _ => isEmptyElim x
      generating := fun {x} _ => isEmptyElim x
      contMDiffOn := fun _ x => isEmptyElim x }
  positive x := isEmptyElim x

/-- Data without loops on the empty manifold. -/
def emptyData : CylinderData EmptyThreeManifold where
  l := 0
  q j := j.elim0
  h _ := 0
  contMDiff_q j := j.elim0
  periodic_q j := j.elim0
  immersion_q j := j.elim0
  base_q := ⟨1, one_pos, fun j => j.elim0⟩
  contDiff_h := contDiff_const
  invariant_h _ _ _ := rfl
  μ := discDensity
  contDiff_μ := ContDiffBump.contDiff_normed _
  nonneg_μ y := ContDiffBump.nonneg_normed _ y
  support_μ := ⟨1 / 2, by norm_num, fun y hy => Function.notMem_support.1 fun h => by
    rw [discDensity, ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h
    exact absurd h hy.not_gt⟩
  integral_μ := ContDiffBump.integral_normed _

/-- A family of perturbations of the empty manifold. -/
def emptyFamily : PerturbationFamily emptyModel :=
  haveI : CompactSpace EmptyThreeManifold := inferInstanceAs (CompactSpace Empty)
  PerturbationFamily.ofConstant emptyModel (fun _ => emptyData) 0 (fun _ => 1)
    (fun _ A => by simp [CylinderData.eval, emptyData]) (fun _ => one_pos) fun _ => by simp

/-- There is one one-form. -/
theorem form_eq (A B : Form EmptyThreeManifold) : A = B :=
  funext fun _ => funext fun x => isEmptyElim x

/-- There is one path of pairs. -/
theorem pairPath_eq (u v : PairPath EmptyThreeManifold) : u = v :=
  funext fun _ => Prod.ext (funext fun x => isEmptyElim x) (form_eq _ _)

/-- Every form is an irreducible critical point. -/
theorem mem_criticalSet_empty (π : emptyFamily.Element) (A : Form EmptyThreeManifold) :
    A ∈ criticalSet emptyFamily π ∧ IsIrreducible emptyModel A :=
  ⟨⟨fun _ => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩, form_eq _ _⟩,
    fun _ _ _ => Or.inl (funext fun x => isEmptyElim x)⟩

/-- The class of the empty manifold. -/
def emptyClass (π : emptyFamily.Element) : IrreducibleCriticalClass emptyFamily π :=
  .mk ⟨0, mem_criticalSet_empty π 0⟩

/-- It is the only one. -/
theorem eq_emptyClass (π : emptyFamily.Element) (a : IrreducibleCriticalClass emptyFamily π) :
    a = emptyClass π :=
  Subtype.ext <| Quot.inductionOn a.1 fun _ => congrArg (Quot.mk _) (Subtype.ext (form_eq _ _))

/-- Orientation data on the empty manifold. -/
def emptyOrientationData (π : emptyFamily.Element) : OrientationData emptyFamily π where
  representative a := ⟨0, ⟨0, mem_criticalSet_empty π 0⟩, rfl, (eq_emptyClass π a).symm⟩
  orientation _ := ⟨⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩,
    ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
      fun _ _ _ => funext fun i => i.elim0, fun f hf _ =>
        ⟨(f, fun i => i.elim0), ⟨hf, Prod.ext (pairPath_eq _ _) (funext fun i => i.elim0)⟩,
          fun _ _ => Prod.ext (pairPath_eq _ _) (funext fun i => i.elim0)⟩⟩⟩

end InstantonFloer.Closed
