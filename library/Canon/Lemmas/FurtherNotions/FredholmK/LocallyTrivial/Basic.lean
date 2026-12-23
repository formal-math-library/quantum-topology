import Canon.FurtherNotions.TwistedFredholm

/-!
# Locally trivial twisted Hilbert bundles

Graded Hilbert bundles that are locally trivial and on which the group acts continuously on the
total space, and the group of their families of odd Fredholm operators, with the topology of Atiyah
and Segal: the operators are continuous on the total space, and their squares less one in the norm.

## Main definitions

* `FurtherNotions.LocalHilbertBundle`: locally trivial twisted graded Hilbert bundles.
* `FurtherNotions.LocalHilbertBundle.OddFredholm`: families of odd Fredholm operators on them.
* `FurtherNotions.LocalFredholmK`: the group of these families.
-/

noncomputable section

open KTheory Bundle Topology
open scoped InnerProductSpace

/-- The twisting on the set of points of the space, without its topology. -/
def KTheory.EquivariantTwist.discrete (τ : EquivariantTwist) : EquivariantTwist where
  space := τ.space
  topology := ⊥
  sym := τ.sym
  antilinearSign := τ.antilinearSign
  paritySign := τ.paritySign
  extension := τ.extension
  act g := @ContinuousMap.mk _ _ ⊥ ⊥ (τ.act g) continuous_bot
  act_one := τ.act_one
  act_mul := τ.act_mul
  kernel := τ.kernel
  act_kernel := τ.act_kernel
  lift := τ.lift
  rightHom_lift := τ.rightHom_lift
  scalar n := @ContinuousMap.mk _ _ ⊥ _ (τ.scalar n) continuous_bot
  scalar_mul := τ.scalar_mul
  normal := τ.normal
  antilinearSign_kernel := τ.antilinearSign_kernel
  paritySign_kernel := τ.paritySign_kernel
  conj_lift := τ.conj_lift
  scalar_conj := τ.scalar_conj

instance (τ : KTheory.EquivariantTwist) : DiscreteTopology τ.discrete.space := ⟨rfl⟩

namespace FurtherNotions

/-- The total space over `X` with the fibre `V` over every point, without a topology. -/
abbrev Total (X V : Type) : Type := TotalSpace ℂ fun _ : X => V

/-- Unitary maps of the fibres that identify the topology of the total space with the product
topology over an open set. -/
structure IsUnitaryChart {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [TopologicalSpace (Total X V)] (U : Set X) (φ : X → V ≃ₗᵢ[ℂ] V) :
    Prop where
  isOpen : IsOpen U
  nhds_eq : ∀ p : Total X V, p.proj ∈ U →
    𝓝 p = (𝓝 (p.proj, φ p.proj p.snd)).comap fun q => (q.proj, φ q.proj q.snd)

variable {τ : EquivariantTwist}

variable (τ) in
/-- A locally trivial graded Hilbert bundle twisted by `(φ, τ, c)`.  All its fibres are one Hilbert
space, and the total space has a topology which up to unitary maps of the fibres is locally the
product topology.  The action and the gradation are continuous on the total space. -/
structure LocalHilbertBundle extends TwistedHilbertBundle τ.discrete where
  /-- The topology of the total space. -/
  [topology : TopologicalSpace (Total τ.space fiber)]
  /-- The bundle is locally trivial. -/
  exists_chart : ∀ x, ∃ U φ, x ∈ U ∧ IsUnitaryChart (X := τ.space) (V := fiber) U φ
  /-- The action is continuous. -/
  continuous_op : ∀ e, Continuous fun p : Total τ.space fiber =>
    (⟨τ.act (τ.extension.ext.rightHom e) p.proj, op e p.proj p.snd⟩ : Total τ.space fiber)
  /-- The gradation is continuous. -/
  continuous_grading : Continuous fun p : Total τ.space fiber =>
    (⟨p.proj, grading p.proj p.snd⟩ : Total τ.space fiber)

instance (E : LocalHilbertBundle τ) : TopologicalSpace (Total τ.space E.fiber) := E.topology

namespace LocalHilbertBundle

/-- A family of operators with a parameter is continuous on the total space, and its square less one
is norm continuous in charts. -/
structure IsContinuous (E : LocalHilbertBundle τ) {T : Type} [TopologicalSpace T]
    (F : T → τ.space → E.fiber →L[ℂ] E.fiber) : Prop where
  continuous : Continuous fun p : T × Total τ.space E.fiber =>
    (⟨p.2.proj, F p.1 p.2.proj p.2.snd⟩ : Total τ.space E.fiber)
  continuousAt_sq : ∀ t x, ∃ U φ, x ∈ U ∧ IsUnitaryChart (V := E.fiber) U φ ∧
    ContinuousAt (fun p : T × τ.space =>
      (φ p.2).conjStarAlgEquiv (F p.1 p.2 * F p.1 p.2 - 1)) (t, x)

/-- A continuous equivariant family of odd self-adjoint Fredholm operators on a locally trivial
bundle. -/
structure OddFredholm (E : LocalHilbertBundle τ) extends
    E.toTwistedHilbertBundle.OddFredholm where
  /-- It is continuous. -/
  isContinuous : E.IsContinuous fun _ : Unit => toFun

end LocalHilbertBundle

variable (τ) in
/-- A locally trivial twisted graded Hilbert bundle with a family of odd Fredholm operators. -/
structure LocalFredholm where
  /-- The bundle. -/
  bundle : LocalHilbertBundle τ
  /-- The operators. -/
  operator : bundle.OddFredholm

namespace LocalFredholm

/-- Two families on one bundle are homotopic if a continuous path of families joins them. -/
def Homotopic (P Q : LocalFredholm τ) : Prop :=
  ∃ (E : LocalHilbertBundle τ) (F : unitInterval → E.OddFredholm),
    E.IsContinuous (fun t => (F t).toFun) ∧ P = ⟨E, F 0⟩ ∧ Q = ⟨E, F 1⟩

/-- `P` is a direct sum of `Q` and `R`: unitary maps that are continuous on the total space carry
the actions, the gradations and the operators to those of the two summands. -/
def IsDirectSum (P Q R : LocalFredholm τ) : Prop :=
  ∃ f : τ.space → P.bundle.fiber →L[ℂ] WithLp 2 (Q.bundle.fiber × R.bundle.fiber),
    (∀ x, Function.Surjective (f x) ∧ ∀ v, ‖f x v‖ = ‖v‖) ∧
    (Continuous fun p : Total τ.space P.bundle.fiber =>
      (⟨p.proj, (f p.proj p.snd).fst⟩ : Total τ.space Q.bundle.fiber)) ∧
    (Continuous fun p : Total τ.space P.bundle.fiber =>
      (⟨p.proj, (f p.proj p.snd).snd⟩ : Total τ.space R.bundle.fiber)) ∧
    (∀ e x v, f (τ.act (τ.extension.ext.rightHom e) x) (P.bundle.op e x v) =
      WithLp.toLp 2 (Q.bundle.op e x (f x v).fst, R.bundle.op e x (f x v).snd)) ∧
    (∀ x v, f x (P.bundle.grading x v) =
      WithLp.toLp 2 (Q.bundle.grading x (f x v).fst, R.bundle.grading x (f x v).snd)) ∧
    ∀ x v, f x (P.operator.toFun x v) =
      WithLp.toLp 2 (Q.operator.toFun x (f x v).fst, R.operator.toFun x (f x v).snd)

variable (τ) in
/-- The relations of the group of Fredholm families. -/
def relations : AddSubgroup (FreeAbelianGroup (LocalFredholm τ)) :=
  AddSubgroup.closure
    ({a | ∃ P Q : LocalFredholm τ, P.Homotopic Q ∧ a = .of P - .of Q} ∪
      {a | ∃ P Q R : LocalFredholm τ, P.IsDirectSum Q R ∧ a = .of P - .of Q - .of R} ∪
      {a | ∃ P : LocalFredholm τ,
        (∀ x, P.operator.toFun x * P.operator.toFun x = 1) ∧ a = .of P})

end LocalFredholm

variable (τ) in
/-- The group of families of odd Fredholm operators on locally trivial bundles. -/
def LocalFredholmK : Type 1 :=
  FreeAbelianGroup (LocalFredholm τ) ⧸ LocalFredholm.relations τ

instance : AddCommGroup (LocalFredholmK τ) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup (LocalFredholm τ) ⧸ LocalFredholm.relations τ))

/-- The class of a family. -/
def LocalFredholmK.mk (P : LocalFredholm τ) : LocalFredholmK τ :=
  QuotientAddGroup.mk (FreeAbelianGroup.of P)

end FurtherNotions
