/-
The stabiliser of an irreducible `SU(2)`-connection and the connected components of the manifold.
-/
import Canon.Lemmas.Gauge.Irreducible
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The stabiliser of an irreducible `SU(2)`-connection

Over a locally connected manifold `M`, a choice of a sign for each connected component gives a
gauge transformation with values `1` and `-1`.  The gauge transformations fixing an irreducible
`SU(2)`-connection are exactly these, so that the stabiliser is in bijection with the functions
from the set of connected components of `M` to `{1, -1}`: it is `(±1)^n` when `M` has `n`
components.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- Two gauge transformations with the same values are equal. -/
theorem GaugeTransformation.ext_apply {g k : GaugeTransformation I M G} (h : ∀ x, g x = k x) :
    g = k := by
  cases g
  cases k
  congr
  exact funext h

/-- The complex `2 × 2` matrix `1` or `-1` of a sign. -/
def signMatrix (ε : ℤˣ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((ε : ℤ) : Matrix (Fin 2) (Fin 2) ℂ)

/-- The matrix of the sign `1` is the identity matrix. -/
theorem signMatrix_one : signMatrix 1 = 1 := by
  simp [signMatrix]

/-- The matrix of the sign `-1` is minus the identity matrix. -/
theorem signMatrix_neg_one : signMatrix (-1) = -1 := by
  simp [signMatrix]

/-- The matrix of a sign is `1` or `-1`. -/
theorem signMatrix_eq_one_or (ε : ℤˣ) : signMatrix ε = 1 ∨ signMatrix ε = -1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl signMatrix_one
  · exact Or.inr signMatrix_neg_one

/-- The identity matrix of size two and its opposite are different. -/
theorem one_ne_neg_one_matrix : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1 := fun h1 => by
  have h00 := congrFun (congrFun h1 0) 0
  rw [Matrix.neg_apply, Matrix.one_apply_eq] at h00
  norm_num at h00

/-- The matrix of a sign determines the sign. -/
theorem signMatrix_injective : Function.Injective signMatrix := by
  intro ε ε' h
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · rfl
  · rw [signMatrix_one, signMatrix_neg_one] at h
    exact absurd h one_ne_neg_one_matrix
  · rw [signMatrix_one, signMatrix_neg_one] at h
    exact absurd h.symm one_ne_neg_one_matrix
  · rfl

/-- The matrix of a sign lies in `SU(2)`. -/
theorem signMatrix_mem (ε : ℤˣ) : signMatrix ε ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rcases signMatrix_eq_one_or ε with h | h
  · rw [h]
    exact one_mem _
  · rw [h]
    exact neg_one_mem_specialUnitaryGroup_two

/-- Over a locally connected manifold, the `SU(2)` gauge transformation given by a sign for each
connected component: its value at `x` is `1` or `-1`, the sign of the component of `x`. -/
def GaugeTransformation.ofSigns [LocallyConnectedSpace M] (ε : ConnectedComponents M → ℤˣ) :
    GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ) where
  toFun := fun x => signMatrix (ε (ConnectedComponents.mk x))
  smooth' := fun x => by
    have hloc : (fun y : M => signMatrix (ε (ConnectedComponents.mk y))) =ᶠ[nhds x]
        fun _ => signMatrix (ε (ConnectedComponents.mk x)) := by
      filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))]
        with y hy
      rw [ConnectedComponents.coe_eq_coe'.mpr hy]
    exact contMDiffAt_const.congr_of_eventuallyEq hloc
  mem' := fun x => signMatrix_mem _
  isUnit' := fun x => (isUnit_and_inverse_mem_specialUnitaryGroup (signMatrix_mem _)).1
  inverse_mem' := fun x => (isUnit_and_inverse_mem_specialUnitaryGroup (signMatrix_mem _)).2

/-- The gauge transformation given by a sign for each component is locally constant. -/
theorem GaugeTransformation.isLocallyConstant_ofSigns [LocallyConnectedSpace M]
    (ε : ConnectedComponents M → ℤˣ) :
    IsLocallyConstant (GaugeTransformation.ofSigns (I := I) ε).toFun := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
  change signMatrix (ε (ConnectedComponents.mk y)) = signMatrix (ε (ConnectedComponents.mk x))
  rw [ConnectedComponents.coe_eq_coe'.mpr hy]

/-- The gauge transformation given by a sign for each component fixes every `SU(2)`-connection. -/
theorem GaugeTransformation.ofSigns_carries [LocallyConnectedSpace M]
    (ε : ConnectedComponents M → ℤˣ) (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    (GaugeTransformation.ofSigns ε).Carries A A :=
  GaugeTransformation.carries_self_of_isLocallyConstant _ A
    (GaugeTransformation.isLocallyConstant_ofSigns ε) fun x h _ => by
      change signMatrix (ε (ConnectedComponents.mk x)) * h =
        h * signMatrix (ε (ConnectedComponents.mk x))
      rcases signMatrix_eq_one_or (ε (ConnectedComponents.mk x)) with h1 | h1
      · rw [h1, one_mul, mul_one]
      · rw [h1, neg_one_mul, mul_neg_one]

open Classical in
/-- Over a locally connected manifold, the gauge transformations fixing an irreducible
`SU(2)`-connection correspond to the families of signs indexed by the connected components of
the manifold: such a gauge transformation is `1` or `-1` on each component, and every choice of
signs occurs. -/
def Connection.stabilizerEquivSigns [LocallyConnectedSpace M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (hA : A.IsIrreducible) :
    {g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ) // g.Carries A A} ≃
      (ConnectedComponents M → ℤˣ) where
  toFun g := Quotient.lift (fun x : M => if g.1 x = 1 then (1 : ℤˣ) else -1) fun a b hab => by
    have hloc : IsLocallyConstant g.1.toFun := ((hA g.1).mp g.2).1
    have hmem : a ∈ connectedComponent b := by
      have h1 : connectedComponent a = connectedComponent b := hab
      rw [← h1]
      exact mem_connectedComponent
    have hgab : g.1 a = g.1 b :=
      hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hmem
        mem_connectedComponent
    simp only [hgab]
  invFun ε := ⟨GaugeTransformation.ofSigns ε, GaugeTransformation.ofSigns_carries ε A⟩
  left_inv g := by
    refine Subtype.ext (GaugeTransformation.ext_apply fun x => ?_)
    have hval : g.1 x = 1 ∨ g.1 x = -1 :=
      (forall_commute_specialUnitaryGroup_iff (g.1.mem' x)).mp (((hA g.1).mp g.2).2 x)
    change signMatrix (if g.1 x = 1 then (1 : ℤˣ) else -1) = g.1 x
    rcases hval with h1 | h1
    · rw [if_pos h1, signMatrix_one, h1]
    · rw [if_neg (by rw [h1]; exact one_ne_neg_one_matrix.symm), signMatrix_neg_one, h1]
  right_inv ε := by
    funext c
    induction c using Quotient.inductionOn with
    | h x =>
      change (if signMatrix (ε (ConnectedComponents.mk x)) = 1 then (1 : ℤˣ) else -1) =
        ε (ConnectedComponents.mk x)
      rcases Int.units_eq_one_or (ε (ConnectedComponents.mk x)) with h1 | h1
      · rw [h1, if_pos signMatrix_one]
      · rw [h1, if_neg (by rw [signMatrix_neg_one]; exact one_ne_neg_one_matrix.symm)]

/-- Over a locally connected manifold with finitely many connected components, the stabiliser of
an irreducible `SU(2)`-connection has `2 ^ n` elements, where `n` is the number of connected
components: it is the group `(±1)^n`. -/
theorem Connection.card_stabilizer_of_isIrreducible [LocallyConnectedSpace M]
    [Finite (ConnectedComponents M)]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (hA : A.IsIrreducible) :
    Nat.card {g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ) //
      g.Carries A A} = 2 ^ Nat.card (ConnectedComponents M) := by
  rw [Nat.card_congr (A.stabilizerEquivSigns hA), Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

end Gauge
