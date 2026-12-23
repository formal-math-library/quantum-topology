/-
The lines of invariant sections for the trivial group.
-/
import Canon.Lemmas.ChernSimons.TrivialGroupData
import Canon.Lemmas.FurtherTheory.ChernSimons.InvariantValue

/-!
# Invariant sections for the trivial group

For the trivial group the value of an invariant section depends neither on the section of the bundle
nor on the extension of its boundary quotient, so the line of invariant sections is `ℂ` and a change
of the trivialisation is the multiplication by the value of an element of the Wess–Zumino–Witten line.
-/

open Bundle MulOpposite Manifold LieGroup
open FurtherTheory.BorderedField FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup

variable {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction Unit EG]
  {ξ : EG → BG} {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  (D : UniversalData (𝓡 0) Unit ξ lam) (W : BorderedField (𝓡 0) Unit)

variable {D W} in
/-- The value of an invariant section does not depend on the maps. -/
theorem value_eq_value (v : InvariantLine W D.form) {q q' : Section W} (Γ : q.Extension)
    (Γ' : q'.Extension) : v.value q Γ = v.value q' Γ' := by
  obtain rfl : q = q' := by
    have h : q.toFun = q'.toFun := funext fun y => by
      obtain ⟨g, hg⟩ := W.bundle.exists_smul_eq ((q.proj_toFun y).trans (q'.proj_toFun y).symm)
      rwa [Subsingleton.elim g 1, op_one, one_smul] at hg
    cases q
    cases q'
    congr
    exact Subsingleton.elim _ _
  exact congrArg (v.value q) (Subtype.ext (Subsingleton.elim _ _))

/-- The line of invariant sections is `ℂ`, by the values. -/
theorem exists_invariantEquiv : ∃ e : ℂ ≃ₗᵢ[ℂ] InvariantLine W D.form,
    ∀ (x : ℂ) (q : Section W) (Γ : q.Extension), (e x).value q Γ = x := by
  obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection W
  let q : Section W := ⟨f, hf, hfp, fun _ => 1, fun x => by rw [hfi, op_one, one_smul]⟩
  let Γ : q.Extension := ⟨fun _ => 1, contMDiff_const, rfl⟩
  obtain ⟨e, he⟩ := InvariantLine.exists_value_equiv (P := D.form) Γ
  exact ⟨e.symm, fun x q' Γ' => (value_eq_value _ Γ' Γ).trans
    ((he _).symm.trans (e.apply_symm_apply x))⟩

/-- The identification of the line of invariant sections with `ℂ`. -/
def invariantEquiv : ℂ ≃ₗᵢ[ℂ] InvariantLine W D.form :=
  (exists_invariantEquiv D W).choose

/-- Its values. -/
theorem value_invariantEquiv (x : ℂ) (q : Section W) (Γ : q.Extension) :
    (invariantEquiv D W x).value q Γ = x :=
  (exists_invariantEquiv D W).choose_spec x q Γ

/-- Constant values depend smoothly on the connection and the trivialisation. -/
theorem isSmoothFamily_invariantEquiv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : V → W.bundle.connections (𝓡 0) W.IQ W.isSmooth) (r : V → BoundarySection W) (x : ℂ) :
    InvariantLine.IsSmoothFamily fun v => invariantEquiv D (withData W (η v) (r v)) x :=
  fun q Γ _ _ => by
    simp only [value_invariantEquiv]
    exact contDiff_const

variable {W} (δ δ' δ'' : W.circles.carrier → Unit)

/-- The constant map to the trivial group as an extension. -/
def constExtension : Extension (𝓡 0) W.IY W.incl δ :=
  ⟨fun _ => 1, contMDiff_const, Subsingleton.elim _ _⟩

/-- The product of the value of an element of the Wess–Zumino–Witten line and a number. -/
def change : ↥(line D.form W.orientation W.incl δ) →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun κ x => κ.1 (constExtension δ) * x) (fun _ _ _ => add_mul _ _ _)
    (fun _ _ _ => mul_assoc _ _ _) (fun _ _ _ => mul_add _ _ _) fun _ _ _ => mul_left_comm _ _ _

variable {D δ δ' δ''}

/-- It is an isometry from the tensor product. -/
theorem norm_change (κ : line D.form W.orientation W.incl δ) (x : ℂ) :
    ‖change D δ κ x‖ = ‖κ‖ * ‖x‖ :=
  (norm_mul _ _).trans (congrArg (· * ‖x‖) (norm_line_apply κ _))

/-- At sections it is the multiplication of the Wess–Zumino–Witten lines. -/
theorem isProduct_change {η : W.bundle.connections (𝓡 0) W.IQ W.isSmooth}
    {r r' : BoundarySection W} (κ : line D.form W.orientation W.incl δ) (x : ℂ)
    (q : Section (withData W η r)) (q' : Section (withData W η r')) :
    IsProduct D.form κ ((invariantEquiv D (withData W η r) x).eval q)
      ((invariantEquiv D (withData W η r') (change D δ κ x)).eval q') := by
  refine ⟨Subsingleton.elim _ _, fun Γ₁ Γ₂ Γ y _ => ?_⟩
  refine Eq.trans (b := 1 * (κ.1 Γ₁ * x)) ((value_invariantEquiv D _ _ q' Γ).trans ?_)
    (congrArg₂ (· * ·) (phase_gaugeForm_const D.form _ 1 y.chain).symm
      (congrArg (κ.1 Γ₁ * ·) (value_invariantEquiv D _ x q Γ₂).symm))
  rw [one_mul, show Γ₁ = constExtension δ from Subtype.ext (Subsingleton.elim _ _)]
  rfl

/-- Changes compose. -/
theorem change_change {κ : line D.form W.orientation W.incl δ}
    {κ' : line D.form W.orientation W.incl δ'} {κ'' : line D.form W.orientation W.incl δ''}
    (h : IsProduct D.form κ' κ κ'') (x : ℂ) :
    change D δ' κ' (change D δ κ x) = change D δ'' κ'' x := by
  have h1 : κ''.1 (constExtension δ'') = κ'.1 (constExtension δ') * κ.1 (constExtension δ) := by
    obtain ⟨i⟩ := W.nonempty_index
    refine (h.2 (constExtension δ') (constExtension δ) _ i.surface
      (Subsingleton.elim _ _)).trans ?_
    exact (congrArg (· * _) (phase_gaugeForm_const D.form _ 1 i.surface.chain)).trans (one_mul _)
  show κ'.1 _ * (κ.1 _ * x) = κ''.1 _ * x
  rw [h1, mul_assoc]

end ChernSimons.TrivialGroup
