/-
The operator `∂̄ + ∂̄*` over a four-orbifold with ends, from the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndFields
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoForms

/-!
# The operator `∂̄ + ∂̄*` from the linearised equation

The values of the linearised equation of instantons with gauge fixing are pairs of a function and a
self-dual two-form.  Its complex linear part mixes the functions and the multiples of the Kähler
form.  The operator `∂̄ + ∂̄*` has the functions of the equation itself and is complex linear, so it
is another complex linear operator which differs from the equation by a term of order zero.  Its
limits at the ends of a four-orbifold arise in the same way from those of the equation.

## Main definitions

* `FurtherProofs.Orbifold.functionPart`: the function of a pair.
* `FurtherProofs.Orbifold.SliceDatum.functionPart`: the same over a slice.
* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.dolbeaultPart`,
  `FurtherProofs.Orbifold.SliceDatum.UnitForm.dolbeaultPart`: the operator and its limits.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAtEnds.dolbeaultPart_mem`: **the limits.**
-/

open scoped BoundedContinuousFunction Manifold Quaternion RealInnerProductSpace Topology
open Filter MeasureTheory Set UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm IsSplitting core imaginaryPart scalarPart toForm
  toForm_imaginaryPart)

/-- The function of a pair of a function and a self-dual two-form, as such a pair. -/
def functionPart : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L scalarPart ∘L toForm.toContinuousLinearMap

theorem toForm_functionPart (a : ImaginaryForm 4) :
    toForm (functionPart a) = scalarPart (toForm a) := by
  refine toForm_imaginaryPart (a := scalarPart (toForm a)) fun i => ?_
  rw [InstantonKnot.scalarPart_apply]
  exact Fin.cases (InstantonKnot.re_toForm a 0) (fun _ => rfl) i

theorem inner_functionPart (a b : ImaginaryForm 4) :
    ⟪functionPart a, b⟫ = ⟪a, functionPart b⟫ := by
  rw [← toForm.inner_map_map, ← toForm.inner_map_map, toForm_functionPart, toForm_functionPart,
    InstantonKnot.scalarPart_apply, InstantonKnot.scalarPart_apply, PiLp.inner_apply,
    PiLp.inner_apply]
  simp [Fin.sum_univ_succ]

private theorem fieldMulL_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}
    {G : Lp (ImaginaryForm 4) 2 μ →L[ℝ] Lp (ImaginaryForm 4) 2 μ}
    (hG : ∀ f, G f =ᵐ[μ] fun x => A (f x)) :
    fieldMulL μ (fun _ => A) (memLp_top_const A) = G :=
  ContinuousLinearMap.ext fun f => Lp.ext <|
    (coeFn_fieldMulL (memLp_top_const A) f).trans (hG f).symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- The complex linear part of an operator to which a part of its difference with its own complex
linear part is added. -/
private theorem complexPart_add_comp_sub {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : X →L[ℝ] X} {B : Y →L[ℝ] Y}
    (hA : A ∘L A = -.id ℝ X) (hB : B ∘L B = -.id ℝ Y) (L : X →L[ℝ] Y) (p : Y →L[ℝ] Y) :
    PropertyP.complexPart A B (L + (2 : ℝ) • p ∘L (L - PropertyP.complexPart A B L)) =
      PropertyP.complexPart A B L +
        (p + B ∘L p ∘L B) ∘L (L - PropertyP.complexPart A B L) := by
  ext x : 1
  have h1 : A (A x) = -x := DFunLike.congr_fun hA x
  have h2 (y : Y) : B (B y) = -y := DFunLike.congr_fun hB y
  simp only [PropertyP.complexPart, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
    smul_apply, map_add, map_sub, map_smul, map_neg, h1, h2]
  module

/-- A complex linear part is its own complex linear part. -/
private theorem comp_eq_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p c k : X →L[ℝ] X} (hp : p ∘L p = -.id ℝ X) (hk : p ∘L c - c ∘L p = k) :
    (1 / 2 : ℝ) • (c - p ∘L c ∘L p - p ∘L k) = c := by
  subst hk
  ext x
  have h1 (y : X) : p (p y) = -y := DFunLike.congr_fun hp y
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub, h1]
  module

namespace SliceDatum

variable (N : SliceDatum J)

/-- A term of order zero to which a part of its difference with another one is added. -/
private theorem line_add_comp_sub {N : SliceDatum J} (a β γ : N.ZeroTerm) :
    N.line (.const ℝ (β + a ∘L (β - γ))) = N.line (.const ℝ β) +
      N.valueTerm (.const ℝ a) ∘L (N.line (.const ℝ β) - N.line (.const ℝ γ)) := by
  have h1 (b c : N.ZeroTerm) : N.line (.const ℝ (b + c)) = N.line (.const ℝ b) +
      N.valueTerm (.const ℝ c) ∘L N.bundle.cylinder.imaginaryForms.jetValue :=
    line_add (.const ℝ b) (.const ℝ c)
  have h2 := h1 γ (β - γ)
  have h3 : N.valueTerm (.const ℝ (a ∘L (β - γ))) =
      N.valueTerm (.const ℝ a) ∘L N.valueTerm (.const ℝ (β - γ)) := valueTerm_comp fun _ => rfl
  rw [add_sub_cancel] at h2
  rw [h1, h2, h3, add_sub_cancel_left]
  rfl

/-- The function of a pair over a slice, as such a pair. -/
def functionPart : N.ZeroTerm :=
  (exists_zeroTerm (N := N) (Y := fun _ => Orbifold.functionPart) aestronglyMeasurable_const
    (C := ‖Orbifold.functionPart‖₊) (.of_forall fun _ => le_rfl)).choose

theorem coeFn_valueTerm_functionPart (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N.valueTerm (.const ℝ N.functionPart) f =ᵐ[N.frame.cylinder.volume]
      fun p => Orbifold.functionPart (f p) :=
  (exists_zeroTerm (N := N) (Y := fun _ => Orbifold.functionPart) aestronglyMeasurable_const
    (C := ‖Orbifold.functionPart‖₊) (.of_forall fun _ => le_rfl)).choose_spec.2.1 f

theorem inner_functionPart (x y : Completion (SmoothSection N.bundle.imaginaryPairs)) :
    ⟪N.functionPart x, y⟫ = ⟪x, N.functionPart y⟫ :=
  (exists_zeroTerm (N := N) (Y := fun _ => Orbifold.functionPart) aestronglyMeasurable_const
    (C := ‖Orbifold.functionPart‖₊) (.of_forall fun _ => le_rfl)).choose_spec.2.2
      (.of_forall fun _ => Orbifold.inner_functionPart) x y

variable {N}

/-- **The limit of the operator `∂̄ + ∂̄*`** if the linearised equation has the limit `β`. -/
def UnitForm.dolbeaultPart (v : N.UnitForm) (β : N.ZeroTerm) : N.ZeroTerm :=
  v.complexPart (β + (2 : ℝ) • N.functionPart ∘L (β - v.complexPart β))

/-- The limit of the operator `∂̄ + ∂̄*` is complex linear. -/
theorem UnitForm.complexPart_dolbeaultPart (v : N.UnitForm) (β : N.ZeroTerm) :
    v.complexPart (v.dolbeaultPart β) = v.dolbeaultPart β :=
  comp_eq_self v.product_comp_self (v.product_comp_complexPart _)

private theorem line_complexPart_eq (v : N.UnitForm) (β : N.ZeroTerm) :
    N.line (.const ℝ (v.complexPart β)) =
      PropertyP.complexPart v.jetStructure v.lpStructure (N.line (.const ℝ β)) :=
  ContinuousLinearMap.ext fun K => (v.line_complexPart β K).trans (by rw [one_div]; rfl)

private theorem line_add_smul_comp_sub (a β γ : N.ZeroTerm) :
    N.line (.const ℝ (β + (2 : ℝ) • a ∘L (β - γ))) = N.line (.const ℝ β) +
      (2 : ℝ) • N.valueTerm (.const ℝ a) ∘L (N.line (.const ℝ β) - N.line (.const ℝ γ)) := by
  have h1 : N.valueTerm (.const ℝ ((2 : ℝ) • a)) = (2 : ℝ) • N.valueTerm (.const ℝ a) :=
    valueTerm_smul 2 (.const ℝ a)
  refine (line_add_comp_sub ((2 : ℝ) • a) β γ).trans ?_
  rw [h1]
  rfl

/-- The operator over the cylinder with this limit, by the linearised equation and its complex
linear part. -/
theorem UnitForm.line_dolbeaultPart (v : N.UnitForm) (β : N.ZeroTerm) :
    N.line (.const ℝ (v.dolbeaultPart β)) = N.line (.const ℝ (v.complexPart β)) +
      (N.valueTerm (.const ℝ N.functionPart) +
        v.lpStructure ∘L N.valueTerm (.const ℝ N.functionPart) ∘L v.lpStructure) ∘L
          (N.line (.const ℝ β) - N.line (.const ℝ (v.complexPart β))) := by
  rw [dolbeaultPart, line_complexPart_eq, line_add_smul_comp_sub, line_complexPart_eq]
  exact complexPart_add_comp_sub v.jetStructure_comp_self
    (ContinuousLinearMap.ext v.valueTerm_valueTerm) _ _

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace QuaternionBundle

/-- **The operator `∂̄ + ∂̄*`** if `L` is the linearised equation without a perturbation. -/
def TwoForm.dolbeaultPart (w : F.TwoForm)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  w.complexPart (L + (2 : ℝ) • functionPart.compLpL 2 T.volume ∘L (L - w.complexPart L))

/-- The operator `∂̄ + ∂̄*` is complex linear. -/
theorem TwoForm.dolbeaultPart_comp_jetStructure (w : F.TwoForm)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    w.dolbeaultPart L ∘L w.jetStructure = w.lpStructure ∘L w.dolbeaultPart L :=
  w.complexPart_comp_jetStructure _

/-- The operator `∂̄ + ∂̄*` and the complex linear part of the equation. -/
theorem TwoForm.dolbeaultPart_eq (w : F.TwoForm)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    w.dolbeaultPart L = w.complexPart L + (functionPart.compLpL 2 T.volume +
      w.lpStructure ∘L functionPart.compLpL 2 T.volume ∘L w.lpStructure) ∘L
        (L - w.complexPart L) :=
  complexPart_add_comp_sub w.jetStructure_comp_self w.lpStructure_comp_self L _

namespace Ends

variable [T2Space M] {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {β γ : ∀ k, (N k).ZeroTerm}
  {L C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}

/-- Operators which are changed by a constant map of the difference of two others. -/
private theorem add_comp_sub_mem {A : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}
    {a : ∀ k, (N k).ZeroTerm} (ha : ∀ k f, (N k).valueTerm (.const ℝ (a k)) f
      =ᵐ[(N k).frame.cylinder.volume] fun p => A (f p))
    (hL : L ∈ W.operators β) (hC : C ∈ W.operators γ) :
    L + A.compLpL 2 T.volume ∘L (L - C) ∈ W.operators fun k => β k + a k ∘L (β k - γ k) := by
  refine ⟨?_, fun k => ?_⟩
  · filter_upwards [hL.1, hC.1] with r h1 h2
    have h3 : (L + A.compLpL 2 T.volume ∘L (L - C) - F.principalPart) ∘L core W.pieces r =
        (L - F.principalPart) ∘L core W.pieces r + A.compLpL 2 T.volume ∘L
          ((L - F.principalPart) ∘L core W.pieces r -
            (C - F.principalPart) ∘L core W.pieces r) := by
      ext K : 1
      simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, map_sub]
      abel
    rw [h3]
    exact add_mem h1 (PropertyP.comp_mem_approximable _ (sub_mem h1 h2))
  · have h1 := (hL.2 k).add (W.isEndSystem.isSplitting_fieldMulL (k := k) _ _
      ((hL.2 k).sub (hC.2 k)) (Y := fun _ _ => A) (Y₁ := fun _ => A) (Y₂ := fun _ => A)
      (fun _ => memLp_top_const A) (memLp_top_const A) (memLp_top_const A) (fun _ => le_rfl)
      (.of_forall fun _ _ _ => rfl) (.of_forall fun _ _ _ => rfl))
    rw [fieldMulL_const (A.coeFn_compLpL (μ := T.volume))] at h1
    have h2 := SliceDatum.line_add_comp_sub (a k) (β k) (γ k)
    rw [← fieldMulL_const (ha k)] at h2
    refine (congrArg (IsSplitting atTop (W.pieces k) _) ?_).mp h1
    exact ContinuousLinearMap.ext fun u => Prod.ext rfl (DFunLike.congr_fun h2 u.2).symm

/-- **The limits of the operator `∂̄ + ∂̄*`.** -/
theorem IsAtEnds.dolbeaultPart_mem {v : ∀ k, (N k).UnitForm} {w : F.TwoForm}
    (hw : W.IsAtEnds v w) (hL : L ∈ W.operators β) :
    w.dolbeaultPart L ∈ W.operators fun k => (v k).dolbeaultPart (β k) := by
  have h1 := add_comp_sub_mem (A := (2 : ℝ) • functionPart) (a := fun k => (2 : ℝ) •
    (N k).functionPart) (fun k f => ?_) hL (hw.complexPart_mem hL)
  · rw [ContinuousLinearMap.smul_compLpL] at h1
    exact hw.complexPart_mem h1
  · have h1 := DFunLike.congr_fun
      (SliceDatum.valueTerm_smul (N := N k) 2 (.const ℝ (N k).functionPart)) f
    filter_upwards [Lp.coeFn_smul (2 : ℝ) ((N k).valueTerm (.const ℝ (N k).functionPart) f),
      (N k).coeFn_valueTerm_functionPart f] with p h2 h3
    exact (congrArg (fun g : Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume => g p) h1).trans
      (h2.trans (congrArg ((2 : ℝ) • ·) h3))

end Ends

end QuaternionBundle

end FurtherProofs.Orbifold
