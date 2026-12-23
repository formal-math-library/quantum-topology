/-
Global forms of an atlas are the smooth forms on its manifold, with the exterior derivative.
-/
import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Canon.Lemmas.Links2.Proofs.HodgeTheory.Form
import Canon.Lemmas.Links2.Proofs.HodgeTheory.Space
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Adjoint
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Semidefinite

/-!
# Global forms and the exterior derivative

A global form of `HodgeRiemann.ChartAtlas` is a family of fields of forms on the charts that the
transitions respect.  Such families are the smooth differential forms on the manifold of the atlas,
and the exterior derivative taken chart by chart is the official one.

## Main definitions

* `Published2.Links.HodgeTheory.globalFormEquiv`: global forms as smooth forms on the manifold.

## Main results

* `Published2.Links.HodgeTheory.exteriorDerivative_smoothEquiv`: the exterior derivatives agree.
* `Published2.Links.HodgeTheory.mem_exact_iff`: the exact forms agree.
-/

open HodgeRiemann Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.HodgeTheory

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {k : ℕ}

theorem contDiffAt_trans {σ τ : ι} {z : Fin d → ℂ} (h : z ∈ X.dom σ τ) :
    ContDiffAt ℝ ∞ (X.trans σ τ) z :=
  X.contDiffAt_trans h

/-- The chain rule for the transitions. -/
theorem fderiv_trans_comp {σ τ υ : ι} {z : Fin d → ℂ} (h : z ∈ X.dom σ τ) (h' : z ∈ X.dom σ υ) :
    (fderiv ℝ (X.trans τ υ) (X.trans σ τ z)).comp (fderiv ℝ (X.trans σ τ) z) =
      fderiv ℝ (X.trans σ υ) z := by
  rw [← fderiv_comp z ((contDiffAt_trans (X.cocycle σ τ υ z h h').1).differentiableAt (by simp))
    ((contDiffAt_trans h).differentiableAt (by simp))]
  refine EventuallyEq.fderiv_eq ?_
  filter_upwards [(X.isOpen_dom σ τ).mem_nhds h, (X.isOpen_dom σ υ).mem_nhds h'] with w hw hw'
  exact (X.cocycle σ τ υ w hw hw').2

/-- A form on the manifold read in the chart `σ`. -/
def inChart (η : Space X → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) (σ : ι) (y : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ :=
  (η (Space.mk σ y)).compContinuousLinearMap
    (fderiv ℝ (X.trans σ (Space.mk σ y : Space X).index) y)

theorem mem_dom_index (σ : ι) (y : Fin d → ℂ) : y ∈ X.dom σ (Space.mk σ y : Space X).index :=
  Space.mk_mem_range_iff.1 (Space.mem_range_mk_index _)

/-- The forms read in two charts correspond by pullback along the transition. -/
theorem inChart_trans (η : Space X → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) {σ τ : ι} {z : Fin d → ℂ}
    (h : z ∈ X.dom σ τ) :
    (inChart η τ (X.trans σ τ z)).compContinuousLinearMap (fderiv ℝ (X.trans σ τ) z) =
      inChart η σ z := by
  have hm := Space.mk_trans h
  have h' := mem_dom_index (X := X) σ z
  rw [inChart, inChart, hm, ← fderiv_trans_comp h h']
  rfl

theorem extChartAt_symm_apply (p : Space X) (y : Fin d → ℂ) :
    (extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm y = Space.mk p.index y :=
  rfl

theorem extChartAt_apply (p q : Space X) :
    extChartAt 𝓘(ℝ, Fin d → ℂ) p q = Space.chart X p.index q :=
  rfl

theorem extChartAt_target (p : Space X) : (extChartAt 𝓘(ℝ, Fin d → ℂ) p).target = univ := by
  rw [extChartAt, OpenPartialHomeomorph.extend_target]
  exact eq_univ_of_forall fun y => ⟨trivial, y, rfl⟩

/-- The official expression of a form in the preferred chart of a point. -/
theorem formInChartFin_eq (η : Space X → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) (p : Space X) :
    LieGroup.formInChartFin 𝓘(ℝ, Fin d → ℂ) η p = inChart η p.index := by
  funext y
  have hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) p).target := by
    rw [extChartAt_target]
    trivial
  rw [LieGroup.formInChartFin, DeRham.mfderivWithin_extChartAt_symm_eq_tangentCoordChange hy,
    tangentCoordChange_def, (extChartAt 𝓘(ℝ, Fin d → ℂ) p).right_inv hy, modelWithCornersSelf_coe,
    range_id, fderivWithin_univ]
  refine congrArg (ContinuousAlternatingMap.compContinuousLinearMap _) (EventuallyEq.fderiv_eq ?_)
  filter_upwards [(X.isOpen_dom _ _).mem_nhds (mem_dom_index (X := X) p.index y)] with w hw
  exact Space.chart_mk_of_mem hw

variable (k) in
/-- A family of fields of forms as a form of degree `k` on the manifold, read in the preferred chart
of every point. -/
def toSpaceForm (a : ι → (Fin d → ℂ) → Form d) (p : Space X) : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ :=
  formsEquiv d (a p.index (Space.chart X p.index p)) k

/-- Read in any chart, the form of a global family is the member of the family. -/
theorem inChart_toSpaceForm {a : ι → (Fin d → ℂ) → Form d} (ha : X.IsGlobal a) (σ : ι)
    (y : Fin d → ℂ) : inChart (toSpaceForm (X := X) k a) σ y = formsEquiv d (a σ y) k := by
  have h := mem_dom_index (X := X) σ y
  ext v
  rw [← ha.2 _ _ _ h, formsEquiv_pullback, inChart, toSpaceForm, Space.chart_mk_of_mem h]
  rfl

/-- A form on the manifold is smooth in the official sense exactly when it is smooth in all
charts. -/
theorem mem_smoothForms_iff {η : Space X → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ} :
    η ∈ DeRham.smoothForms 𝓘(ℝ, Fin d → ℂ) (Space X) k ↔ ∀ σ, ContDiff ℝ ∞ (inChart η σ) := by
  refine ⟨fun h σ => contDiff_iff_contDiffAt.2 fun y => ?_, fun h p => ?_⟩
  · set p : Space X := Space.mk σ y with hp
    have hy := mem_dom_index (X := X) σ y
    have h1 : ContDiffAt ℝ ∞ (inChart η p.index) (X.trans σ p.index y) := by
      rw [← formInChartFin_eq]
      have := h p
      rw [extChartAt_target] at this
      exact this.contDiffAt univ_mem
    have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (X.trans σ p.index)) y :=
      (contDiffAt_trans hy).fderiv_right (by simp)
    have h3 := Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp y
      ((h1.comp y (contDiffAt_trans hy)).prodMk h2)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(X.isOpen_dom _ _).mem_nhds hy] with w hw
    exact (inChart_trans η hw).symm
  · rw [formInChartFin_eq]
    exact (h p.index).contDiffOn

/-- A form read in the preferred chart of a point has there the value of the form. -/
theorem inChart_index (η : Space X → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) (p : Space X) :
    inChart η p.index (Space.chart X p.index p) = η p := by
  have hp : Space.mk p.index (Space.chart X p.index p) = p :=
    (Space.chart X p.index).left_inv p.mem_range_mk_index
  rw [inChart, hp, show X.trans p.index p.index = id from funext (X.trans_self _), fderiv_id]
  rfl

variable (X k) in
/-- **The global forms of an atlas are the smooth forms on its manifold**: a family of fields of
forms that the transitions respect is the expression of one smooth form in the charts. -/
def globalFormEquiv :
    X.globalGr k ≃ₗ[ℝ] DeRham.smoothForms 𝓘(ℝ, Fin d → ℂ) (Space X) k where
  toFun a := ⟨toSpaceForm k a.1, mem_smoothForms_iff.2 fun σ => by
    rw [show inChart (toSpaceForm k a.1) σ = fun y => formsEquiv d (a.1 σ y) k from
      funext (inChart_toSpaceForm a.2.1 σ)]
    exact (LinearMap.toContinuousLinearMap
      (LinearMap.proj k ∘ₗ (formsEquiv d).toLinearMap)).contDiff.comp (a.2.1.1 σ)⟩
  map_add' a b := Subtype.ext <| funext fun p => by
    show formsEquiv d (a.1 _ _ + b.1 _ _) k = _
    rw [map_add]
    rfl
  map_smul' r a := Subtype.ext <| funext fun p => by
    show formsEquiv d (r • a.1 _ _) k = _
    rw [map_smul]
    rfl
  invFun η := ⟨fun σ y => (gradedEquiv d k).symm (inChart η.1 σ y), ⟨fun σ => by
      have := (gradedEquiv d k).finiteDimensional
      exact (LinearMap.toContinuousLinearMap ((Form.gr d k).subtype ∘ₗ
        (gradedEquiv d k).symm.toLinearMap)).contDiff.comp (mem_smoothForms_iff.1 η.2 σ),
    fun σ τ z hz => by
      have hg : Form.pullback (fderiv ℝ (X.trans σ τ) z).toLinearMap
          ((gradedEquiv d k).symm (inChart η.1 τ (X.trans σ τ z)) : Form d) ∈ Form.gr d k :=
        Form.pullback_mem_gr _ (Subtype.property _)
      refine congrArg Subtype.val (a₁ := ⟨_, hg⟩) ((gradedEquiv d k).eq_symm_apply.2 ?_)
      ext v
      rw [gradedEquiv_apply, formsEquiv_pullback, formsEquiv_gradedEquiv_symm,
        ← inChart_trans η.1 hz]
      rfl⟩, fun σ z => Subtype.property _⟩
  left_inv a := Subtype.ext <| funext fun σ => funext fun y => by
    refine congrArg Subtype.val (a₂ := (⟨a.1 σ y, a.2.2 σ y⟩ : Form.gr d k)) ?_
    rw [LinearEquiv.symm_apply_eq]
    exact inChart_toSpaceForm a.2.1 σ y
  right_inv η := Subtype.ext <| funext fun p =>
    (formsEquiv_gradedEquiv_symm _).trans (inChart_index η.1 p)

/-- The expression in a chart of the form of a global family is the member of the family. -/
theorem inChart_globalFormEquiv (a : X.globalGr k) (σ : ι) (y : Fin d → ℂ) :
    inChart (globalFormEquiv X k a).1 σ y = formsEquiv d (a.1 σ y) k :=
  inChart_toSpaceForm a.2.1 σ y

variable (S : HodgeStar X)

/-- The spaces of global forms on which the Hodge theory works are the official smooth forms. -/
def smoothEquiv (k : ℕ) :
    S.Smooth k ≃ₗ[ℝ] DeRham.smoothForms 𝓘(ℝ, Fin d → ℂ) (Space X) k :=
  globalFormEquiv X k

/-- **The exterior derivative of the Hodge theory is the official exterior derivative** of smooth
forms on the manifold of the atlas, in every degree. -/
theorem exteriorDerivative_smoothEquiv (a : S.Smooth k) :
    DeRham.exteriorDerivative 𝓘(ℝ, Fin d → ℂ) (Space X) k (smoothEquiv S k a) =
      smoothEquiv S (k + 1) (S.diff rfl a) := by
  refine Subtype.ext (funext fun p => ?_)
  have ha := S.toForm_mem a
  show extDerivWithin (LieGroup.formInChartFin 𝓘(ℝ, Fin d → ℂ) (toSpaceForm k (S.toForm k a)) p)
    (range 𝓘(ℝ, Fin d → ℂ)) (extChartAt 𝓘(ℝ, Fin d → ℂ) p p) = formsEquiv d (Form.extD _ _) (k + 1)
  rw [formInChartFin_eq, modelWithCornersSelf_coe, range_id, extDerivWithin_univ,
    show inChart (toSpaceForm k (S.toForm k a)) p.index = _ from
      funext (inChart_toSpaceForm ha.1 _),
    formsEquiv_extD ((ha.1.1 _).differentiable (by simp) _)]
  rfl

/-- **The exact forms of the middle calculus are the square integrable classes of the official exact
forms**, for a calculus whose differential into the middle degree is the exterior derivative. -/
theorem mem_exact_iff {m n : ℕ} (K : S.MiddleCalculus m n) (h : m + 1 = n)
    (hK : K.dBelow = S.diff h) (x : S.L2 n) :
    x ∈ K.exact ↔ ∃ a : S.Smooth n, S.incl n a = x ∧
      (smoothEquiv S n a : Space X → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℝ) ∈
        DeRham.exactForms 𝓘(ℝ, Fin d → ℂ) (Space X) n := by
  subst h
  rw [HodgeStar.MiddleCalculus.exact, hK]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨S.diff rfl b, rfl, smoothEquiv S m b,
      congrArg Subtype.val (exteriorDerivative_smoothEquiv S b)⟩
  · rintro ⟨a, rfl, b, hb⟩
    obtain ⟨b, rfl⟩ := (smoothEquiv S m).surjective b
    refine ⟨b, congrArg (S.incl _) ((smoothEquiv S (m + 1)).injective (Subtype.ext ?_))⟩
    rw [← exteriorDerivative_smoothEquiv]
    exact hb

end Published2.Links.HodgeTheory
