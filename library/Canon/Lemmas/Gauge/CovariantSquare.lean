/-
The covariant exterior derivative of a flat connection squares to zero.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence

/-!
# `d_A ∘ d_A = 0` for a flat connection

For a connection `A` on the trivial bundle over a manifold, with values in a normed algebra `𝔸`,
the covariant exterior derivative of an `𝔸`-valued form is `d_A η = dη + [A ∧ η]`.  This file
proves that `d_A (d_A η) = 0` for every smooth form `η` when `A` is flat
(`Gauge.Connection.IsFlat.extDeriv_add_wedgeOne_commutator_twice`), so that the forms with the
maps `d_A` make a complex.

The computation is done on a vector space (`Manifold.extDerivWithin_add_wedgeOneAt_twice`), for a
bilinear map satisfying the Jacobi identity, and is carried to the manifold through the charts:
reading a form in a chart commutes with the wedge product (`Manifold.formInChart_wedgeOne`) and
with the exterior derivative.
-/

open Set Filter ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-! ### The norm on nested spaces of linear maps

Mathlib finds the group, the topology and the scalar action of such spaces in several ways, which
agree by definition but are slow to compare.  Here they all come from the norm. -/

/-- The scalar action of a normed space, over the semiring that comes from the normed field. -/
@[reducible] def normedModule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : @Module ℝ E
    (@DivisionSemiring.toSemiring ℝ (@Semifield.toDivisionSemiring ℝ
      (@Field.toSemifield ℝ (@NormedField.toField ℝ NontriviallyNormedField.toNormedField))))
    (@AddCommGroup.toAddCommMonoid E NormedAddCommGroup.toAddCommGroup) :=
  NormedSpace.toModule

attribute [local instance 1900] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  UniformSpace.toTopologicalSpace PseudoMetricSpace.toUniformSpace
  SeminormedAddCommGroup.toPseudoMetricSpace NormedAddCommGroup.toSeminormedAddCommGroup
  AddCommGroup.toAddCommMonoid SeminormedAddCommGroup.toIsTopologicalAddGroup
  IsTopologicalAddGroup.toContinuousAdd IsBoundedSMul.continuousSMul DivisionSemiring.toSemiring
  Semifield.toDivisionSemiring Field.toSemifield NormedField.toField
  NontriviallyNormedField.toNormedField

attribute [local instance 1950] normedModule

/-- The operator norm. -/
@[reducible] def homNormedGroup (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The scalar action on linear maps with the operator norm. -/
@[reducible] def homNormedSpace (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    @NormedSpace ℝ (E →L[ℝ] F) NontriviallyNormedField.toNormedField
      (@NormedAddCommGroup.toSeminormedAddCommGroup (E →L[ℝ] F) (homNormedGroup E F)) :=
  ContinuousLinearMap.toNormedSpace

attribute [local instance 2000] homNormedGroup homNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  {k : ℕ}

/-- A bilinear map composed with a family of linear maps in its first argument, curried so that
the argument of the family comes last: it sends `a` and `b` to `v ↦ C (ι a v) b`.
abstract spaces, where the nested norms are cheap to check. -/
def curriedCompLeft {P Q R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (C : V₁ →L[ℝ] Q →L[ℝ] R) (ι : P →L[ℝ] E →L[ℝ] V₁) : P →L[ℝ] Q →L[ℝ] E →L[ℝ] R :=
  (ContinuousLinearMap.flipₗᵢ ℝ E Q R).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ContinuousLinearMap.compL ℝ E V₁ (Q →L[ℝ] R) C) ∘L ι

theorem curriedCompLeft_apply {P Q R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (C : V₁ →L[ℝ] Q →L[ℝ] R) (ι : P →L[ℝ] E →L[ℝ] V₁) (a : P) (b : Q) (v : E) :
    curriedCompLeft C ι a b v = C (ι a v) b :=
  rfl

/-- The wedge product of a one-form and a `k`-form on a vector space before alternation, as a
continuous bilinear map: it sends `a` and `b` to the linear map `v ↦ B (a v) ∘ b`. -/
def wedgeOneCurried (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) :
    (E [⋀^Fin 1]→L[ℝ] V₁) →L[ℝ] (E [⋀^Fin k]→L[ℝ] V₂) →L[ℝ] E →L[ℝ] E [⋀^Fin k]→L[ℝ] V₃ :=
  curriedCompLeft ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V₂ V₃ (Fin k)) ∘L B)
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V₁)
      (0 : Fin 1)).symm.toContinuousLinearEquiv : (E [⋀^Fin 1]→L[ℝ] V₁) →L[ℝ] E →L[ℝ] V₁)

theorem wedgeOneCurried_apply (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (a : E [⋀^Fin 1]→L[ℝ] V₁)
    (b : E [⋀^Fin k]→L[ℝ] V₂) (v : E) (u : Fin k → E) :
    wedgeOneCurried B a b v u = B (a ![v]) (b u) := by
  have h : (fun _ : Fin 1 => v) = ![v] := by
    funext j
    simp
  refine (congrArg (fun T : E [⋀^Fin k]→L[ℝ] V₃ => T u) (curriedCompLeft_apply _ _ a b v)).trans ?_
  simp [h]

theorem wedgeOneAt_eq_alternatizeUncurryFin (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (a : E [⋀^Fin 1]→L[ℝ] V₁) (b : E [⋀^Fin k]→L[ℝ] V₂) :
    wedgeOneAt B a b = alternatizeUncurryFin (wedgeOneCurried B a b) := by
  ext v
  simp [wedgeOneAt_apply, alternatizeUncurryFin_apply, wedgeOneCurried_apply]

/-- A form read in the chart at `x` has, at the coordinates of `x`, the value of the form at
`x`. -/
theorem formInChart_extChartAt_self (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x : M) :
    formInChartB I x η (extChartAt I x x) = η x := by
  ext v
  rw [formInChart_apply, extChartAt_to_inv]
  congr 1
  funext i
  exact tangentCoordChange_self (mem_extChartAt_source x)

/-- The wedge product of a one-form and a `k`-form on a vector space commutes with pull-back
along a continuous linear map. -/
theorem wedgeOneAt_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (a : E [⋀^Fin 1]→L[ℝ] V₁)
    (b : E [⋀^Fin k]→L[ℝ] V₂) (L : E' →L[ℝ] E) :
    (wedgeOneAt B a b).compContinuousLinearMap L =
      wedgeOneAt B (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  ext v
  simp only [compContinuousLinearMap_apply, wedgeOneAt_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (⇑L ∘ ![v i]) = ![L (v i)] := by
    funext j
    simp
  have h2 : Fin.removeNth i (⇑L ∘ v) = ⇑L ∘ Fin.removeNth i v := rfl
  rw [h1, h2]
  rfl

/-- Reading in a chart commutes with the wedge product of a one-form and a `k`-form. -/
theorem formInChart_wedgeOne (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) (x₀ : M) (z : E) :
    formInChartB I x₀ (wedgeOne I B α β) z =
      wedgeOneAt B (formInChartB I x₀ α z) (formInChartB I x₀ β z) :=
  wedgeOneAt_compContinuousLinearMap (E := E) B
    (show E [⋀^Fin 1]→L[ℝ] V₁ from α ((extChartAt I x₀).symm z))
    (show E [⋀^Fin k]→L[ℝ] V₂ from β ((extChartAt I x₀).symm z))
    (tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z))

/-- The derivative of the image under a linear map of a map plus a bilinear term. Stated for
abstract spaces, where the nested norms are cheap to check. -/
theorem exists_fderivWithin_clm_add_bilin {P Q R W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : R →L[ℝ] W) (β : P →L[ℝ] Q →L[ℝ] R) {F : E → R}
    {a : E → P} {b : E → Q} {s : Set E} {x : E} (hF : DifferentiableWithinAt ℝ F s x)
    (ha : DifferentiableWithinAt ℝ a s x) (hb : DifferentiableWithinAt ℝ b s x)
    (hs : UniqueDiffWithinAt ℝ s x) :
    ∃ f₁ : E →L[ℝ] R,
      (∀ u, f₁ u = fderivWithin ℝ F s x u +
        (β (a x) (fderivWithin ℝ b s x u) + β (fderivWithin ℝ a s x u) (b x))) ∧
      fderivWithin ℝ (fun y => L (F y + β (a y) (b y))) s x = L ∘L f₁ := by
  refine ⟨_, fun u => ?_, (HasFDerivAt.comp_hasFDerivWithinAt x L.hasFDerivAt
    (hF.hasFDerivWithinAt.add (β.hasFDerivWithinAt_of_bilinear ha.hasFDerivWithinAt
      hb.hasFDerivWithinAt))).fderivWithin hs⟩
  simp

/-- A bilinear map composed with a linear map in each argument. Stated for abstract spaces, where
the nested norms are cheap to check. -/
theorem exists_bilinearComp {P Q R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (C : P →L[ℝ] Q →L[ℝ] R) (f : E →L[ℝ] P) (g : E →L[ℝ] Q) :
    ∃ h : E →L[ℝ] E →L[ℝ] R, ∀ u v, h u v = C (f u) (g v) :=
  ⟨C.bilinearComp f g, fun _ _ => rfl⟩

/-- **Local form of `d_A ∘ d_A = 0` for a flat connection.**  On a vector space, let `A` be a
one-form and `η` a `k`-form with values in `V`, and let `B` be a bilinear map on `V` that
satisfies the Jacobi identity in the form `B a (B b c) - B b (B a c) = B (B a b) c`.  If the
curvature `dA (u, v) + B (A u) (A v)` vanishes at `x`, then `d_A (d_A η) = 0` at `x`, where
`d_A η = dη + A ∧ η` with the wedge product taken through `B`. -/
theorem extDerivWithin_add_wedgeOneAt_twice (B : V →L[ℝ] V →L[ℝ] V)
    (hB : ∀ a b c, B a (B b c) - B b (B a c) = B (B a b) c)
    {A : E → E [⋀^Fin 1]→L[ℝ] V} {η : E → E [⋀^Fin k]→L[ℝ] V} {s : Set E} {x : E}
    (hA : DifferentiableWithinAt ℝ A s x)
    (hη : ContDiffWithinAt ℝ 2 η s x) (hs : UniqueDiffOn ℝ s) (hx : x ∈ closure (interior s))
    (h'x : x ∈ s)
    (hflat : ∀ u v, fderivWithin ℝ A s x u ![v] - fderivWithin ℝ A s x v ![u] +
      B (A x ![u]) (A x ![v]) = 0) :
    extDerivWithin (fun y => extDerivWithin η s y + wedgeOneAt B (A y) (η y)) s x +
      wedgeOneAt B (A x) (extDerivWithin η s x + wedgeOneAt B (A x) (η x)) = 0 := by
  have hη1 : DifferentiableWithinAt ℝ η s x := hη.differentiableWithinAt (by norm_num)
  have hη2 : DifferentiableWithinAt ℝ (fderivWithin ℝ η s) s x :=
    (hη.fderivWithin_right hs (by norm_num) h'x).differentiableWithinAt one_ne_zero
  have hsx : UniqueDiffWithinAt ℝ s x := hs x h'x
  -- the derivative of `y ↦ d_A η y`
  obtain ⟨f₁, hf₁', h1⟩ := exists_fderivWithin_clm_add_bilin (alternatizeUncurryFinCLM ℝ E V)
    (wedgeOneCurried B) hη2 hA hη1 hsx
  have hf₁ : ∀ u v w, f₁ u v w = fderivWithin ℝ (fderivWithin ℝ η s) s x u v w +
      (B (A x ![v]) (fderivWithin ℝ η s x u w) + B (fderivWithin ℝ A s x u ![v]) (η x w)) :=
    fun u v w => by simp [hf₁', wedgeOneCurried_apply]
  have hfun : (fun y => extDerivWithin η s y + wedgeOneAt B (A y) (η y)) =
      fun y => alternatizeUncurryFinCLM ℝ E V
        (fderivWithin ℝ η s y + wedgeOneCurried B (A y) (η y)) := by
    funext y
    simp [extDerivWithin, wedgeOneAt_eq_alternatizeUncurryFin]
  rw [← hfun] at h1
  -- the bracket of `A` with `d_A η`
  set g : E →L[ℝ] E [⋀^Fin k]→L[ℝ] V := fderivWithin ℝ η s x + wedgeOneCurried B (A x) (η x)
    with hg
  obtain ⟨f₂, hf₂⟩ := exists_bilinearComp
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V (Fin k)) ∘L B)
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V) (0 : Fin 1)).symm
      (A x)) g
  have hf₂' : ∀ u v w, f₂ u v w = B (A x ![u]) (g v w) := by
    intro u v w
    have h : (fun _ : Fin 1 => u) = ![u] := by
      funext j
      simp
    simp [hf₂, h]
  have h2 : wedgeOneCurried B (A x) (extDerivWithin η s x + wedgeOneAt B (A x) (η x)) =
      alternatizeUncurryFinCLM ℝ E V ∘L f₂ := by
    ext u : 1
    have : extDerivWithin η s x + wedgeOneAt B (A x) (η x) = alternatizeUncurryFin g := by
      simp [extDerivWithin, wedgeOneAt_eq_alternatizeUncurryFin, hg]
    rw [this]
    ext v
    simp [hf₂', wedgeOneCurried_apply, alternatizeUncurryFin_apply, _root_.map_sum]
  have key : extDerivWithin (fun y => extDerivWithin η s y + wedgeOneAt B (A y) (η y)) s x +
      wedgeOneAt B (A x) (extDerivWithin η s x + wedgeOneAt B (A x) (η x)) =
      alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E V ∘L (f₁ + f₂)) := by
    rw [extDerivWithin, h1, wedgeOneAt_eq_alternatizeUncurryFin, h2, ContinuousLinearMap.comp_add,
      alternatizeUncurryFin_add]
  rw [key]
  apply alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
  intro u v
  have hsymm : fderivWithin ℝ (fderivWithin ℝ η s) s x u v =
      fderivWithin ℝ (fderivWithin ℝ η s) s x v u :=
    hη.isSymmSndFDerivWithinAt (by simp) hs hx h'x u v
  ext w
  have e1 := hflat u v
  have e2 := hB (A x ![u]) (A x ![v]) (η x w)
  have e3 : B (fderivWithin ℝ A s x u ![v] - fderivWithin ℝ A s x v ![u] +
      B (A x ![u]) (A x ![v])) (η x w) = 0 := by rw [e1]; simp
  simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply] at e3
  simp only [hf₁, hf₂', hg, _root_.add_apply, ContinuousAlternatingMap.add_apply,
    wedgeOneCurried_apply, hsymm, map_add]
  rw [sub_eq_iff_eq_add] at e2
  rw [add_eq_zero_iff_eq_neg, sub_eq_iff_eq_add] at e3
  rw [e2, e3]
  abel

end Manifold

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {k : ℕ}

/-- **`d_A ∘ d_A = 0` for a flat connection.**  For a flat connection `A` and a smooth form `η`
with values in the algebra `𝔸`, applying `d_A η = dη + [A ∧ η]` twice gives zero; the bracket is
the commutator of `𝔸`. -/
theorem Connection.IsFlat.extDeriv_add_wedgeOne_commutator_twice {A : Connection I M G}
    (hA : A.IsFlat) {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸}
    (hη : Manifold.IsSmoothForm I η) :
    Manifold.extDeriv I (Manifold.extDeriv I η + Manifold.wedgeOne I
        (ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip) A.toFun η) +
      Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip)
        A.toFun (Manifold.extDeriv I η + Manifold.wedgeOne I
          (ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip) A.toFun η) = 0 := by
  funext x
  set B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸 := ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip
    with hB
  have hBapp : ∀ a b : 𝔸, B a b = a * b - b * a := fun a b => by simp [hB]
  set z₀ : E := extChartAt I x x with hz₀
  have hz : z₀ ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hzr : z₀ ∈ range I := mem_range_self _
  set Ac : E → E [⋀^Fin 1]→L[ℝ] 𝔸 := Manifold.formInChartB I x A.toFun with hAc
  set ηc : E → E [⋀^Fin k]→L[ℝ] 𝔸 := Manifold.formInChartB I x η with hηc
  set Ax : E [⋀^Fin 1]→L[ℝ] 𝔸 := A.toFun x with hAx'
  set ηx : E [⋀^Fin k]→L[ℝ] 𝔸 := η x with hηx'
  have hAx : Ac z₀ = Ax := Manifold.formInChart_extChartAt_self A.toFun x
  have hηx : ηc z₀ = ηx := Manifold.formInChart_extChartAt_self η x
  have heq : Manifold.formInChartB I x (Manifold.extDeriv I η + Manifold.wedgeOne I B A.toFun η)
      =ᶠ[𝓝[range I] z₀] fun z => extDerivWithin ηc (range I) z +
        Manifold.wedgeOneAt B (Ac z) (ηc z) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz'
    rw [Manifold.formInChart_add, Pi.add_apply, Manifold.formInChart_extDeriv hη x hz',
      Manifold.formInChart_wedgeOne]
  have hcurv : extDerivWithin Ac (range I) z₀ +
      Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ 𝔸) Ax Ax = 0 := hA x
  have hflat : ∀ u v, fderivWithin ℝ Ac (range I) z₀ u ![v] - fderivWithin ℝ Ac (range I) z₀ v ![u]
      + B (Ac z₀ ![u]) (Ac z₀ ![v]) = 0 := by
    intro u v
    have r0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
      funext j
      fin_cases j
      rfl
    have r1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
      funext j
      fin_cases j
      rfl
    have h1 : extDerivWithin Ac (range I) z₀ ![u, v] =
        fderivWithin ℝ Ac (range I) z₀ u ![v] - fderivWithin ℝ Ac (range I) z₀ v ![u] := by
      rw [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
        r0, r1]
      simp [sub_eq_add_neg]
    have h2 : Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ 𝔸) Ax Ax ![u, v] =
        Ax ![u] * Ax ![v] - Ax ![v] * Ax ![u] := by
      rw [Manifold.wedgeOneAt_apply, Fin.sum_univ_two, r0, r1]
      simp [sub_eq_add_neg]
    have h := congrArg (fun F : E [⋀^Fin 2]→L[ℝ] 𝔸 => F ![u, v]) hcurv
    simp only [ContinuousAlternatingMap.add_apply, h1, h2] at h
    rw [hBapp, hAx]
    simpa using h
  change extDerivWithin (Manifold.formInChartB I x
      (Manifold.extDeriv I η + Manifold.wedgeOne I B A.toFun η)) (range I) z₀ +
    Manifold.wedgeOneAt B Ax (extDerivWithin ηc (range I) z₀ + Manifold.wedgeOneAt B Ax ηx) = 0
  rw [heq.extDerivWithin_eq_of_mem hzr, ← hAx, ← hηx]
  refine Manifold.extDerivWithin_add_wedgeOneAt_twice B ?_ (A.smooth'.differentiableWithinAt x)
    ?_ I.uniqueDiffOn (I.range_subset_closure_interior hzr) hzr hflat
  · intro a b c
    simp only [hBapp]
    noncomm_ring
  · exact ((hη x z₀ hz).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)).of_le
      ENat.LEInfty.out

end Gauge
