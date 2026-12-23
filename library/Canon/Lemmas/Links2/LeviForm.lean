/-
The Levi form on a vector field, through derivatives and a Lie bracket.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Published2.LeviForm
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# The Levi form on vector fields

For an almost complex structure `J` and a smooth function `u` on a manifold, and a smooth vector
field `X`, the Levi form of `u` on `X` is `X (X u) + JX (JX u) + (J [X, JX]) u`
(`Published2.leviForm_vectorField`).
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : M → ℝ}

/-- The form `dᶜu` on a tangent vector. -/
theorem conjugateDifferential_apply (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    conjugateDifferential J u x ![v] = -mvfderiv 𝓘(ℝ, E) u x (J x v) :=
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- For a smooth function and a smooth field of endomorphisms the form `dᶜu` is smooth. -/
theorem isSmoothForm_conjugateDifferential
    (hJ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x =>
      Bundle.TotalSpace.mk'
        (E := fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) x
        (J x)) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) :
    Manifold.IsSmoothForm 𝓘(ℝ, E) (conjugateDifferential J u) := by
  refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  have hD := (Manifold.isSmoothForm_differential hu).contDiffWithinAt x
  have hK := ((contMDiffAt_hom_bundle _).1 (hJ x)).2
  set y₀ := extChartAt 𝓘(ℝ, E) x x with hy₀
  have hT : (extChartAt 𝓘(ℝ, E) x).target ∈ 𝓝 y₀ :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  let K : M → E →L[ℝ] E := fun p => ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) E
    (TangentSpace 𝓘(ℝ, E)) x p x p (J p)
  have hK' : ContDiffAt ℝ ∞ (K ∘ (extChartAt 𝓘(ℝ, E) x).symm) y₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp y₀ (I' := 𝓘(ℝ, E)) ?_
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).contMDiffAt hT)
    rw [hy₀, extChartAt_to_inv]
    exact hK
  have h1 := (Manifold.contDiff_alternating_compContinuousLinearMap (k := 1)
    (V := ℝ)).comp_contDiffWithinAt (hD.neg.prodMk hK'.contDiffWithinAt)
  refine h1.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hT] with z hz
  refine ContinuousAlternatingMap.ext_fin_one fun w => ?_
  set p := (extChartAt 𝓘(ℝ, E) x).symm z with hp
  have hx0 : p ∈ (extChartAt 𝓘(ℝ, E) x).source := (extChartAt 𝓘(ℝ, E) x).map_target hz
  have hxx : p ∈ (extChartAt 𝓘(ℝ, E) p).source := mem_extChartAt_source p
  have hx : p ∈ (chartAt E x).source := by rwa [extChartAt_source] at hx0
  have hKp : K p w = tangentCoordChange 𝓘(ℝ, E) p x p
      (J p (tangentCoordChange 𝓘(ℝ, E) x p p w)) :=
    congrArg (fun L : E →L[ℝ] E => L w)
      ((tangentBundleCore 𝓘(ℝ, E) M).inCoordinates_eq (tangentBundleCore 𝓘(ℝ, E) M)
        (show E →L[ℝ] E from J p) hx hx)
  have hback : ∀ v : E, tangentCoordChange 𝓘(ℝ, E) x p p (tangentCoordChange 𝓘(ℝ, E) p x p v) = v :=
    fun v => (tangentCoordChange_comp ⟨⟨hxx, hx0⟩, hxx⟩).trans (tangentCoordChange_self hxx)
  have hL : Manifold.formInChartB 𝓘(ℝ, E) x (conjugateDifferential J u) z ![w] =
      -mvfderiv 𝓘(ℝ, E) u p (J p (tangentCoordChange 𝓘(ℝ, E) x p p w)) := by
    rw [Manifold.formInChart_apply]
    rfl
  have hR : Manifold.formInChartB 𝓘(ℝ, E) x (Manifold.differential 𝓘(ℝ, E) u) z ![K p w] =
      mvfderiv 𝓘(ℝ, E) u p (J p (tangentCoordChange 𝓘(ℝ, E) x p p w)) := by
    rw [Manifold.formInChart_apply, hKp]
    have h := Manifold.differential_apply ((hu p).mdifferentiableAt (by simp))
      (J p (tangentCoordChange 𝓘(ℝ, E) x p p w))
    refine Eq.trans (congrArg (Manifold.differential 𝓘(ℝ, E) u p) (funext fun i => ?_)) h
    fin_cases i
    exact hback _
  rw [hL, ← hR]
  change _ = (-Manifold.formInChartB 𝓘(ℝ, E) x (Manifold.differential 𝓘(ℝ, E) u) z) fun i =>
    K p (![w] i)
  refine congrArg (fun v => -Manifold.formInChartB 𝓘(ℝ, E) x
    (Manifold.differential 𝓘(ℝ, E) u) z v) (funext fun i => ?_)
  fin_cases i
  rfl

variable [FiniteDimensional ℝ E]

/-- **The Levi form on a vector field**: for an almost complex structure `J`, a smooth function `u`
and a smooth vector field `X`, it is `X (X u) + JX (JX u) + (J [X, JX]) u`. -/
theorem leviForm_vectorField (hJ : IsAlmostComplexStructure J) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u)
    {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (x : M) :
    leviForm J u x (X x) =
      mvfderiv 𝓘(ℝ, E) (fun y => mvfderiv 𝓘(ℝ, E) u y (X y)) x (X x) +
      mvfderiv 𝓘(ℝ, E) (fun y => mvfderiv 𝓘(ℝ, E) u y (J y (X y))) x (J x (X x)) +
      mvfderiv 𝓘(ℝ, E) u x
        (J x (VectorField.mlieBracket 𝓘(ℝ, E) X (fun y => J y (X y)) x)) := by
  have hJX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x => (⟨x, J x (X x)⟩ : TangentBundle 𝓘(ℝ, E) M) := fun x =>
    (hJ.contMDiff x).clm_bundle_apply (hX x)
  have hF : ∀ i : Bool, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x =>
      (⟨x, (bif i then X x else J x (X x))⟩ : TangentBundle 𝓘(ℝ, E) M) := by
    rintro (_ | _)
    exacts [hJX, hX]
  have hJJ : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, E) y), J y (J y v) = -v := fun y v =>
    congrArg (fun L : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y => L v) (hJ.comp_self y)
  have key := Manifold.extDeriv_apply_vectorFields
    (isSmoothForm_conjugateDifferential hJ.contMDiff hu) hF true false x
  have h1 : (fun y => conjugateDifferential J u y ![J y (X y)]) =
      fun y => mvfderiv 𝓘(ℝ, E) u y (X y) := by
    funext y
    rw [conjugateDifferential_apply, hJJ, map_neg, neg_neg]
  have h2 : mvfderiv 𝓘(ℝ, E) (fun y => conjugateDifferential J u y ![X y]) x =
      -mvfderiv 𝓘(ℝ, E) (fun y => mvfderiv 𝓘(ℝ, E) u y (J y (X y))) x :=
    mvfderiv_neg
  refine key.trans ?_
  change mvfderiv 𝓘(ℝ, E) (fun y => conjugateDifferential J u y ![J y (X y)]) x (X x) -
    mvfderiv 𝓘(ℝ, E) (fun y => conjugateDifferential J u y ![X y]) x (J x (X x)) -
    conjugateDifferential J u x ![VectorField.mlieBracket 𝓘(ℝ, E) X (fun y => J y (X y)) x] = _
  rw [h1, h2, conjugateDifferential_apply]
  simp

end Published2
