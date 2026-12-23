/-
Fields of endomorphisms of the tangent spaces of an immersed manifold.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Endomorphism fields on immersed manifolds

Let `e` be an immersion of a manifold into a vector space `V`.  A smooth family of endomorphisms
of `V` that preserves the tangent spaces restricts to a smooth field of endomorphisms of them.

## Main results

* `SkeinCount.contMDiff_endomorphismField`: the restriction is smooth.
* `SkeinCount.contMDiffAt_endomorphismField_family`: the same at a point, for fields that depend on
  parameters.
* `SkeinCount.contMDiff_endomorphismField_family`: the global version.
* `SkeinCount.exists_endomorphismField`: the restriction exists.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinCount

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {e : X → V}

/-- A field of endomorphisms of the tangent spaces that depends on parameters is smooth at a point
if it is the restriction of a smooth family of endomorphisms of the vector space near this point. -/
theorem contMDiffAt_endomorphismField_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {e : P → X → V} {t₀ : P} {x₀ : X}
    (he : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ (fun q : P × X => e q.1 q.2) (t₀, x₀))
    (hd : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t₀) x₀)) {A : P → X → V →L[ℝ] V}
    (hA : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun q : P × X => A q.1 q.2)
      (t₀, x₀)) {J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ᶠ q : P × X in 𝓝 (t₀, x₀), ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e q.1) q.2 (J q.1 q.2 v) =
      A q.1 q.2 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e q.1) q.2 v)) :
    ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q : P × X =>
      Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
        (E →L[ℝ] E) q.2 (J q.1 q.2)) (t₀, x₀) := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, ?_⟩
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by simp)
  -- the changes of coordinates of the tangent spaces near the point
  let C : X → E →L[ℝ] E := fun x =>
    (tangentBundleCore 𝓘(ℝ, E) X).coordChange (achart E x₀) (achart E x) x
  let C' : X → E →L[ℝ] E := fun x =>
    (tangentBundleCore 𝓘(ℝ, E) X).coordChange (achart E x) (achart E x₀) x
  let D : P × X → E →L[ℝ] V := inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, V) Prod.snd (fun q => e q.1 q.2)
    (fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e q.1) q.2) (t₀, x₀)
  have hDs : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] V) ∞ D (t₀, x₀) :=
    ContMDiffAt.mfderiv (fun q : P × X => e q.1) Prod.snd (n := ∞)
      (ContMDiffAt.comp (f := fun p : (P × X) × X => (p.1.1, p.2)) ((t₀, x₀), x₀) he
        ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt) contMDiffAt_snd
      (by simp)
  let J' : P × X → E →L[ℝ] E := inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) Prod.snd Prod.snd
    (fun q => J q.1 q.2) (t₀, x₀)
  have hx₀ := mem_chart_source E x₀
  have hC : ∀ x ∈ (chartAt E x₀).source, ∀ u, C x (C' x u) = u := fun x hx u =>
    ((tangentBundleCore 𝓘(ℝ, E) X).coordChange_comp (achart E x) (achart E x₀) (achart E x) x
      ⟨⟨mem_chart_source E x, hx⟩, mem_chart_source E x⟩ u).trans
      ((tangentBundleCore 𝓘(ℝ, E) X).coordChange_self (achart E x) x (mem_chart_source E x) u)
  have hD : ∀ t, ∀ x ∈ (chartAt E x₀).source, D (t, x) =
      (show E →L[ℝ] V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t) x).comp (C x) := fun t x hx => by
    refine (inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, V)) Prod.snd (fun q => e q.1 q.2)
      (fun q : P × X => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e q.1) q.2) (x₀ := (t₀, x₀)) (x := (t, x)) hx
      (mem_univ _)).trans ?_
    rw [tangentBundleCore_coordChange_model_space]
    rfl
  have hcomm : ∀ q : P × X, q.2 ∈ (chartAt E x₀).source →
      (∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e q.1) q.2 (J q.1 q.2 v) =
        A q.1 q.2 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e q.1) q.2 v)) →
      (D q).comp (J' q) = (A q.1 q.2).comp (D q) := fun ⟨t, x⟩ hx hq => by
    have h : J' (t, x) = (C' x).comp ((show E →L[ℝ] E from J t x).comp (C x)) :=
      inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) Prod.snd Prod.snd
        (fun q : P × X => J q.1 q.2) (x₀ := (t₀, x₀)) (x := (t, x)) hx hx
    rw [hD t x hx, h]
    exact ContinuousLinearMap.ext fun u =>
      (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t) x) (hC x hx (J t x (C x u)))).trans (hq (C x u))
  -- a left inverse of the differential at the point inverts it up to a unit nearby
  have hDinj : Injective (D (t₀, x₀)) := fun u v huv => by
    have h : ∀ u, C x₀ u = u := fun u =>
      (tangentBundleCore 𝓘(ℝ, E) X).coordChange_self (achart E x₀) x₀ hx₀ u
    rw [hD t₀ x₀ hx₀] at huv
    exact (h u).symm.trans ((hd (a₁ := C x₀ u) (a₂ := C x₀ v) huv).trans (h v))
  obtain ⟨B, hB⟩ := (D (t₀, x₀) : E →ₗ[ℝ] V).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hDinj)
  let B' : V →L[ℝ] E := LinearMap.toContinuousLinearMap B
  let G : P × X → E →L[ℝ] E := fun q => B'.comp (D q)
  have hG : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞ G (t₀, x₀) :=
    contMDiffAt_const.clm_comp hDs
  have hG0 : G (t₀, x₀) = 1 := ContinuousLinearMap.ext fun v => LinearMap.congr_fun hB v
  have hunit : ∀ᶠ q in 𝓝 (t₀, x₀), IsUnit (G q) :=
    hG.continuousAt.eventually (Units.isOpen.mem_nhds (hG0 ▸ isUnit_one : IsUnit (G (t₀, x₀))))
  have hinv : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun q => Ring.inverse (G q)) (t₀, x₀) := by
    refine ContMDiffAt.comp (t₀, x₀) (g := Ring.inverse) ?_ hG
    rw [hG0]
    exact (contDiffAt_ringInverse ℝ (n := ∞) (1 : (E →L[ℝ] E)ˣ)).contMDiffAt
  refine (hinv.clm_comp (contMDiffAt_const.clm_comp (hA.clm_comp hDs) :
    ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun q : P × X => B'.comp ((A q.1 q.2).comp (D q))) (t₀, x₀))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    ((chartAt E x₀).open_source.mem_nhds hx₀), hunit, hJ] with q hx hu hq
  show J' q = _
  rw [← hcomm q hx hq]
  exact (Ring.inverse_mul_cancel_left (G q) (J' q) hu).symm

/-- A field of endomorphisms of the tangent spaces that depends on parameters is smooth if it is the
restriction of a smooth family of endomorphisms of the vector space. -/
theorem contMDiff_endomorphismField_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {e : P → X → V} (he : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ fun q : P × X => e q.1 q.2)
    (hd : ∀ t x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t) x)) {A : P → X → V →L[ℝ] V}
    (hA : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, V →L[ℝ] V) ∞ fun q : P × X => A q.1 q.2)
    {J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ t x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t) x (J t x v) =
      A t x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t) x v)) :
    ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun q : P × X =>
      Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
        (E →L[ℝ] E) q.2 (J q.1 q.2) := fun q =>
  contMDiffAt_endomorphismField_family (he q) (hd q.1 q.2) (hA q)
    (Filter.Eventually.of_forall fun q => hJ q.1 q.2)

/-- A field of endomorphisms of the tangent spaces is smooth if it is the restriction of a smooth
family of endomorphisms of the vector space. -/
theorem contMDiff_endomorphismField (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x)) {A : X → V →L[ℝ] V}
    (hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞ A)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x (J x v) = A x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x v)) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x =>
      Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
        (E →L[ℝ] E) x (J x) :=
  (contMDiff_endomorphismField_family (P := ℝ) (e := fun _ => e) (he.comp contMDiff_snd)
    (fun _ => hd) (A := fun _ => A) (hA.comp contMDiff_snd) fun _ => hJ).comp
      ((contMDiff_const (c := 0)).prodMk contMDiff_id)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A family of endomorphisms of the vector space that preserves the tangent spaces restricts to
them. -/
theorem exists_endomorphismField (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x))
    (A : X → V →L[ℝ] V) (hA : ∀ x v, A x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x v) ∈
      range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x)) :
    ∃ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x (J x v) = A x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x v) := by
  have h : ∀ x, ∃ J : E →L[ℝ] E, ∀ v : E,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x (J v) = A x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x v) := fun x => by
    let D : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x
    obtain ⟨B, hB⟩ := (D : E →ₗ[ℝ] V).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (hd x))
    refine ⟨(LinearMap.toContinuousLinearMap B).comp ((A x).comp D), fun v => ?_⟩
    obtain ⟨w, hw⟩ := hA x v
    have hw' : D w = A x (D v) := hw
    show D (B (A x (D v))) = A x (D v)
    rw [← hw']
    exact congrArg D (LinearMap.congr_fun hB w)
  choose J hJ using h
  exact ⟨J, hJ⟩

end SkeinCount
