import Canon.Lemmas.LanglandsSpectral.LS.ChartAtPoint
import Canon.Lemmas.LanglandsSpectral.LS.PointLifts
import Canon.Lemmas.LanglandsSpectral.LS.SingularityFibreDual

/-!
# Membership of the point of a functional, by the section with its pairings

A functional on the classes of degree two of a chart at a point with values in a field is given by
one section through the pairings with deformations.  If at dg points over fields membership in a
support condition is a property of sections, the point of the functional is in the condition
exactly when its section has the property.

## Main results

* `LanglandsSpectral.exists_section_functionalPoint_mem_iff`: the section.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **The point of a functional lies in a support condition exactly when the section with its
pairings has the property that describes the condition at dg points over fields.** -/
theorem exists_section_functionalPoint_mem_iff (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
    {N : SupportCondition Y}
    {K : CommAlgCat.{u} k} [IsDomain K] {σ : Y.points _⦋0⦌} {S : Type u} [AddCommGroup S]
    [Module K S] [Module.IsReflexive K S]
    {β : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → S →ₗ[K] (Fin m → K)}
    (hβ : IsDeformationPairing β) {nil : S → Prop}
    (hiff : ∀ {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (_ : Nonempty (SmoothChartAt Y w))
      {a : hoObj w.1.1 ⟶ hoObj σ}
      {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
      (_ : dgPoints.IsEvaluationAlong a θ) (_ : Function.Bijective θ) (s : S)
      (T : chartFunctionals Y w
        (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)),
      (∀ (c : SmoothChartAt Y w)
        (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) f
        (d : ShiftDeformation K (Fin 1 → K) σ),
        d.IsPushforward (chartClass c a)
          (G.shiftMap (θ.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => f)
            fun _ => (1 : Fin 1 → K)) → (T.1 c).1 (homClass f) = β 1 d s 0) →
      (LiesInOnCharts Y w (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)
        N T ↔ nil s))
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) {h : hoObj y.1.1.1 ⟶ hoObj σ}
    {θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ₀) (Λ : singularityFunctionals
      (θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1 →+* K)) :
    ∃ s : S,
      (∀ (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) f
        (d : ShiftDeformation K (Fin 1 → K) σ),
        d.IsPushforward h (G.shiftMap θ₀ (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)) →
          Λ.1 (homClass f) = β 1 d s 0) ∧
        (functionalPoint
          (θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1 →+* K) Λ ∈ N y ↔
          nil s) := by
  refine (exists_dgPoint_of_eval y.1 K θ₀).elim fun w h₁ => h₁.elim fun E h₁ => h₁.elim fun φ h₁ =>
    h₁.elim fun ι h₁ => ?_
  have hθ : θ₀ = ι.toAlgHom.comp (zeroHomologyMap φ) := AlgHom.ext fun r => (h₁.2 r).symm
  subst hθ
  refine (exists_comp_eq_of_isEvaluationAlong E h₁.1.symm hh).elim fun a ha => ?_
  let c : SmoothChartAt Y w := ⟨y, E, φ, h₁.1⟩
  have hv : c.eval ((ι.toAlgHom : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1
      →ₐ[k] K).toRingHom) = (ι.toAlgHom.comp (zeroHomologyMap φ)).toRingHom :=
    (AlgHom.comp_toRingHom ι.toAlgHom (zeroHomologyMap φ)).symm
  refine (exists_singularityFibre_liesInCondition_iff (N := N) hT hft hqs c _ hv Λ).elim
    fun T hTc => ?_
  refine (exists_linearEquiv_singularityFibre ha.2 hT hft hqs ⟨c⟩ hβ).elim fun Φ hΦ => ?_
  refine (Φ.surjective T).elim fun s hs => ⟨s, fun G f d hd => ?_,
    hTc.2.symm.trans (hiff ⟨c⟩ ha.2 ι.bijective s T fun c' G f d hd =>
      (congrArg (fun T' => (T'.1 c').1 (homClass f)) hs.symm).trans (hΦ s c' G f d hd))⟩
  exact (hTc.1 (homClass f)).symm.trans
    ((congrArg (fun T' => (T'.1 c).1 (homClass f)) hs.symm).trans
    (hΦ s c G f d ((congrArg (fun b => d.IsPushforward b _) ha.1).mpr hd)))

end LanglandsSpectral

end
