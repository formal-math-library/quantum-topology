import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesExtension
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibreSupport
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties

/-!
# A point of a chart as a point of the stack

A point with values in an algebra `K` of a smooth affine over a prestack is the chart of a dg point
whose `H₀` is `K`.  So whether the point of a functional on the chart lies in a support condition
is read at that dg point of the stack.

## Main results

* `LanglandsSpectral.exists_dgPoint_of_eval`: the dg point.
* `LanglandsSpectral.exists_singularityFibre_liesInCondition_iff`: the functional at it.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- A connective algebra maps to an algebra through any map of its `H₀`, after resolving it. -/
theorem exists_hom_resolvedAlgebra {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (K : CommAlgCat.{u} k) (ev : R.1.zeroHomology →ₐ[k] K) :
    ∃ (φ : R.1 ⟶ (resolvedAlgebra (ofAlgebra k K)).1)
      (ι : (resolvedAlgebra (ofAlgebra k K)).1.zeroHomology ≃ₐ[k] K),
      ∀ r, ι (zeroHomologyMap φ r) = ev r := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  have hR : ∀ i : ℤ, i < 0 → ∀ a ∈ R.1.obj.deg i, a = 0 := fun i hi a ha =>
    G.eq_zero_of_neg hi ha
  have hK : ∀ i : ℤ, i < 0 → (ofAlgebra k K).obj.deg i = ⊥ := fun i hi =>
    (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_mem_degreeZeroDeg hi.ne ha
  obtain ⟨φ, hφ⟩ := exists_map_over (X := ⟨R.1, R.2⟩) (Y := resolvedAlgebra (ofAlgebra k K))
    (q' := resolutionProj _)
    (surjective_resolutionProj _ fun i hi a ha => (Submodule.mem_bot k).1 (hK i hi ▸ ha))
    (resolutionProj_exists_primitive _) (toHomologyAlgebra hR ≫ ofAlgebraMap ev)
  let ι := (AlgEquiv.ofBijective (zeroHomologyMap (resolutionProj (ofAlgebra k K)))
    (bijective_zeroHomologyMap_resolutionProj K)).trans (zeroHomologyOfAlgebraEquiv k K)
  have hι : ∀ y, ι y = zeroHomologyOfAlgebraEquiv k K
      (zeroHomologyMap (resolutionProj (ofAlgebra k K)) y) := fun _ => rfl
  refine ⟨φ, ι, fun r => ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
  have e := DFunLike.congr_fun (zeroHomologyMap_comp φ (resolutionProj (ofAlgebra k K)))
    (Ideal.Quotient.mk _ z)
  rw [hφ] at e
  refine (hι _).trans ((congrArg (zeroHomologyOfAlgebraEquiv k K) e.symm).trans ?_)
  exact congrArg ev (congrArg (toZeroHomology R.1) (zeroPartHom_cycle hR z))

/-- **A point of a chart is the chart of a dg point.** -/
theorem exists_dgPoint_of_eval (x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (K : CommAlgCat.{u} k)
    (ev : (algebraOf ((dgPoints.algebra Y).app _ x)).1.zeroHomology →ₐ[k] K) :
    ∃ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (d : Edge x w)
      (φ : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
        (algebraOf ((dgPoints.algebra Y).app _ w)).1)
      (ι : (algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology ≃ₐ[k] K),
      (algebraEdge φ).edge = (dgPoints.algebra Y).app _ d.edge ∧
        ∀ r, ι (zeroHomologyMap φ r) = ev r := by
  let alg := dgPoints.algebra Y
  obtain ⟨φ₀, ι₀, h₀⟩ := exists_hom_resolvedAlgebra K ev
  obtain ⟨l, hl₁, hlφ⟩ := leftFibrations.exists_lift_edge (leftFibrations_dgPointsAlgebra Y) x
    (algebraEdge φ₀).edge ((algebraEdge φ₀).src_eq.trans (algebraVertex_algebraOf _))
  let d : Edge x _ := Edge.mk l hl₁ rfl
  have hU : algebraOf (alg.app _ ((dgPoints Y : SSet.{u + 1}).δ 0 l)) =
      resolvedAlgebra (ofAlgebra k K) :=
    congrArg algebraOf ((δ_naturality_apply alg 0 l).trans
      ((congrArg ((DGAlgebra k).δ 0) hlφ).trans (algebraEdge φ₀).tgt_eq))
  obtain ⟨ψ, hψ⟩ := exists_algebraMap_of_edge d
  have key : ∀ (U : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : _ ⟶ U.1),
      (algebraEdge χ).edge = (algebraEdge φ₀).edge → U = resolvedAlgebra (ofAlgebra k K) →
      ∃ ι : U.1.zeroHomology ≃ₐ[k] K, ∀ r, ι (zeroHomologyMap χ r) = ev r :=
    fun U χ hχ hU => by
    subst hU
    exact ⟨ι₀, fun r => by rw [eq_of_algebraEdge_eq hχ, h₀]⟩
  obtain ⟨ι, hι⟩ := key _ ψ (hψ.trans hlφ) hU
  exact ⟨_, d, ψ, ι, hψ, hι⟩

variable [IsNoetherianRing k]

/-- **Membership of the point of a functional on a chart is read at the dg point.** -/
theorem exists_singularityFibre_liesInCondition_iff (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
    {N : SupportCondition Y}
    {K : Type u} [CommRing K] [IsDomain K] {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (c : SmoothChartAt Y w) (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)
    {v : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 →+* K}
    (hv : c.eval ev = v) (Λ : DG.singularityFunctionals v) :
    ∃ A : chartFunctionals Y w ev, (∀ ξ, (A.1 c).1 ξ = Λ.1 ξ) ∧
      (LiesInOnCharts Y w ev N A ↔ DG.functionalPoint v Λ ∈ N c.chart) := by
  subst hv
  exact ((bijective_singularityFibre_chart hT hft hqs ev c).2 Λ).elim fun A hA =>
    ⟨A, fun ξ => congrArg (fun L => L.1 ξ) hA,
      (liesInCondition_iff_functionalPoint_mem hft hqs ev hT A c).trans
        (iff_of_eq (congrArg (fun L => DG.functionalPoint (c.eval ev) L ∈ N c.chart) hA))⟩

end LanglandsSpectral

end
