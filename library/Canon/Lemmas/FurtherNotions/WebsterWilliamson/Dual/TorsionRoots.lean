import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DivisibleTensor
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.RootSequences

/-!
# Systems of roots of torsion units

On torsion complexes it does not matter whether one takes the tensor product with the systems of
roots of all units, or only with those of the units that a power of `ℓ` kills.

## Main results

* `WebsterWilliamson.LineChart.isIso_torsionRoots`
-/

open CategoryTheory Limits Pretriangulated StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.LineChart

open QuotientStack Charts

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {ℓ : ℕ} [Fact ℓ.Prime] (J : UnitsResolution.{0, 0} k) {S : QuotientStack k} (χ : Character S)

instance : IsTorsionFree ℓ (freePresheaf ℓ (units k F)) := ⟨injective_nsmul_freePresheaf ℓ _⟩

theorem shortExact_torsionRoots (N : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    ∃ h, (ShortComplex.mk (((groupTensor (etaleTopology S F) ℓ).map
      (Functor.whiskerLeft (χ.lineCharts F).op (torsionRootsι F ℓ J))).app N)
    (((groupTensor (etaleTopology S F) ℓ).map (Functor.whiskerLeft (χ.lineCharts F).op
      (rootPresheafπ ℓ (unitsι ≫ augmentation J) ≫ freePresheafπ ℓ (units k F)))).app N)
        h).ShortExact := by
  let s := (χ.lineCharts F).op
  let f := Functor.whiskerLeft s (torsionPresheafι ℓ (units k F))
  let g := Functor.whiskerLeft s (freePresheafπ ℓ (units k F))
  let θ := Functor.whiskerLeft s (unitsι (k := k) (F := F) ≫ augmentation J)
  have hfg : f ≫ g = 0 := congrArg (Functor.whiskerLeft s) (torsionPresheafι_comp ℓ _)
  have := Presheaf.isLocallyInjective_of_injective (etaleTopology S F) f
    fun p ↦ injective_torsionPresheafι ℓ _ (s.obj p)
  have := Presheaf.isLocallySurjective_of_surjective (etaleTopology S F) g
    fun p ↦ surjective_freePresheafπ ℓ _ (s.obj p)
  have := isLocallySurjective_rootPresheafπ (ℓ := ℓ) (θ := θ) (etaleTopology S F) (g := g)
    fun _ ↦ J.exists_nsmul_eq (Fact.out : ℓ.Prime).ne_zero
  refine shortExact_groupTensor ℓ (f := rootPresheafMap ℓ f (θ := θ) rfl)
    (g := rootPresheafπ ℓ θ ≫ g) (rootPresheafMap_comp f rfl hfg)
    (imageSieve_rootPresheafMap_mem f rfl _ fun p x hx ↦ ?_)
    (IsTorsionFree.injective_nsmul (M := s ⋙ freePresheaf ℓ (units k F))) N
  obtain ⟨x, rfl⟩ : ∃ y, f.app p y = x := exists_torsionPresheafι_eq ℓ _ hx
  rw [Presheaf.imageSieve_app]
  exact (etaleTopology S F).top_mem _

variable [NeZero (ℓ : k)]

/-- On torsion complexes only the roots of the units that a power of `ℓ` kills matter. -/
theorem isIso_torsionRoots {N : WeilComplex S F ℓ} (hN : IsLevelTorsion ℓ N) :
    IsIso ((NatTrans.mapDerivedPlus ((groupTensor (etaleTopology S F) ℓ).map
      (Functor.whiskerLeft (χ.lineCharts F).op (torsionRootsι F ℓ J)))).app N) := by
  have h := shortExact_torsionRoots (F := F) (ℓ := ℓ) J χ
  have : Presheaf.IsLocallySurjective (etaleTopology S F)
      (ℓ • 𝟙 ((χ.lineCharts F).op ⋙ freePresheaf ℓ (units k F))) :=
    isLocallySurjective_nsmul_freeUnits χ ℓ
  exact (Triangle.isZero₃_iff_isIso₁ _ (derivedPlusTriangle_distinguished _ _
    (fun X ↦ (h X).choose) (fun X ↦ (h X).choose_spec) N)).1
      (isZero_groupTensor_of_isLevelTorsion hN)

end WebsterWilliamson.LineChart
