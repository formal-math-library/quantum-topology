/-
Operators on a punctured surface are Fredholm operators in L².
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.BanachIndex
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareFredholm

/-!
# Fredholm operators between `L²_1` and `L²`

The operator `f ↦ df(X) + i df(iX) + T f` from functions of class `L²_1` on a punctured surface to
square integrable ones is a Fredholm operator, if its limits at the punctures are nondegenerate.
Its range is closed, and up to a space of finite dimension it contains the test functions, because
they are images of functions.

## Main definition

* `FarFloer.Taubes.squareTest`: test functions as square integrable functions.

## Main result

* `FarFloer.Taubes.IsSurfacePotential.isFredholm_surfaceMap`
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {f : v.Domain → ℂ}
  [T2Space v.Domain] [CompactSpace v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X)

/-- Test functions are square integrable. -/
theorem memLp_of_mem_surfaceTests (hf : f ∈ surfaceTests v) :
    MemLp (fun z : surface v => f z) 2 (surfaceMetric hX).volume :=
  memLp_of_isBigO hX hf.1.continuousOn fun p hp => ⟨1, one_pos,
    (isBigO_zero _ _).congr' ((hf.2 p hp).filter_mono nhdsWithin_le_nhds).symm .rfl⟩

/-- Test functions as square integrable functions. -/
def squareTest : surfaceTests v →ₗ[ℝ] SquareField hX where
  toFun f := (memLp_of_mem_surfaceTests hX f.2).toLp _
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' _ _ := MemLp.toLp_const_smul _ _

theorem coeFn_squareTest (f : surfaceTests v) :
    squareTest hX f =ᵐ[(surfaceMetric hX).volume] fun z => f.1 z :=
  (memLp_of_mem_surfaceTests hX f.2).coeFn_toLp

variable (hT : IsSurfacePotential v σ l T A)
  (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))
include hA

/-- **The operator is Fredholm in `L²`.** -/
theorem IsSurfacePotential.isFredholm_surfaceMap :
    ContinuousLinearMap.IsFredholm (surfaceMap hX (hT.memLp hX)) := by
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  obtain ⟨h1, h2⟩ := hT.isClosed_range_surfaceMap hX hA
  obtain ⟨n, hn⟩ := exists_hasSurfaceIndex (hX := hX) hT
  obtain ⟨hD, -, h3, -⟩ := hasSurfaceIndex_iff.1 hn
  set R₀ := ((hD.mk' _).submoduleComap (surfaceSpace v σ)).range
  set q := R₀.mkQ ∘ₗ Submodule.inclusion (surfaceTests_le_surfaceSpace σ)
  obtain ⟨V, hV⟩ := q.ker.exists_isCompl
  have : FiniteDimensional ℝ (surfaceTests v ⧸ q.ker) := q.quotKerEquivRange.symm.finiteDimensional
  have : FiniteDimensional ℝ V := (q.ker.quotientEquivOfIsCompl V hV).finiteDimensional
  set R := (surfaceMap hX (hT.memLp hX)).range
  have h4 (g : surfaceTests v) : squareTest hX g ∈ R ⊔ V.map (squareTest hX) := by
    obtain ⟨g₀, hg₀, w, hw, rfl⟩ := Submodule.mem_sup.1 (hV.sup_eq_top ▸ Submodule.mem_top (x := g))
    rw [map_add]
    refine Submodule.add_mem_sup ?_ (Submodule.mem_map_of_mem hw)
    obtain ⟨f, hf⟩ := (Submodule.Quotient.mk_eq_zero R₀).1 hg₀
    have h5 : surfaceOperator v X T f.1 = g₀ := congrArg Subtype.val hf
    refine hT.exists_surfaceMap_eq hX hA f.1.2 (h5 ▸ g₀.2) ?_
    rw [h5]
    exact coeFn_squareTest hX g₀
  have h5 : R ⊔ V.map (squareTest hX) = ⊤ := by
    have hc := Submodule.isClosed_sup_finiteDimensional R (V.map (squareTest hX)) h2
    have h6 (J : SobolevField hX) : F.jetValue J ∈ R ⊔ V.map (squareTest hX) := by
      refine MetricBundle.jets_induction (hc.preimage F.jetValue.continuous) (fun J u hu hJ => ?_) J
      obtain ⟨g, hg, hgu⟩ :=
        exists_mem_surfaceTests (MetricBundle.isSmooth_trivial.1 hJ.isSmooth) hu
      have h7 : F.jetValue J = squareTest hX ⟨g, hg⟩ :=
        Lp.ext (hJ.fst_ae_eq.trans (by
          rw [← funext hgu]
          exact (coeFn_squareTest hX ⟨g, hg⟩).symm))
      exact (congrArg (· ∈ R ⊔ V.map (squareTest hX)) h7).mpr (h4 _)
    exact Submodule.eq_top_iff'.2 fun G =>
      closure_minimal (range_subset_iff.2 h6) hc (F.denseRange_jetValue G)
  refine FloerAnalysis.isFredholm_of_semiFredholm h1 h2 ?_
  refine Module.Finite.of_surjective (R.mkQ ∘ₗ (V.map (squareTest hX)).subtype) fun y => ?_
  obtain ⟨y, rfl⟩ := R.mkQ_surjective y
  obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.1 (h5 ▸ Submodule.mem_top (x := y))
  refine ⟨⟨w, hw⟩, ?_⟩
  have h6 : R.mkQ r = 0 := (Submodule.Quotient.mk_eq_zero R).2 hr
  rw [map_add, h6, zero_add]
  rfl

end FarFloer.Taubes
