/-
Parallel maps act on the sections of class `L²_1` of metric bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets

/-!
# Parallel maps on sections of class `L²_1` over orbifolds

A parallel linear map between two metric bundles commutes with covariant derivatives, so it carries
sections of class `L²_1` to sections of class `L²_1`.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.mapJets`: the map of sections of class `L²_1`.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (mapForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {L : V →ₗ[ℝ] V'} {J : JetSpace T V} {w : M → V}

variable (T) in
/-- A linear map acting on pairs of sections and forms. -/
def mapJet (L : V →ₗ[ℝ] V') : JetSpace T V →L[ℝ] JetSpace T V' :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    (L.toContinuousLinearMap.compLpL 2 T.volume ∘L WithLp.fstL 2 ℝ _ _).prod
      ((mapForm n L).toContinuousLinearMap.compLpL 2 T.volume ∘L WithLp.sndL 2 ℝ _ _)

theorem coeFn_mapJet_fst (L : V →ₗ[ℝ] V') (J : JetSpace T V) :
    (mapJet T L J).fst =ᵐ[T.volume] fun x => L (J.fst x) :=
  L.toContinuousLinearMap.coeFn_compLp J.fst

theorem coeFn_mapJet_snd (L : V →ₗ[ℝ] V') (J : JetSpace T V) :
    (mapJet T L J).snd =ᵐ[T.volume] fun x => mapForm n L (J.snd x) :=
  (mapForm n L).toContinuousLinearMap.coeFn_compLp J.snd

variable [FiniteDimensional ℝ V']

theorem IsJet.mapJet (hL : IsParallel F F' L) (hJ : F.IsJet J w) :
    F'.IsJet (mapJet T L J) fun x => L (w x) where
  isSmooth := hL.isSmooth hJ.isSmooth
  fst_ae_eq := by
    filter_upwards [coeFn_mapJet_fst L J, hJ.fst_ae_eq] with x h1 h2
    rw [h1, h2]
  snd_ae_eq := by
    filter_upwards [coeFn_mapJet_snd L J, hJ.snd_ae_eq] with x h1 h2
    rw [h1, h2]
    exact PiLp.ext fun i => (hL.deriv (hJ.isSmooth.isDiffAt x) i).symm

/-- **A parallel map acts on the sections of class `L²_1`.** -/
def mapJets (hL : IsParallel F F' L) : F.jets →L[ℝ] F'.jets :=
  (mapJet T L).restrict fun _ hJ => map_mem_closure (mapJet T L).continuous hJ
    fun _ ⟨_, hw, hK⟩ => ⟨_, hw.comp_left (map_zero L), hK.mapJet hL⟩

theorem coeFn_jetValue_mapJets (hL : IsParallel F F' L) (J : F.jets) :
    F'.jetValue (mapJets hL J) =ᵐ[T.volume] fun x => L (F.jetValue J x) :=
  coeFn_mapJet_fst L J.1

theorem coeFn_jetGradient_mapJets (hL : IsParallel F F' L) (J : F.jets) :
    F'.jetGradient (mapJets hL J) =ᵐ[T.volume] fun x => mapForm n L (F.jetGradient J x) :=
  coeFn_mapJet_snd L J.1

end FurtherProofs.Orbifold.MetricBundle
