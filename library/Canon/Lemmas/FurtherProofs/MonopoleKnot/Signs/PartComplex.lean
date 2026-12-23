/-
The complex structure of spinors over a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ComplexSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartSymbols

/-!
# The complex structure of spinors

The Dirac operators for all metrics are complex linear.  So operators on spinors with complex linear
limits at the ends are complex linear up to limits of operators of finite rank.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.jetsI`, `FurtherProofs.MonopoleKnot.spinorI`: the
  complex structures of spinors.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.isAlmostComplex_of_mem_endClass`: operators with
  complex linear limits at the ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.spinorOperator_comp_jetsI`: the Dirac operators.
* `FurtherProofs.MonopoleKnot.SpincBundle.isAlmostComplex_of_mem_endClass`: operators on spinors.
-/

open scoped Manifold ContDiff Quaternion ENNReal Topology
open Set Manifold MeasureTheory WithLp Filter
open FurtherProofs.PropertyP (IsAlmostComplex)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Operators which are glued to complex linear ones. -/
private theorem isAlmostComplex_of_comm {ι κ : Type*} [Fintype κ] {l : Filter ι} [l.NeBot]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)]
    [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
    {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)} {D T : E →L[ℝ] F} {K : ∀ k, E₀ k →L[ℝ] F₀ k}
    {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {J₀ : ∀ k, E₀ k →L[ℝ] E₀ k} {J₀' : ∀ k, F₀ k →L[ℝ] F₀ k}
    (hP : ∀ k, IsExhausting l (P k))
    (hJ : ∀ k i, (P k i).IsComplex J J' (J.prodMap (J₀ k)) (J'.prodMap (J₀' k)))
    (hD : D ∘L J = J' ∘L D) (hK : ∀ k, K k ∘L J₀ k = J₀' k ∘L K k) (hT : T ∈ endClass l P D K) :
    IsAlmostComplex J J' T :=
  isAlmostComplex_of_mem_endClass hP (fun k => .of_forall (hJ k)) (.of_forall fun i => by
    rw [hD, sub_self, ContinuousLinearMap.zero_comp]
    exact zero_mem _) hK hT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Fintype κ] {τ : M → ℝ}
  {Φ : κ → T.End J} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F₀ : ∀ k, MetricBundle (Φ k).frame.cylinder V} {L : V →L[ℝ] V}
  {K : W →L[ℝ] W}

/-- **Operators with complex linear limits** are complex linear up to limits of operators of finite
rank, if the complex structure is parallel. -/
theorem IsEndSystem.isAlmostComplex_of_mem_endClass (h : IsEndSystem τ Φ)
    (hF₀ : ∀ k c, (F₀ k).IsIdentification (F₀ k) (translate (Φ k).Slice c))
    (hF : ∀ k, (F₀ k).IsIdentification F (Φ k).map) (hL : IsParallel F F L.toLinearMap)
    (hL₀ : ∀ k, IsParallel (F₀ k) (F₀ k) L.toLinearMap) {D₀ : F.jets →L[ℝ] Lp W 2 T.volume}
    (hD₀ : D₀ ∘L MetricBundle.mapJets hL = K.compLpL 2 T.volume ∘L D₀)
    {A : ∀ k, (F₀ k).jets →L[ℝ] Lp W 2 (Φ k).frame.cylinder.volume}
    (hA : ∀ k, A k ∘L MetricBundle.mapJets (hL₀ k) = K.compLpL 2 _ ∘L A k)
    {D : F.jets →L[ℝ] Lp W 2 T.volume}
    (hD : D ∈ endClass atTop (fun k => h.pieces k W (hF₀ k) (hF k)) D₀ A) :
    IsAlmostComplex (MetricBundle.mapJets hL) (K.compLpL 2 T.volume) D := by
  have h1 (k : κ) := h.isExhausting_pieces k W (hF₀ k) (hF k)
  exact isAlmostComplex_of_comm (J₀ := fun k => MetricBundle.mapJets (hL₀ k))
    (J₀' := fun k => K.compLpL 2 (Φ k).frame.cylinder.volume) h1
    (fun k r => (h.neck k r.2).isComplex_pieces K _ _ (MetricBundle.jetValue_mapJets hL)
      (MetricBundle.jetValue_mapJets hL) (MetricBundle.jetValue_mapJets (hL₀ k))) hD₀ hA hD

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The complex structure of square integrable spinors. -/
def spinorI {X : Type*} [MeasurableSpace X] (μ : Measure X) : Lp ℍ[ℝ] 2 μ →L[ℝ] Lp ℍ[ℝ] 2 μ :=
  (phase Complex.I).toContinuousLinearMap.compLpL 2 μ

theorem phase_I_phase_I (p : ℍ[ℝ]) : phase Complex.I (phase Complex.I p) = -p := by
  rw [← phase_mul, Complex.I_mul_I, map_neg, LinearMap.neg_apply, phase_one]

/-- The Dirac operators are complex linear. -/
theorem spinorSymbol_mapForm (m : Matrix (Fin 4) (Fin 4) ℝ) (v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
    spinorSymbol m (mapForm 4 (phase Complex.I) v) = phase Complex.I (spinorSymbol m v) := by
  have h := symbolMap_apply cliffordSymbol
  refine (h _).trans (Eq.trans ?_ (congrArg (phase Complex.I) (h _)).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := MetricBundle.gradientMap_apply m (.id ℝ ℍ[ℝ])
  refine (congrArg (cliffordSymbol i) (h1 _ i)).trans (Eq.trans ?_
    (congrArg (fun p => phase Complex.I (cliffordSymbol i p)) (h1 v i)).symm)
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ => congrArg (m i j • ·) (mul_assoc _ _ _).symm

theorem spinorI_comp_spinorI {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    spinorI μ ∘L spinorI μ = -.id ℝ (Lp ℍ[ℝ] 2 μ) :=
  compLpL_comp_self (ContinuousLinearMap.ext phase_I_phase_I)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}

namespace SpincBundle

variable (S : SpincBundle T)

/-- The complex structure of the spinors of class `L²_1`. -/
def jetsI : S.plus.jets →L[ℝ] S.plus.jets := MetricBundle.mapJets S.isParallel_plus

theorem jetValue_jetsI (u : S.plus.jets) :
    S.plus.jetValue (S.jetsI u) = spinorI T.volume (S.plus.jetValue u) :=
  MetricBundle.jetValue_mapJets S.isParallel_plus u

theorem jetsI_comp_jetsI [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] :
    S.jetsI ∘L S.jetsI = -.id ℝ S.plus.jets :=
  comp_self_of_jetValue (Y := (phase Complex.I).toContinuousLinearMap)
    (ContinuousLinearMap.ext phase_I_phase_I) S.jetValue_jetsI

/-- **The Dirac operators** are complex linear for all metrics. -/
theorem spinorOperator_comp_jetsI (G : T.Metric) :
    S.spinorOperator G ∘L S.jetsI = spinorI T.volume ∘L S.spinorOperator G :=
  ContinuousLinearMap.ext fun u => Lp.ext <| by
    filter_upwards [coeFn_fieldMulL (G.memLp continuous_spinorSymbol T.volume)
      (S.plus.jetGradient (S.jetsI u)), coeFn_fieldMulL (G.memLp continuous_spinorSymbol T.volume)
      (S.plus.jetGradient u), MetricBundle.coeFn_jetGradient_mapJets S.isParallel_plus u,
      (phase Complex.I).toContinuousLinearMap.coeFn_compLpL (p := 2) (S.spinorOperator G u)]
      with x h1 h2 h3 h4
    refine h1.trans ((congrArg _ h3).trans ((spinorSymbol_mapForm _ _).trans ?_))
    exact (congrArg (phase Complex.I) h2).symm.trans h4.symm

variable {S} [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Fintype κ] {τ : M → ℝ}
  {Φ : κ → T.End J} {S₀ : ∀ k, SpincBundle (Φ k).frame.cylinder}

/-- **Spinors with complex linear limits**: the operators are complex linear up to limits of
operators of finite rank. -/
theorem isAlmostComplex_of_mem_endClass (h : IsEndSystem τ Φ)
    (hS : ∀ k c, (S₀ k).plus.IsIdentification (S₀ k).plus (translate (Φ k).Slice c))
    (hS' : ∀ k, (S₀ k).plus.IsIdentification S.plus (Φ k).map) {G : T.Metric}
    {L : ∀ k, (S₀ k).plus.jets →L[ℝ] Lp ℍ[ℝ] 2 (Φ k).frame.cylinder.volume}
    (hL : ∀ k, L k ∘L (S₀ k).jetsI = spinorI _ ∘L L k) {D : S.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 T.volume}
    (hD : D ∈ endClass atTop (fun k => h.pieces k ℍ[ℝ] (hS k) (hS' k)) (S.spinorOperator G) L) :
    IsAlmostComplex S.jetsI (spinorI T.volume) D := by
  exact h.isAlmostComplex_of_mem_endClass hS hS' (L := (phase Complex.I).toContinuousLinearMap)
    S.isParallel_plus (fun k => (S₀ k).isParallel_plus) (S.spinorOperator_comp_jetsI G) hL hD

end SpincBundle

end FurtherProofs.MonopoleKnot
