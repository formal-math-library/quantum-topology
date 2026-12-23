/-
Operators with complex linear limits at the ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.PairingTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LocallyNear
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PairSigns

/-!
# Complex linear limits at the ends of a four-orbifold

Let a self-dual two-form of length one be given on the ends of a four-orbifold.  Operators of first
order whose limits at the ends are complex linear have complex signs in pairs.

## Main results

* `FurtherProofs.Orbifold.IsEndField.isAlmostComplex_of_mem_endClass`: complex linear limits.
* `FurtherProofs.Orbifold.IsEndField.endClass_subset_operators`: imaginary forms.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (ImaginaryForm core endClass fieldForm imaginaryProduct imaginarySymbol
  imaginarySymbol_imaginaryProduct isComplex_of_after symbolPairing translate)
open FurtherProofs.PropertyP
open FurtherProofs.Orbifold.MetricBundle (pairJets trivial)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {κ : Type*} [Fintype κ] {w : M → PiLp 2 fun _ : Fin 4 => ℝ} {σ : M → ℝ}

/-- **Operators with complex linear limits** are complex linear up to limits of operators of finite
rank. -/
theorem IsEndField.isAlmostComplex_of_mem_endClass {τ : M → ℝ} {Φ : κ → T.End J}
    {v : ∀ k, (Φ k).Slice → PiLp 2 fun _ : Fin 3 => ℝ} (hw : IsEndField Φ v w σ)
    (h : IsEndSystem τ Φ) {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {F : MetricBundle T V} {F' : ∀ k, MetricBundle (Φ k).frame.cylinder V}
    {hF' : ∀ k c, (F' k).IsIdentification (F' k) (translate (Φ k).Slice c)}
    {hF : ∀ k, (F' k).IsIdentification F (Φ k).map}
    {B : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] V →ₗ[ℝ] V}
    {B' : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] W →ₗ[ℝ] W}
    (hB : IsParallelPairing (trivial T ℝ).values F F B)
    (hB₃ : ∀ k, IsParallelPairing (trivial (Φ k).frame.cylinder ℝ).values (F' k) (F' k) B)
    (hv : ∀ k, (trivial (Φ k).frame.cylinder ℝ).values.IsBounded fun p => fieldForm (v k p.2))
    (hV : IsEndStructure (trivial T ℝ).values B w σ)
    (hW : IsEndStructure (trivial T ℝ).values B' w σ) {γ : Fin 4 → V →L[ℝ] W}
    (hγ : ∀ i p a, γ i (B p a) = B' p (γ i a))
    {K : ∀ k, (F' k).jets →L[ℝ] Lp W 2 (Φ k).frame.cylinder.volume}
    (hK : ∀ k, K k ∘L pairJets (hB₃ k) (hv k) = fieldMulL _ _ ((hv k).memLp B') ∘L K k)
    {L : F.jets →L[ℝ] Lp W 2 T.volume}
    (hL : L ∈ endClass atTop (fun k => h.pieces k W (hF' k) (hF k)) (F.diracOperator γ 0) K) :
    IsAlmostComplex (pairJets hB hw.isBounded)
      (fieldMulL T.volume _ (hw.isBounded.memLp B')) L := by
  refine InstantonKnot.isAlmostComplex_of_mem_endClass
    (fun k => h.isExhausting_pieces k W (hF' k) (hF k)) (fun k => ?_) (.of_forall fun a => ?_) hK hL
  · exact (hw.eventually_isComplex h hF' hF hB hB₃ hv hV hW k).mono fun _ hr =>
      isComplex_of_after hr
  · have h2 : F.diracOperator γ 0 ∘L pairJets hB hw.isBounded -
        fieldMulL T.volume _ (hw.isBounded.memLp B') ∘L F.diracOperator γ 0 =
          fieldMulL T.volume _ (hw.isBounded.memLp_gradient (symbolPairing γ B)) ∘L F.jetValue :=
      ContinuousLinearMap.ext fun u => sub_eq_of_eq_add'
        (MetricBundle.diracOperator_pairJets hB hγ hw.isBounded u)
    exact (congrArg (fun C => C ∘L core (fun k => h.pieces k W (hF' k) (hF k)) a ∈
      approximable F.jets (Lp W 2 T.volume)) h2).mpr (h.comp_core_mem hF' hF _ a)

variable {F : QuaternionBundle T} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
  {v : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℝ}
  (h : IsEndField (fun k => (W.toEnd k).toEnd) v w σ)
  (hv : ∀ k, (trivial (N k).frame.cylinder ℝ).values.IsBounded fun p => fieldForm (v k p.2))

/-- **Operators with complex linear limits** at the ends are complex linear on the ends. -/
theorem IsEndField.endClass_subset_operators
    {K : ∀ k, (N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume}
    (hK : ∀ k, K k ∘L pairJets (N k).bundle.cylinder.isParallelPairing_imaginaryProduct (hv k) =
      fieldMulL _ _ ((hv k).memLp imaginaryProduct) ∘L K k) :
    endClass atTop W.pieces (F.imaginaryForms.diracOperator imaginarySymbol 0) K ⊆
      h.operators F := fun _ hL =>
  ⟨W.isEndSystem.isLocallyNear_of_mem_endClass _ _ hL, h.isAlmostComplex_of_mem_endClass
    W.isEndSystem _ _ hv h.isEndStructure_imaginary h.isEndStructure_imaginary
    (fun i p a => imaginarySymbol_imaginaryProduct p i a) hK hL⟩

end FurtherProofs.Orbifold
