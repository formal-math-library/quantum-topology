/-
Operators on forms with real values which are complex linear on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DiracEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndFieldExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceProduct
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexJets

/-!
# Complex linear operators on forms with real values

A one-form of length one on the slices at the ends of a four-manifold is part of a self-dual
two-form there, and the product with this two-form is a complex structure of the one-forms.  The
operators over the cylinders with complex linear terms over the slices are complex linear.  So there
are operators of first order over the four-manifold which are complex linear on the ends, and some
of them are invertible with finitely many further unknowns and equations.

## Main results

* `FurtherProofs.InstantonKnot.IsComplexField.lineOperator_comp`: complex linear operators over a
  cylinder.
* `FurtherProofs.InstantonKnot.IsEndField.exists_isInvertible_forms`: operators on forms with real
  values which are complex linear on the ends.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP (IsAlmostComplex IsDiracSymbol)
open FurtherProofs.InstantonKnot.MetricBundle (pairJets trivial)

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

/-- Operators which commute, read through isomorphisms. -/
theorem comp_eq_of_dense {X Y X' Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {e : X ≃L[ℝ] X'} {f : Y ≃L[ℝ] Y'} {L : X →L[ℝ] Y}
    {L' : X' →L[ℝ] Y'} {A : X →L[ℝ] X} {A' : Y →L[ℝ] Y} {B : X' →L[ℝ] X'} {B' : Y' →L[ℝ] Y'}
    {v : X' →L[ℝ] Y'} (hv : DenseRange v) (hL : ∀ x, L' (e x) = f (L x))
    (hA : ∀ x, e (A x) = B (e x)) (hA' : ∀ x, B' (v x) = f (A' (f.symm (v x))))
    (hB : ∀ x, L' (B x) = B' (L' x)) : L ∘L A = A' ∘L L := by
  have h1 (y : Y') : B' y = f (A' (f.symm y)) :=
    hv.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) hA'
  refine ContinuousLinearMap.ext fun x => f.injective ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hL, hA, hB, h1, hL,
    f.symm_apply_apply]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Slice

variable {N : Type} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {S : MetricFrame J N 3} (F : MetricBundle S V) {v : N → PiLp 2 fun _ : Fin 3 => ℝ}
  (hv : (trivial S ℝ).forms.IsSmooth v) (hv1 : ∀ y, ‖v y‖ = 1)

omit [MeasurableSpace E'] [BorelSpace E'] in
include hv hv1 in
private theorem isComplexField_sliceProduct [CompactSpace N] :
    IsComplexField (F.prod F.forms) (hessianSymbol V) fun y => sliceProduct V (v y) where
  isSmooth hu := isSmooth_sliceProduct F hv hu
  apply_apply y := sliceProduct_sliceProduct (hv1 y)
  norm_apply y := norm_sliceProduct (hv1 y)
  symbol_apply i y := sliceProduct_hessianSymbol (v y) i

end Slice

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {ρ : V ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S} {γ : Fin (n + 1) → V →L[ℝ] W} {β : Fin n → S →L[ℝ] S}
  {F : MetricBundle Ψ.frame S} {G : MetricBundle Ψ.frame.cylinder V}

/-- Operators over a cylinder as evolution operators. -/
private theorem exists_evolution (hσ : ∀ p, σ (γ 0 p) = ρ p)
    (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
    (hρ : IsParallel G F.cylinder ρ.toLinearEquiv.toLinearMap)
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    ∃ (Φ : G.jets ≃L[ℝ] F.cylinder.jets)
      (σ' : Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp S 2 Ψ.frame.cylinder.volume),
      (∀ K, F.cylinder.jetValue (Φ K) =ᵐ[Ψ.frame.cylinder.volume] fun p => ρ (G.jetValue K p)) ∧
      (∀ f, σ' f =ᵐ[Ψ.frame.cylinder.volume] fun p => σ (f p)) ∧
      ∀ K, F.evolution β b (Φ K) = σ' (F.lineOperator G γ ρ σ.symm b K) := by
  refine (MetricBundle.exists_evolution_eq (ρ := ρ.toContinuousLinearEquiv)
    (σ := σ.toContinuousLinearEquiv) hρ hρ.symm fun i => Fin.cases hσ hσβ i).elim fun Φ hΦ => ?_
  exact ⟨Φ, σ.toContinuousLinearEquiv.compLpL Ψ.frame.cylinder.volume 2, fun K =>
    (EventuallyEq.of_eq (congrArg (fun f : Lp S 2 Ψ.frame.cylinder.volume => ⇑f) (hΦ.2.1 K))).trans
      (ρ.toContinuousLinearEquiv.coeFn_compLpL _ _ _),
    σ.toContinuousLinearEquiv.coeFn_compLpL _ _, hΦ.2.2 b⟩

/-- **Operators over a cylinder** are complex linear if those over the slices are so. -/
theorem IsComplexField.lineOperator_comp {Y : Ψ.Slice → S →L[ℝ] S} (hY : IsComplexField F β Y)
    (hγ : IsDiracSymbol γ) (hσ : ∀ p, σ (γ 0 p) = ρ p) (hβ : IsParallelSymbol F F β)
    (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
    (hρ : IsParallel G F.cylinder ρ.toLinearEquiv.toLinearMap)
    {b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : hY.IsLinearTerm hβ b) {A : G.jets →L[ℝ] G.jets}
    {A' : Lp W 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    (hA : ∀ K, (fun p => ρ (G.jetValue (A K) p)) =ᵐ[Ψ.frame.cylinder.volume]
      fun p => Y p.2 (ρ (G.jetValue K p)))
    (hA' : ∀ f, (fun p => σ (A' f p)) =ᵐ[Ψ.frame.cylinder.volume] fun p => Y p.2 (σ (f p))) :
    F.lineOperator G γ ρ σ.symm (.const ℝ b) ∘L A =
      A' ∘L F.lineOperator G γ ρ σ.symm (.const ℝ b) := by
  obtain ⟨Φ, σ', h1, hσ', hΦ⟩ := exists_evolution hσ hσβ hρ (.const ℝ b)
  have h2 (K : G.jets) : Φ (A K) = hY.jetsI (Φ K) := by
    refine F.cylinder.injective_jetValue (Lp.ext ?_)
    filter_upwards [h1 (A K), hA K, hY.coeFn_jetValue_jetsI (Φ K), h1 K] with p h3 h4 h5 h6
    exact h3.trans (h4.trans ((congrArg (Y p.2) h6).symm.trans h5.symm))
  have h3 (K : F.cylinder.jets) :
      hY.lpI (F.cylinder.jetValue K) = σ' (A' (σ'.symm (F.cylinder.jetValue K))) := by
    rw [← hY.jetValue_jetsI]
    refine Lp.ext ?_
    filter_upwards [hY.coeFn_jetValue_jetsI K, hσ' (A' (σ'.symm (F.cylinder.jetValue K))),
      hA' (σ'.symm (F.cylinder.jetValue K)), hσ' (σ'.symm (F.cylinder.jetValue K))]
      with p h3 h4 h5 h6
    have h7 := congrArg (fun f : Lp S 2 Ψ.frame.cylinder.volume => f p)
      (σ'.apply_symm_apply (F.cylinder.jetValue K))
    exact h3.trans ((congrArg (Y p.2) (h7.symm.trans h6)).trans (h4.trans h5).symm)
  exact comp_eq_of_dense F.cylinder.denseRange_jetValue hΦ h2 h3 fun K => hY.evolution_jetsI hβ
    (inner_sliceSymbol hγ hσ hσβ) (sliceSymbol_sliceSymbol hγ hσ hσβ) (fun _ => hb) K

end Line

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {Ψ : T.End J} (F : MetricBundle Ψ.frame V)

/-- **Complex linear operators** over a cylinder: forms with values in a bundle. -/
private theorem exists_isInvertible_lineOperator {v : Ψ.Slice → PiLp 2 fun _ : Fin 3 => ℝ}
    (hv : (trivial Ψ.frame ℝ).forms.IsSmooth v) (hv1 : ∀ y, ‖v y‖ = 1) :
    ∃ b : Completion (SmoothSection (F.prod F.forms)) →L[ℝ]
      Completion (SmoothSection (F.prod F.forms)),
      ((F.prod F.forms).lineOperator F.cylinder.forms (valueSymbol V) (consForm 3 V).symm
        (consForm 3 V).symm.symm (.const ℝ b)).IsInvertible ∧
      (F.prod F.forms).lineOperator F.cylinder.forms (valueSymbol V) (consForm 3 V).symm
          (consForm 3 V).symm.symm (.const ℝ b) ∘L
          pairJets F.cylinder.isParallelPairing_formProduct (isBounded_fieldForm hv) =
        fieldMulL _ _ ((isBounded_fieldForm hv).memLp (formProduct V)) ∘L
          (F.prod F.forms).lineOperator F.cylinder.forms (valueSymbol V) (consForm 3 V).symm
            (consForm 3 V).symm.symm (.const ℝ b) := by
  have hY := isComplexField_sliceProduct F hv hv1
  have hσ (p : PiLp 2 fun _ : Fin 4 => V) :
      (consForm 3 V).symm (valueSymbol V 0 p) = (consForm 3 V).symm p := by
    rw [valueSymbol_zero]
    rfl
  have hβ := isParallelSymbol_hessianSymbol F
  obtain ⟨b, hb, c, hc, hb'⟩ := hY.exists_isLinearTerm hβ
    (inner_sliceSymbol isDiracSymbol_valueSymbol hσ consForm_symm_valueSymbol)
    (sliceSymbol_sliceSymbol isDiracSymbol_valueSymbol hσ consForm_symm_valueSymbol)
  refine ⟨b, isInvertible_lineOperator isDiracSymbol_valueSymbol hσ hβ consForm_symm_valueSymbol
    F.isParallel_consForm.symm hc hb', hY.lineOperator_comp isDiracSymbol_valueSymbol hσ hβ
      consForm_symm_valueSymbol F.isParallel_consForm.symm hb (fun K => ?_) fun f => ?_⟩
  · filter_upwards [MetricBundle.coeFn_jetValue_pairJets F.cylinder.isParallelPairing_formProduct
      (isBounded_fieldForm hv) K] with p h1
    exact (congrArg (consForm 3 V).symm h1).trans (sliceProduct_symm _ _).symm
  · filter_upwards [coeFn_fieldMulL ((isBounded_fieldForm hv).memLp (formProduct V)) f] with p h1
    exact (congrArg (consForm 3 V).symm h1).trans (sliceProduct_symm _ _).symm

end Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {κ : Type*} [Fintype κ] {τ : M → ℝ} {Φ : κ → T.End J}
  {v : ∀ k, (Φ k).Slice → PiLp 2 fun _ : Fin 3 => ℝ} {w : M → PiLp 2 fun _ : Fin 4 => ℝ}
  {s : M → ℝ}

/-- **Operators on forms with real values** which are complex linear on the ends: with finitely many
further unknowns and equations some of them are invertible. -/
theorem IsEndField.exists_isInvertible_forms (h : IsEndField Φ v w s) (hΦ : IsEndSystem τ Φ)
    (hv : ∀ k, (trivial (Φ k).frame ℝ).forms.IsSmooth (v k)) (hv1 : ∀ k y, ‖v k y‖ = 1) :
    ∃ (r m : ℕ) (R : (trivial T ℝ).forms.jets × (Fin r → ℝ) →L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume × (Fin m → ℝ)), R.IsInvertible ∧
      (trivial T ℝ).forms.IsLocallyNear ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0)
        (corner R) ∧
      IsAlmostComplex (pairJets (trivial T ℝ).isParallelPairing_formProduct h.isBounded)
        (fieldMulL T.volume _ (h.isBounded.memLp (formProduct ℝ))) (corner R) := by
  choose b hb hb' using fun k => exists_isInvertible_lineOperator (trivial (Φ k).frame ℝ) (hv k)
    (hv1 k)
  have hσ (p : PiLp 2 fun _ : Fin 4 => ℝ) :
      (consForm 3 ℝ).symm (valueSymbol ℝ 0 p) = (consForm 3 ℝ).symm p := by
    rw [valueSymbol_zero]
    rfl
  obtain ⟨r, m, R, hR, i⟩ :=
    (trivial T ℝ).isParallelSymbol_valueSymbol.exists_isInvertible_endClass
      isDiracSymbol_valueSymbol hΦ
      (fun k => (Φ k).isSliceBundle_values ((Φ k).isIdentification_trivial ℝ)) hσ
      (fun k => isParallelSymbol_hessianSymbol (trivial (Φ k).frame ℝ)) consForm_symm_valueSymbol
      (fun k c => ((trivial (Φ k).frame ℝ).isIdentification_translate c).forms)
      (fun k => ((Φ k).isIdentification_trivial ℝ).forms)
      (fun k => (trivial (Φ k).frame ℝ).isParallel_consForm.symm) hb
  exact ⟨r, m, R, i, hΦ.isLocallyNear_of_mem_endClass _ _ hR, h.isAlmostComplex_of_mem_endClass hΦ
    (trivial T ℝ).isParallelPairing_formProduct
    (fun k => (trivial (Φ k).frame ℝ).cylinder.isParallelPairing_formProduct)
    (fun k => isBounded_fieldForm (hv k)) (h.isEndStructure ℝ) (h.isEndStructure ℝ)
    (fun i p a => valueSymbol_formProduct p i a) hb' hR⟩

end FurtherProofs.InstantonKnot
