/-
Evolution equations on paths which decay at both ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndDecay
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.IndexCount
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareIntegrablePaths
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Extension
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.PathLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CylinderSymbol
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.PathEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PathSpaces

/-!
# Evolution equations on decaying paths

The paths of smooth sections over a closed manifold which decay exponentially at both ends are
square integrable over the cylinder.  An evolution equation whose limits at both ends have no kernel
is realised on them by an operator on the sections of class `L²_1`.  This applies to the linearised
equation along a path of connections with non-degenerate limits.

## Main definition

* `FurtherProofs.Orbifold.IsPathSpace.formSpaces`: decaying paths as forms over the cylinder.

## Main results

* `FurtherProofs.Orbifold.IsPathSpace.realises_evolution`: evolution equations.
* `FurtherProofs.Orbifold.IsPathSpace.realises_sliceDeriv`: the linearised equation.
-/

open Set Filter Manifold MeasureTheory Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (RegularOperator SolvableOperator)
open FurtherProofs.PropertyP (FormSpace)
open scoped Manifold ContDiff Quaternion NNReal Topology BoundedContinuousFunction
open scoped RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (HasSmoothCore ImaginaryForm IsOrderZero IsPathOperator)

open FurtherProofs.InstantonKnot (WeakSpaces coe_mem_weightedBounded cylinderSymbol)

open FurtherProofs.InstantonKnot (exists_mem_weightedBounded_of_isWeak hessianMap_hessianMap)

open FurtherProofs.InstantonKnot (hessianSymbol inner_hessianMap)

open FurtherProofs.InstantonKnot (memLp_of_mem_weightedBounded)

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}

/-- Decaying paths are square integrable. -/
theorem IsPathSpace.memLp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {A : End ℝ G} {hA : SolvableOperator A} {Φ : U₀ →ₗ[ℝ] ℝ → G}
    (h : IsPathSpace hA Φ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
    (u : U₀) : MemLp (fun t => Real.exp ((0 : ℝ → ℝ) t) • (Φ u t : Completion G)) 2 volume := by
  obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨u, rfl⟩
  simpa using memLp_of_mem_weightedBounded i.2 (coe_mem_weightedBounded (hi ()))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N]

/-- **The evolution equation on decaying paths** is realised by an operator of class `L²_1`, if the
limits at both ends have no kernel. -/
theorem IsPathSpace.realises_evolution {n : ℕ} {T : MetricFrame I N n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {β : Fin n → V →L[ℝ] V} {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F} {D : X → X}
    {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {Q Q' : End ℝ (SmoothSection F)} {C C' : Completion (SmoothSection F) →L[ℝ]
      Completion (SmoothSection F)} {A : End ℝ (SmoothSection F)} {hA : SolvableOperator A}
    (h : IsPathSpace hA Φ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
    (hL : IsTimeOperator A (F.cylinder.diracOperator (cylinderSymbol β) 0))
    (hc : HasSmoothCore hA) {K : ℝ → End ℝ (SmoothSection F)} (hK : IsOrderZero hA K B)
    (hD : IsPathOperator A K Φ D) (hB : Tendsto B atBot (𝓝 C)) (hB' : Tendsto B atTop (𝓝 C'))
    (hC : ∀ u : SmoothSection F, C u = (Q u : SmoothSection F))
    (hC' : ∀ u : SmoothSection F, C' u = (Q' u : SmoothSection F))
    (hQ : RegularOperator (Q - A)) (hQ' : RegularOperator (Q' - A))
    (h0 : ∀ u, (Q - A) u = 0 → u = 0) (h0' : ∀ u, (Q' - A) u = 0 → u = 0) :
    (h.weakSpaces (φ := 0) contDiff_const h.memLp).Realises D (F.evolution β B) := by
  refine h.realises (B := B) (B' := B) contDiff_const h.memLp hc hK hD hL
    (fun t => by simp) fun i f x hf hx hw => ?_
  obtain ⟨ε, hε, h1⟩ := exists_mem_weightedBounded_of_isWeak hA.toRegularOperator hB hB' hC hC'
    hQ hQ' h0 h0' i.2 (hf ()) hx hw
  exact ⟨⟨ε, hε.1⟩, fun _ => ⟨h1, (), neg_le_neg hε.2, hε.2⟩⟩

variable {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F.imaginaryPairs} {D : X → X} {h0 : F.forms.IsSmooth 0}
  {hT : SolvableOperator (-F.hessian h0)}

/-- **Decaying paths of pairs as square integrable forms** over the cylinder. -/
def IsPathSpace.formSpaces
    (h : IsPathSpace hT Φ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ)) :
    WeakSpaces U₀ F.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.cylinder.volume) :=
  (h.weakSpaces (φ := 0) contDiff_const h.memLp).congr F.toPairJets (toPairs T)

/-- **The linearised equation along a path of connections** with non-degenerate limits is realised
on decaying paths by its operator on the forms of class `L²_1`. -/
theorem IsPathSpace.realises_sliceDeriv [SecondCountableTopology N]
    (h : IsPathSpace hT Φ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
    (hc : HasSmoothCore hT) {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnectionPath a)
    {B : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)}
    (hK : IsOrderZero hT (fun t => S.hessian (ha.isConnection t) - F.hessian h0) B)
    (hD : IsPathOperator (-F.hessian h0)
      (fun t => S.hessian (ha.isConnection t) - F.hessian h0) Φ D)
    {α β : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hα : F.IsConnection α) (hβ : F.IsConnection β)
    (hl : TendstoUniformly a α atBot) (hr : TendstoUniformly a β atTop)
    (hnα : ∀ u, S.hessian hα u = 0 → u = 0) (hnβ : ∀ u, S.hessian hβ u = 0 → u = 0)
    {A : ℝ × N → FormSpace} (hA : F.cylinder.IsConnection A)
    (hAa : ∀ p, A p = liftForm (a p.1 p.2)) {φ : ℝ → ℝ} {hφ : ContDiff ℝ ∞ φ}
    {hφ' : ∀ k, ∃ C, ∀ t, ‖iteratedDeriv k φ t‖ ≤ C} (hφ1 : ∀ t, φ t = 1)
    (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C) :
    h.formSpaces.Realises D ((S.perturbation φ hφ hφ').sliceDeriv hA hb hC 0) := by
  have h0' : F.IsConnection 0 := ⟨h0, fun _ _ => rfl⟩
  refine (S.exists_coe_hessian_sub hα h0').elim fun P hP =>
    (S.exists_coe_hessian_sub hβ h0').elim fun P' hP' => ?_
  have e (Q : End ℝ (SmoothSection F.imaginaryPairs)) : Q - F.hessian h0 - -F.hessian h0 = Q := by
    rw [sub_neg_eq_add, sub_add_cancel]
  have hL := IsParallelSymbol.isTimeOperator (F := F.imaginaryPairs)
    (β := fun i => (hessianSymbol ℍ[ℝ] i).restrict (InstantonKnot.QuaternionBundle.hessianSymbol_mem
        i))
    F.isParallelSymbol_imaginaryPairs (fun i p q => inner_hessianMap i p.1 q.1)
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
  rw [← QuaternionBundle.hessian_eq_operator h0] at hL
  exact (h.realises_evolution hL hc hK hD (SliceTerm.tendsto_hessian_sub ha hα hK.apply_coe hP hl)
    (SliceTerm.tendsto_hessian_sub ha hβ hK.apply_coe hP' hr) hP hP'
    ((e _).symm ▸ (S.solvableOperator_hessian hα).toRegularOperator)
    ((e _).symm ▸ (S.solvableOperator_hessian hβ).toRegularOperator)
    ((e _).symm ▸ hnα) ((e _).symm ▸ hnβ)).congr
      (SliceTerm.toPairs_sliceDeriv ha hA hAa hφ1 hb hC hK.apply_coe)

end FurtherProofs.Orbifold
