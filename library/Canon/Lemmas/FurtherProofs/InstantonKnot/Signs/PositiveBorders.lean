/-
Signs of borders which are positive on the solutions, for equations whose terms depend on two times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeightedBasis

/-!
# Positive borders on slow paths

Let a linearised equation be onto, and let a border of it on slow paths be positive on the
solutions.  After a small exponential weight the border has a sign over the cylinder.  It is the
sign of the equation without a weight.

## Main result

* `FurtherProofs.InstantonKnot.IsSlidingTerm.eventually_hasSign_of_isPositiveOn`: the sign.
-/

open Filter Manifold MeasureTheory Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open MonopoleFloer (IsPositiveOn)
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Carried

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {k : ℕ}
  {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)}

theorem corner_carried_mem_carriedClass {𝒟 : Set (E →L[ℝ] F)} (hS : corner S ∈ 𝒟) :
    corner (carried a b S) ∈ carriedClass a b 𝒟 := by
  rw [corner_carried]
  exact comp_comp_mem_carriedClass hS

/-- The values of a carried operator. -/
theorem carried_apply_mk_zero (x : E) : carried a b S (a x, 0) = (b (S (x, 0)).1, (S (x, 0)).2) :=
  congrArg (fun x => (b (S (x, 0)).1, (S (x, 0)).2)) (a.symm_apply_apply x)

/-- The sign of a carried operator for the carried signs. -/
theorem carried_apply_carried (σ : BorderFunction E F) : σ.carried a b (carried a b S) = σ S :=
  congrArg (fun S => σ S) (carried_symm_carried S)

theorem det_carried_pos {J : Fin k → E}
    (h : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det) :
    0 < (Matrix.of fun i j => (carried a b S (a (J j), 0)).2 i).det := by
  simpa only [carried_apply_mk_zero] using h

end Carried

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N]

/-- The slices of the cylinder carry the Borel sets. -/
private local instance : MeasurableSpace N := borel N

/-- The slices of the cylinder carry the Borel sets. -/
private local instance : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  {A : End ℝ (SmoothSection F)} {hA : SolvableOperator A}
  {k k' : EReal → EReal → End ℝ (SmoothSection F)}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {D : EReal → EReal → X → X} [Nonempty N]
  {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- **Borders which are positive on the solutions** have the sign of the operator without a weight,
for small weights. -/
theorem IsSlidingTerm.eventually_hasSign_of_isPositiveOn (h : IsSlidingTerm hA k B)
    (h' : ∀ p q (v : SmoothSection F), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)
    (hc : HasSmoothCore hA) (hΦ : IsSlowSpace hA Φ 0)
    (hD : ∀ p q, IsPathOperator A (fun t => k (t + p) (t + q)) Φ (D p q))
    (hβ : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hβA : -hβ.operator = A) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {L : Icc 0 δ₀ → G →L[ℝ] G'}
    {𝒟 : Icc 0 δ₀ → Set (G →L[ℝ] G')} {σ : Icc 0 δ₀ → BorderFunction G G'}
    (hσ : OrientsMoving L 𝒟 σ) {a : G ≃L[ℝ] F.cylinder.jets} {b : G' ≃L[ℝ] Lp V 2 T.cylinder.volume}
    {p q : EReal}
    (hL : ∀ δ : Icc 0 δ₀, b.toContinuousLinearMap ∘L L δ ∘L a.symm.toContinuousLinearMap =
      slidingOperator β B δ p q) {m : ℕ} {S : G × (Fin 0 → ℝ) →L[ℝ] G' × (Fin m → ℝ)}
    (hS : corner S = L ⟨0, left_mem_Icc.2 hδ₀.le⟩) (hS𝒟 : corner S ∈ 𝒟 ⟨0, left_mem_Icc.2 hδ₀.le⟩)
    (hS' : S.IsInvertible) {J : Fin m → G} (hJ : ∀ j, (S (J j, 0)).1 = 0)
    (hdet : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det) {w : Fin m → U}
    (hw : ∀ j, F.sliceEquiv (F.cylinder.jetValue (a (J j))) =ᵐ[volume] fun t =>
      (Φ (w j) t : Completion (SmoothSection F))) (hDw : ∀ j, D p q (w j) = 0)
    {Q₀ : Set (X → ℝ)} {f : Border X X} (hf : f.IsFraming (D p q) U U Q₀) (hm : f.m = 0)
    (hfw : IsPositiveOn f fun j => (w j : X)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) (hδ' : δ ∈ Icc 0 δ₀),
      (hΦ.fasterSpaces hδ).HasSign (slidingOperator β B δ p q) ((σ ⟨δ, hδ'⟩).carried a b) f
        (σ ⟨0, left_mem_Icc.2 hδ₀.le⟩ S) := by
  have h0 : corner (carried a b S) = slidingOperator β B 0 p q := (corner_carried S).trans
    ((congrArg (fun L => b.toContinuousLinearMap ∘L L ∘L a.symm.toContinuousLinearMap) hS).trans
      (hL _))
  have h1 := hσ.carried (a := a) (b := b)
  simp only [hL] at h1
  have h2 := h1.eventually_hasSign_of_isPositiveOn hδ₀ (D := D p q) (v := fun j => (w j : X)) h0
    (corner_carried_mem_carriedClass hS𝒟) (isInvertible_carried hS')
    (fun j => by rw [carried_apply_mk_zero, hJ, map_zero]) (det_carried_pos hdet) hw
  rw [carried_apply_carried] at h2
  filter_upwards [h2, h.eventually_realises h' hc hΦ hD hβ hs hcl hβA,
    h.eventually_gains h' hc hΦ hD, eventually_all.2 fun j => hΦ.eventually_mem_fasterPart (w j).2]
    with δ h3 h4 h5 h6 hδ hδ'
  exact h3 hδ' _ _ (h4 hδ p q).2 (fun j => ⟨⟨w j, h6 j⟩, rfl, rfl, hDw j⟩)
    ((h5 p q).isFraming fasterPart_le hf fun j => (Fin.cast hm j).elim0) hm hfw

end FurtherProofs.InstantonKnot
