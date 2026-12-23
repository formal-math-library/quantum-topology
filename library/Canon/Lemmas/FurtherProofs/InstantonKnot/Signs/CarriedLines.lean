/-
Signs over a cylinder in one bundle are signs in another.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOperators

/-!
# Operators over a cylinder in two bundles

An isomorphism of two bundles over a cylinder which does not depend on the time carries the
operators with given limits in one bundle to those in the other.  It carries signs which multiply
when the cylinder is cut to such signs.

## Main results

* `FurtherProofs.InstantonKnot.carriedClass_lineOperators`: the operators with given limits.
* `FurtherProofs.InstantonKnot.multiplies_carried_lineOperators`: **signs which multiply**.
-/

open scoped ContDiff
open Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricFrame.End (laterPieces)

/-- Isomorphisms which carry the operator `T` to `T'` carry no other operator to `T'`. -/
theorem comp_comp_eq_iff {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {T : E →L[ℝ] F}
    {K T' : G →L[ℝ] H} (h : ∀ u, b (T u) = T' (a u)) :
    b.symm.toContinuousLinearMap ∘L K ∘L a.toContinuousLinearMap = T ↔ K = T' := by
  refine ⟨fun hK => ContinuousLinearMap.ext fun u => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := a.surjective u
    rw [← h, ← hK]
    exact (b.apply_symm_apply _).symm
  · rintro rfl
    exact ContinuousLinearMap.ext fun u => b.symm_apply_eq.2 (h u).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W} {γ₀ : Fin (n + 1) → V →L[ℝ] V}
  {a : F'.jets ≃L[ℝ] F.cylinder.jets}
  {b : Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp V 2 Ψ.frame.cylinder.volume}
  {A : V' →L[ℝ] V} {B : W →L[ℝ] V}
  {σ σ₁ σ₂ : BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}
  {r s t : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- Isomorphisms which respect the operators of each slice term carry the operators with the limits
`r` and `s` to those in the other bundle. -/
theorem carriedClass_lineOperators
    (h : ∀ β u, b (F.lineOperator F' γ L L' β u) =
      F.lineOperator F.cylinder γ₀ (.id ℝ V) (.id ℝ V) β (a u)) :
    carriedClass a b (F.lineOperators F' γ L L' r s) =
      F.lineOperators F.cylinder γ₀ (.id ℝ V) (.id ℝ V) r s :=
  Set.ext fun _ => exists_congr fun β => and_congr_right fun _ => and_congr_right fun _ =>
    comp_comp_eq_iff (h β)

/-- **Signs which multiply** in one bundle are signs which multiply in the other. -/
theorem multiplies_carried_lineOperators
    (h : ∀ β u, b (F.lineOperator F' γ L L' β u) =
      F.lineOperator F.cylinder γ₀ (.id ℝ V) (.id ℝ V) β (a u))
    (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    (ha : ∀ u, F.cylinder.jetValue (a u) =ᵐ[Ψ.frame.cylinder.volume] fun p => A (F'.jetValue u p))
    (hb : ∀ f, b f =ᵐ[Ψ.frame.cylinder.volume] fun p => B (f p)) {c : ℝ}
    (hσ : Multiplies atTop (laterPieces W hF' c) 1 (F.lineOperators F' γ L L' r t) σ
      (F.lineOperators F' γ L L' r s) σ₁ (F.lineOperators F' γ L L' s t) σ₂) :
    Multiplies atTop (laterPieces V F.isIdentification_translate c) 1
      (F.lineOperators F.cylinder γ₀ (.id ℝ V) (.id ℝ V) r t) (σ.carried a b)
      (F.lineOperators F.cylinder γ₀ (.id ℝ V) (.id ℝ V) r s) (σ₁.carried a b)
      (F.lineOperators F.cylinder γ₀ (.id ℝ V) (.id ℝ V) s t) (σ₂.carried a b) := by
  have h1 := hσ.carried (Q := laterPieces V F.isIdentification_translate c) (a := a) (b := b)
    (a₁ := a) (b₁ := b) (a₂ := a) (b₂ := b) (.of_forall
      (MetricFrame.End.isCarried_laterPieces_along hF' F.isIdentification_translate rfl (σ := id)
        (A₀ := fun _ => A) (B₀ := fun _ => B) ⟨tendsto_id, ha, hb⟩ c))
  simpa only [carriedClass_lineOperators h] using h1

end FurtherProofs.InstantonKnot
