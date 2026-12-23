/-
Operators with given limits at the ends are carried along isomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CarriedForms

/-!
# One-forms on manifolds with ends and equivalences

Let isomorphisms of sections over manifolds with ends not depend on the time far out on the ends.
They carry operators with given limits at the ends to such operators.  The isomorphisms of one-forms
which belong to an equivalence have this property.

## Main results

* `FurtherProofs.InstantonKnot.IsCarriedAlong.comp_comp_mem_endClass`: **operators with limits**
  are carried to such operators.
* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence.exists_formMap_eq_id`: the isomorphisms
  of one-forms far out on the ends.
-/

open scoped Manifold ContDiff
open Set Function Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (valueTurn)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {n : ℕ} {κ : Type*} [Fintype κ]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **Operators with limits at the ends** are carried to such operators by isomorphisms of sections
which do not depend on the time far out on the ends. -/
theorem IsCarriedAlong.comp_comp_mem_endClass {T : MetricFrame I M (n + 1)}
    {T' : MetricFrame I' N (n + 1)} {F : MetricBundle T V} {F' : MetricBundle T' V} {τ : M → ℝ}
    {Φ : κ → T.End J} {τ' : N → ℝ} {Φ' : κ → T'.End J} (hΦ : IsEndSystem τ Φ)
    (hΦ' : IsEndSystem τ' Φ') {F₀ : ∀ k, MetricBundle (Φ k).frame.cylinder V}
    {F₀' : ∀ k, MetricBundle (Φ' k).frame.cylinder V}
    (hF₀ : ∀ k c, (F₀ k).IsIdentification (F₀ k) (translate (Φ k).Slice c))
    (hF : ∀ k, (F₀ k).IsIdentification F (Φ k).map)
    (hF₀' : ∀ k c, (F₀' k).IsIdentification (F₀' k) (translate (Φ' k).Slice c))
    (hF' : ∀ k, (F₀' k).IsIdentification F' (Φ' k).map) {a : F.jets ≃L[ℝ] F'.jets}
    {b : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T'.volume} {a₀ : ∀ k, (F₀ k).jets ≃L[ℝ] (F₀' k).jets}
    {b₀ : ∀ k, Lp W 2 (Φ k).frame.cylinder.volume ≃L[ℝ] Lp W 2 (Φ' k).frame.cylinder.volume}
    {φ : N → M} {A : N → V →L[ℝ] V} {B : N → W →L[ℝ] W} {σ : ∀ k, (Φ' k).Slice → (Φ k).Slice}
    {A₀ : ∀ k, (Φ' k).Slice → V →L[ℝ] V} {B₀ : ∀ k, (Φ' k).Slice → W →L[ℝ] W}
    (h : IsCarriedAlong a b φ A B) (h₀ : ∀ k, IsCarriedAlong (a₀ k) (b₀ k) (fun p => (p.1, σ k p.2))
      (fun p => A₀ k p.2) fun p => B₀ k p.2) (hφ : Injective φ) (hσ : ∀ k, Surjective (σ k))
    (hsign : ∀ k, (Φ' k).sign = (Φ k).sign) {R : ℝ} (hR : ∀ k p, R < (Φ k).sign * p.1 →
      φ ((Φ' k).map p) = (Φ k).map (p.1, σ k p.2) ∧ A ((Φ' k).map p) = A₀ k p.2 ∧
        B ((Φ' k).map p) = B₀ k p.2)
    {D₀ : F.jets →L[ℝ] Lp W 2 T.volume} {D₀' : F'.jets →L[ℝ] Lp W 2 T'.volume}
    (hD₀ : IsCompactOperator (D₀' ∘L a.toContinuousLinearMap - b.toContinuousLinearMap ∘L D₀))
    {L : ∀ k, (F₀ k).jets →L[ℝ] Lp W 2 (Φ k).frame.cylinder.volume}
    {D : F.jets →L[ℝ] Lp W 2 T.volume}
    (hD : D ∈ endClass atTop (fun k => hΦ.pieces k W (hF₀ k) (hF k)) D₀ L) :
    b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap ∈
      endClass atTop (fun k => hΦ'.pieces k W (hF₀' k) (hF' k)) D₀' fun k =>
        (b₀ k).toContinuousLinearMap ∘L L k ∘L (a₀ k).symm.toContinuousLinearMap := by
  refine InstantonKnot.comp_comp_mem_endClass hD (fun k => hΦ.eventually_isCarried_along hΦ' (hF₀ k)
    (hF k) (hF₀' k) (hF' k) (hsign k) hφ (hσ k) (fun p hp => (hR k p hp).1) h (h₀ k)
      (fun p hp => (hR k p hp).2.1) fun p hp => (hR k p hp).2.2) (.of_forall fun i => ?_)
  refine PropertyP.mem_approximable_comp (PropertyP.mem_approximable_of_isCompactOperator ?_) _
  refine (congrArg IsCompactOperator (funext fun u => ?_)).mp
    (hD₀.comp_clm a.symm.toContinuousLinearMap).neg
  simp

end Ends

namespace MetricBundle.IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [T2Space N] [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {T : MetricFrame I M 4}
  {T' : MetricFrame I' N 4} {F : MetricBundle T V} {F' : MetricBundle T' V}
  {j : OpenPartialHomeomorph N M} {U : N → V ≃ₗᵢ[ℝ] V} {K : Set N} (h : F'.IsEquivalence F j U K)
include h

/-- Off a compact set nothing changes. -/
private theorem exists_isCompact (G : T.Metric) : ∃ L : Set N, IsCompact L ∧ ∀ x ∉ L,
    formMap (T'.derivMatrix T j x) ((U x).symm : V →L[ℝ] V) = .id ℝ _ ∧
      formMap (valueTurn ((h.comap G).turnAlong G.toStretch j x)) ((U x).symm : V →L[ℝ] V) =
        .id ℝ _ := by
  obtain ⟨L, hL, h1⟩ := G.exists_isCompact
  obtain ⟨L', hL', h2⟩ := (h.comap G).exists_isCompact
  refine ⟨K ∪ L' ∪ j ⁻¹' L, (h.isCompact.union hL').union
    (h.diffeomorph.toHomeomorph.isCompact_preimage.2 hL), fun x hx => ?_⟩
  simp only [mem_union, not_or] at hx
  have h3 : (h.comap G).turnAlong G.toStretch j x = 1 := by
    rw [MetricFrame.Stretch.turnAlong, h1 _ hx.2, h2 x hx.1.2, h.derivMatrix_eq_one hx.1.1]
    simp
  rw [h3, valueTurn_one, h.derivMatrix_eq_one hx.1.1, h.lift_eq hx.1.1]
  exact ⟨formMap_one_id, formMap_one_id⟩

/-- **Far out on the ends** the isomorphisms of one-forms do not change the values. -/
theorem exists_formMap_eq_id {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*}
    [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {τ : N → ℝ}
    {Φ : κ → T'.End J} (hΦ : IsEndSystem τ Φ) (G : T.Metric) : ∃ R, ∀ k p,
    R < (Φ k).sign * p.1 →
      formMap (T'.derivMatrix T j ((Φ k).map p)) ((U ((Φ k).map p)).symm : V →L[ℝ] V) = .id ℝ _ ∧
      formMap (valueTurn ((h.comap G).turnAlong G.toStretch j ((Φ k).map p)))
        ((U ((Φ k).map p)).symm : V →L[ℝ] V) = .id ℝ _ := by
  obtain ⟨C, hC, h1⟩ := h.exists_isCompact G
  obtain ⟨B, hB⟩ := hC.bddAbove_image hΦ.contMDiff.continuous.continuousOn
  refine ⟨max 0 B, fun k p hp => h1 _ fun h2 => ?_⟩
  have h3 := hB (mem_image_of_mem τ h2)
  rw [hΦ.apply_map k p (((Φ k).mem_source_map p).2 ((le_max_left _ _).trans_lt hp))] at h3
  exact ((le_max_right _ _).trans_lt hp).not_ge h3

end MetricBundle.IsEquivalence

end FurtherProofs.InstantonKnot
