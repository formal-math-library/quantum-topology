/-
Cutting far out on the ends under equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Motion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends

/-!
# Cutting off and equivalences

Let two manifolds with ends be equivalent, by a diffeomorphism which is the identity far out on the
ends.  Then it is the same to cut a section far out and to carry the pieces along or to carry the
section along and to cut it afterwards.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.eventually_isCarried`: the
  places of the cuts correspond.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {h : F'.IsEquivalence F j U K} {Λ Φ : Type*}

/-- Off a compact set nothing changes. -/
private theorem IsImage.eq_id {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ}
    (hP : h.IsImage P P') (l : Λ) {x : N} (hx : x ∉ K) (h1 : (P.metric l).toFun (j x) = 1)
    (h2 : (P'.metric l).toFun x = 1) :
    (h.variation x : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) = .id ℝ _ ∧
      (hP.value l x : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) = .id ℝ _ := by
  have h3 : (P'.metric l).turnAlong (P.metric l) j x = 1 := by
    rw [MetricFrame.Stretch.turnAlong, h1, h2, h.derivMatrix_eq_one hx]
    simp
  have h4 : PropertyP.valueTurn (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
    rw [valueTurn_eq_sum (one_mem _)]
    simp [Matrix.one_apply, symbolMatrix]
  refine ⟨ContinuousLinearMap.ext fun a => toForm.injective ((h.toForm_variation x a).trans ?_),
    ContinuousLinearMap.ext fun a => toForm.injective ((hP.toForm_value l x a).trans ?_)⟩
  · rw [h.derivMatrix_eq_one hx, h.lift_eq hx]
    exact congrArg (fun L : _ →L[ℝ] _ => L (toForm a)) formMap_one_id
  · rw [h3, h4, h.lift_eq hx]
    exact congrArg (fun L : _ →L[ℝ] _ => L (toForm a)) formMap_one_id

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [SigmaCompactSpace M] [T2Space M] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N] [I'.Boundaryless] [SigmaCompactSpace N] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends S ε} {W' : F'.Ends S ε} {R : ℝ}

/-- Isomorphisms of sections which are the identity far out on an end respect its cuts. -/
private theorem eventually_isCarried {φ : N → M} (hφ : Injective φ) {k : κ}
    (hj : ∀ p, R < ε k * p.1 → φ ((W'.endAt k).map p) = (W.endAt k).map p)
    {a : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets}
    {b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume}
    {A B : N → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4} (ha : IsCarriedAlong a b φ A B)
    (hA : ∀ p, R < ε k * p.1 →
      A ((W'.endAt k).map p) = .id ℝ _ ∧ B ((W'.endAt k).map p) = .id ℝ _) :
    ∀ᶠ r in atTop, (W.pieces k r).IsCarried (W'.pieces k r) a b (a.prodCongr (.refl ℝ _))
      (b.prodCongr (.refl ℝ _)) :=
  W.isEndSystem.eventually_isCarried_along (k := k) W'.isEndSystem (k₁ := k) _ _ _ _ rfl hφ
    (show Surjective (id : (S k).Slice → (S k).Slice) from surjective_id) hj ha
      (A₀ := fun _ => .id ℝ _) (B₀ := fun _ => .id ℝ _)
        ⟨tendsto_id, fun _ => .rfl, fun _ => .rfl⟩ (fun p hp => (hA p hp).1) fun p hp => (hA p hp).2

/-- **The places of the cuts correspond** far out on the ends. -/
theorem IsImage.eventually_isCarried
    (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    {P : Family F Λ} {P' : Family F' Λ} {c : Λ → (M → FormSpace) → Φ}
    {c' : Λ → (N → FormSpace) → Φ} (hP : h.IsImage (P.problem c) (P'.problem c'))
    (hc : ∀ y, Continuous fun l => ((P.problem c).metric l).toFun y)
    (hc' : ∀ x, Continuous fun l => ((P'.problem c').metric l).toFun x) (l : Λ) (k : κ) :
    ∀ᶠ r in atTop, (W.pieces k r).IsCarried (W'.pieces k r) (hP.transfer hc hc').jets
      ((hP.transfer hc hc').values l) ((hP.transfer hc hc').jets.prodCongr (.refl ℝ _))
        (((hP.transfer hc hc').values l).prodCongr (.refl ℝ _)) := by
  have h1 : IsCompact (K ∪ P'.core ∪ j ⁻¹' P.core) := (h.isCompact.union P'.isCompact_core).union
    ((h.diffeomorph.toHomeomorph.isCompact_preimage).2 P.isCompact_core)
  have h2 := (h1.image W'.isEndSystem.contMDiff.continuous).bddAbove
  obtain ⟨r, hr⟩ := h2
  refine QuaternionBundle.IsEquivalence.eventually_isCarried (R := max 0 (max R r))
    h.diffeomorph.injective (fun p hp => hj k p.1 p.2
      (((le_max_left R r).trans (le_max_right 0 _)).trans_lt hp))
    ⟨fun s hs => (h.ae_iff (· ∈ s)).2 hs, hP.jetValue_jets hc hc', hP.coeFn_values hc hc' l⟩
      fun p hp => ?_
  obtain ⟨hp0, hp⟩ := max_lt_iff.1 hp
  have h3 : (W'.endAt k).map p ∉ K ∪ P'.core ∪ j ⁻¹' P.core := fun h3 =>
    ((hr (mem_image_of_mem _ h3)).trans (le_max_right R r)).not_gt (hp.trans_eq
      (W'.isEndSystem.apply_map k p (((W'.endAt k).mem_source_map p).2 hp0)).symm)
  simp only [mem_union, not_or] at h3
  exact hP.eq_id l h3.1.1 (P.metric_eq_one l h3.2) (P'.metric_eq_one l h3.1.2)

end FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence
