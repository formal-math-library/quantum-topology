/-
Isomorphisms of families of equations of gauge theory.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Number

/-!
# Isomorphisms of problems

Two problems on two manifolds, or one problem in two descriptions, may be isomorphic: the fields
correspond to each other, also up to gauge transformations, and so do the solutions and the problems
linearised there.  Then the numbers of solutions agree.

## Main definition

* `FurtherProofs.InstantonKnot.Problem.Isomorphism P P'`: the isomorphisms.

## Main results

* `FurtherProofs.InstantonKnot.Problem.Isomorphism.isRegular_iff`: regular solutions correspond.
* `FurtherProofs.InstantonKnot.Problem.Isomorphism.number_eq`: **the numbers agree**.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M'] {T' : MetricFrame I' M' 4}
  {V' D' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup D']
  [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D'] {𝒯' : Theory T' V' D'}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- Isomorphisms of the spaces keep Fredholm operators and their indices. -/
private theorem isFredholm_arrowCongr_iff {X Y X' Y' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (a : X ≃L[ℝ] X') (b : Y ≃L[ℝ] Y')
    {L : X →L[ℝ] Y} {d : ℤ} :
    (a.arrowCongr b L).IsFredholm ∧ (a.arrowCongr b L).toLinearMap.index = d ↔
      L.IsFredholm ∧ L.toLinearMap.index = d := by
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp h a b.symm
    have h3 : (b.symm : Y' →L[ℝ] Y) ∘L a.arrowCongr b L ∘L (a : X →L[ℝ] X') = L := by
      ext x
      simp
    rw [h3] at h1 h2
    exact ⟨h1, h2.trans h'⟩
  · obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp h a.symm b
    exact ⟨h1, h2.trans h'⟩

/-- **Isomorphisms of problems** with the same parameters and conditions. -/
structure Isomorphism (P : Problem 𝒯 Λ Φ) (P' : Problem 𝒯' Λ Φ) where
  /-- The fields which correspond. -/
  field : (M → V) ≃ (M' → V')
  /-- The variations which correspond. -/
  jets : 𝒯.bundle.jets ≃L[ℝ] 𝒯'.bundle.jets
  /-- The values which correspond for one parameter. -/
  values : Λ → Lp D 2 T.volume ≃L[ℝ] Lp D' 2 T'.volume
  isField_iff (A : M → V) : 𝒯'.IsField (field A) ↔ 𝒯.IsField A
  isGaugeEquivalent_iff {A B : M → V} : 𝒯.IsField A → 𝒯.IsField B →
    (𝒯'.IsGaugeEquivalent (field A) (field B) ↔ 𝒯.IsGaugeEquivalent A B)
  isSolution_iff (l : Λ) (A : M → V) : P'.IsSolution (l, field A) ↔ P.IsSolution (l, A)
  isLinearization_iff {l : Λ} {A : M → V} {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} :
    P.IsSolution (l, A) → (P'.IsLinearization (l, field A)
      (((ContinuousLinearEquiv.refl ℝ Λ).prodCongr jets).arrowCongr
        ((values l).prodCongr (.refl ℝ Φ)) L) ↔ P.IsLinearization (l, A) L)

namespace Isomorphism

variable {P : Problem 𝒯 Λ Φ} {P' : Problem 𝒯' Λ Φ} (e : P.Isomorphism P')

/-- The operators which correspond for the parameter `l`. -/
def operators (l : Λ) : (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) ≃L[ℝ]
    (Λ × 𝒯'.bundle.jets →L[ℝ] Lp D' 2 T'.volume × Φ) :=
  ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr e.jets).arrowCongr
    ((e.values l).prodCongr (.refl ℝ Φ))

theorem operators_apply (l : Λ) (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) (l' : Λ)
    (J : 𝒯.bundle.jets) :
    e.operators l L (l', e.jets J) = (e.values l (L (l', J)).1, (L (l', J)).2) := by
  rw [operators, ContinuousLinearEquiv.arrowCongr_apply]
  simp

/-- The pairs of a parameter and a field which correspond. -/
def pairs : Λ × (M → V) ≃ Λ × (M' → V') := (Equiv.refl Λ).prodCongr e.field

variable {z : Λ × (M → V)} {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}

theorem isInvertible_operators (l : Λ) : (e.operators l L).IsInvertible ↔ L.IsInvertible :=
  ContinuousLinearMap.isInvertible_equiv_comp.trans ContinuousLinearMap.isInvertible_comp_equiv

theorem isLinearization_pairs_iff (hz : P.IsSolution z) :
    P'.IsLinearization (e.pairs z) (e.operators z.1 L) ↔ P.IsLinearization z L :=
  e.isLinearization_iff hz

/-- The linearised problem at the solution which corresponds. -/
theorem exists_isLinearization_iff (hz : P.IsSolution z)
    {p : (Λ × 𝒯'.bundle.jets →L[ℝ] Lp D' 2 T'.volume × Φ) → Prop} :
    (∃ L, P'.IsLinearization (e.pairs z) L ∧ p L) ↔
      ∃ L, P.IsLinearization z L ∧ p (e.operators z.1 L) :=
  (e.operators z.1).surjective.exists.trans <| exists_congr fun _ =>
    and_congr_left' (e.isLinearization_pairs_iff hz)

/-- **Regular solutions correspond.** -/
theorem isRegular_iff (hz : P.IsSolution z) : P'.IsRegular (e.pairs z) ↔ P.IsRegular z :=
  (e.exists_isLinearization_iff hz).trans <| exists_congr fun _ =>
    and_congr_right' (e.isInvertible_operators z.1)

/-- **The dimensions agree.** -/
theorem hasDimension_iff (hz : P.IsSolution z) {d : ℤ} :
    P'.HasDimension (e.pairs z) d ↔ P.HasDimension z d :=
  (e.exists_isLinearization_iff hz).trans <| exists_congr fun _ =>
    and_congr_right' (isFredholm_arrowCongr_iff _ _)

theorem linearization_pairs (hz : P.IsSolution z) :
    P'.linearization (e.pairs z) = e.operators z.1 (P.linearization z) := by
  by_cases h : ∃ L, P.IsLinearization z L
  · obtain ⟨L, hL⟩ := h
    rw [hL.linearization_eq, ((e.isLinearization_pairs_iff hz).2 hL).linearization_eq]
  · have h1 : ¬∃ L, P'.IsLinearization (e.pairs z) L := by
      simpa using (e.exists_isLinearization_iff hz (p := fun _ => True)).not.2 (by simpa using h)
    have h2 : P.linearization z = 0 := dif_neg h
    exact (dif_neg h1).trans
      ((e.operators z.1).map_zero.symm.trans (congrArg (e.operators z.1) h2.symm))

/-- The solutions which correspond. -/
private def solutions (K : Set (Λ × (M' → V'))) :
    P.solutions (e.pairs ⁻¹' K) ≃ P'.solutions K :=
  e.pairs.subtypeEquiv fun z => and_congr_left' (e.isSolution_iff z.1 z.2).symm

/-- **The numbers of solutions agree.** -/
theorem count_eq {K : Set (Λ × (M' → V'))} {σ : Λ × (M' → V') → ℤ}
    (hσ : ∀ z ∈ P'.solutions K, ∀ z' ∈ P'.solutions K, z.1 = z'.1 →
      𝒯'.IsGaugeEquivalent z.2 z'.2 → P'.IsRegular z → P'.IsRegular z' ∧ σ z = σ z') :
    P.count (e.pairs ⁻¹' K) (fun z => σ (e.pairs z)) = P'.count K σ := by
  classical
  let q : Quotient (P.setoid (e.pairs ⁻¹' K)) ≃ Quotient (P'.setoid K) :=
    Quotient.congr (e.solutions K) fun z z' => and_congr_right'
      (e.isGaugeEquivalent_iff z.2.1.isField z'.2.1.isField).symm
  refine finsum_eq_of_bijective q q.bijective fun c => ?_
  have h0 : q c = ⟦e.solutions K c.out⟧ := (congrArg q c.out_eq).symm
  obtain ⟨h1, h2⟩ := h0 ▸ Quotient.mk_out (s := P'.setoid K) (e.solutions K c.out)
  have h3 := e.isRegular_iff c.out.2.1
  by_cases h : P.IsRegular c.out.1
  · obtain ⟨h4, h5⟩ := hσ _ (e.solutions K c.out).2 _ (q c).out.2 h1.symm
      (𝒯'.equivalence.symm h2) (h3.2 h)
    rw [if_pos h, if_pos h4, ← h5]
    rfl
  · rw [if_neg h, if_neg fun h' => h (h3.1 (hσ _ (q c).out.2 _ (e.solutions K c.out).2 h1 h2 h').1)]

/-- **The numbers of solutions agree**, where the signs are those of the linearised problems. -/
theorem number_eq {K : Set (Λ × (M' → V'))}
    {sgn : Λ × (M' → V') → (Λ × 𝒯'.bundle.jets →L[ℝ] Lp D' 2 T'.volume × Φ) → ℤ}
    (h : ∀ z ∈ P'.solutions K, ∀ z' ∈ P'.solutions K, z.1 = z'.1 →
      𝒯'.IsGaugeEquivalent z.2 z'.2 → P'.IsRegular z →
        P'.IsRegular z' ∧ sgn z (P'.linearization z) = sgn z' (P'.linearization z')) :
    P.number (e.pairs ⁻¹' K) (fun z L => sgn (e.pairs z) (e.operators z.1 L)) =
      P'.number K sgn := by
  refine (finsum_congr fun c => ?_).trans (e.count_eq h)
  beta_reduce
  rw [e.linearization_pairs c.out.2.1]

end Isomorphism

end FurtherProofs.InstantonKnot.Problem
