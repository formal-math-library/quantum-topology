/-
Perturbations and regular solutions over punctured four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CommonProblems
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Slicewise
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.ExtendedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.SmoothSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Totals

/-!
# Perturbations over punctured four-orbifolds

Perturbations which are given slice by slice on the ends of a four-orbifold are so without the
points where it is a cone, and they are the same for all bundles.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSlicewise.areSlicewise_outer`: perturbations
  without the points.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.isRegular_iff`: regular
  solutions.
-/

open scoped Quaternion
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Solutions of dimension zero with surjective linearised equations are regular. -/
private theorem Problem.IsLinearization.isRegular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {V D Λ Φ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [CompleteSpace Φ] {𝒯 : Theory T V D}
    {P : Problem 𝒯 Λ Φ} {z : Λ × (M → V)} {L} (hL : P.IsLinearization z L) (hF : L.IsFredholm)
    (hi : L.toLinearMap.index = 0) (h : Function.Surjective L) : P.IsRegular z := by
  have h2 : FiniteDimensional ℝ L.toLinearMap.ker := hF.finite_ker
  rw [LinearMap.index_of_surjective (f := L.toLinearMap) h, Nat.cast_eq_zero,
    Submodule.finrank_eq_zero] at hi
  exact ⟨L, hL, .ofBijective L hi (LinearMap.range_eq_top.2 h), rfl⟩

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M M' : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace M'] [OrbifoldSpace I M']
  [MeasurableSpace M'] [BorelSpace M'] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ ι : Type} [Finite ι] {N : κ → SliceDatum J}
  {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {j : OpenPartialHomeomorph M' M} {q : ι → M} {K C : Set M}
  {T T₁ T₂ : MetricFrame I M 4} {T₁' T₂' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F₁' : QuaternionBundle T₁'}
  {F₂' : QuaternionBundle T₂'} {W : F.Ends N ε}
  {W₁' : F₁'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
  {W₂' : F₂'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {P₁ : Family F₁' Λ}
  {P₂ : Family F₂' Λ} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {l : Λ}
  (hC : IsClosed C) (hWC : ∀ x, 0 < W.time x → x ∈ C) (hPC : P.IsWithin C)
  {h₁ : F₁.IsRelative F C} {h₂ : F₂.IsRelative F C}

omit [J.Boundaryless] in
/-- The terms without the points at a connection are those at a connection with the points. -/
private theorem exists_term_eq {p₁ : Puncture W₁' (h₁.ends W hWC) j q K}
    (hP : p₁.IsPulled P₁ (h₁.carryFamily hC hPC)) {A : M' → FormSpace} (hA : F₁'.IsConnection A) :
    ∃ B, F.IsConnection B ∧ (∀ y, P₁.term l A y = P.term l B (j y)) ∧
      ∀ k t, 0 < ε k * t → (W₁'.toEnd (.inl k)).slice A t = (W.toEnd k).slice B t := by
  obtain ⟨A₁, hA₁, h3⟩ := p₁.exists_isConnection_eq hA
  obtain ⟨B, hB, hBA⟩ := h₁.exists_eqOn hC hA₁
  refine ⟨B, hB, fun y => (hP.term_eq l hA₁ hA h3 y).trans
    (congrFun (h₁.term_carryFamily hC hPC hB hA₁ hBA l) _), fun k t ht => funext fun y =>
      PiLp.ext fun i => congrArg (fun a : FormSpace => a i.succ) ?_⟩
  have h4 : W.time ((W.endAt k).map (t, y)) = ε k * t := W.time_map k (p := (t, y)) ht
  have h5 : j ((W₁'.endAt (.inl k)).map (t, y)) = (W.endAt k).map (t, y) := p₁.apply_inl k (t, y) ht
  refine (h3 _ fun h6 => ?_).trans
    ((congrArg A₁ h5).trans (hBA (hWC _ (ht.trans_eq h4.symm))).symm)
  exact (p₁.time_nonpos (h5 ▸ h6)).not_gt (ht.trans_eq h4.symm)

/-- **Terms without the points** are given by the same vector fields on the slices. -/
theorem IsSlicewise.areSlicewise_outer (h : W.IsSlicewise G (P.term l))
    (hW' : ∀ k, (W₁'.endAt k).map = (W₂'.endAt k).map)
    {p₁ : Puncture W₁' (h₁.ends W hWC) j q K} (hP₁ : p₁.IsPulled P₁ (h₁.carryFamily hC hPC))
    {p₂ : Puncture W₂' (h₂.ends W hWC) j q K} (hP₂ : p₂.IsPulled P₂ (h₂.carryFamily hC hPC)) :
    W₁'.AreSlicewise W₂' (outerGroups N₀ G) (P₁.term l) (P₂.term l) where
  map_eq := hW'
  eq_zero {A' A y} hA' hA hy := by
    have h1 : W.time (j y) ≤ 0 := not_lt.1 fun h1 => (p₂.le_time h1 le_rfl).not_gt (hy.trans_lt h1)
    obtain ⟨B', hB', h2, -⟩ := exists_term_eq hC hWC hPC (l := l) hP₁ hA'
    obtain ⟨B, hB, h3, -⟩ := exists_term_eq hC hWC hPC (l := l) hP₂ hA
    exact ⟨(h2 y).trans (h.eq_zero hB' h1), (h3 y).trans (h.eq_zero hB h1)⟩
  exists_eq k t ht := by
    obtain k | i := k
    · obtain ⟨V, hV, h1⟩ := h.exists_eq k ht
      refine ⟨V, hV, fun A hA y => ?_, fun A hA y => ?_⟩
      · obtain ⟨B, hB, h2, h3⟩ := exists_term_eq hC hWC hPC (l := l) hP₁ hA
        rw [h2, h3 k t ht]
        exact (congrArg (P.term l B) (p₁.apply_inl k (t, y) ht)).trans (h1 B hB y)
      · obtain ⟨B, hB, h2, h3⟩ := exists_term_eq hC hWC hPC (l := l) hP₂ hA
        rw [h2, h3 k t ht]
        exact (congrArg (P.term l B) (p₂.apply_inl k (t, y) ht)).trans (h1 B hB y)
    · have h1 (y : (N₀ i).Slice) {z} (hz : (W₁'.endAt (.inr i)).map (t, y) = z) :
          W.time (j z) ≤ 0 :=
        p₁.time_nonpos (hz ▸ p₁.apply_inr_mem i (t, y) (ht.trans_eq (one_mul t)))
      have h0 : liftForm 0 = 0 := PiLp.ext (Fin.cases rfl fun _ => rfl)
      refine ⟨0, fun u _ c hc a _ y => (map_zero _).symm, fun A hA y => ?_, fun A hA y => ?_⟩
      · obtain ⟨B, hB, h2, -⟩ := exists_term_eq hC hWC hPC (l := l) hP₁ hA
        exact (h2 _).trans ((h.eq_zero hB (h1 y rfl)).trans h0.symm)
      · obtain ⟨B, hB, h2, -⟩ := exists_term_eq hC hWC hPC (l := l) hP₂ hA
        exact (h2 _).trans ((h.eq_zero hB (h1 y (by rw [hW']))).trans h0.symm)

omit hC hWC hPC in
/-- **Regular solutions without the points** are the regular solutions. -/
theorem Puncture.IsPulled.isRegular_iff [SigmaCompactSpace M] [SigmaCompactSpace M'] [T2Space M']
    [Finite κ] [FiniteDimensional ℝ Λ] {W' : F₁'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
    {p : Puncture W' W j q K} (hP : p.IsPulled P₁ P) (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ i, (N₀ i).term.IsRegular)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hPc : P.IsCylindrical W)
    (hPc' : P₁.IsCylindrical W') {A : M → FormSpace}
    (hA : (P.problem fun _ _ => ()).IsSolution (l, A)) {s : ∀ k, (N k).CriticalClass}
    (hs : A ∈ W.withLimits s) : (P₁.problem fun _ _ => ()).IsRegular (l, p.pull A) ↔
      (P.problem fun _ _ => ()).IsRegular (l, A) := by
  have h1 {d : ℤ} := hP.hasDimension_iff h0 hN hN' hW hPc hPc' (f := fun _ => ()) contDiff_const hA
    hs (d := d)
  have h2 {L L'} := hP.surjective_iff h0 hN hN' hW hPc hPc' (f := fun _ => ()) contDiff_const hA hs
    (L := L) (L' := L')
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨L, hL, hF, hi⟩ := h1.1 h.hasDimension
    obtain ⟨_, hL', e, rfl⟩ := h
    exact hL.isRegular hF hi ((h2 hL hL').1 e.surjective)
  · obtain ⟨L', hL', hF, hi⟩ := h1.2 h.hasDimension
    obtain ⟨_, hL, e, rfl⟩ := h
    exact hL'.isRegular hF hi ((h2 hL hL').2 e.surjective)

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
