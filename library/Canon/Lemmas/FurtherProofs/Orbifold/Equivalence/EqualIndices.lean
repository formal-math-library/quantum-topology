/-
The constants of the index for equivalent bundles over four-orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.MetricFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CylindricalFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.InnerPart
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Lowest
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.EndWeights

/-!
# Equivalent bundles and the constants of the index

Over a four-orbifold with cylindrical ends the index of the linearised equation is four times the
charge plus a number which depends on the limits.  A connection which is constant far out is carried
along an equivalence of bundles, together with the metric and with a term of the slices which begins
late.  This changes neither the index nor the charge, so equivalent bundles with the same ends have
the same numbers.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.eq_of_hasIndices`
-/

open scoped Manifold ContDiff Quaternion
open MeasureTheory Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁]
  [OrbifoldSpace I₁ M₁] [T2Space M₁] [MeasurableSpace M₁] [BorelSpace M₁] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {T₁ : MetricFrame I₁ M₁ 4} {F₁ : QuaternionBundle T₁} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {W₁ : F₁.Ends N ε}
  {j : OpenPartialHomeomorph M₁ M} {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M₁} {Q : Perturbation F}
  {Q₁ : Perturbation F₁} {c c₁ : (∀ k, (N k).CriticalClass) → ℝ}

omit [T2Space M] in
/-- Terms of the slices which begin as late as one likes. -/
private theorem QuaternionBundle.Ends.exists_isAdapted (W : F.Ends N ε) {R : ℝ} (hR : 0 < R) :
    ∃ P : Family F Unit, P.metric () = 1 ∧ P.IsWithin {x | R ≤ W.time x} ∧ P.IsAdapted W := by
  have h0 (k : κ) (t : ℝ) (ht : ε k * t ≤ R) : Real.smoothTransition (ε k * t - R) = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)
  have h1 (k : κ) (t : ℝ) (ht : R + 1 ≤ ε k * t) : Real.smoothTransition (ε k * t - R) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨S, h2, h3, -, h4, -⟩ := W.exists_isWeightedTerm (fun k => (N k).term)
    (Z := fun _ => univ) (fun _ => isClosed_univ) (fun k f g h => congrArg _ (funext fun y =>
      h y trivial)) (fun k => Real.smoothTransition.contDiff.comp (by fun_prop)) hR h0 h1
  have h5 : S.support ⊆ {x | R ≤ W.time x} :=
    h2.trans_subset (W.iUnion_image_subset isClosed_Ici (fun t ht => hR.trans_le ht)
      fun k t ht => (not_le.1 fun h => ht (h0 k t h)).le)
  obtain ⟨P, rfl, -, h6, h7⟩ := Family.exists_of_metrics S
    (MetricFrame.isSmoothFamily_const (P := Unit) 1) isCompact_empty fun _ _ _ => rfl
  refine ⟨P, (h7 ()).1, ⟨⟨h5, fun h x _ => congrFun (h3 fun y hy => h (h5 hy)) x⟩,
    fun m => isEmptyElim m⟩, R + 1, fun k A hA t y ht => ?_⟩
  have ht : R + 1 < ε k * t := ht
  refine (h4 k A hA t (show 0 < ε k * t by linarith) y).trans ?_
  rw [Function.comp_apply, h1 k t ht.le, one_smul]
  rfl

/-- **Equivalent bundles** with the same ends have the same constants of the index. -/
theorem QuaternionBundle.IsEquivalence.eq_of_hasIndices (e : F₁.IsEquivalence F j U K)
    (hj : ∃ r, ∀ k t y, r < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hN : ∀ k, (N k).term.IsRegular) (hQ : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R)
    (hQ₁ : ∃ R, ∀ k, (W₁.toEnd k).IsSliceTermAfter Q₁.toFun R) (hc : W.HasIndices Q c)
    (hc₁ : W₁.HasIndices Q₁ c₁) : c₁ = c := by
  cases nonempty_fintype κ
  obtain ⟨r, hj⟩ := hj
  have hW := W.isEndSystem.contMDiff.continuous
  obtain ⟨b, hb⟩ := ((e.isCompact.image e.continuous).image hW).bddAbove
  obtain ⟨P, hP1, hPC, hPW⟩ := W.exists_isAdapted (lt_max_of_lt_left one_pos : 0 < max 1 (b + 1))
  have hC : IsClosed {x | max 1 (b + 1) ≤ W.time x} := isClosed_le continuous_const hW
  have hK (x) (hx : x ∈ K) : j x ∉ {x | max 1 (b + 1) ≤ W.time x} := fun h => by
    have h1 := hb ⟨j x, ⟨x, hx, rfl⟩, rfl⟩
    have h2 := (le_max_right 1 (b + 1)).trans h
    linarith
  have hP (l : Unit) (x : M) : ((P.metric l).toFun x).PosDef := by
    rw [hP1]
    exact Matrix.PosDef.one
  have hPW₁ := hPW.carry hPC e hC hK hj
  have hS (k : κ) : ∃ R, ∀ i, ((N k).cylinder.toEnd i).IsSliceTermAfter
      (N k).perturbation.toFun R :=
    ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  obtain ⟨d, -, hd, -⟩ := W.exists_hasIndices hN hPW hS
  obtain ⟨d₁, -, hd₁, -⟩ := W₁.exists_hasIndices hN hPW₁ hS
  obtain ⟨δ, hδ⟩ := (eventually_all.2 fun k => (N k).eventually_hasGap).exists
  funext x
  obtain ⟨A, hA, hAx⟩ := W.isEndSystem.exists_isConnection_map_eq (Φ := W.toEnd)
    fun k => (x k).out.2.1
  obtain ⟨r', hr'⟩ := e.exists_carry_map_eq hj
  obtain ⟨h1, h2⟩ := hd.index_operator hN hPW (l := ()) (fun y => (hP () y).isStraight) hA (R := 1)
    fun k => ⟨(x k).out, Quotient.out_eq _, hAx k⟩
  obtain ⟨-, h3⟩ := hd₁.index_operator hN hPW₁ (l := ())
    (fun y => (Family.posDef_carry hPC e hC hK () y).isStraight) (e.isConnection_carry.2 hA)
      (x := x) (R := max 1 r') fun k => ⟨(x k).out, Quotient.out_eq _, fun t y ht =>
        (hr' A k t y ((le_max_right _ _).trans_lt ht)).trans
          (hAx k t y ((le_max_left _ _).trans_lt ht))⟩
  have hI := Family.isImage_carry hPC e hC hK hP (c := fun _ _ => ()) (c' := fun _ _ => ())
    fun _ _ => rfl
  have h4 := (hI.isMatching_symm (W := W) (W' := W₁) hj (fun _ _ _ _ => rfl)
    ()).fieldOperator_apply ((), e.carry A)
  dsimp only at h4
  rw [e.carry.symm_apply_apply] at h4
  have key {a : F₁.imaginaryForms.jets ≃L[ℝ] F.imaginaryForms.jets}
      {b : Lp (ImaginaryForm 4) 2 T₁.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
      {D : F₁.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T₁.volume}
      (h : ∀ J, P.operator () A (a J) = b (D J)) :
      D.toLinearMap.index = (P.operator () A).toLinearMap.index := by
    rw [← (FloerAnalysis.isFredholm_equiv_comp h1 a b.symm).2]
    exact congrArg (fun D : F₁.imaginaryForms.jets →L[ℝ] _ => D.toLinearMap.index)
      (ContinuousLinearMap.ext fun J => (b.symm_apply_eq.2 (h J)).symm)
  have h5 := key h4
  rw [e.charge_carry hA] at h3
  have h6 := hc.eq_innerPart_add hN hQ hδ x
  have h7 := hd.eq_innerPart_add hN hPW hδ x
  have h8 := hc₁.eq_innerPart_add hN hQ₁ hδ x
  have h9 := hd₁.eq_innerPart_add hN hPW₁ hδ x
  have h10 := h3.symm.trans ((congrArg (Int.cast (R := ℝ)) h5).trans h2)
  linarith

end FurtherProofs.Orbifold
