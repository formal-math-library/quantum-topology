/-
Generic self-dual forms make monopoles regular.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.UniversalCharts

/-!
# Generic self-dual forms

Let a self-dual form be added to the perturbations of a family with necks, with a coefficient which
depends on the parameter.  For generic forms all monopoles are regular at whose parameters the
coefficient is not zero.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks.exists_isGδ`: generic forms.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

/-- The kernel of the projection to the first factor. -/
private theorem finiteDimensional_ker_fst (X Λ : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] :
    FiniteDimensional ℝ (ContinuousLinearMap.fst ℝ X Λ).ker :=
  .of_injective ((ContinuousLinearMap.snd ℝ X Λ).toLinearMap ∘ₗ Submodule.subtype _)
    fun x y h => Subtype.ext (Prod.ext (x.2.trans y.2.symm) h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ X : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [FiniteDimensional ℝ Φ] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] {P : S.Family Λ} {κ : Type*} [Finite κ] {N : κ → SliceDatum}
  {ε : κ → ℝ} {W : S.Ends N ε} {K : Set M} {η : X →ₗ[ℝ] M → PairSpace} {b : Λ → ℝ} {f : Λ → Φ}
  (hP : P.HasNecks W) (hN : ∀ k, (N k).IsRegular)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
  (hK : ∀ m, Disjoint K (P.neckTerm m).support)
  (hKU : ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty)
  (hη : S.IsFormFamily K η) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
include hP hN hM hK hKU hη hb hf

/-- Generic forms for the monopoles near a field. -/
private theorem HasNecks.exists_isGδ_universalSolutions [Nonempty M] (v : M → PairSpace) :
    ∃ G : Set X, IsGδ G ∧ Dense G ∧ ∀ y ∈ universalSolutions P W η b f v, y.1.1 ∈ G → ∀ L,
      (P.universal b η f).IsLinearizationAt v y L →
        IsOntoOver L (ContinuousLinearMap.fst ℝ X Λ).ker := by
  have := finiteDimensional_ker_fst X Λ
  have := FiniteDimensional.proper_real Λ
  have := FiniteDimensional.complete ℝ Φ
  choose G hG hGd h using fun k =>
    (hP.isTransverse_universal hN hM hK hKU hη hb hf T.finrank_eq v k).exists_isGδ
      (q := ContinuousLinearMap.fst ℝ X Λ) ⟨.inl ℝ X Λ, fun _ => rfl⟩
  exact ⟨⋂ k, G k, .iInter hG, dense_iInter_of_Gδ hG hGd, fun y hy hyG L hL =>
    h _ y hy (mem_iInter.1 hyG _) L hL (Int.self_le_toNat _)⟩

/-- **Generic self-dual forms** make all monopoles regular at whose parameters the coefficient of
the form is not zero and the conditions are regular. -/
theorem HasNecks.exists_isGδ : ∃ G : Set X, IsGδ G ∧ Dense G ∧ ∀ w ∈ G, ∀ z : Λ × (M → PairSpace),
    b z.1 ≠ 0 → Surjective (fderiv ℝ f z.1) →
      ((P.addForm hb (hη.isForm w)).problem fun l _ => f l).IsSolution z →
        (∃ x, z.2 ∈ withLimits W.toEnd x) → ∀ L,
          ((P.addForm hb (hη.isForm w)).problem fun l _ => f l).IsLinearization z L →
            Surjective L := by
  rcases isEmpty_or_nonempty M with hM0 | hM0
  · refine ⟨univ, .univ, dense_univ, fun w _ z _ hfl _ _ L hL y =>
      (hfl y.2).imp' (·, 0) fun l hl => ?_⟩
    exact Prod.ext (Lp.ext (ae_of_all _ fun x => isEmptyElim x))
      ((snd_linearization_apply rfl (hf.differentiable (by simp) _) hL l 0).trans hl)
  obtain ⟨V, hV, -, h1⟩ := exists_countable_isConstantAfter (e := W.toEnd) W.isEndSystem hN Λ
  choose G hG hGd h using hP.exists_isGδ_universalSolutions hN hM hK hKU hη hb hf
  refine ⟨⋂ v ∈ V, G v, .biInter hV fun v _ => hG v, dense_biInter_of_Gδ (fun v _ => hG v) hV
    fun v _ => hGd v, fun w hw z hbl hfl hz hzx L hL => ?_⟩
  obtain ⟨v, hv, a, hg, hu, ⟨J, hJ⟩, -, h2⟩ := h1 (P.addForm hb (hη.isForm w))
    (hP.hasEnds.addForm hb W.isEndSystem (hη.isForm w)) z.1 z.2 hz.isField.1 _ hzx.choose_spec
      hz.equation_eq_zero
  choose x hx hxa using h2
  have hv' : S.theory.IsField (v + a) :=
    ⟨hu.isSmooth, hu.isBounded.exists_bound.imp fun _ hC x => (hC x).1⟩
  have hz' := isSolution_universal hb (hη.isForm w) hf hz hv' hg
  have hu' : P.IsCentre (v + a) := ⟨hu.isSmooth, hu.exists_orderSize_le, hu.exists_isConstantFarOut⟩
  obtain ⟨L', hL', -⟩ := hP.exists_surjective_universal hN hM hK hKU hf hu'
    (hg.mem_withLimits hzx.choose_spec) hη hb hz' hbl hfl
  exact surjective_of_isOntoOver hb (hη.isForm w) hf hz hv' hg hL hL' (h v ((w, z.1), J)
    ⟨hbl, hfl, a, hJ, hu', hz', x, hx, hu.isSmooth, hxa⟩
      (mem_iInter₂.1 hw v hv) L' ⟨a, hJ, hL'⟩)

end FurtherProofs.MonopoleKnot.SpincBundle.Family
