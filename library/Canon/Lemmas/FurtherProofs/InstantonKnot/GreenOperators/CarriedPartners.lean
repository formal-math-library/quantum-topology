/-
Partners on isomorphic spaces of values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairedSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallEnds

/-!
# Partners which correspond to each other

Two isomorphisms of spaces of values take the operators `R⁻¹` and `R'⁻¹` to others, up to terms.
Then limits which become complex linear beside each other correspond to such limits.  The
isomorphisms may move with the limits.

## Main result

* `FurtherProofs.InstantonKnot.ArePartnerPaths.of_hasCommutator`
-/

open Function MeasureTheory WithLp
open AffineMap (lineMap_apply_module')

open private lastHalf besidePath_lastHalf from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartnerPaths
open private conjugateTerm_comp_add from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedPaths
open private linearised_const from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallEnds

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [NormedAddCommGroup K']
  [InnerProductSpace ℝ K']

private theorem isBelow_of_invertible {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} (h : T.IsInvertible) : IsBelow T := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨(‖e.symm.toContinuousLinearMap‖ + 1)⁻¹, by positivity, fun x => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  have h := e.symm.toContinuousLinearMap.le_of_opNorm_le (lt_add_one _).le (e x)
  rwa [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h

private theorem hasCommutator_zero {R : PathOperator H} {G : PathOperator K} :
    HasCommutator R G 0 0 := fun f => by
  have h1 (f : SquarePaths H) : (0 : H →L[ℝ] K).compLpL 2 volume f = 0 := by
    simpa using add_compLpL_apply (0 : H →L[ℝ] K) 0 f
  rw [h1, h1, map_zero, sub_zero]

private theorem pairEquiv_eq_blockTerm (A : H ≃L[ℝ] K) (B : H' ≃L[ℝ] K') :
    (pairEquiv A B).toContinuousLinearMap = blockTerm A.toContinuousLinearMap 0 0 B :=
  ContinuousLinearMap.ext fun _ => ofLp_injective 2 (Prod.ext (add_zero _).symm (zero_add _).symm)

private theorem symm_pairEquiv (A : H ≃L[ℝ] K) (B : H' ≃L[ℝ] K') :
    (pairEquiv A B).symm = pairEquiv A.symm B.symm :=
  ContinuousLinearEquiv.ext rfl

/-- Two isomorphisms side by side. -/
private theorem hasCommutator_pairEquiv {R : PathOperator H} {R' : PathOperator H'}
    {G : PathOperator K} {G' : PathOperator K'} {A : H ≃L[ℝ] K} {B : H' ≃L[ℝ] K'} {X : H →L[ℝ] K}
    {X' : H' →L[ℝ] K'} (h : HasCommutator R G A X) (h' : HasCommutator R' G' B X') :
    HasCommutator (greenSum R R') (greenSum G G') (pairEquiv A B) (blockTerm X 0 0 X') := by
  rw [pairEquiv_eq_blockTerm]
  exact h.blockTerm hasCommutator_zero hasCommutator_zero h'

/-- The complex linear parts of limits which correspond to each other. -/
private theorem linearTerm_comp_add {J C β : H →L[ℝ] H} {J' C' β' : K →L[ℝ] K} {L : H ≃L[ℝ] K}
    {X : H →L[ℝ] K} (hJ : J' ∘L J' = -.id ℝ K) (hJL : J' ∘L L = L ∘L J)
    (hC : C' ∘L L + J' ∘L X = X ∘L J + L ∘L C) (hβ : β' ∘L L + X = L ∘L β) (z : unitInterval) :
    linearTerm J' C' z β' ∘L L + X = L ∘L linearTerm J C z β := by
  have h1 := conjugateTerm_comp_add hJ hJL hC hβ
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 : β' (L v) + X v = L (β v) := DFunLike.congr_fun hβ v
  have h3 : conjugateTerm J' C' β' (L v) + X v = L (conjugateTerm J C β v) :=
    DFunLike.congr_fun h1 v
  simp only [linearTerm, lineMap_apply_module', add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, ContinuousLinearEquiv.coe_coe]
  linear_combination (norm := module) (1 - (z / 2 : ℝ)) • h2 + (z / 2 : ℝ) • h3

/-- **Partners which correspond to each other.**  The isomorphisms of the values may move. -/
theorem ArePartnerPaths.of_hasCommutator [CompleteSpace H] [CompleteSpace H'] {R : PathOperator H}
    {R' : PathOperator H'} {G : PathOperator K} {G' : PathOperator K'}
    {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
    {J' C' : WithLp 2 (K × K') →L[ℝ] WithLp 2 (K × K')} {p : unitInterval → H →L[ℝ] H}
    {p' : unitInterval → H' →L[ℝ] H'} {q : unitInterval → K →L[ℝ] K}
    {q' : unitInterval → K' →L[ℝ] K'} (h : ArePartnerPaths R R' J C p p')
    (hJ : IsComplexFor (greenSum R R') J C) (hJ' : IsComplexFor (greenSum G G') J' C')
    (hR : Injective R) (hR' : Injective R') (hG : Injective G) (hG' : Injective G')
    (hRd : DenseRange R) (hRd' : DenseRange R') (hGd : DenseRange G) (hGd' : DenseRange G')
    {A : unitInterval → H ≃L[ℝ] K} {X : unitInterval → H →L[ℝ] K} {Y : unitInterval → K →L[ℝ] H}
    {A' : unitInterval → H' ≃L[ℝ] K'} {X' : unitInterval → H' →L[ℝ] K'}
    {Y' : unitInterval → K' →L[ℝ] H'} (hA : ∀ z, HasCommutator R G (A z) (X z))
    (hAs : ∀ z, HasCommutator G R (A z).symm (Y z)) (hA' : ∀ z, HasCommutator R' G' (A' z) (X' z))
    (hAs' : ∀ z, HasCommutator G' R' (A' z).symm (Y' z))
    (hJA : J' ∘L pairEquiv (A 1) (A' 1) = pairEquiv (A 1) (A' 1) ∘L J) (hq : Continuous q)
    (hq' : Continuous q') (hpq : ∀ z, q z ∘L A z + X z = A z ∘L p z)
    (hpq' : ∀ z, q' z ∘L A' z + X' z = A' z ∘L p' z) : ArePartnerPaths G G' J' C' q q' where
  continuous_fst := hq
  continuous_snd := hq'
  isInvertible_fst z :=
    (hA z).isInvertible (hAs z) hR hG hRd hGd (hpq z) (h.isInvertible_fst z)
  isInvertible_snd z :=
    (hA' z).isInvertible (hAs' z) hR' hG' hRd' hGd' (hpq' z) (h.isInvertible_snd z)
  isLinearBeside z := by
    have i := injective_greenSum hR hR'
    have i' := injective_greenSum hG hG'
    have d := denseRange_greenSum hRd hRd'
    have h1 := hasCommutator_pairEquiv (hA 1) (hA' 1)
    have h2 := hasCommutator_pairEquiv (hAs 1) (hAs' 1)
    rw [← symm_pairEquiv] at h2
    have h3 : termSum (q 1) (q' 1) ∘L pairEquiv (A 1) (A' 1) + blockTerm (X 1) 0 0 (X' 1) =
        pairEquiv (A 1) (A' 1) ∘L termSum (p 1) (p' 1) :=
      ContinuousLinearMap.ext fun u => ofLp_injective 2 (Prod.ext
        ((congrArg (_ + ·) (add_zero _)).trans (DFunLike.congr_fun (hpq 1) u.fst))
        ((congrArg (_ + ·) (zero_add _)).trans (DFunLike.congr_fun (hpq' 1) u.snd)))
    have h4 := linearTerm_comp_add hJ'.comp_self hJA
      ((hJA ▸ HasCommutator.comp hJ'.comm h1).eq d i' (h1.comp hJ.comm)) h3 z
    have h5 := h.isInvertible hJ (lastHalf z)
    rw [besidePath_lastHalf] at h5
    rw [greenTogether_withoutBorder, linearised_const hJ']
    exact isBelow_of_invertible (isInvertible_withoutBorder
      (h1.isInvertible h2 i i' d (denseRange_greenSum hGd hGd') h4 h5))

end FurtherProofs.InstantonKnot
