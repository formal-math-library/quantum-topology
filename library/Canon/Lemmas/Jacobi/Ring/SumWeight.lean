/-
The weights of placed pieces and their sums.
-/
import Canon.Lemmas.Jacobi.Ring.SumAssemble
import Canon.Lemmas.Jacobi.Strands.Iterated
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The weights of placed pieces

Pieces with densities and parameters, and a diagram of one line with a density on the parameters
of its legs: the weight of a numbering of the legs is the integral over the increasing parameters
of the pieces and the configurations of the diagram for which the numbering follows the circle.
The weights times the classes add up to the iterated integral of the pieces times the integral of
the diagram times the closure of the product of the pieces times the parallels.

## Main definitions

* `Jacobi.ThinRing.orderedSet`, `Jacobi.ThinRing.placedWeight`

## Main results

* `Jacobi.ThinRing.setIntegral_orderedSet`: the iterated integral is an integral over a product.
* `Jacobi.ThinRing.sum_placedWeight_smul`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.ThinRing

open TangleDiagram TangleSpace Strands StrandResolution

section Ordered

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasureSpace (X i)] (g π : ∀ i, X i → ℝ)

/-- A point of the space of each entry of a list. -/
abbrev ListPoint (X : ι → Type*) (L : List ι) : Type _ := ∀ i : Fin L.length, X (L.get i)

/-- The parameters of a point. -/
def parameters (L : List ι) (x : ListPoint X L) (i : Fin L.length) : ℝ := π (L.get i) (x i)

/-- The points with parameters that increase along the list inside an interval. -/
def orderedSet (L : List ι) (a b : ℝ) : Set (ListPoint X L) :=
  {x | StrictMono (parameters π L x) ∧ ∀ i, parameters π L x i ∈ Ioo a b}

variable {g π}

theorem measurableSet_orderedSet (h : IsDensityFamily g π) (L : List ι) (a b : ℝ) :
    MeasurableSet (orderedSet π L a b) := by
  have hm : ∀ i, Measurable fun x : ListPoint X L => parameters π L x i := fun i =>
    (h.measurable _).comp (measurable_pi_apply i)
  have e : orderedSet π L a b = (⋂ (i) (j) (_ : i < j),
      {x | parameters π L x i < parameters π L x j}) ∩
        ⋂ i, {x | parameters π L x i ∈ Ioo a b} := by
    ext x
    simp [orderedSet, StrictMono]
  rw [e]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (hm i) (hm j)).inter (MeasurableSet.iInter fun i => hm i measurableSet_Ioo)

variable [∀ i, SigmaFinite (volume : Measure (X i))]

/-- The product of the densities is integrable. -/
theorem integrable_prod_density (h : IsDensityFamily g π) (L : List ι) :
    Integrable fun x : ListPoint X L => ∏ i, g (L.get i) (x i) :=
  Integrable.fintype_prod_dep fun _ => h.integrable _

/-- **The iterated integral of a list is the integral over the increasing parameters.** -/
theorem setIntegral_orderedSet (h : IsDensityFamily g π) (L : List ι) (a b : ℝ) :
    ∫ x in orderedSet π L a b, ∏ i, g (L.get i) (x i) = iterated g π L a b := by
  induction L generalizing a with
  | nil =>
    rw [iterated_nil]
    have : IsEmpty (Fin ([] : List ι).length) := inferInstanceAs (IsEmpty (Fin 0))
    have e : orderedSet π ([] : List ι) a b = univ :=
      eq_univ_of_forall fun x => ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
    rw [e, setIntegral_univ]
    simp [volume_pi, measureReal_def, Measure.pi_empty_univ]
  | cons P L ih =>
    let T : Set (X P × ListPoint X L) :=
      {z | π P z.1 ∈ Ioo a b ∧ z.2 ∈ orderedSet π L (π P z.1) b}
    let e : ListPoint X (P :: L) ≃ᵐ X P × ListPoint X L :=
      MeasurableEquiv.piFinSuccAbove (fun i : Fin (L.length + 1) => X ((P :: L).get i)) 0
    have hmp : MeasurePreserving e :=
      volume_preserving_piFinSuccAbove (fun i : Fin (L.length + 1) => X ((P :: L).get i)) 0
    have he : ∀ x : ListPoint X (P :: L), (e x).1 = x 0 ∧ ∀ i, (e x).2 i = x i.succ :=
      fun x => ⟨rfl, fun _ => rfl⟩
    have hset : orderedSet π (P :: L) a b = e ⁻¹' T := by
      ext x
      obtain ⟨h0, hsucc⟩ := he x
      have hp : ∀ i, parameters π L (e x).2 i = parameters π (P :: L) x i.succ := fun i =>
        congrArg (π _) (hsucc i)
      simp only [orderedSet, T, mem_preimage, mem_ofPred_eq, h0, hp]
      constructor
      · rintro ⟨hmono, hI⟩
        exact ⟨hI 0, fun i j hij => by rw [hp, hp]; exact hmono (Fin.succ_lt_succ_iff.mpr hij),
          fun i => ⟨hmono i.succ_pos, (hI i.succ).2⟩⟩
      · rintro ⟨h1, hmono, hI⟩
        refine ⟨Fin.strictMono_iff_lt_succ.mpr fun i => ?_, fun i => ?_⟩
        · rcases Fin.eq_zero_or_eq_succ i.castSucc with hi | ⟨j, hj⟩
          · rw [hi]
            exact (hI i).1
          · rw [hj]
            have hji : j < i := by
              have := congrArg Fin.val hj
              simp only [Fin.val_castSucc, Fin.val_succ] at this
              exact Fin.lt_def.mpr (by omega)
            have := hmono hji
            rwa [hp, hp] at this
        · refine Fin.cases h1 (fun j => ⟨h1.1.trans (hI j).1, (hI j).2⟩) i
    have hT : MeasurableSet T := by
      rw [← e.measurableSet_preimage, ← hset]
      exact measurableSet_orderedSet h _ a b
    have hint : Integrable (fun z : X P × ListPoint X L => g P z.1 * ∏ i, g (L.get i) (z.2 i))
        ((volume : Measure (X P)).prod volume) :=
      (h.integrable P).mul_prod (integrable_prod_density h L)
    have hprod : ∀ x : ListPoint X (P :: L),
        ∏ i, g ((P :: L).get i) (x i) = g P (e x).1 * ∏ i, g (L.get i) ((e x).2 i) := fun x => by
      rw [(he x).1]
      simp only [(he x).2]
      exact Fin.prod_univ_succ fun i => g ((P :: L).get i) (x i)
    rw [hset]
    simp only [hprod]
    rw [hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun z : X P × ListPoint X L => g P z.1 * ∏ i, g (L.get i) (z.2 i)) T, ← integral_indicator hT,
      Measure.volume_eq_prod, integral_prod _ (hint.indicator hT),
      iterated_cons_eq_indicator h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : π P x ∈ Ioo a b
    · rw [indicator_of_mem (show x ∈ {y | π P y ∈ Ioo a b} from hx), ← ih, ← integral_const_mul,
        ← integral_indicator (measurableSet_orderedSet h _ _ _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      beta_reduce
      by_cases hy : y ∈ orderedSet π L (π P x) b
      · rw [indicator_of_mem (show (x, y) ∈ T from ⟨hx, hy⟩), indicator_of_mem hy]
      · rw [indicator_of_notMem (show (x, y) ∉ T from fun hm => hy hm.2), indicator_of_notMem hy]
    · rw [indicator_of_notMem (show x ∉ {y | π P y ∈ Ioo a b} from hx)]
      exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y =>
        indicator_of_notMem (show (x, y) ∉ T from fun hm => hx hm.1) _)

end Ordered

variable {n t s : ℕ} {X : Piece n → Type*} [∀ P, MeasureSpace (X P)]
  [∀ P, SigmaFinite (volume : Measure (X P))] (g π : ∀ P, X P → ℝ)
  (Q : List (Piece n)) (M : TangleDiagram Unit) {Y : Type*} [MeasureSpace Y]
  [SigmaFinite (volume : Measure Y)] (key : Y → M.L → ℝ) (F : Y → ℝ) (R : Set Y) (a b : ℝ)
  (o : List (Fin n))

/-- The points at which a numbering of the legs follows the circle. -/
def placedSet (f : M.L → Fin n) (eL : ((pieceLine Q).stack M).L ≃ Fin s) :
    Set (ListPoint X Q × Y) :=
  {z | IsPlaced Q M o (parameters π Q z.1) (key z.2) f eL}

/-- The weight of a numbering: the integral over increasing parameters of the pieces and the
configurations of the diagram, where it follows the circle. -/
def placedWeight (f : M.L → Fin n) (eL : ((pieceLine Q).stack M).L ≃ Fin s) : ℝ :=
  ∫ z in (orderedSet π Q a b ×ˢ R) ∩ placedSet π Q M key o f eL,
    (∏ i, g (Q.get i) (z.1 i)) * F z.2

variable {g π key F R}

omit [∀ P, SigmaFinite (volume : Measure (X P))] [SigmaFinite (volume : Measure Y)] in
theorem measurableSet_placedSet (h : IsDensityFamily g π)
    (hkey : ∀ l, Measurable fun y => key y l) (f : M.L → Fin n)
    (eL : ((pieceLine Q).stack M).L ≃ Fin s) :
    MeasurableSet (placedSet π Q M key o f eL) := by
  let G := (pieceLine Q).stack M
  let c : ListPoint X Q × Y → G.L → G.L → Bool := fun z x y =>
    decide (legKey Q M (parameters π Q z.1) (key z.2) x ≤
      legKey Q M (parameters π Q z.1) (key z.2) y)
  have hp : ∀ i, Measurable fun x : ListPoint X Q => parameters π Q x i := fun i =>
    (h.measurable _).comp (measurable_pi_apply i)
  have hk : ∀ l : G.L, Measurable fun z : ListPoint X Q × Y =>
      legKey Q M (parameters π Q z.1) (key z.2) l := by
    rintro (l | l)
    · exact (hp (pieceIndex Q (Sum.inr l))).comp measurable_fst
    · exact (hkey l).comp measurable_snd
  have hc : Measurable c := measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun y =>
    measurable_to_bool (by
      simpa [c, Set.preimage] using measurableSet_le (hk x) (hk y))
  let Φ : (G.L → G.L → Bool) → Prop := fun m =>
    (o.flatMap fun i => ((((pieceLine Q).legs ()).map Sum.inl).merge ((M.legs ()).map Sum.inr) m
      ).filter fun l => Sum.elim (pieceColour Q) f l = i).map eL = List.finRange s
  exact hc (Set.toFinite {m | Φ m}).measurableSet

/-- **The weights times the classes add up to the product of the integrals times the closure.** -/
theorem sum_placedWeight_smul [NeZero n] (h : IsDensityFamily g π)
    (hkey : ∀ l, Measurable fun y => key y l) (hR : MeasurableSet R) (hF : Integrable F)
    (hnd : o.Nodup) (hmem : ∀ i, i ∈ o) (eV : ((pieceLine Q).stack M).V ≃ Fin t)
    (hs : Fintype.card ((pieceLine Q).stack M).L = s) :
    ∑ f : M.L → Fin n, ∑ eL : ((pieceLine Q).stack M).L ≃ Fin s,
        placedWeight g π Q M key F R a b o f eL • (assemble Q M eV eL).closedClass ℝ =
      (iterated g π Q a b * ∫ y in R, F y) •
        circleJoin ℝ hnd hmem ((Q.map fun P => of ℝ _ P.diagram).prod *
          parallelStrands ℝ n (of ℝ (fun _ : Unit => SiteKind.interval) M)) := by
  classical
  refine Module.eval_apply_injective ℝ (LinearMap.ext fun ℓ => ?_)
  change ℓ _ = ℓ _
  simp only [map_sum, map_smul, smul_eq_mul]
  let φ : ListPoint X Q × Y → ℝ := fun z => (∏ i, g (Q.get i) (z.1 i)) * F z.2
  let S : Set (ListPoint X Q × Y) := orderedSet π Q a b ×ˢ R
  have hS : MeasurableSet S := (measurableSet_orderedSet h Q a b).prod hR
  have hφ : Integrable φ ((volume : Measure (ListPoint X Q)).prod volume) :=
    (integrable_prod_density h Q).mul_prod hF
  have hI : iterated g π Q a b * ∫ y in R, F y = ∫ z in S, φ z := by
    rw [← setIntegral_orderedSet h, Measure.volume_eq_prod]
    exact (setIntegral_prod_mul _ _ _ _).symm
  have hterm : ∀ (f : M.L → Fin n) (eL : ((pieceLine Q).stack M).L ≃ Fin s), placedWeight g π Q M key F R a b o f eL *
        ℓ ((assemble Q M eV eL).closedClass ℝ) =
      ∫ z in S, (placedSet π Q M key o f eL).indicator
        (fun z => φ z * ℓ ((assemble Q M eV eL).closedClass ℝ)) z := fun f eL => by
    rw [setIntegral_indicator (measurableSet_placedSet Q M o h hkey f eL), integral_mul_const]
    rfl
  have hint : ∀ (f : M.L → Fin n) (eL : ((pieceLine Q).stack M).L ≃ Fin s), IntegrableOn ((placedSet π Q M key o f eL).indicator
      fun z => φ z * ℓ ((assemble Q M eV eL).closedClass ℝ)) S := fun f eL =>
    ((hφ.mul_const _).indicator (measurableSet_placedSet Q M o h hkey f eL)).integrableOn
  simp only [hterm]
  rw [hI, ← integral_mul_const,
    Finset.sum_congr rfl fun f _ => (integral_finsetSum _ fun eL _ => hint f eL).symm,
    ← integral_finsetSum _ fun f _ => integrable_finsetSum _ fun eL _ => hint f eL]
  refine setIntegral_congr_fun hS fun z hz => ?_
  have hsum := congrArg ℓ (sum_closedClass_assemble Q M (parameters π Q z.1) (key z.2) hnd hmem ℝ
    hz.1.1.monotone eV hs)
  simp only [map_sum] at hsum
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun eL _ => ?_
  by_cases hp : z ∈ placedSet π Q M key o f eL
  · rw [indicator_of_mem hp, if_pos (show IsPlaced Q M o _ _ f eL from hp)]
  · rw [indicator_of_notMem hp, if_neg (show ¬ IsPlaced Q M o _ _ f eL from hp), map_zero, mul_zero]

end Jacobi.ThinRing

end
