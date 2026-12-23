/-
The chord of a quarter turn of two lines.
-/
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.Analysis.GaussLinking.PlaneIntegral
import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder
import Canon.Lemmas.Jacobi.Strands.Symmetry.OneLine
import Canon.Lemmas.Jacobi.Strands.Iterated
import Mathlib.Tactic.FinCases

/-!
# A quarter turn of two lines

In degree one the only diagram that counts is the chord between the lines.  Along the quarter turn
from `(1, 0)` to `(0, 1)` the directions of the chord fill two opposite quarters of each hemisphere,
so the term of degree one is a quarter of the chord.

## Main definitions

* `Jacobi.Strands.twoLineChord`: the chord between two lines.
* `Jacobi.Strands.quarterFeet`, `Jacobi.Strands.quarterMotion`: the quarter turn.

## Main results

* `Jacobi.Strands.integral_hemisphereDensity`
* `Jacobi.Strands.value_twoLineChord`
* `Jacobi.Strands.holonomyTerm_one_quarterTurn`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function

noncomputable section

namespace Jacobi.Strands

/-- The total mass of the density of one hemisphere. -/
theorem integral_hemisphereDensity : ∫ q : ℝ × ℝ, hemisphereDensity q.1 q.2 = 1 / 2 := by
  have e : ∀ q : ℝ × ℝ, hemisphereDensity q.1 q.2 =
      (4 * Real.pi)⁻¹ * GaussLinking.planeKernel (1, 0, 0) (0, 1, 0) (0, 0, 1) q := fun q => by
    simp only [hemisphereDensity, GaussLinking.planeKernel, GaussLinking.dot3, one_div,
      mul_inv_rev, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring_nf
  simp only [e]
  rw [integral_const_mul, GaussLinking.integral_planeKernel (by norm_num [GaussLinking.det3])]
  norm_num [GaussLinking.det3]
  field_simp
  ring

theorem integrable_hemisphereDensity : Integrable fun q : ℝ × ℝ => hemisphereDensity q.1 q.2 :=
  Integrable.of_integral_ne_zero (by rw [integral_hemisphereDensity]; norm_num)

/-- The mass of two opposite quarters of a hemisphere. -/
theorem integral_quarters :
    ∫ q : ℝ × ℝ, {q : ℝ × ℝ | 0 < q.1 * q.2}.indicator
      (fun q => hemisphereDensity q.1 q.2) q = 1 / 4 := by
  set S := {q : ℝ × ℝ | 0 < q.1 * q.2}
  set G := fun q : ℝ × ℝ => hemisphereDensity q.1 q.2
  let N : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  have hN : MeasurePreserving N volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id _)
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)
  have hint : Integrable (S.indicator G) := integrable_hemisphereDensity.indicator hS
  have hint' : Integrable (fun q => S.indicator G (N q)) :=
    (hN.integrable_comp_emb N.measurableEmbedding).2 hint
  have hsum : (fun q => S.indicator G q + S.indicator G (N q)) =ᵐ[volume] G := by
    have h0 : ∀ᵐ q : ℝ × ℝ, q.1 ≠ 0 ∧ q.2 ≠ 0 := by
      refine Filter.Eventually.and ?_ ?_
      · exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)
      · exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
    filter_upwards [h0] with q hq
    have hGN : G (N q) = G q := by simp [G, N, MeasurableEquiv.prodCongr, hemisphereDensity]
    have hNq : N q ∈ S ↔ q ∉ S := by
      have : q.1 * q.2 ≠ 0 := mul_ne_zero hq.1 hq.2
      simp only [S, N, MeasurableEquiv.prodCongr, mem_ofPred_eq, not_lt]
      change 0 < -q.1 * q.2 ↔ _
      rw [neg_mul, neg_pos]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h this⟩
    by_cases h : q ∈ S <;> simp [h, hNq, hGN]
  have h := integral_congr_ae hsum
  rw [integral_add hint hint', hN.integral_comp' (S.indicator G),
    show ∫ q, G q = 1 / 2 from integral_hemisphereDensity] at h
  linarith

/-- The chord between the two lines. -/
def twoLineChord : Piece 2 where
  t := 0
  s := 1
  col := id
  graph := Diagram.singleChord
  monotone := monotone_id
  loopFree := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · fin_cases l <;> simp [Diagram.singleChord, Diagram.vertexOf]
  connected := by
    rintro (v | l)
    · exact v.elim0
    · fin_cases l
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨Sum.inr 1, rfl, by
          simp [Diagram.singleChord, Diagram.vertexOf]⟩

theorem degree_twoLineChord : twoLineChord.degree = 1 := rfl

open FiniteTypeFoundations StrandChord in
/-- The class of the chord between two lines is the chord of the two strands. -/
theorem value_twoLineChord : twoLineChord.value =
    chordsToJacobi ℝ (fun _ : Fin 2 => false)
      (ChordAlgebra.of ℝ (Fin 2) (StrandChord.Diagram.chord 0 1)) := by
  rw [chordsToJacobi_of, Piece.value]
  have h1 : (twoLineChord.namingCount : ℝ)⁻¹ = 1 := by
    simp [Piece.namingCount, twoLineChord]
  rw [h1, one_smul]
  let key : Fin 2 → Fin 2 × ℕ := fun l => (l, l)
  have hkey : Function.Injective key := fun a b h => (Prod.ext_iff.1 h).1
  have hτ : Function.Involutive (Equiv.swap (0 : Fin 2) 1) := Equiv.swap_apply_self _ _
  have hτ' : ∀ l, Equiv.swap (0 : Fin 2) 1 l ≠ l := by decide
  have hval : Raw.IsValid ({s(((0 : Fin 2), 0), ((1 : Fin 2), 1))} : Finset (Sym2 (Fin 2 × ℕ))) :=
    Raw.isValid_singleton (by simp)
  have e := chordTangle_ofRaw_iso (key := key) hτ hτ' hkey hval
    (fun a => by fin_cases a <;> simp [key, Sym2.eq_swap])
    (fun z hz => by
      obtain ⟨c, hc, hzc⟩ := Raw.mem_points.mp hz
      rw [Finset.mem_singleton.mp hc, Sym2.mem_iff] at hzc
      rcases hzc with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩])
    (skeletonKinds fun _ : Fin 2 => false)
  refine ((TangleSpace.of_iso e).trans ?_).symm
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := twoLineChord.diagram)
    (E := placedTangle key _ hτ hτ') (Equiv.refl (Fin 0)) (Equiv.refl (Fin 2)) ?_ fun i => ?_)
  · rintro (⟨v, _⟩ | (l : Fin 2))
    · exact v.elim0
    · fin_cases l <;> rfl
  · refine SiteKind.SameLegs.of_eq _ ?_
    change sortByHeight key i = ((List.finRange 2).filter fun l => decide (id l = i)).map id
    rw [List.map_id]
    refine eq_of_increasing (key := key) (pairwise_sortByHeight hkey i) ?_ fun a => ?_
    · exact ((List.pairwise_lt_finRange 2).filter _).imp fun h => h
    · rw [mem_sortByHeight]
      simp [key]

theorem edgeTails_singleChord :
    (Diagram.singleChord : Diagram (Fin 0) (Fin 2)).edgeTails = {Sum.inr 0} := by
  decide

theorem mem_edgeTails_singleChord (l : Fin 2) :
    (Sum.inr l : HalfEdge (Fin 0) (Fin 2)) ∈ Diagram.singleChord.edgeTails ↔ l = 0 := by
  simp [edgeTails_singleChord]

theorem tailOf_singleChord (l : Fin 2) : tailOf Diagram.singleChord (Sum.inr l) = Sum.inr 0 := by
  fin_cases l <;> decide

theorem pair_singleChord : Diagram.singleChord.pair (Sum.inr 0) = Sum.inr 1 := by decide

/-- The half-edges of a chord. -/
def chordSlots : HalfEdge (Fin 0) (Fin 2) ≃ Fin 2 := Equiv.emptySum _ _

/-- The first line stands at the origin, the second starts at `(1, 0)`. -/
def quarterFeet : Feet 2 := ![0, ![1, 0]]

/-- The second line moves to `(0, 1)`. -/
def quarterMotion : Feet 2 := ![0, ![-1, 1]]

/-- The system of the chord on the quarter turn. -/
abbrev quarterSystem : SlopeSystem (HalfEdge (Fin 0) (Fin 2)) :=
  system quarterFeet quarterMotion id 0 Diagram.singleChord

theorem quarterSystem_num (x : Coord 0 2) :
    quarterSystem.num (Sum.inr 0) x = 1 - x (Sum.inr 0) ∧
      quarterSystem.num (Sum.inr 1) x = x (Sum.inr 0) ∧
      (∀ h, quarterSystem.den h x = x (Sum.inr 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [system, tailOf_singleChord, mem_edgeTails_singleChord, pair_singleChord, edgeMap, pointMap,
      coordinate, quarterFeet, quarterMotion, Diagram.vertexOf]
    ring
  · simp [system, tailOf_singleChord, mem_edgeTails_singleChord, pair_singleChord, edgeMap, pointMap,
      coordinate, quarterFeet, quarterMotion, Diagram.vertexOf]
  · rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · simp [system, tailOf_singleChord, pair_singleChord, edgeMap, pointMap, height, coordinate,
        Diagram.vertexOf]

theorem det_quarterSystem (u : Coord 0 2) :
    (quarterSystem.matrix u).det = u (Sum.inr 0) + u (Sum.inr 1) := by
  rw [← Matrix.det_reindex_self chordSlots, Matrix.det_fin_two]
  simp [SlopeSystem.matrix, chordSlots, system, tailOf_singleChord, mem_edgeTails_singleChord,
    pair_singleChord, edgeMap, pointMap, height, coordinate, quarterFeet, quarterMotion,
    Diagram.vertexOf]
  ring

theorem quarterWeight_eq (u : Coord 0 2) :
    {u | quarterSystem.solve u (Sum.inr 0) ∈ Ioo (0 : ℝ) 1}.indicator
        ((admissibleSlopes quarterFeet quarterMotion id 0 Diagram.singleChord univ).indicator
          (weightDensity quarterFeet quarterMotion id 0 Diagram.singleChord)) u =
      {q : ℝ × ℝ | 0 < q.1 * q.2}.indicator (fun q => hemisphereDensity q.1 q.2)
        (u (Sum.inr 0), u (Sum.inr 1)) := by
  classical
  set a := u (Sum.inr 0) with ha
  set b := u (Sum.inr 1) with hb
  rcases eq_or_ne (a + b) 0 with hab | hab
  · have hnot : u ∉ admissibleSlopes quarterFeet quarterMotion id 0 Diagram.singleChord univ :=
      fun h => h.1 (by rw [det_quarterSystem, ← ha, ← hb, hab])
    rw [indicator_apply_eq_zero.2 fun _ => indicator_of_notMem hnot _, indicator_of_notMem]
    simp only [mem_ofPred_eq, not_lt, eq_neg_of_add_eq_zero_left hab]
    nlinarith [mul_self_nonneg b]
  set x : Coord 0 2 := Sum.elim (fun y => y.1.elim0) ![b / (a + b), (a + b)⁻¹] with hx
  have hden : ∀ h, quarterSystem.den h x = (a + b)⁻¹ := fun h => by
    rw [(quarterSystem_num x).2.2 h]; simp [hx]
  have hreg : quarterSystem.Regular x := fun h => by rw [hden]; exact inv_ne_zero hab
  have hslope : quarterSystem.slope x = u := by
    funext h
    rcases h with ⟨v, _⟩ | l
    · exact v.elim0
    · rw [SlopeSystem.slope, hden]
      fin_cases l
      · rw [show (Sum.inr (⟨0, _⟩ : Fin 2)) = (Sum.inr 0 : HalfEdge (Fin 0) (Fin 2)) from rfl,
          (quarterSystem_num x).1]
        simp [hx, ← ha]
        field_simp
        ring
      · rw [show (Sum.inr (⟨1, _⟩ : Fin 2)) = (Sum.inr 1 : HalfEdge (Fin 0) (Fin 2)) from rfl,
          (quarterSystem_num x).2.1]
        simp [hx, ← hb]
        field_simp
  have hsolve : quarterSystem.solve u = x :=
    (quarterSystem.eq_solve (by rwa [det_quarterSystem]) hreg hslope).symm
  have hmem : u ∈ admissibleSlopes quarterFeet quarterMotion id 0 Diagram.singleChord univ := by
    refine ⟨by rwa [det_quarterSystem], ?_, trivial, fun l l' e hlt => absurd e hlt.ne⟩
    exact hsolve.symm ▸ hreg
  have hdens : (admissibleSlopes quarterFeet quarterMotion id 0 Diagram.singleChord univ).indicator
      (weightDensity quarterFeet quarterMotion id 0 Diagram.singleChord) u =
        hemisphereDensity a b := by
    rw [indicator_of_mem hmem, weightDensity, det_quarterSystem, edgeTails_singleChord,
      Finset.prod_singleton, Finset.prod_singleton, hsolve, hden, ← ha, ← hb, ← mul_assoc]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (inv_lt_zero.2 h)]
      simp [pair_singleChord, ha, hb]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (inv_pos.2 h)]
      simp [pair_singleChord, ha, hb]
  have hparam : quarterSystem.solve u (Sum.inr 0) = b / (a + b) := by
    rw [hsolve]
    simp [hx]
  have hiff : b / (a + b) ∈ Ioo (0 : ℝ) 1 ↔ 0 < a * b := by
    rw [mem_Ioo]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [lt_div_iff_of_neg h, div_lt_one_of_neg h, zero_mul]
      exact ⟨fun ⟨h1, h2⟩ => mul_pos_of_neg_of_neg (by linarith) h1,
        fun hm => by rcases mul_pos_iff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith⟩
    · rw [lt_div_iff₀ h, div_lt_one h, zero_mul]
      exact ⟨fun ⟨h1, h2⟩ => mul_pos (by linarith) h1,
        fun hm => by rcases mul_pos_iff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith⟩
  rw [indicator_apply, hdens, indicator_apply]
  simp only [mem_ofPred_eq, hparam, hiff]

theorem iterated_twoLineChord :
    iterated (pieceDensity quarterFeet quarterMotion) (pieceParameter quarterFeet quarterMotion)
      [twoLineChord] 0 1 = 1 / 4 := by
  rw [iterated_cons_eq_indicator (isDensityFamily_piece _ _)]
  simp only [iterated_nil, mul_one]
  let Ψ : Coord 0 2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) chordSlots).trans MeasurableEquiv.finTwoArrow
  have hΨ : MeasurePreserving Ψ volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => ℝ) chordSlots)
  rw [← integral_quarters, ← hΨ.integral_comp']
  change ∫ u : Coord 0 2, {u : Coord 0 2 | quarterSystem.solve u (Sum.inr 0) ∈ Ioo (0 : ℝ) 1}.indicator
    (fun u => (admissibleSlopes quarterFeet quarterMotion id 0 Diagram.singleChord univ).indicator
      (weightDensity quarterFeet quarterMotion id 0 Diagram.singleChord) u) u = _
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  refine (quarterWeight_eq u).trans (congrArg _ ?_)
  have e : ∀ h, MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) chordSlots u (chordSlots h) = u h :=
    fun h => MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  exact Prod.ext (e (Sum.inr 0)).symm (e (Sum.inr 1)).symm

/-- A piece of degree one on two lines with a weight is the chord between them. -/
theorem eq_twoLineChord {p v : Feet 2} {P : Piece 2} (hP : P.degree = 1)
    (hw : pieceDensity p v P ≠ 0) : P = twoLineChord := by
  have hsum := P.two_mul_degree
  rw [hP] at hsum
  obtain ⟨t, s, col, G, hm, hl, hc⟩ := P
  simp only at hsum
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (t = 0 ∧ s = 1) ∨ (t = 1 ∧ s = 0) := by omega
  · have hG : G = Diagram.singleChord := by
      refine Diagram.ext fun x => ?_
      have := G.pair_ne x
      generalize G.pair x = y at this ⊢
      revert x y
      decide
    subst hG
    have hcol : col = id := by
      have h01 : col 0 ≠ col 1 := fun e => hw (pieceDensity_eq_zero_of_oneLine p v _
        (c := col 0) fun l => by fin_cases l <;> simp [e])
      have := hm (show (0 : Fin 2) ≤ 1 by decide)
      have h0 : col 0 = 0 := by omega
      have h1 : col 1 = 1 := by omega
      funext l
      fin_cases l <;> simp [h0, h1]
    subst hcol
    rfl
  · exfalso
    obtain ⟨i, hi⟩ : ∃ i, G.pair (Sum.inr 0) = Sum.inl (0, i) := by
      rcases e : G.pair (Sum.inr 0) with ⟨a, i⟩ | l
      · exact ⟨i, by rw [Subsingleton.elim a 0]⟩
      · exact absurd (e.trans (congrArg Sum.inr (Fin.fin_one_eq_zero l))) (G.pair_ne _)
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := exists_ne i
    rcases e : G.pair (Sum.inl (0, j)) with ⟨a, k⟩ | l
    · refine hl (Sum.inl (0, j)) ?_
      rw [e]
      simp [Diagram.vertexOf, Subsingleton.elim a 0]
    · rw [show l = 0 from Fin.fin_one_eq_zero l, ← G.pair.apply_eq_iff_eq, G.pair_pair, hi] at e
      simp [hj] at e

/-- **A quarter turn is a quarter of the chord in degree one.** -/
theorem holonomyTerm_one_quarterTurn :
    holonomyTerm quarterFeet quarterMotion 1 0 1 = (1 / 4 : ℝ) • twoLineChord.value := by
  rw [holonomyTerm, Finset.sum_eq_single [twoLineChord]]
  · simp [iterated_twoLineChord]
  · intro L hL hne
    rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hL
    match L with
    | [] => simp at hL
    | [P] =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hL
      have : pieceDensity quarterFeet quarterMotion P = 0 :=
        by_contra fun h => hne (by rw [eq_twoLineChord hL h])
      simp [iterated, this]
    | P :: Q :: M =>
      have := P.degree_pos
      have := Q.degree_pos
      simp at hL
      omega
  · simp [degree_twoLineChord]

end Jacobi.Strands

end
