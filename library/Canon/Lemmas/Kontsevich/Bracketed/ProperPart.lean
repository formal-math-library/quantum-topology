import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.Forest.Deframe
import Canon.Lemmas.Jacobi.Forest.Glue
import Canon.Lemmas.Jacobi.KeepConnected
import Canon.Lemmas.Jacobi.RemoveChord
import Canon.Lemmas.Jacobi.Wheeling.Locality
import Canon.Lemmas.Kontsevich.Milnor.AlgebraMain

/-!
# Connected diagrams with a trivial tree part

A combination of connected diagrams with legs of `m` colours, none of them a chord with both ends
of one colour, is a combination of diagrams with a cycle when its commutators with the chords to one
more strand are.

## Main results

* `FurtherNotions.BracketedIntegral.mem_cyclePart_of_polarTreeMap`: the criterion.
-/

noncomputable section

open TensorProduct

namespace FurtherNotions.BracketedIntegral

open Jacobi Jacobi.TangleSpace Jacobi.Forest SmallDiagram

/-- A connected diagram that is not a chord with both ends of one colour. -/
def IsProper {S : Type} [DecidableEq S] (D : TangleDiagram S) : Prop :=
  D.graph.Connected ∧ ∀ j, ¬(Fintype.card D.V = 0 ∧ D.numLegs = chordFeet j j)

/-- A chord with both ends of one colour beside a diagram is not proper. -/
theorem not_isProper_stack_strandChord {S : Type} [DecidableEq S] (j : S) (E : TangleDiagram S) :
    ¬IsProper ((strandChord j j).stack E) := by
  rintro ⟨⟨-, hl⟩, h⟩
  have hc : ((strandChord j j).stack E).IsNodeColoring
      ((TangleDiagram.stackColourings _ _ _ _ (Fin 2)).symm (fun _ => 0, fun _ => 1)) := by
    refine (TangleDiagram.isNodeColoring_stack_iff _ _ _).2 ?_
    constructor <;> intro z <;> rcases Diagram.vertexOf z with v | l <;>
      rcases Diagram.vertexOf (Diagram.pair _ z) with v' | l' <;> rfl
  have hE : IsEmpty (E.V ⊕ E.L) := ⟨fun b => by
    have e := hc.eq_of_linked (hl (Sum.inr (Sum.inl (0 : Fin 2))) (Sum.map Sum.inr Sum.inr b))
    rcases b with b | b <;> exact absurd e (show (0 : Fin 2) ≠ 1 by decide)⟩
  have hV : IsEmpty E.V := ⟨fun v => hE.elim (.inl v)⟩
  have hL : IsEmpty E.L := ⟨fun l => hE.elim (.inr l)⟩
  refine h j ⟨Fintype.card_eq_zero_iff.2 ⟨Sum.elim (fun v => v.elim) hV.elim⟩, ?_⟩
  have e0 : E.numLegs = 0 := funext fun s => List.length_eq_zero_iff.2
    (List.eq_nil_iff_forall_not_mem.2 fun l => hL.elim l)
  funext s
  rw [TangleDiagram.numLegs_stack, e0, Pi.zero_apply, add_zero, strandChord_numLegs]
  rfl

/-- Identified diagrams are proper together. -/
theorem isProper_iso {S : Type} [DecidableEq S] {κ : S → SiteKind} {D E : TangleDiagram S}
    (h : TangleDiagram.Iso κ D E) : IsProper E ↔ IsProper D :=
  and_congr (TangleDiagram.connected_iso h) (forall_congr' fun j => by
    have e : E.numLegs = D.numLegs := funext fun s => numLegs_eq_of_iso h s
    obtain ⟨f, -⟩ := h
    rw [Fintype.card_congr f, e])

variable (K : Type*) [Field K] {m : ℕ}

/-- The projection on the span of the proper diagrams. -/
def keepProper : TangleSpace K (fun _ : Fin m => SiteKind.asterisk) →ₗ[K]
    TangleSpace K (fun _ : Fin m => SiteKind.asterisk) :=
  keepPlain K _ IsProper
    (fun _ _ h => isProper_iso h)
    (fun D v i j => show IsProper _ ↔ IsProper _ from
      and_congr (D.connected_swapSlots v i j) Iff.rfl)
    (fun D v w j hD hj => show IsProper _ ↔ IsProper _ from
      and_congr (D.connected_ihxSwap v w j hD hj) Iff.rfl)

open Classical in
/-- The projection on a diagram. -/
theorem keepProper_of (D : TangleDiagram (Fin m)) :
    keepProper K (of K _ D) = if IsProper D then of K _ D else 0 := by
  rw [keepProper, keepPlain_of]
  simp

variable {K}

/-- The projection keeps combinations of diagrams with a cycle. -/
theorem keepProper_mem_cyclePart {x : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ cyclePart K _) : keepProper K x ∈ cyclePart K _ := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    rw [keepProper_of]
    split_ifs
    · exact Submodule.subset_span ⟨D, hD, rfl⟩
    · exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- Connected diagrams of degree at least two are proper. -/
theorem keepProper_eq_self {n : ℕ} (hn : 2 ≤ n)
    {c : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)}
    (hc : c ∈ Submodule.span K {x | ∃ D : TangleDiagram (Fin m), D.graph.Connected ∧ D.degree = n ∧
      x = of K (fun _ : Fin m => SiteKind.asterisk) D}) : keepProper K c = c := by
  classical
  refine LinearMap.eqOn_span (f := keepProper K) (g := LinearMap.id) ?_ hc
  rintro _ ⟨D, hD, hDn, rfl⟩
  have hp : IsProper D := ⟨hD, fun j h => by
    have hL := sum_numLegs_eq_card D
    rw [h.2, sum_chordFeet] at hL
    rw [TangleDiagram.degree, h.1, ← hL] at hDn
    omega⟩
  rw [keepProper_of, if_pos hp, LinearMap.id_apply]

/-- A combination of diagrams of degree one without chords with both ends of one colour is one of
chords with ends of two colours, up to diagrams with a cycle. -/
theorem exists_sum_strandChord {b : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)}
    (hb : b ∈ degreePart K (fun _ : Fin m => SiteKind.asterisk) 1)
    (h : ∀ j, chordCount K _ j j b = 0) :
    ∃ r : Fin m × Fin m → K, (∀ p, ¬p.1 < p.2 → r p = 0) ∧
      b - ∑ p, r p • of K (fun _ : Fin m => SiteKind.asterisk) (strandChord p.1 p.2) ∈
        cyclePart K _ := by
  obtain ⟨r, hr0, hr⟩ := exists_sum_strandChord_of_mem_degreePart_one K hb
  refine ⟨r, fun p hp => ?_, hr⟩
  by_cases hp' : p.1 ≤ p.2
  swap
  · exact hr0 p hp'
  obtain ⟨j, rfl⟩ : ∃ j, p = (j, j) := ⟨p.1, Prod.ext rfl (hp'.antisymm (not_lt.1 hp)).symm⟩
  have hf : chordFeet j j = (strandChord j j).numLegs := (strandChord_numLegs j j).symm
  have h1 := legCount_eq_zero_of_mem_cyclePart K _
    (fun n => if n = chordFeet j j then (1 : K) else 0) hr
  rw [map_sub, ← chordCount, h, zero_sub, neg_eq_zero, map_sum, Fintype.sum_eq_single (j, j)] at h1
  · rwa [map_smul, chordCount_of, if_pos ⟨rfl, hf.symm⟩, smul_eq_mul, mul_one] at h1
  · intro q hq
    by_cases hq' : q.1 ≤ q.2
    · rw [map_smul, chordCount_of, if_neg fun e => hq
        (strandChord_numLegs_injective hq' (q := (j, j)) le_rfl (e.2.trans hf)), smul_zero]
    · rw [hr0 q hq', zero_smul, map_zero]

/-- Such a combination is proper up to diagrams with a cycle. -/
theorem keepProper_sub_mem_cyclePart {b : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)}
    (hb : b ∈ degreePart K (fun _ : Fin m => SiteKind.asterisk) 1)
    (h : ∀ j, chordCount K _ j j b = 0) : keepProper K b - b ∈ cyclePart K _ := by
  classical
  obtain ⟨r, hr0, hr⟩ := exists_sum_strandChord hb h
  have hS : keepProper K (∑ p, r p • of K (fun _ : Fin m => SiteKind.asterisk)
      (strandChord p.1 p.2)) = ∑ p, r p • of K _ (strandChord p.1 p.2) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 < p.2
    · have hp' : IsProper (strandChord p.1 p.2) := ⟨connected_strandChord _ _, fun j hj => by
        rw [strandChord_numLegs_injective hp.le (q := (j, j)) le_rfl
          (hj.2.trans (strandChord_numLegs j j).symm)] at hp
        exact lt_irrefl _ hp⟩
      rw [map_smul, keepProper_of, if_pos hp']
    · rw [hr0 p hp, zero_smul, map_zero]
  have h1 := sub_mem (keepProper_mem_cyclePart hr) hr
  rw [map_sub, hS] at h1
  convert h1 using 1
  abel

open FreeLieAlgebra Kontsevich.Milnor in
/-- The tree map of such a combination has no coefficient of `a_j ⊗ A_j`. -/
theorem diagCoeff_treeMap_eq_zero {b : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)}
    (hb : b ∈ degreePart K (fun _ : Fin m => SiteKind.asterisk) 1)
    (h : ∀ j, chordCount K _ j j b = 0) (j : Fin m) : diagCoeff K j (treeMap K m b) = 0 := by
  obtain ⟨r, hr0, hr⟩ := exists_sum_strandChord hb h
  rw [treeMap_eq_of_sub_mem_cyclePart K m hr, map_sum, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p.1 < p.2
  · rw [map_smul, map_smul, treeMap_strandChord, map_add, diagCoeff_tmul, diagCoeff_tmul,
      genCoeff_of, genCoeff_of, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : p.1 = j
    · rw [if_neg (show p.2 ≠ j from (h1 ▸ hp).ne'), mul_zero, zero_mul, add_zero, smul_zero]
    · rw [if_neg h1, mul_zero, zero_mul, add_zero, smul_zero]
  · rw [hr0 p hp, zero_smul, map_zero, map_zero]

/-- **The criterion.** Let `b` be a combination of diagrams of a positive degree that are proper up
to diagrams with a cycle.  If its polarised tree maps commute with the generators, then `b` is a
combination of diagrams with a cycle. -/
theorem mem_cyclePart_of_polarTreeMap [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    {b : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)}
    (hb : b ∈ degreePart K (fun _ : Fin m => SiteKind.asterisk) n)
    (hP : keepProper K b - b ∈ cyclePart K _)
    (hd : ∀ j, (Kontsevich.Milnor.adGen K j).rTensor _ (polarTreeMap K m j b) = 0) :
    b ∈ cyclePart K _ := by
  classical
  refine Kontsevich.Milnor.mem_cyclePart_of_polarised_eq_of_tmul (P := keepProper K)
    (SS := fun D => ∃ (j : Fin m) (E : TangleDiagram (Fin m)), D = (strandChord j j).stack E)
    (dd := polarTreeMap K m) (glue := glue K (Fin m)) (fun y hy => keepProper_mem_cyclePart hy)
    (fun D hD => ?_) sum_glue_polarTreeMap (fun j y => ?_) hn hb hP fun j =>
      FreeLieAlgebra.exists_eq_of_tmul_of_rTensor_toFreeAlgebra_comp_ad_eq_zero j (hd j)
  · obtain ⟨j, E, rfl⟩ := hD
    rw [keepProper_of, if_neg (not_isProper_stack_strandChord j E)]
    exact zero_mem _
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    induction z using TangleSpace.induction_on with
    | h0 => rw [map_zero, tmul_zero, map_zero]; exact zero_mem _
    | hof E =>
      rw [glue_of_tmul_mk_of]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, ⟨j, E, rfl⟩, rfl⟩)
    | hadd y z hy hz => rw [map_add, tmul_add, map_add]; exact add_mem hy hz
    | hsmul r y hy => rw [map_smul, tmul_smul, map_smul]; exact Submodule.smul_mem _ r hy

end FurtherNotions.BracketedIntegral
