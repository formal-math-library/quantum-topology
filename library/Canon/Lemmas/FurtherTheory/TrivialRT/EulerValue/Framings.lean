import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Existence
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Rotation
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerDataMap
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue.States
import Canon.Lemmas.FurtherTheory.TrivialRT.Ribbonisation.ChangeOfPoints

/-!
# Framings of the lines of a bordism

Framings of a bordism without points give choices for the state sum and exist.

## Main results

* `FurtherTheory.EulerRT.decoration d`: the choices of a framing.
* `FurtherTheory.EulerRT.nonempty_framing`: framings of the ends extend to framings.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.GraphChoices
  DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k]

theorem fixesStrata_higherLabel : FixesStrata (higherLabel (k := k)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

section Turn

variable {K : StratifiedComplex (trivialRTLabel k) 0} (d : LineFraming K)

/-- The rotation at a vertex of an edge: that of the framing at the head. -/
def turn (e : LineCell K) (v : ℕ) : ℕ := if v = vertex e 1 then (d e).2 else 0

theorem turn_vertex (e : LineCell K) (s : Fin 2) : turn d e (vertex e s) = s * (d e).2 := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · rw [turn, if_neg fun h => absurd (vertex_injective e h) (by decide), Fin.val_zero, zero_mul]
  · rw [turn, if_pos rfl, Fin.val_one, one_mul]

theorem number_eq {e : LineCell K} {s : Fin 2} {v : ℕ} (h : vertex e s = v)
    (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) :
    (((finRotate _ ^ turn d e v) ((d e).1.number t)) : ℕ) = d.number s t := by
  rw [← h, turn_vertex]
  rfl

/-- The numbering that starts at another sheet with the same list. -/
def rotate {e : LineCell K} (m : Marking e) {r : ℕ} (h : e.label.IsSymmetry r) : Marking e :=
  ⟨m.number.trans (finRotate _ ^ r), fun t => (h _).trans (m.sheet_eq t), fun t t' ht => by
    change (finRotate _ ^ r) (m.number t') = finRotate _ ((finRotate _ ^ r) (m.number t))
    rw [m.next_eq t t' ht]
    exact congrArg (fun g : Equiv.Perm _ => g (m.number t))
      ((pow_succ (finRotate _) r).symm.trans (pow_succ' _ r))⟩

end Turn

variable {M N : DefectObj (_root_.trivialRTData k)} {W : Prebordism M N} (hW : W.IsDecorated)
  {μ : EndFraming M.complex} {ν : EndFraming N.complex}

/-- Bordisms with the labels of the theory without points have no points. -/
instance isEmpty_pointVertex {X Y : DefectObj (eulerRTData k)} (W : DefectBordism X Y) :
    IsEmpty (PointVertex ((TrivialRT.toPointed k).bordism W).toPrebordism.complex) :=
  ⟨fun z => by
    obtain ⟨⟨i, y⟩, -, h⟩ := Option.map_eq_some_iff.1 z.2
    match i, y, h with
    | 0, y, _ => exact y.elim⟩

variable [IsEmpty (PointVertex W.complex)]

/-- The choices for the state sum that a framing of a bordism without points gives. -/
def decoration (d : Framing W.complex W.inMap W.outMap μ ν) :
    Decoration W.complex W.inMap W.outMap μ ν := by
  refine ⟨(fun e => (d.1 e).1, turn d.1, fun z => (hW.exists_anchor z).choose, isEmptyElim),
    fun e v hv => ?_, fun z => (hW.exists_anchor z).choose_spec,
    fun v x _ hi ho e e' t t' he he' ht => ?_, fun e p v t t₀ t₁ hp he ht ht₀ => ?_,
    fun e p v t t₀ t₁ hp he ht ht₀ => ?_, isEmptyElim⟩
  · obtain ⟨s, rfl⟩ := exists_vertex_eq e hv
    exact (congrArg e.label.IsSymmetry (turn_vertex d.1 e s)).mpr ((d.2.1 e).mul_left _)
  · obtain ⟨s, hs⟩ := exists_vertex_eq e he
    obtain ⟨s', hs'⟩ := exists_vertex_eq e' he'
    refine (number_eq d.1 hs t).trans (Eq.trans ?_ (number_eq d.1 hs' t').symm)
    subst hs
    exact d.2.2.1 e e' s s' t t' hs'.symm (not_or_intro hi ho) ht
  · obtain ⟨s, rfl⟩ := exists_vertex_eq e he
    exact (number_eq d.1 rfl t).trans (d.2.2.2.1 e s t t₁ p t₀ hp ht ht₀)
  · obtain ⟨s, rfl⟩ := exists_vertex_eq e he
    exact (number_eq d.1 rfl t).trans (d.2.2.2.2.1 e s t t₁ p t₀ hp ht ht₀)

include hW in
variable (μ ν) in
/-- Framings of the ends extend to framings. -/
theorem nonempty_framing : Nonempty (Framing W.complex W.inMap W.outMap μ ν) := by
  obtain ⟨c⟩ := nonempty_decoration hW μ ν
  have hsymm : ∀ (e : LineCell W.complex) s, e.label.IsSymmetry (c.turn e (vertex e s)) :=
    fun e s => c.turn_isSymmetry e _ (vertex_mem e s)
  let d : LineFraming W.complex := fun e => (rotate (c.marking e) (hsymm e 0),
    c.turn e (vertex e 1) + (e.label.size - 1) * c.turn e (vertex e 0))
  have hd : ∀ (e : LineCell W.complex) s (t : {t : SurfaceCell W.complex // e.cell ⊆ t.cell}),
      d.number s t =
        ((finRotate e.label.size ^ c.turn e (vertex e s)) ((c.marking e).number t) : ℕ) :=
    fun e s t => by
      have h : ∀ i : Fin e.label.size, (finRotate e.label.size ^ (s * (c.turn e (vertex e 1) +
          (e.label.size - 1) * c.turn e (vertex e 0)) : ℕ))
            ((finRotate e.label.size ^ c.turn e (vertex e 0)) i) =
          (finRotate e.label.size ^ c.turn e (vertex e s)) i := fun i => by
        rw [← Equiv.Perm.mul_apply, ← pow_add]
        obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
        · rw [Fin.val_zero, zero_mul, zero_add]
        · rw [Fin.val_one, one_mul, add_assoc, add_comm (_ * _), pow_add,
            finRotate_pow_add_pred_mul, mul_one]
      exact congrArg Fin.val (h _)
  refine ⟨⟨d, fun e => (hsymm e 1).add ((hsymm e 0).mul_left _),
    fun e e' s s' t t' hv hend hj => ?_, fun e s t t' p t₀ hp hj ht => ?_,
    fun e s t t' p t₀ hp hj ht => ?_, fun s x hx => ?_⟩⟩
  · have hx : ∃ x : LineMultimodule k, W.complex.label {vertex e s} = some ⟨1, x⟩ := by
      have hv : ({vertex e s} : Finset ℕ) = {lineEnd e s} := congrArg _ (vertex_eq_lineEnd e s)
      rcases lineEnd_cases hW c.1 e s with ⟨z, h⟩ | ⟨q, h⟩ | ⟨q, h⟩
      · exact ⟨z.1.2, (congrArg _ (hv.trans (congrArg _ h))).trans z.2.1⟩
      · exact ⟨q.label, (congrArg _ (hv.trans h.symm)).trans
          ((hW.label_in _ q.mem_faces).trans q.label_eq)⟩
      · exact ⟨q.label, (congrArg _ (hv.trans h.symm)).trans
          ((hW.label_out _ q.mem_faces).trans q.label_eq)⟩
    refine (hd e s t).trans (Eq.trans ?_ (hd e' s' t').symm)
    exact (c.turn_line hx.choose_spec (fun h => hend (.inl h)) (fun h => hend (.inr h)) e e' t t'
      (vertex_mem e s) (hv ▸ vertex_mem e' s') hj).trans (by rw [hv])
  · exact (hd e s t).trans (c.turn_in e p t t₀ t' hp (vertex_mem e s) hj ht)
  · exact (hd e s t).trans (c.turn_out e p t t₀ t' hp (vertex_mem e s) hj ht)
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (W.complex.card_le hx)
      (Finset.card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (Option.isSome_of_eq_some hx)))))
    exact isEmptyElim (α := PointVertex W.complex) ⟨(v, x), hx⟩

end FurtherTheory.EulerRT
