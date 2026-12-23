import Canon.Lemmas.Complexity.PolyTime.Raw
import Canon.Lemmas.Links2.Complexity.BoundedRun
import Canon.Other.Proofs.Complexity.Problem

/-!
# The two notions of a function problem in FP

In the proofs a computational problem on bit strings is a promise together with the acceptable
answers, and it is in FP (`Canon.Complexity.Problem.InFP`) when a function on all bit strings that
is computed in polynomial time solves it. The official `Complexity.InFP ea eb f` speaks of a
function `f` between types with injective codes, and asks for a machine that is fast on the codes of
the instances; what it does on other words does not matter. The two agree for the problem of
computing `f` through these codes.

## Main results

* `Published2.Links.FP.inFP_ofEncoded_iff`: the two notions agree for the problem of computing a
  function through injective codes.
* `Published2.Links.FP.inFP_iff`: any problem is in FP in the sense of the proofs exactly when a
  function on bit strings that is officially in FP solves it.
-/

open Complexity Turing

namespace Published2.Links.FP

/-- A problem with coded instances and answers is solved in polynomial time in the sense of the
proofs exactly when one machine finds the code of every answer in polynomial time. -/
theorem polyTimeComputableOn_iff {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} : Canon.Complexity.PolyTimeComputableOn ea eb f ↔
      ∃ (M : TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
        ∀ a, OutputsWithin M (ea a) (eb (f a)) (p.eval (ea a).length) :=
  ⟨fun ⟨M, p, h⟩ => ⟨M, p, fun a => ⟨h a⟩⟩, fun ⟨M, p, h⟩ => ⟨M, p, fun a => (h a).some⟩⟩

/-- A function on bit strings is computed in polynomial time in the sense of the proofs exactly when
it is in the sense of `Complexity.PolyFun`. -/
theorem polyTimeComputable_iff {f : List Bool → List Bool} :
    Canon.Complexity.PolyTimeComputable f ↔ PolyFun f :=
  polyTimeComputableOn_iff.trans polyFun_iff.symm

/-- A machine that is fast on the codes of the instances may be replaced by a function on all bit
strings that is computed in polynomial time. -/
theorem exists_polyTimeComputable {α : Type} {ea : α → List Bool} {val : α → List Bool}
    (h : ∃ (M : TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
      ∀ a, OutputsWithin M (ea a) (val a) (p.eval (ea a).length)) :
    ∃ g, Canon.Complexity.PolyTimeComputable g ∧ ∀ a, g (ea a) = val a := by
  obtain ⟨M, p, hM⟩ := h
  obtain ⟨run, hrun, hrunM⟩ := exists_polyTime_run M
  refine ⟨fun w => (run (w, List.replicate (p.eval w.length) ())).getD [],
    polyTimeComputable_iff.2 (PolyTime.polyFun ?_), fun a => ?_⟩
  · have h : PolyTime fun w : List Bool => List.replicate (p.eval w.length) () :=
      ((polyTime_unary_eval p).comp (polyTime_id.length)).congr fun w => by
        rw [List.length_replicate]
    exact (hrun.comp (polyTime_id.prodMk h)).getD (polyTime_const [])
  · have h := (hrunM (ea a) (List.replicate (p.eval (ea a).length) ()) (val a)).2
      (by rw [List.length_replicate]; exact hM a)
    simp only [h, Option.getD_some]

/-- A problem is in FP in the sense of the proofs exactly when some function on bit strings that
solves it is officially in FP. -/
theorem inFP_iff {P : Canon.Complexity.Problem} :
    P.InFP ↔ ∃ g, Complexity.InFP (id : List Bool → List Bool) (id : List Bool → List Bool) g ∧
      P.IsSolvedBy g :=
  exists_congr fun _ => and_congr_left fun _ => polyTimeComputableOn_iff.trans
    ⟨fun h => ⟨Function.injective_id, Function.injective_id, h⟩, fun h => h.2.2⟩

/-- The problem of computing a function through injective codes of its instances and values is in FP
in the sense of the proofs exactly when the function is officially in FP. -/
theorem inFP_ofEncoded_iff {α β : Type} {ea : α → List Bool} (hea : Function.Injective ea)
    {eb : β → List Bool} (heb : Function.Injective eb) {f : α → β} :
    (Canon.Complexity.Problem.ofEncoded ea hea eb f).InFP ↔ Complexity.InFP ea eb f := by
  constructor
  · rintro ⟨g, hg, hgf⟩
    obtain ⟨M, p, hM⟩ := polyTimeComputableOn_iff.1 hg
    exact ⟨hea, heb, M, p, fun a => hgf (ea a) ⟨a, rfl⟩ a rfl ▸ hM (ea a)⟩
  · rintro ⟨-, -, h⟩
    obtain ⟨g, hg, hgf⟩ := exists_polyTimeComputable h
    refine ⟨g, hg, ?_⟩
    rintro _ ⟨a, rfl⟩ b hb
    rw [hgf, hea hb]

end Published2.Links.FP
