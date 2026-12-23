import Canon.Bridge.Proofs.Complexity.Verifier
import Canon.Complexity.ClassNP
import Canon.Lemmas.Links2.Proofs.Complexity.FP

/-!
# The two classes NP

`Canon.Complexity.NP` is a class of languages of bit strings; a verifier is a language of pairs that
is decided in polynomial time, and certificates have polynomial length. The official
`Complexity.classNP enc size` is a class of sets of instances written by a code `enc`; a verifier is
a machine that is run on an instance and a certificate of any length and stops within polynomial
time. For bit strings the two classes are equal, and for instances coded in bits a set lies in the
second one exactly when a language in the first one cuts it out.

## Main results

* `Published2.Links.NP.NP_eq_classNP`: the two classes agree on bit strings.
* `Published2.Links.NP.mem_classNP_iff`: the same for instances coded in bits.
-/

open Complexity Turing

namespace Published2.Links.NP

open Canon.Complexity (pairCode pairFst pairSnd programComputable_pairFst programComputable_pairSnd)
open Published2.Links.FP (polyTimeComputableOn_iff polyTimeComputable_iff)

/-- A truth value is decided in polynomial time in the sense of the proofs as soon as it is computed
in the typed layer. -/
theorem mem_P_of_polyTime {f : List Bool → Bool} (hf : PolyTime f) :
    {z | f z = true} ∈ Canon.Complexity.P := by
  refine ⟨f, ?_, fun _ => Iff.rfl⟩
  obtain ⟨M, p, h⟩ := polyFun_iff.1 (hf.cons (polyTime_const [])).polyFun
  exact polyTimeComputableOn_iff.2 ⟨M, p, h⟩

variable {α : Type} {enc : α → List Bool} {size : α → ℕ} {Y : Set α}

/-- A decision problem in the official class NP is cut out of the codes of its instances by a
language in the class NP of the proofs. -/
theorem exists_mem_NP (h : InNP enc size Y) :
    ∃ L ∈ Canon.Complexity.NP, ∀ a, a ∈ Y ↔ enc a ∈ L := by
  obtain ⟨⟨qs, hqs⟩, -, V, p, hV⟩ := h
  let _ : PCode (Bool ⊕ Bool) := PCode.ofFintype _
  obtain ⟨run, hrun, hrunV⟩ := exists_polyTime_run V
  -- the time, in terms of the length of the code
  let T : Polynomial ℕ := p.comp qs
  have hT : ∀ a, p.eval (size a) ≤ T.eval (enc a).length := fun a =>
    Polynomial.eval_le_eval_comp_nat p qs (hqs a)
  -- whether the verifier accepts within that time
  let word : List Bool → List (Bool ⊕ Bool) × List Unit := fun z =>
    (withCertificate (pairFst z) (pairSnd z), List.replicate (T.eval (pairFst z).length) ())
  let f : List Bool → Bool := fun z =>
    (((run (word z)).getD []).head?.getD false) && ((run (word z)).getD []).tail.isEmpty
  have hfirst : PolyTime pairFst :=
    (polyTimeComputable_iff.1 programComputable_pairFst.polyTimeComputable).polyTime
  have hsecond : PolyTime pairSnd :=
    (polyTimeComputable_iff.1 programComputable_pairSnd.polyTimeComputable).polyTime
  have hword : PolyTime word := by
    have hinl : PolyTime (Sum.inl : Bool → Bool ⊕ Bool) := .of_finite _
    have hinr : PolyTime (Sum.inr : Bool → Bool ⊕ Bool) := .of_finite _
    exact ((PolyTime.map (g := fun _ b => Sum.inl b) (hinl.comp PolyTime.snd') hfirst).append
      (PolyTime.map (g := fun _ b => Sum.inr b) (hinr.comp PolyTime.snd') hsecond)).prodMk
        (((polyTime_unary_eval T).comp hfirst.length).congr fun z => by rw [List.length_replicate])
  have hf : PolyTime f := by
    have h := hrun.comp hword
    fun_prop
  have hf' : ∀ z, f z = true ↔ run (word z) = some [true] := by
    intro z
    simp only [f]
    match run (word z) with
    | none => simp
    | some [] => simp
    | some [b] => simp
    | some (b :: c :: v) => simp
  let B : Polynomial ℕ := 1 + Polynomial.C (TM2.opsBound V.tm) * T
  refine ⟨{x | ∃ y, y.length ≤ B.eval x.length ∧ pairCode x y ∈ {z | f z = true}},
    ⟨B, _, mem_P_of_polyTime hf, fun _ => Iff.rfl⟩, fun a => ?_⟩
  have key : ∀ y, f (pairCode (enc a) y) = true ↔
      OutputsWithin V (withCertificate (enc a) y) [true] (T.eval (enc a).length) := by
    intro y
    rw [hf', hrunV, Canon.Complexity.pairFst_pairCode, Canon.Complexity.pairSnd_pairCode,
      List.length_replicate]
  rw [(hV a).2]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_, (key y).2 (hy.of_le (hT a))⟩
    obtain ⟨h⟩ := hy.of_le (hT a)
    have := TM2.length_input_le V.tm h
    simp only [withCertificate, List.length_map, List.length_append, List.length_singleton] at this
    simp only [B, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  · rintro ⟨y, -, hy⟩
    refine ⟨y, ?_⟩
    obtain ⟨n, hn, c, hc, hsteps⟩ := (hV a).1 y
    obtain ⟨n', hn', hsteps'⟩ := FinTM2.nonempty_outputsInTime_iff.1 ((key y).1 hy)
    have hc' : V.tm.step c = none := TM2.step_eq_none_of_label _ _ hc
    obtain ⟨rfl, -⟩ := StateTransition.StepsTo.halt_unique hsteps hc' hsteps'
      (FinTM2.step_haltList _ _)
    exact FinTM2.nonempty_outputsInTime_iff.2 ⟨n, hn, hsteps'⟩

/-- A set of instances written by a code in bits, whose lengths and sizes bound each other by
polynomials, lies in the official class NP exactly when a language in the class NP of the proofs
cuts it out of the codes. -/
theorem mem_classNP_iff : Y ∈ classNP enc size ↔
    (∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length) ∧
      (∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a)) ∧
        ∃ L ∈ Canon.Complexity.NP, ∀ a, a ∈ Y ↔ enc a ∈ L := by
  refine ⟨fun h => ⟨h.1, h.2.1, exists_mem_NP h⟩, fun ⟨hsize, hlen, L, hL, hY⟩ => ?_⟩
  exact InNP.of_mem_NP (fun b => [b]) hsize hlen hL id Canon.Complexity.ProgramComputable.id
    fun a => by rw [List.flatMap_singleton', id, hY]

/-- The class NP of the proofs is the official class NP for bit strings, written as they are and
measured by their length. -/
theorem NP_eq_classNP :
    (Canon.Complexity.NP : Set (Set (List Bool))) = classNP (id : List Bool → List Bool)
      List.length := by
  refine Set.ext fun L : Set (List Bool) => Iff.trans ?_ mem_classNP_iff.symm
  refine ⟨fun h => ⟨⟨Polynomial.X, by simp⟩, ⟨Polynomial.X, by simp⟩, L, h, fun _ => Iff.rfl⟩, ?_⟩
  rintro ⟨-, -, L', hL', h⟩
  rwa [show L = L' from Set.ext h]

end Published2.Links.NP
