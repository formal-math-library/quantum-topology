import Canon.Bridge.Proofs.Complexity.Verifier
import Canon.Complexity.ClassCoNP
import Canon.Complexity.ClassNP
import Canon.Complexity.ClassP
import Canon.Lemmas.Complexity.PolyFun.Forward
import Canon.Lemmas.Links3.Complexity.Judge
import Canon.Other.Proofs.Complexity.Basic

/-!
# The classes P, NP and coNP of languages of bit strings

Some proofs use classes of languages of bit strings, in which a verifier reads the instance and the
certificate as one coded pair of strings and the length of the certificate is bounded.  The official
classes put the certificate behind the instance, marked by other letters, and bound the time, not
the length.  For languages of bit strings, measured by their lengths, the classes are the same.

## Main results

* `Published3.Links.Complexity.P_eq_classP`
* `Published3.Links.Complexity.NP_eq_classNP`
* `Published3.Links.Complexity.coNP_eq_classCoNP`
-/

open Turing Complexity

namespace Published3.Links.Complexity

/-- A language of bit strings lies in the class P of the proofs exactly when a machine tells in
polynomial time whether a string belongs to it. -/
theorem mem_P_iff {L : Language Bool} {q : List Bool → Prop} [DecidablePred q]
    (hq : ∀ w, w ∈ L ↔ q w) :
    L ∈ Canon.Complexity.P ↔ PolyFun fun w => [decide (q w)] := by
  rw [polyFun_iff]
  constructor
  · rintro ⟨f, ⟨M, p, h⟩, hf⟩
    refine ⟨M, p, fun w => ⟨?_⟩⟩
    have e : f w = decide (q w) := by rw [Bool.eq_iff_iff, ← hf, hq, decide_eq_true_iff]
    exact e ▸ h w
  · rintro ⟨M, p, h⟩
    exact ⟨fun w => decide (q w), ⟨M, p, fun w => (h w).some⟩, fun w => by
      rw [hq, decide_eq_true_iff]⟩

/-- **The class P.**  The class P of the proofs is the official class P of languages of bit
strings. -/
theorem P_eq_classP : Canon.Complexity.P = classP Bool := by
  classical
  ext L
  rw [mem_P_iff (q := (· ∈ L)) fun _ => Iff.rfl, polyFun_iff]
  refine exists_congr fun M => exists_congr fun p => forall_congr' fun w => ?_
  by_cases hw : w ∈ L <;> simp [hw]

/-- The transducer that reads a coded pair of strings: in the state `none` it expects a mark, in the
state `some true` a bit of the first string, and in the state `some false` it is in the second
string. -/
def readPair : Option Bool → Bool → Option Bool × List (Bool ⊕ Bool)
  | none, b => (some b, [])
  | some true, b => (none, [Sum.inl b])
  | some false, b => (some false, [Sum.inr b])

/-- The word that the transducer writes behind a given point. -/
abbrev unpair (q : Option Bool) : List Bool → List (Bool ⊕ Bool) :=
  fwdRun readPair (fun _ => []) q

/-- In the second string the bits are marked as bits of the certificate. -/
theorem unpair_some_false (y : List Bool) : unpair (some false) y = y.map Sum.inr := by
  induction y with
  | nil => rfl
  | cons b y ih => simpa [unpair, readPair] using ih

/-- A coded pair is read as the instance followed by the certificate. -/
theorem unpair_pairCode (x y : List Bool) :
    unpair none (Canon.Complexity.pairCode x y) = withCertificate x y := by
  induction x with
  | nil => simpa [unpair, readPair, withCertificate, Canon.Complexity.pairCode] using
      unpair_some_false y
  | cons b x ih =>
    simp only [unpair, withCertificate, Canon.Complexity.pairCode] at ih ⊢
    simp [readPair, ih]

/-- Every string is read as some instance followed by some certificate. -/
theorem exists_unpair_eq (z : List Bool) : ∃ x y, unpair none z = withCertificate x y := by
  have key : ∀ z : List Bool, (∃ x y, unpair none z = withCertificate x y) ∧
      ∃ x y, unpair (some true) z = withCertificate x y := by
    intro z
    induction z with
    | nil => exact ⟨⟨[], [], rfl⟩, [], [], rfl⟩
    | cons b z ih =>
      obtain ⟨⟨x, y, h⟩, h'⟩ := ih
      refine ⟨?_, b :: x, y, by simp [readPair, h, withCertificate]⟩
      cases b
      · exact ⟨[], z, by simpa [readPair, withCertificate] using unpair_some_false z⟩
      · simpa [readPair] using h'
  exact (key z).1

/-- **The class NP.**  The class NP of the proofs is the official class NP of languages of bit
strings, measured by their lengths. -/
theorem NP_eq_classNP :
    Canon.Complexity.NP = classNP (fun w : List Bool => w) List.length := by
  classical
  ext L
  constructor
  · intro hL
    exact InNP.of_mem_NP (fun b => [b]) ⟨Polynomial.X, fun w => by simp⟩
      ⟨Polynomial.X, fun w => by simp⟩ hL id Canon.Complexity.ProgramComputable.id fun w => by
        rw [id_eq, List.flatMap_singleton']
        rfl
  · rintro ⟨-, -, V, p, hV⟩
    have hacc : PolyFun fun z => [decide (∃ t, OutputsWithin V (unpair none z) [true] t)] := by
      refine PolyFunOn.comp (Published3.Judge.polyFunOn_accepts V
        (D := {w | ∃ x y, w = withCertificate x y}) (p := p) ?_)
        (polyFun_fwdRun readPair (fun _ => []) none) fun z _ => exists_unpair_eq z
      rintro _ ⟨x, y, rfl⟩
      obtain ⟨n, hn, h⟩ := (hV x).1 y
      exact ⟨n, hn.trans (Polynomial.eval_mono_nat p (by simp [withCertificate])), h⟩
    refine ⟨1 + Polynomial.C (TM2.opsBound V.tm) * p,
      {z | ∃ t, OutputsWithin V (unpair none z) [true] t}, (mem_P_iff fun _ => Iff.rfl).2 hacc,
      fun x => ((hV x).2).trans ⟨?_, ?_⟩⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_, p.eval x.length, by rwa [unpair_pairCode]⟩
      have h := TM2.length_input_le V.tm hy.some
      simp only [withCertificate, List.length_map, List.length_append, List.length_cons,
        List.length_nil] at h
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C]
      omega
    · rintro ⟨y, -, t, ht⟩
      rw [unpair_pairCode] at ht
      obtain ⟨n, hn, c, hc, hrun⟩ := (hV x).1 y
      obtain ⟨m, -, hm⟩ := FinTM2.nonempty_outputsInTime_iff.1 ht
      obtain ⟨rfl, -⟩ := StateTransition.StepsTo.halt_unique hrun
        (TM2.step_eq_none_of_label _ _ hc) hm (FinTM2.step_haltList _ _)
      exact ⟨y, FinTM2.nonempty_outputsInTime_iff.2 ⟨n, hn, hm⟩⟩

/-- **The class coNP.**  The class coNP of the proofs is the official class coNP of languages of bit
strings, measured by their lengths. -/
theorem coNP_eq_classCoNP :
    Canon.Complexity.coNP = classCoNP (fun w : List Bool => w) List.length := by
  ext L
  exact Set.ext_iff.1 NP_eq_classNP Lᶜ

end Published3.Links.Complexity
