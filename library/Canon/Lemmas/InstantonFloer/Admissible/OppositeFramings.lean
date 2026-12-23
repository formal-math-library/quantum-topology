/-
Framings of the other sign for one of the operators that a transport sign compares.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevFramings
import Canon.Lemmas.InstantonFloer.JoinedBorders

/-!
# Framings of the other sign

A framing that comes first in the second border of a transport sign can be replaced by one with the
opposite sign: it gets two further unknowns and equations, and one of these equations is reversed.

## Main results

* `InstantonFloer.Admissible.IsTransportSign.exists_neg`: a framing of the other sign.
-/

open scoped Topology
open Filter InstantonWeb
open SingularInstanton (Border TransportSign)
open FloerAnalysis.Orientation

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A}

/-- A stabilised border is carried along. -/
private theorem transport_stabilise {U T : Type*} [AddCommGroup T] {e : T → T} (he : e 0 = 0)
    (e' : U → U) (b : Border U T) (k : ℕ) :
    (stabilise b k).transport e e' = stabilise (b.transport e e') k := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  have h : (fun j => e (Fin.append ψ (0 : Fin k → T) j)) = Fin.append (fun j => e (ψ j)) 0 :=
    funext fun j => Fin.addCases (fun j => by simp) (fun j => by simp [he]) j
  exact congrArg (fun ψ => (⟨m + k, n + k, ψ, _, _⟩ : Border U T)) h

/-- An equation that is reversed before a transport is reversed after it. -/
private theorem exists_transport_negRow_append {U T : Type*} (b c : Border U T) (i : Fin b.n)
    (e : T → T) (e' : U → U) : ∃ k, ((b.negRow i).transport e e').append c =
      ((b.transport e e').append c).negRow k := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  exact Border.negRow_append ⟨m, n, fun j => e (ψ j), fun u => Q (e' u), N⟩ c i

/-- **A framing of the other sign**: if transport carries the framings `b` to the framings `c`,
moved and followed by `e`, with a sign, then it carries them to those of another framing in place of
`c` with the opposite sign. -/
theorem IsTransportSign.exists_neg {D : ℝ → ℝ → (ℝ → FramePair A) → ℝ → FramePair A}
    {E : (ℝ → FramePair A) → ℝ → FramePair A}
    {b e : ℝ → Border (ℝ → FramePair A) (ℝ → FramePair A)}
    {c : Border (ℝ → FramePair A) (ℝ → FramePair A)}
    {F F' : ℝ → (ℝ → FramePair A) → ℝ → FramePair A} {s : ℤ} (hF : ∀ T, F T 0 = 0)
    (hc : IsFraming P E c) (hs : s ≠ 0)
    (h : IsTransportSign P D b (fun T => (c.transport (F T) (F' T)).append (e T)) s) :
    ∃ c', IsFraming P E c' ∧
      IsTransportSign P D b (fun T => (c'.transport (F T) (F' T)).append (e T)) (-s) := by
  obtain ⟨-, hn⟩ := stabilise_level c 2
  let i : Fin (stabilise c 2).n := ⟨c.n, by omega⟩
  have h1 : IsFraming P E (stabilise c 2) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨m, n, ψ, Q, N⟩ := c
      exact ⟨Fin.addCases (fun j => (congrArg (· ∈ testSections P) (Fin.append_left ψ 0 j)).mpr
        (hc.1.1 j)) fun j => (congrArg (· ∈ testSections P) (Fin.append_right ψ 0 j)).mpr
          (zero_mem_testSections P), Fin.addCases (fun i => by
            simpa [stabilise, Border.append, Border.Q] using hc.1.2 i)
          fun i => by
            simpa [stabilise, Border.append, Border.Q] using
              (show (fun _ => (0 : ℝ)) ∈ testForms A from (testForms A).zero_mem)⟩
    · filter_upwards [h, hc.2] with ε h hc
      obtain ⟨T, h⟩ := h.exists
      obtain ⟨⟨U0, hU, -⟩, T0, hT⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
      rw [← hU, ← hT] at hc ⊢
      rw [classBorder_stabilise]
      exact isFraming_stabilise zero_mem_classForms hc 2
  have h2 : IsTransportSign P D b
      (fun T => ((stabilise c 2).transport (F T) (F' T)).append (e T)) s := by
    refine h.mono fun ε h => h.mono fun T h => ?_
    obtain ⟨⟨U0, hU, hl⟩, T0, hT⟩ := h.1 1 ⟨zero_le_one, le_rfl⟩
    rw [classBorder_append, ← hU, ← hT] at h ⊢
    rw [transport_stabilise (hF T), classBorder_stabilise]
    have hb := (h.isFraming hs).2
    have h3 := isFraming_stabilise_append zero_mem_classForms hb 2
    have h4 := relSign_stabilise_append hl zero_mem_classForms hb 2
    rw [(even_two_mul _).neg_one_pow, SingularInstanton.relSign_comm hl] at h4
    obtain ⟨hD, N, r, g, h00, h11, hm, hfr, hg, rfl⟩ := h
    refine ⟨hD, N, r, g, h00, h11, hm, hfr, hg, ?_⟩
    rw [← relSign_trans hl (hfr _ 1 ⟨h11 ▸ hm.monotone (Fin.le_last _),
      le_of_eq (by rw [Fin.succ_last, h11])⟩) hb h3, h4, mul_one]
  choose k hk using fun T => exists_transport_negRow_append (stabilise c 2) (e T) i (F T) (F' T)
  exact ⟨_, h1.negRow i,
    (congrArg (IsTransportSign P D b · (-s)) (funext hk)).mpr (h2.negRow_right k)⟩

end InstantonFloer.Admissible
