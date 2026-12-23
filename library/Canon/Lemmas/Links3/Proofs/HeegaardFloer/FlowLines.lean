import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.Correspondence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.EndWindows
import Canon.Published3.HeegaardFloer.FlowLines

/-!
# Rigid disks and broken flow lines

The proofs name the disks of index one of a doubly pointed Heegaard diagram, sorted by their
multiplicity at the basepoint, and chains of disks between the intersection points of two tori.
These are the official rigid disks and the official broken flow lines.

## Main results

* `Published3.Links.FlowLines.indexOneOrbits_eq`: the disks of index one.
* `Published3.Links.FlowLines.exists_isDiscChain_iff`: the chains of disks.
-/

open Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

namespace Published3.Links.FlowLines

/-- **The disks of index one** and multiplicity `n` from one generator to another are the official
rigid disks, for the first basepoint. -/
theorem indexOneOrbits_eq (P : DoublyPointed) (J : P.Path) (x y : P.D.Generator) (n : ℤ) :
    FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed.indexOneOrbits P J x y n =
      rigidDisks SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) (P.D.w P.m) J
        x.1 y.1 n :=
  rfl

section Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p} {Tα Tβ : Set X}

/-- A list of disks is a flow line when it has intersection points between which the disks run. -/
theorem isFlowLineChain_ofFn_iff {l : ℕ} {x y : X} (hx : x ∈ Tα ∩ Tβ)
    (v : Fin l → C(closedBall (0 : ℂ) 1, X)) :
    IsFlowLineChain I J Tα Tβ x y (List.ofFn v) ↔ ∃ p : Fin (l + 1) → ↑(Tα ∩ Tβ),
      (p 0).1 = x ∧ (p (Fin.last l)).1 = y ∧ ∀ i, (∃ φ, v i ∈ moduliSpace I J Tα Tβ
        (p i.castSucc).1 (p i.succ).1 φ) ∧ ∃ z z', v i z ≠ v i z' := by
  induction l generalizing x with
  | zero =>
    rw [List.ofFn_zero]
    refine ⟨fun h => ?_, fun ⟨p, h0, h1, _⟩ => ?_⟩
    · cases h
      exact ⟨fun _ => ⟨_, hx⟩, rfl, rfl, fun i => i.elim0⟩
    · obtain rfl : x = y := h0.symm.trans h1
      exact .nil hx
  | succ l ih =>
    rw [List.ofFn_succ]
    constructor
    · intro h
      cases h with
      | @cons _ z _ _ _ φ hu hne hl =>
        have hz : z ∈ Tα ∩ Tβ := by
          obtain ⟨-, ⟨-, h1, h2, h3⟩, -⟩ := hu
          have h := h1 ⟨Complex.I, by simp⟩ rfl
          exact h ▸ ⟨h2 _ (by simp) (by simp), h3 _ (by simp) (by simp)⟩
        obtain ⟨p, hp, h1, h2⟩ := (ih hz _).1 hl
        refine ⟨Fin.cons ⟨x, hx⟩ p, rfl, h1, Fin.cases ?_ h2⟩
        subst hp
        exact ⟨⟨φ, hu⟩, hne⟩
    · rintro ⟨p, rfl, h1, h2⟩
      obtain ⟨⟨φ, hφ⟩, hne⟩ := h2 0
      exact .cons φ hφ hne ((ih (p 1).2 _).2 ⟨fun i => p i.succ, rfl, h1, fun i => h2 i.succ⟩)

end Chain

/-- **The chains of disks** between generators, chosen without repetition from a family of disks,
are the official possibly broken flow lines. -/
theorem exists_isDiscChain_iff {N : ℕ} (D : MultiDiagram N) {a b : Fin N}
    (P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    (x₀ x₁ : D.Generator a b) {m l : ℕ}
    (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (ι : Fin l → Fin m) :
    (∃ x y p, FurtherProofs.RationalSurgery.FloerAnalysis.MultiDiagram.IsDiscChain D P x₀ x₁ x y w
      ι p) ↔ Function.Injective ι ∧ IsFlowLineChain 𝓘(ℝ, Fin D.d → ℂ) P
        (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) x₀.1 x₁.1
        (List.ofFn fun i => w (ι i)) := by
  rw [isFlowLineChain_ofFn_iff x₀.2]
  constructor
  · rintro ⟨x, y, p, h⟩
    refine ⟨h.injective, p, congrArg _ h.first, congrArg _ h.last, fun i => ?_⟩
    obtain ⟨hw, h1, z, hz⟩ := h.mem i
    exact ⟨⟨_, h1⟩, z, ⟨Complex.I, by simp⟩, by rwa [hw.2.1 ⟨Complex.I, _⟩ rfl]⟩
  · rintro ⟨hι, p, h0, h1, h2⟩
    refine ⟨Function.extend ι (fun i => (p i.castSucc).1) fun _ => x₀.1,
      Function.extend ι (fun i => (p i.succ).1) fun _ => x₀.1, p, hι, Subtype.ext h0, Subtype.ext h1,
      hι.extend_apply _ _, hι.extend_apply _ _, fun i => ?_⟩
    obtain ⟨⟨φ, hJ, hw, rfl, hh⟩, z, z', hz⟩ := h2 i
    refine ⟨hw, ⟨hJ, hw, rfl, hh⟩, ?_⟩
    by_contra! h
    exact hz ((h z).trans (h z').symm)

end Published3.Links.FlowLines
