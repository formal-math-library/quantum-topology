/-
Moving parallels of a model tube as shells.
-/
import Canon.Lemmas.Lasagna.CableBraid.Model.Cable
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidDiagram
import Canon.Lemmas.Lasagna.CableBraid.Slide.Homotopy

/-!
# Braids of a model tube as shells of moving parallels

Strands of a cable of a model tube that move in the disc are parallels with offsets constant along
each component, moving in time.  So the diagram of their braid is the shell of every cobordism
swept by the mirror images of these parallels.  Conversely, small offsets are those of one point
of the disc, given by tangents.

## Main definitions

* `Lasagna.CableBraid.Winding.tubeCoord`: the point of the disc with an offset.

## Main results

* `Lasagna.CableBraid.Winding.IsModelTube.isShellOf_of_isBraidDiagram`: the shell.
* `Lasagna.CableBraid.Winding.tubeOffset_tubeCoord`.
-/

open scoped Manifold ContDiff
open Metric Set Braid.ClosedBraid

noncomputable section

namespace Lasagna.CableBraid

variable {m n : ℕ} {W : Winding m}

/-- A parallel with the offset of a point of the disc runs in the model tube beside that point. -/
theorem Parallels.curve_eq_tubePoint (P : Parallels W n) {a : Fin n} {i : Fin m} {ε θ : ℝ}
    {z : ℂ} (hi : P.comp a = i)
    (ho : P.offset a (P.sign a * θ) = Winding.tubeOffset ε z) :
    P.winding.curve a θ = W.tubePoint ε i (P.sign a * θ, z) := by
  subst hi
  show cyl _ _ = cyl _ _
  refine congrArg₂ cyl ?_ ?_
  · show (W.radius (P.comp a) (P.sign a * θ) + (P.offset a (P.sign a * θ)).re,
      W.height (P.comp a) (P.sign a * θ) + (P.offset a (P.sign a * θ)).im) = _
    rw [ho]
  · show ((P.dir a * W.turns (P.comp a) : ℤ) : ℝ) * θ = _
    simp only [Parallels.sign]
    push_cast
    ring

namespace Winding

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {ε : ℝ}

/-- The point of the disc with an offset at width `ε`. -/
def tubeCoord (ε : ℝ) (w : ℂ) : ℂ := ⟨Real.tan (w.re / ε), ε * Real.tan (w.im / ε)⟩

theorem tubeOffset_tubeCoord {w : ℂ} (hε : 0 < ε) (hr : |w.re| < ε * (Real.pi / 2))
    (hi : |w.im| < ε * (Real.pi / 2)) : tubeOffset ε (tubeCoord ε w) = w := by
  have key : ∀ x : ℝ, |x| < ε * (Real.pi / 2) → ε * Real.arctan (Real.tan (x / ε)) = x := by
    intro x hx
    rw [abs_lt] at hx
    rw [Real.arctan_tan (by rw [lt_div_iff₀ hε]; nlinarith [hx.1])
      (by rw [div_lt_iff₀ hε]; nlinarith [hx.2]), mul_div_cancel₀ _ hε.ne']
  refine Complex.ext (key _ hr) ?_
  show ε * Real.arctan (ε * Real.tan (w.im / ε) / ε) = w.im
  rw [mul_div_cancel_left₀ _ hε.ne']
  exact key _ hi

/-- A real offset is that of a real point. -/
theorem tubeCoord_tubeOffset_ofReal (hε : 0 < ε) (x : ℝ) :
    tubeCoord ε (tubeOffset ε (x : ℂ)) = (x : ℂ) :=
  Complex.ext (by simp [tubeCoord, tubeOffset, hε.ne', Real.tan_arctan])
    (by simp [tubeCoord, tubeOffset])

/-- Coordinates of smoothly moving small offsets move smoothly. -/
theorem contDiff_tubeCoord_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    (hf : ContDiff ℝ ∞ f) (hε : 0 < ε) (h : ∀ x, |(f x).re| < ε * (Real.pi / 2) ∧
      |(f x).im| < ε * (Real.pi / 2)) :
    ContDiff ℝ ∞ fun x => tubeCoord ε (f x) := by
  have key : ∀ g : E → ℝ, ContDiff ℝ ∞ g → (∀ x, |g x| < ε * (Real.pi / 2)) →
      ContDiff ℝ ∞ fun x => Real.tan (g x / ε) := fun g hg hb => by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    have hb' := abs_lt.1 (hb x)
    refine ContDiffAt.comp (g := Real.tan) x
      (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne')
      (hg.div_const ε).contDiffAt
    · rw [lt_div_iff₀ hε]; nlinarith [hb'.1]
    · rw [div_lt_iff₀ hε]; nlinarith [hb'.2]
  have e : (fun x => tubeCoord ε (f x)) = fun x => ((Real.tan ((f x).re / ε) : ℝ) : ℂ) +
      ((ε * Real.tan ((f x).im / ε) : ℝ) : ℂ) * Complex.I :=
    funext fun x => Complex.ext
      (by simp [tubeCoord, -Complex.ofReal_tan, -Complex.ofReal_div, -Complex.ofReal_mul])
      (by simp [tubeCoord, -Complex.ofReal_tan, -Complex.ofReal_div, -Complex.ofReal_mul])
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (key _ (Complex.reCLM.contDiff.comp hf) fun x =>
    (h x).1)).add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (key _ (Complex.imCLM.contDiff.comp hf) fun x => (h x).2))).mul contDiff_const)

/-- **The diagram of moving strands of a model tube is the shell** of every cobordism swept by the
mirror images of the parallels with the offsets of the strands. -/
theorem IsModelTube.isShellOf_of_isBraidDiagram {T : Knot.Tube L} (hT : W.IsModelTube ε T)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} {γ : Strand k → ℝ → ℂ}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : IsBraidDiagram T γ E)
    (e : Fin n ≃ Strand k) (P : ℝ → Parallels W n)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, (P t).comp a = (e a).1 ∧
      (P t).sign a = (e a).direction ∧
      ∀ τ, (P t).offset a τ = tubeOffset ε (γ (e a) ((1 + t) / 2))) {n₀ n₁ : ℕ}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} (S : Knot.LinkCobordism L₀ L₁)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔
      ∃ a θ, Knot.mirrorMap ((P t).winding.curve a θ) = x) :
    E.IsShellOf S := by
  have hmm : ∀ x : EuclideanSpace ℝ (Fin 3), Knot.mirrorMap (Knot.mirrorMap x) = x := fun x => by
    ext i
    fin_cases i <;> simp [Knot.mirrorMap_apply]
  have hcurve : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a θ, (T (e a).1 ((e a).direction * θ,
      γ (e a) ((1 + t) / 2)) : EuclideanSpace ℝ (Fin 4)) =
        (Knot.stereoInv ((P t).winding.curve a θ) : EuclideanSpace ℝ (Fin 4)) := fun t ht a θ => by
    obtain ⟨hc, hs, ho⟩ := hP t ht a
    rw [(P t).curve_eq_tubePoint hc (ho _), hs, hT.2]
  refine ⟨hE.1, hE.2.1.trans (Set.ext fun v => ?_)⟩
  constructor
  · rintro ⟨b, s, ρ, hρ, rfl⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    have ht : 2 * ρ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    have hρ' : (1 + (2 * ρ - 1)) / 2 = ρ := by ring
    refine ⟨(Knot.mirrorMap ((P (2 * ρ - 1)).winding.curve a ((e a).direction * s)), 2 * ρ - 1),
      ⟨(hS _ ht _).2 ⟨a, _, rfl⟩, ht⟩, ?_⟩
    simp only [shellPoint]
    rw [hmm, ← hcurve _ ht, hρ']
    rcases (e a).direction_eq with h | h <;> simp [h]
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    obtain ⟨a, θ, rfl⟩ := (hS t ht x).1 hx
    refine ⟨e a, (e a).direction * θ, (1 + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simp only [shellPoint]
    rw [hmm, hcurve t ht]

end Winding

end Lasagna.CableBraid

end
