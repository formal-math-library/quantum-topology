/-
Lemmas only: systems of orientations changed by signs at pairs of points.
-/
import Canon.Lemmas.FloerTheory.SuturedShellSigns.PointTwist
import Canon.Lemmas.FloerTheory.TwistedInfinity.SignedMatrix
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.DiagramSystems

/-!
# Systems of orientations changed at pairs of points

For pairs of points `p i`, `q i` off the circles and signs `ε i` a coherent system of orientations
can be changed so that a disc with multiplicities `m i` and `n i` there gets the sign
`∏ ε i ^ (n i - m i)` times the old one.

## Main results

* `FloerTheory.PointTwist.diskSign_twist_eq`: the signs of the system twisted at one pair.
* `FloerTheory.TwistedInfinity.exists_twistedSystem`: the changed system.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FloerTheory.PointTwist

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} [PreconnectedSpace S] {c e : Fin d → Circle → S} [T2Space (SymmetricProductSpace S d)]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  (hc : CurveFamily.IsCurveFamily c) (he : CurveFamily.IsCurveFamily e)
  (hce : CurveFamily.Crosses c e) {p q : S} (hp : p ∈ offCurves (range ∘ c) (range ∘ e))
  (hq : q ∈ offCurves (range ∘ c) (range ∘ e))
  {o : CoherentOrientation 𝒥 (torus (range ∘ c)) (torus (range ∘ e))}
  {x y : ↥(torus (range ∘ c) ∩ torus (range ∘ e))}
  {φ : WhitneyClass (torus (range ∘ c)) (torus (range ∘ e)) (x : SymmetricProductSpace S d) y}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- The twisted system gives every disk the old weight times the parity of its class. -/
theorem diskSign_twist_eq :
    (twist hc he hce hp hq o).diskSign J φ O = parity p q φ * o.diskSign J φ O := by
  by_cases h : o.diskSign J φ O = 0
  · rw [h, mul_zero]
    have key (ε : ℤˣ) (h' : (twist hc he hce hp hq o).HasDiskSign J φ O ε) : False := by
      obtain ⟨hJ, hO, u, huO, r, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h'
      have h9 : o.HasDiskSign J φ O (parity p q φ * ε : ℤˣ) := by
        refine ⟨hJ, hO, u, huO, r, b, h1, h2, h3, h4, h5, h6, h7, ?_⟩
        have h8' : (parity p q φ : ℤ) * o.sign φ J r b = ε := h8
        rw [Units.val_mul, ← h8', ← mul_assoc, Int.units_coe_mul_self, one_mul]
      have h10 : o.HasDiskSign J φ O 1 ∨ o.HasDiskSign J φ O (-1) :=
        (Int.units_eq_one_or (parity p q φ * ε)).imp (fun e => by simpa [e] using h9)
          fun e => by simpa [e] using h9
      unfold CoherentOrientation.diskSign at h
      by_cases h1 : o.HasDiskSign J φ O 1
      · exact one_ne_zero ((if_pos h1).symm.trans h)
      · rw [if_neg h1, if_pos (h10.resolve_left h1)] at h
        exact neg_ne_zero.2 one_ne_zero h
    exact (if_neg (key 1)).trans (if_neg (key (-1)))
  · exact diskSign_twist hc he hce hp hq h

end FloerTheory.PointTwist

namespace FloerTheory.TwistedInfinity

variable {D : PointedDiagram}

/-- A system of orientations changed by signs at pairs of points. -/
theorem exists_twistedSystem (os : TamedSystem D) {s : ℕ} {p q : Fin s → D.Surface}
    (hp : ∀ i, p i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (ε : Fin s → ℤˣ) :
    ∃ os' : TamedSystem D,
      ∀ (J : D.target.Path D.d) (x y : D.Generator) (t : Disc D.lower D.upper J x y)
        (m n : Fin s → ℤ),
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (p i) t.1.1 (m i)) →
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (q i) t.1.1 (n i)) →
          os'.diskSign (x := x) (y := y) J t.1.1 t.2.1 =
            ((∏ i, ε i ^ (n i - m i) : ℤˣ) : ℤ) *
              os.diskSign (x := x) (y := y) J t.1.1 t.2.1 := by
  induction s with
  | zero => exact ⟨os, fun J x y t m n _ _ => by simp⟩
  | succ s ih =>
    obtain ⟨os', h⟩ := ih (fun i => hp i.succ) (fun i => hq i.succ) (fun i => ε i.succ)
    have h' (J : D.target.Path D.d) (x y : D.Generator) (t : Disc D.lower D.upper J x y)
        (m n : Fin (s + 1) → ℤ)
        (hm : ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (p i) t.1.1 (m i))
        (hn : ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (q i) t.1.1 (n i)) :=
      h J x y t _ _ (fun i => hm i.succ) fun i => hn i.succ
    obtain hε | hε := Int.units_eq_one_or (ε 0)
    · refine ⟨os', fun J x y t m n hm hn => ?_⟩
      rw [h' J x y t m n hm hn, Fin.prod_univ_succ, hε, one_zpow, one_mul]
    · refine ⟨PointTwist.twist D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (hp 0) (hq 0)
        os', fun J x y t m n hm hn => ?_⟩
      obtain ⟨f, hf⟩ := exists_isDomain t.1.1
      refine (PointTwist.diskSign_twist_eq _ _ _ _ _).trans ?_
      rw [h' J x y t m n hm hn, Fin.prod_univ_succ, hε, PointTwist.parity_eq (hp 0) (hq 0) hf,
        ← (hf _ (hp 0) _).1 (hm 0), ← (hf _ (hq 0) _).1 (hn 0), Units.val_mul, mul_assoc,
        ← neg_sub (n 0), zpow_neg, Int.units_inv_eq_self]

end FloerTheory.TwistedInfinity

end
