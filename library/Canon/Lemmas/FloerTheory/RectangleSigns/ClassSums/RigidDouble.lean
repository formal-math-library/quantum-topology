/-
The signs of an isolated rectangle and of its double turn.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.RigidTurn
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleAgreement
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.RegularDouble

/-!
# An isolated rectangle and its double turn

Two turns keep the height, so the linearisations at readings at that height correspond with the
rate one.  Where they carry one orientation to the other with a sign, the signs of an isolated
rectangle and of its double turn differ by that sign.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleOrientation.rigidRectangleSign_doubleTurn`: the signs.
* `FloerTheory.RectangleSigns.rigidRectangleSign_doubleTurn_eq`: at every rectangle of a family.
-/

open Set Metric HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v x' y' z' v' : SymmetricProductSpace S d}
  {M M' : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {o o' : RectangleSignFunction S d}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {H : ℝ} {hh : 1 / 5 ≤ H}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {ξ ξ' : RectangleW d hh}

/-- **The signs of an isolated rectangle and of its double turn.** -/
theorem IsRectangleOrientation.rigidRectangleSign_doubleTurn
    (ho : IsRectangleOrientation a b c e J M o)
    (ho' : IsRectangleOrientation c e a b (turnedFamily (turnedFamily J)) M' o')
    (hS : IsRectangleSpace a b c e J x y z v M)
    (hS' : IsRectangleSpace c e a b (turnedFamily (turnedFamily J)) x' y' z' v' M')
    (hq : q ∈ M) (hq' : turnPair (turnPair q) ∈ M')
    (hr : IsRectangleReading a b c e J q hh Φ Ψ 0 ξ)
    (hr' : IsRectangleReading c e a b (turnedFamily (turnedFamily J)) (turnPair (turnPair q)) hh
      Φ' Ψ' 0 ξ')
    (hD : Function.Bijective (heightLinearization J hh Φ 0 ξ))
    (hF : (sliceLinearization (turnedFamily (turnedFamily J)) hh Φ' 0 ξ').IsFredholm) {σ : ℤ}
    (hturn : IsDoubleTurnSign a b c e J M M' o o' σ) :
    rigidRectangleSign c e a b (turnedFamily (turnedFamily J)) o' (turnPair (turnPair q)) =
      σ * rigidRectangleSign a b c e J o q := by
  obtain ⟨P, Q, Δ, hcor, hP, hQ⟩ := exists_correspondence_doubleTurn hS hS' hr hr' hF
  have hPQ : ∀ η, Q (sliceLinearization J hh Φ 0 ξ η) =
      sliceLinearization (turnedFamily (turnedFamily J)) hh Φ' 0 ξ' (P η) := fun η => by
    simpa [sliceLinearization] using hcor 0 η
  have h := ho.rigidRectangleSign_correspondence ho' hq hq' hr hr' hD one_ne_zero P Q (Δ := Δ)
    (fun t η => by rw [one_mul]; exact hcor t η) (hturn H hh q hq hq' Φ Φ' Ψ Ψ' ξ ξ'
      hr hr' P Q hPQ hP hQ)
  simpa using h

section Family

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o₀ : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o₀) (hio : i ≠ o₀)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {ς : Fin 4 → ℝ → ℝ} {J₀ : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J₀)
include hij hjl hlo hio hP hJ

/-- **The signs of a rectangle and of its double turn in a family.**  Both signs are zero unless
the rectangle is isolated, and then they differ by the sign of two turns. -/
theorem rigidRectangleSign_doubleTurn_eq
    {x y z v x' y' z' v' : SymmetricProductSpace D.Surface D.d}
    {M M' : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
    {o o' : RectangleSignFunction D.Surface D.d}
    (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o₀) J₀ x y z v M)
    (hS' : IsRectangleSpace (D.curve l) (D.curve o₀) (D.curve i) (D.curve j)
      (turnedFamily (turnedFamily J₀)) x' y' z' v' M')
    (ho : IsRectangleOrientation (D.curve i) (D.curve j) (D.curve l) (D.curve o₀) J₀ M o)
    (ho' : IsRectangleOrientation (D.curve l) (D.curve o₀) (D.curve i) (D.curve j)
      (turnedFamily (turnedFamily J₀)) M' o')
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hq : q ∈ M)
    (hq' : turnPair (turnPair q) ∈ M') (hH : 1 / 5 ≤ q.1) {σ : ℤ}
    (hturn : IsDoubleTurnSign (D.curve i) (D.curve j) (D.curve l) (D.curve o₀) J₀ M M' o o' σ) :
    rigidRectangleSign (D.curve l) (D.curve o₀) (D.curve i) (D.curve j)
        (turnedFamily (turnedFamily J₀)) o' (turnPair (turnPair q)) =
      σ * rigidRectangleSign (D.curve i) (D.curve j) (D.curve l) (D.curve o₀) J₀ o q := by
  have hiff := exists_bijective_doubleTurn_iff Δ hij hjl hlo hio hP hJ hS hS' hq hq' hH rfl
  by_cases hex : ∃ Φ Ψ ξ,
      IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o₀) J₀ q hH Φ Ψ 0 ξ ∧
        Function.Bijective (heightLinearization J₀ hH Φ 0 ξ)
  · obtain ⟨Φ', Ψ', ξ', hr', hD'⟩ := hiff.1 hex
    obtain ⟨Φ, Ψ, ξ, hr, hD⟩ := hex
    exact ho.rigidRectangleSign_doubleTurn ho' hS hS' hq hq' hr hr' hD
      (isFredholm_comp_inr_of_bijective hD') hturn
  have h : ¬∃ ε, HasRigidRectangleSign (D.curve i) (D.curve j) (D.curve l) (D.curve o₀) J₀ o q ε :=
    fun ⟨_, _, _, _, _, _, _, hr, hf, _⟩ => hex (exists_bijective_ownHeight hS hr
      ((isFraming_heightBorder_iff _).1 hf) hH rfl)
  have h' : ¬∃ ε, HasRigidRectangleSign (D.curve l) (D.curve o₀) (D.curve i) (D.curve j)
      (turnedFamily (turnedFamily J₀)) o' (turnPair (turnPair q)) ε :=
    fun ⟨_, _, _, _, _, _, _, hr, hf, _⟩ => hex (hiff.2 (exists_bijective_ownHeight hS' hr
      ((isFraming_heightBorder_iff _).1 hf) hH (fst_turnPair_twice (hS.smooth q hq).1)))
  rw [rigidRectangleSign, rigidRectangleSign, dif_neg h, dif_neg h', mul_zero]

end Family

end FloerTheory.RectangleSigns

end
