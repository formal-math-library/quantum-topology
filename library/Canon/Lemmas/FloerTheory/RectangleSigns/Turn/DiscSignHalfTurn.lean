/-
The sign of an orbit of half turned discs in the reversed framed tori.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DiscHalfTurn

/-!
# The signs of half turned orbits

Two systems that agree up to one sign on borders of index one count rigid orbits up to that sign.
So an orbit half turned has, in the orientation by the reversed framed tori, its sign times one
sign for its two ends, whatever its class.

## Main results

* `FloerTheory.RectangleSigns.diskSign_eq_mul_of_index_one`: two systems.
* `FloerTheory.RectangleSigns.exists_diskSign_halfTurn`, `diskSign_halfTurn_eq`: half turned orbits.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {P P' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- Two systems that differ by one sign on borders of index one. -/
theorem diskSign_eq_mul_of_index_one (o o' : CoherentOrientation P Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (x : X) y}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {c : ℤ} (hc : c = 1 ∨ c = -1)
    (h : ∀ (r : StripRep d X) (b : StripBorder d), r.IsOver φ → b.m = 0 → b.n = 1 →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      o'.sign φ J r b = c * o.sign φ J r b) :
    o'.diskSign J φ O = c * o.diskSign J φ O := by
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> simp
  have hto : ∀ ε, o.HasDiskSign J φ O ε ↔ o'.HasDiskSign J φ O (c * ε) := fun ε =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun u => and_congr_right fun _ =>
      exists_congr fun r => exists_congr fun b => by
        constructor <;> rintro ⟨hr, hm, hl, hm0, hn1, hb, hv, he⟩ <;>
          refine ⟨hr, hm, hl, hm0, hn1, hb, hv, ?_⟩
        · rw [h r b hr.1 hm0 hn1 hb, he]
        · rw [h r b hr.1 hm0 hn1 hb] at he
          linear_combination c * he + (ε - o.sign φ J r b) * hcc
  by_cases hO : ∃ ε, o.HasDiskSign J φ O ε
  · obtain ⟨ε, hε⟩ := hO
    rw [diskSign_eq o hε, diskSign_eq o' ((hto ε).1 hε)]
  · simp only [not_exists] at hO
    have h0 : ∀ ε, ¬ o'.HasDiskSign J φ O ε := fun ε hε => hO (c * ε)
      ((hto (c * ε)).2 (by rwa [← mul_assoc, hcc, one_mul]))
    simp [CoherentOrientation.diskSign, hO, h0]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] [NeZero d]
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  {F : FramedTori (d := d) Tα Tβ}

omit [NeZero d] in
/-- The sign of a half turned orbit from the orientation of half turned discs of index one. -/
theorem diskSign_halfTurn_of_turn (hsys : IsSignSystem sgn) (hins : IsNormalised sgn)
    (hF : F.ExtendsLocally) (hR : (reversedTori F).ExtendsLocally)
    (hP : ∀ J ∈ P, IsTamedPath Tα Tβ J) (hP' : ∀ J ∈ P', IsTamedPath Tβ Tα J)
    (h' : MapsTo revPath P' P) {x y : ↥(Tα ∩ Tβ)} {c₀ : ℤ} (hc₀ : c₀ = 1 ∨ c₀ = -1)
    (hrev : ∀ (φ : WhitneyClass Tα Tβ (x : X) y) (r : StripRep d X)
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (b : StripBorder d),
      IsTamedPath Tα Tβ J → IsTamedPath Tβ Tα (revPath J) → r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      (b.n : ℤ) - b.m = 1 →
      orientationSign sgn (reversedTori F) y x (revPath J) (turnRep r) (turnBorder b) =
        c₀ * orientationSign sgn F x y J r b)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ P) (hJ' : revPath J ∈ P')
    (φ : WhitneyClass Tα Tβ (x : X) y) (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (orientationOfSigns hsys hins hR hP').diskSign (x := swapPoint Tα Tβ y)
        (y := swapPoint Tα Tβ x) (revPath J) (Duality.classEquiv φ) (Duality.halfTurn '' O) =
      -c₀ * (orientationOfSigns hsys hins hF hP).diskSign J φ O := by
  set t := turnSign (levelSum F (x : X)) (levelSum F (y : X))
  obtain ⟨c, hc, hcdef⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ c = t * c₀ := ⟨_, Int.isUnit_iff.1
    ((Int.isUnit_iff.2 (turnSign_eq_one_or _ _)).mul (Int.isUnit_iff.2 hc₀)), rfl⟩
  rw [diskSign_eq_mul_of_index_one (turnedOrientation (orientationOfSigns hsys hins hF hP) hF hP h')
      (orientationOfSigns hsys hins hR hP') hc (fun r b hr hm hn hb => ?_),
    diskSign_turnedOrientation (orientationOfSigns hsys hins hF hP) hF hP h' hJ hJ', hcdef]
  · rcases turnSign_eq_one_or (levelSum F (x : X)) (levelSum F (y : X)) with e | e <;>
      simp only [t, e] <;> ring
  · have hr' : (turnRep r).IsOver φ := (congrArg (fun ψ => (turnRep r).IsOver ψ)
      (classEquiv_classEquiv φ)).mp (isOver_turnRep hr)
    have hb' : (turnBorder b).IsFraming ((turnRep r).operator J) (stripSections d)
        (stripTargets d) (stripForms d) := by
      have := (FarFloer.Signs.turnChange d).isFraming
        (intertwines_turnRep r (revPath J) fun ξ hξ =>
          ((hP' _ hJ').realises two_lt_four four_ne_top hR hr).mapsTo ⟨ξ, hξ⟩) hb
      rwa [revPath_revPath] at this
    have key := hrev φ (turnRep r) J (turnBorder b) (hP J hJ) (hP' _ hJ') hr' hb'
      (by show (b.n : ℤ) - b.m = 1; rw [hm, hn]; simp)
    rw [turnRep_turnRep, turnBorder_turnBorder] at key
    show orientationSign sgn (reversedTori F) y x (revPath J) r b =
      c * (t * orientationSign sgn F x y (revPath (revPath J)) (turnRep r) (turnBorder b))
    rw [revPath_revPath, key, hcdef]
    rcases turnSign_eq_one_or (levelSum F (x : X)) (levelSum F (y : X)) with e | e <;>
      simp only [t, e] <;> ring

/-- **The sign of a half turned orbit.** -/
theorem exists_diskSign_halfTurn (hsys : IsSignSystem sgn) (hins : IsNormalised sgn)
    (hF : F.ExtendsLocally) (hR : (reversedTori F).ExtendsLocally)
    (hP : ∀ J ∈ P, IsTamedPath Tα Tβ J) (hP' : ∀ J ∈ P', IsTamedPath Tβ Tα J)
    (h' : MapsTo revPath P' P) (x y : ↥(Tα ∩ Tβ)) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ J ∈ P, revPath J ∈ P' →
      ∀ (φ : WhitneyClass Tα Tβ (x : X) y) (O : Set C(Metric.closedBall (0 : ℂ) 1, X)),
        (orientationOfSigns hsys hins hR hP').diskSign (x := swapPoint Tα Tβ y)
            (y := swapPoint Tα Tβ x) (revPath J) (Duality.classEquiv φ) (Duality.halfTurn '' O) =
          c * (orientationOfSigns hsys hins hF hP).diskSign J φ O := by
  obtain ⟨c₀, hc₀, hrev⟩ := exists_orientationSign_turn hsys hF x.2 y.2 1
  exact ⟨-c₀, by rcases hc₀ with rfl | rfl <;> simp, fun J hJ hJ' φ O =>
    diskSign_halfTurn_of_turn hsys hins hF hR hP hP' h' hc₀ hrev hJ hJ' φ O⟩

/-- **The sign of a half turned orbit from the sign of the half turn** between its ends. -/
theorem diskSign_halfTurn_eq (hsys : IsSignSystem sgn) (hins : IsNormalised sgn)
    (hF : F.ExtendsLocally) (hR : (reversedTori F).ExtendsLocally)
    (hP : ∀ J ∈ P, IsTamedPath Tα Tβ J) (hP' : ∀ J ∈ P', IsTamedPath Tβ Tα J)
    (h' : MapsTo revPath P' P) {x y : ↥(Tα ∩ Tβ)} {k : ℤ}
    (hk : levelSum F (y : X) - levelSum F (x : X) + 2 * k = 1) {c₀ : ℤ}
    (hc₀ : c₀ = 1 ∨ c₀ = -1)
    (hflip : ∀ S g, IsPotential (F.angle x) (shiftEnd k (F.angle y)) S → IsModelFraming g S →
      sgn (-shiftEnd k (F.angle y)) (-F.angle x) (flipField S)
          (g.transport (flipOut d) (flipBack d)) =
        c₀ * sgn (F.angle x) (shiftEnd k (F.angle y)) S g)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ P) (hJ' : revPath J ∈ P')
    (φ : WhitneyClass Tα Tβ (x : X) y) (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (orientationOfSigns hsys hins hR hP').diskSign (x := swapPoint Tα Tβ y)
        (y := swapPoint Tα Tβ x) (revPath J) (Duality.classEquiv φ) (Duality.halfTurn '' O) =
      -c₀ * (orientationOfSigns hsys hins hF hP).diskSign J φ O :=
  diskSign_halfTurn_of_turn hsys hins hF hR hP hP' h' hc₀
    (fun _ _ _ _ h₁ h₂ hr hb hμ => orientationSign_turn_eq hsys hF hk hflip h₁ h₂ hr hb hμ)
    hJ hJ' φ O

end FloerTheory.RectangleSigns

end
