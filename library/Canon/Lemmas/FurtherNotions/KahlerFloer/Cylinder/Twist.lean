/-
Systems of orientations twisted by the parity of the turns.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.FloerAnalysis.Orientation.Twist
import Canon.Lemmas.FurtherNotions.KahlerFloer.Cylinder.Turns

/-!
# Twists by the parity of turns

The number of turns of a class of discs about the zero of a function adds up under gluing, and sums
with spheres do not change it.  So its parity is a sign by which systems of orientations can be
multiplied.

## Main results

* `FurtherNotions.KahlerFloer.exists_hasSignRatio_turns`: the second system.
-/

open Metric Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KahlerFloer

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}

/-- A sum with spheres does not change the boundary of the disc. -/
theorem eq_on_circle_of_isSphereSum {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X}
    {n : ℕ} {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
    {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (h : r.IsSphereSum J r' M p v)
    {u u' : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u)
    (hu' : IsWhitneyDisk Tα Tβ x y u') (hr : ∀ q ∈ strip, r.map q = stripForm u q)
    (hr' : ∀ q ∈ strip, r'.map q = stripForm u' q) {w : closedBall (0 : ℂ) 1}
    (hw : ‖(w : ℂ)‖ = 1) : u' w = u w := by
  by_cases hI : (w : ℂ) = Complex.I
  · rw [hu.2.1 w hI, hu'.2.1 w hI]
  by_cases hI' : (w : ℂ) = -Complex.I
  · rw [hu.1 w hI', hu'.1 w hI']
  obtain ⟨S, c, ρ, hS, -, hout⟩ := h.exists_sphere
  have hmap : stripMap (stripInv (w : ℂ)) = w := StripDisc.stripMap_stripInv hI hI'
  set q : ℝ × ℝ := ((stripInv (w : ℂ)).re, (stripInv (w : ℂ)).im) with hq
  have hqs : q ∈ strip := ⟨StripDisc.re_stripInv_mem w.2, mem_univ _⟩
  have hedge : q.1 ∉ Ioo (0 : ℝ) 1 := fun h => by
    have h' := norm_stripMap_lt h.1 h.2
    rw [hmap, hw] at h'
    exact lt_irrefl _ h'
  have hval : ∀ e : C(closedBall (0 : ℂ) 1, X), stripForm e q = e w := fun e => by
    rw [stripForm, hq, Complex.re_add_im, hmap, diskExtension, dif_pos w.2]
  rw [← hval u, ← hval u', ← hr q hqs, ← hr' q hqs]
  exact (hout q hqs (not_lt.1 fun h => hedge (hS.2.1 q h.le).1)).1

/-- **Two systems whose ratio is the parity of the turns.** -/
theorem exists_hasSignRatio_turns [T2Space X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (o : CoherentOrientation 𝒥 Tα Tβ) {f : C(X, ℂ)} (hf : ∀ x, f x ≠ 0) :
    ∃ o' : CoherentOrientation 𝒥 Tα Tβ, ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
      (n : ℤ), HasTurns f φ n → HasSignRatio o o' φ ((-1) ^ n) := by
  choose m hm using fun (x y : X) (φ : WhitneyClass Tα Tβ x y) => exists_hasTurns hf φ
  refine ⟨twist o (fun x y φ => (-1) ^ m x y φ)
    (fun x y z φ φ' ψ r r' R T hr hr' hs hs' _ hT hψ => ?_)
    fun x y φ φ' J r r' n M p v hr hr' h => ?_, fun x y φ n hn J r hJ hr b hb => ?_⟩
  · rw [← zpow_add]
    refine congrArg _ ((hm _ _ ψ).unique hf ?_)
    rw [eq_juxtapose_of_isOver_glue x.2 y.2 z.2 hr hr' hs hs' hT hψ]
    exact (hm _ _ φ).juxtapose (hm _ _ φ')
  · obtain ⟨⟨u, hu, rfl, hru⟩, -⟩ := hr
    obtain ⟨⟨u', hu', rfl, hru'⟩, -⟩ := hr'
    simp only [diskExtension_stripPoint_eq] at hru hru'
    exact congrArg _ ((hm _ _ _).unique hf ((hm _ _ _).of_eq_on_circle hf hu' fun p hp =>
      eq_on_circle_of_isSphereSum h hu hu' hru hru' hp))
  · rw [hn.unique hf (hm _ _ φ)]
    rfl

end FurtherNotions.KahlerFloer
