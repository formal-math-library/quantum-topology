/-
Coordinate systems act trivially on the lines of all windings if they do for one wound direction.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.CarriedLines
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.IntegralLines

/-!
# Trivial lines

With twisted coefficients a winding has one line on each torsion part. Its faces belong to the
windings with one direction less, and the systems of orientations given by coordinates go to such
systems. So for these systems the variables act trivially on the line if they do for windings in one
direction: each variable is on a face that leaves out another one.

## Main definition

* `FloerTheory.TwistedInfinity.HasCoordinateLines`: the variables act trivially on the lines of the
  coordinate systems.

## Main result

* `FloerTheory.TwistedInfinity.hasCoordinateLines`
-/

open Set HeegaardFloer Manifold3 FloerAnalysis FloerTheory.TorsionNonvanishing

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} (F : WindFrame X d k) (hd : 0 < d)

/-- The coordinate systems of the winding of the directions `e` have one line on each torsion part,
on which all variables are one. -/
def HasCoordinateLines {s : ℕ} (e : Fin s ↪ Fin k) : Prop :=
  HoldsForWindings F fun _ _ hw => ∀ Δ : AnalyticData (windDiagram hd (Finset.univ.map e) hw),
    Δ.HoldsForGenericPath (HasCoordinateLinesAt (windDiagram hd (Finset.univ.map e) hw)
      (windPoints F e) (laurentTurns s))

/-- **Coordinate systems of windings in several directions** act trivially if those of the windings
with one direction less do. -/
theorem hasCoordinateLines_succ {s : ℕ} (e : Fin (s + 2) ↪ Fin k)
    (hprev : ∀ i, HasCoordinateLines F hd (withoutDirection e i)) : HasCoordinateLines F hd e := by
  refine (exists_lines_of_faces F hd e (map_withoutDirection e) hprev).mono fun N h hw _ H Δ => ?_
  obtain ⟨G, hG, hGd, H⟩ := H Δ
  refine ⟨G, hG, hGd, fun J hJ os hos x hx _ => ?_⟩
  obtain ⟨h', hw', J', hJ', H⟩ := H J hJ
  obtain ⟨os', x', hx', hos', H⟩ := H os x hx
  have hfin i := (windDiagram hd (Finset.univ.map (withoutDirection e i)) (hw' i)).finite_generator
  have inst i := Fintype.ofFinite (part _ (x' i))
  choose χ hχ hχ' using fun i => hJ' i (os' i) (hos' i hos) (x' i) (hx' i)
  obtain ⟨χ', hface, h⟩ := H hχ'
  refine ⟨χ', fun l => ?_, h⟩
  have hunit (j : Fin (s + 2)) : Units.map (χ' : Laurent (s + 2) →* ℤ) (laurentUnit j) = 1 := by
    obtain ⟨i, hi⟩ := exists_ne j
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi.symm
    rw [← map_laurentUnit]
    refine Units.ext ((DFunLike.congr_fun (hface i) _).trans ?_)
    have h1 := hχ i (Fin.natAdd _ m)
    rwa [laurentTurns, Fin.append_right] at h1
  refine Fin.addCases (fun j => ?_) (fun j => ?_) l
  · rw [laurentTurns, Fin.append_left]
    have h1 := congrArg (fun v : ℤˣ => ((v⁻¹ : ℤˣ) : ℤ)) (hunit j)
    rw [← map_inv] at h1
    exact h1
  · rw [laurentTurns, Fin.append_right]
    exact congrArg Units.val (hunit j)

/-- **Coordinate systems act trivially** on the lines of all windings if they do for windings in one
direction. -/
theorem hasCoordinateLines (h₁ : ∀ e : Fin 1 ↪ Fin k, HasCoordinateLines F hd e) :
    ∀ {s : ℕ} (e : Fin s ↪ Fin k), HasCoordinateLines F hd e
  | 0, e => (hasIntegralLines F hd e).mono fun _ _ _ _ H Δ =>
    (H Δ).imp fun _ ⟨hG, hGd, H⟩ => ⟨hG, hGd, fun J hJ os _ x hx _ =>
      (H J hJ os x hx).imp fun _ h => ⟨fun i => i.elim0, h⟩⟩
  | 1, e => h₁ e
  | _ + 2, e => hasCoordinateLines_succ F hd e fun _ => hasCoordinateLines h₁ _

end FloerTheory.TwistedInfinity
