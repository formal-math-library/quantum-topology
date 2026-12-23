/-
The places and the number of the projectors in a cut cable do not matter.
-/
import Canon.Lemmas.FurtherNotions.CutCable.DroppedMarks
import Canon.Lemmas.FurtherNotions.CutCable.KeptMarks

/-!
# Any marked points

Two collections of marked points of a cut cable are parts of a third one that has points on all
bands, and there the projectors outside either of them absorb.  So all collections of marked points,
with at least one on each component, give the same complex up to homotopy equivalence.

## Main results

* `FurtherNotions.CutCable.nonempty_homotopyEquiv_markedComplex`: the complexes are equivalent.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram CategoryTheory Diagram Diagram.PD

variable {P : PD} {o : P.Orientation} {k : ℕ} {e : P.Component ≃ Fin k} {n : Fin k → ℕ}
  {R : Type} [CommRing R]

/-- **The marked points do not matter**: neither their places nor their number. -/
theorem nonempty_homotopyEquiv_markedComplex (hn : ∀ i, 0 < n i) {r r' : ℕ} {l : Fin r → ℕ}
    {l' : Fin r' → ℕ} {C : ∀ w, BddTangleComplex R w} (hC : ∀ w, (C w).IsProjectorLike)
    (ov : P.Crossing → Bool)
    (Ω : MarkedPoints o (colourMult e n) l) (Ω' : MarkedPoints o (colourMult e n) l') :
    Nonempty (HomotopyEquiv (markedComplex Ω ov fun j => C (l j))
      (markedComplex Ω' ov fun j => C (l' j))) := by
  classical
  let b := (Finite.equivFin (Band o (colourMult e n))).symm
  let Ω₀ : MarkedPoints o (colourMult e n) (fun j => colourMult e n (bandComponent (b j))) :=
    ⟨b, fun _ => rfl, fun i => by
      obtain ⟨j, hj⟩ := Ω.2.2 i
      exact ⟨b.symm (Ω.1 j), by rw [Equiv.apply_symm_apply, hj]⟩⟩
  have key : ∀ {r : ℕ} {l : Fin r → ℕ} (Ω : MarkedPoints o (colourMult e n) l),
      Nonempty (HomotopyEquiv (markedComplex Ω ov fun j => C (l j))
        (markedComplex Ω₀ ov fun j => C (colourMult e n (bandComponent (b j))))) := by
    intro r l Ω
    let Ω₁ : MarkedPoints o (colourMult e n)
        (fun j => colourMult e n (bandComponent (Fin.append b Ω.1 j))) :=
      ⟨Fin.append b Ω.1, fun _ => rfl, fun i => by
        obtain ⟨j, hj⟩ := Ω.2.2 i
        exact ⟨Fin.natAdd _ j, by rw [Fin.append_right, hj]⟩⟩
    have hfull : ∀ t, ∃ j, Ω₁.1 j = t := fun t =>
      ⟨Fin.castAdd _ (b.symm t), (Fin.append_left _ _ _).trans (b.apply_symm_apply t)⟩
    have h₁ : Ω₁.1 ∘ Fin.natAdd _ = Ω.1 := funext (Fin.append_right _ _)
    have h₂ : Ω₁.1 ∘ Fin.castAdd _ = Ω₀.1 := funext (Fin.append_left _ _)
    obtain ⟨E₁⟩ := nonempty_iso_markedComplex Ω (Fin.strictMono_natAdd _) h₁ hn ov C
      (S := Finset.univ.image (Fin.natAdd _)) (by simp)
    obtain ⟨E₂⟩ := nonempty_iso_markedComplex Ω₀ (Fin.strictMono_castAdd _) h₂ hn ov C
      (S := Finset.univ.image (Fin.castAdd _)) (by simp)
    obtain ⟨F₁⟩ := nonempty_homotopyEquiv_markedComplex_univ hn Ω₁ hC ov hfull
      (S₀ := Finset.univ.image (Fin.natAdd _)) fun i => by
        obtain ⟨j, hj⟩ := Ω.2.2 i
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j),
          (congrArg bandComponent (congrFun h₁ j)).trans hj⟩
    obtain ⟨F₂⟩ := nonempty_homotopyEquiv_markedComplex_univ hn Ω₁ hC ov hfull
      (S₀ := Finset.univ.image (Fin.castAdd _)) fun i => by
        obtain ⟨j, hj⟩ := Ω₀.2.2 i
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j),
          (congrArg bandComponent (congrFun h₂ j)).trans hj⟩
    exact ⟨(HomotopyEquiv.ofIso E₁.symm).trans (F₁.symm.trans (F₂.trans (HomotopyEquiv.ofIso E₂)))⟩
  obtain ⟨E⟩ := key Ω
  obtain ⟨E'⟩ := key Ω'
  exact ⟨E.trans E'.symm⟩

end FurtherNotions.CutCable
