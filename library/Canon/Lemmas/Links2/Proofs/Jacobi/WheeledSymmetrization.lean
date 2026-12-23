/-
The wheeled symmetrization of coloured open diagrams and the official Wheeling map.
-/
import Canon.Jacobi.FullWheeling
import Canon.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.FullWheelingLink
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.Wheeling.WheeledColours

/-!
# The wheeled symmetrization and the Wheeling map

`Jacobi.wheeledSymmetrization k m` sends the open diagrams with `m` colours to the diagrams on `m`
strands.  The official Wheeling map `Jacobi.FullOpenSpace.wheeling` is about open diagrams with one
colour, admits components without legs and has its values on a circle.  On the diagrams whose legs
all have one colour the two agree, once the strand of this colour is closed and the diagrams with a
component beside the circle are removed.  For several colours the wheeled symmetrization is made of
the official operators `Jacobi.wheelingMap` at the single colours and the official map
`Jacobi.symmetrization`.

## Main definitions

* `Published2.Links.Jacobi.closeStrand`: closing one strand of the diagrams on it.

## Main statements

* `Published2.Links.Jacobi.dropVacuum_wheeling`: the two maps on the diagrams of one colour.
* `Published2.Links.Jacobi.wheeledSymmetrization_eq`: the official maps at several colours.
-/

noncomputable section

namespace Published2.Links.Jacobi

open _root_.Jacobi _root_.Jacobi.TangleSpace _root_.Jacobi.GaussianParts GradedCompletion

variable (k : Type*) [Field k] [CharZero k]

/-- Closing the line after the symmetrization onto it is the symmetrization onto the circle. -/
theorem lineClosure_lineSymmetrization (x : OpenSpace k) :
    lineClosure k (lineSymmetrization k x) =
      symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) x := by
  induction x using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof D =>
    rw [lineSymmetrization, symmetrizationAt, symmetrizationAt]
    erw [lift_of, lift_of]
    rw [map_smul, map_list_sum, List.map_map]
    exact congrArg (_ • ·) (congrArg List.sum (List.map_congr_left fun l _ => lineClosure_of k _))

/-- The map that closes the strand `c` to a circle, from the diagrams on `m` strands to the diagrams
on a circle.  A diagram with a leg on another strand goes to zero. -/
def closeStrand {m : ℕ} (c : Fin m) :
    TangleSpace k (fun _ : Fin m => SiteKind.interval) →ₗ[k] ClosedSpace k :=
  lineClosure k ∘ₗ restrictSites k (fun _ : Unit => SiteKind.interval) _
    (isPartialInv_const_unit c).injective fun _ => rfl

/-- On the diagrams whose legs all have the colour `c` the wheeled symmetrization agrees with the
official Wheeling map, for every number `m` of colours and every `c`.  For a series `x` of open
diagrams with a leg on every component, the term of degree `d` of the official Wheeling map of `x`,
without the diagrams that have a component beside the circle, is the wheeled symmetrization of the
term of degree `d` of `x` with its legs coloured by `c`, after the strand `c` has been closed. -/
theorem dropVacuum_wheeling {m : ℕ} (c : Fin m)
    (x : GradedCompletion (degreePart k fun _ : Unit => SiteKind.asterisk)) (d : ℕ) :
    SupportSpace.dropVacuum k (fun _ : Unit => true)
        ((FullOpenSpace.wheeling k (GradedCompletion.map (FullOpenSpace.ofOpenAlgHom k)
          (FullOpenSpace.ofOpenAlgHom_mem_degreePart k) x) :
            ℕ → SupportSpace k fun _ : Unit => true) d) =
      SupportSpace.ofTangle (closed := fun _ : Unit => true)
        (closeStrand k c (wheeledSymmetrization k m (atColour k c (component _ d x)))) := by
  rw [FullOpenSpace.dropVacuum_wheeling_map_ofOpenAlgHom, wheeledSymmetrization_atColour,
    closeStrand, LinearMap.comp_apply, placeAt_eq_embedSites, restrictSites_embedSites,
    lineClosure_lineSymmetrization, completedWheeling, LinearMap.comp_apply,
    completedSymmetrization, component_mapL, component_mapL]

/-- The wheeling maps at the colours of a list, as a product of operators. -/
theorem wheelingOver_eq_prod {S : Type} {κ : S → SiteKind} (hκ : ∀ s, κ s = SiteKind.asterisk)
    (l : List S) :
    wheelingOver k κ l (fun s _ => Or.inl (hκ s)) =
      (l.map fun s =>
        (wheelingMap k s (Or.inl (hκ s)) : Module.End k (TangleSpace k κ))).prod := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [wheelingOver_cons, ih, List.map_cons, List.prod_cons, Module.End.mul_eq_comp]

/-- On all open diagrams with `m` colours the wheeled symmetrization is the composite of the
official operators `Jacobi.wheelingMap` at the `m` colours, followed by the official symmetrization
map `Jacobi.symmetrization` at all the colours. -/
theorem wheeledSymmetrization_eq (m : ℕ) :
    wheeledSymmetrization k m =
      symmetrization k (List.finRange m) (colourKinds m) (fun _ => SiteKind.interval)
          (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_finRange t) ht) ∘ₗ
        ((List.finRange m).map fun s => (wheelingMap k s (Or.inl (colourKinds_eq m s)) :
          Module.End k (TangleSpace k (colourKinds m)))).prod :=
  congrArg (_ ∘ₗ ·) (wheelingOver_eq_prod k (colourKinds_eq m) (List.finRange m))

end Published2.Links.Jacobi

end
