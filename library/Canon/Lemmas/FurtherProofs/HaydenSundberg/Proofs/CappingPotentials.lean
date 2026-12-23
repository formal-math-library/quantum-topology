/-
Potentials modulo a subgroup on the complements of what movies present.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.MoviePieces
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.StepPotentials
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TracePotentials

/-!
# Fundamental groups of the complements of capping movies

Potentials off the cobordism of a capping movie extend upwards.  So the complement of a cobordism
which begins with a saddle and goes on with a capping movie has a cyclic group as soon as that of
the saddle has one.

## Main results

* `FurtherProofs.HaydenSundberg.extendsUp_of_isCappingMovie`;
* `FurtherProofs.HaydenSundberg.hasCyclicPotentials_of_bandMovie`.
-/

open Set VanKampen Knot Knot.HaydenSundberg

namespace FurtherProofs.HaydenSundberg

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {S T : LinkCobordism F.link G.link} {J : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)}

/-- Potentials off a planar isotopy extend upwards and downwards. -/
theorem extends_of_isIsotopyStep {s : MovieStep X Y} (h : IsIsotopyStep F G S s) :
    ExtendsUp S ∧ ExtendsDown S := by
  obtain ⟨Φ, e, hΦ, -⟩ := h
  exact extends_of_isTrace hΦ

/-- Potentials off what a capping movie presents extend upwards. -/
theorem extendsUp_of_isCappingMovie {m : Knot.Movie X Y} (hm : IsCappingMovie m)
    (h : m.Represents F J G S) : ExtendsUp S := by
  refine induction_of_isCappingMovie (P := fun _ _ S => ExtendsUp S)
    (fun F => (extends_of_homeomorph (K := F.link.carrier) (.refl _) (fun _ => rfl)
      fun _ => Iff.rfl).1) (fun {X Y F G E s} hs hE => ?_) ExtendsUp.stack
    (fun h hT => hT.of_isotopicB h.symm) hm h
  rcases hs with hs | hs | hs
  · rw [MovieStep.IsRealizedBy, hs] at hE
    exact (extends_of_isIsotopyStep hE).1
  · rw [MovieStep.IsRealizedBy, hs] at hE
    obtain ⟨Φ, e, _, _, _, _, hΦ, -⟩ := hE
    exact (extends_of_isTrace hΦ).1
  · rw [MovieStep.IsRealizedBy, hs] at hE
    exact extendsUp_of_isDeathStep hE

/-- **The saddle decides**: if the complements of the saddles along a band have cyclic groups,
then so have the complements of what the movies of the band present. -/
theorem hasCyclicPotentials_of_bandMovie {i : Fin 2}
    (hi : ∀ {F : Frame knotCode} {G : Frame (bandCode i)} {E : LinkCobordism F.link G.link},
      IsSaddleStep F G E (bandStep i) → HasCyclicPotentials E)
    {m : Knot.Movie (bandCode i) emptyCode} (hm : IsCappingMovie m) {F : Frame knotCode}
    {Z : Frame emptyCode} {S : LinkCobordism F.link Z.link}
    (h : (bandMovie i m).Represents F J Z S) : HasCyclicPotentials S := by
  obtain ⟨J₁, J₂, G, S₁, S₂, h₁, h₂, hiso⟩ := exists_of_represents_comp m h
  obtain ⟨-, F', G', I, E', I', hI, hE, hI', hiso'⟩ :=
    (Movie.represents_single (bandStep i) F J₁ G S₁).1 h₁
  exact .of_isotopicB (.stack_right (.of_isotopicB (.stack_right (.stack_left (hi hE)
    (extends_of_isIsotopyStep hI).2) (extends_of_isIsotopyStep hI').1) hiso'.symm)
    (extendsUp_of_isCappingMovie hm h₂)) hiso.symm

end FurtherProofs.HaydenSundberg
