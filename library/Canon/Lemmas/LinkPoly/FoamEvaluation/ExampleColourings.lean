/-
Colourings of two example foams, the sphere and the theta foam.
-/
import Canon.LinkPoly.FoamEvaluation.Colouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleFoams
import Mathlib.Tactic.FinCases

/-!
# The colourings of the sphere and of the theta foam by two pigments

* `GlFoam.Witness.sphereColour`: the colouring of the sphere of thickness `1` by one pigment.
* `GlFoam.Witness.thetaColour`: the colouring of the theta foam of thicknesses `1`, `1`, `2` with
  one pigment on the first thin disc and the other on the second.
-/

namespace GlFoam.Witness

open Triangulation

/-- The sphere of thickness `1`. -/
abbrev unitSphere : Foam (Fin 4) := sphere 1 Nat.one_pos

/-- The theta foam of thicknesses `1`, `1`, `2`. -/
abbrev unitTheta : Foam (Fin 6) := theta 1 1 Nat.one_pos Nat.one_pos

/-- The sphere coloured by the pigment `i`. -/
def sphereColour {N : ℕ} (i : Fin N) : Colouring N unitSphere :=
  ⟨fun _ => {i}, fun _ => Finset.card_singleton i,
    fun s h => absurd h.1 (by revert s; decide +kernel)⟩

/-- Every colouring of the sphere of thickness `1` is by one pigment. -/
theorem exists_sphereColour {N : ℕ} (c : Colouring N unitSphere) : ∃ i, c = sphereColour i := by
  have conn : ∀ f g : Facet unitSphere.vertex, f = g := by
    have key : ∀ t t' : Fin 4, t' ∈ FiniteCheck.reach (RegularAdj sphereVertex) 3 t := by
      decide +kernel
    rintro ⟨a⟩ ⟨b⟩
    exact Quot.eqvGen_sound
      (FiniteCheck.eqvGen_of_mem_reach (RegularAdj sphereVertex) (n := 3) (key a b))
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (c.2.1 (facetOf sphereVertex 0))
  exact ⟨i, Subtype.ext (funext fun f => (congrArg c.1 (conn f _)).trans hi)⟩

/-- The pigments of the three discs of the theta foam. -/
def thetaSet (i j : Fin 2) : Fin 3 → Finset (Fin 2) := ![{i}, {j}, {i, j}]

/-- The theta foam with the pigment `i` on the first disc and the other pigment on the second. -/
def thetaColour (i : Fin 2) : Colouring 2 unitTheta :=
  ⟨Quot.lift (fun t => thetaSet i (i + 1) (thetaSheet t)) fun t t' h =>
      congrArg (thetaSet i (i + 1)) ((by decide +kernel :
        ∀ t t', RegularAdj thetaVertex t t' → thetaSheet t = thetaSheet t') t t' h),
    by
      rintro ⟨t⟩
      revert t i
      show ∀ (i : Fin 2) (t : Fin 9),
        (thetaSet i (i + 1) (thetaSheet t)).card = thetaLabel 1 1 (thetaSheet t)
      decide +kernel,
    by
      revert i
      show ∀ (i : Fin 2) (s : Fin 9 × Fin 3), IsThick thetaVertex thetaNext s →
        thetaSet i (i + 1) (thetaSheet (thetaNext s).1) ∪
            thetaSet i (i + 1) (thetaSheet (thetaNext (thetaNext s)).1) =
          thetaSet i (i + 1) (thetaSheet s.1)
      decide +kernel⟩

/-- The two colourings of the theta foam differ. -/
theorem thetaColour_ne : thetaColour 0 ≠ thetaColour 1 := fun h =>
  absurd (congrArg (fun c : Colouring 2 unitTheta => c.1 (facetOf thetaVertex 0)) h)
    (show thetaSet 0 (0 + 1) (thetaSheet 0) ≠ thetaSet 1 (1 + 1) (thetaSheet 0) by decide +kernel)

/-- The theta foam has these two colourings by two pigments. -/
theorem exists_thetaColour (c : Colouring 2 unitTheta) : ∃ i, c = thetaColour i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (c.2.1 (facetOf thetaVertex 0))
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (c.2.1 (facetOf thetaVertex 3))
  have h6 := c.2.2 ((6 : Fin 9), (0 : Fin 3))
    (show IsThick thetaVertex thetaNext (6, 0) by decide +kernel)
  change c.1 (facetOf thetaVertex 0) ∪ c.1 (facetOf thetaVertex 3) = c.1 (facetOf thetaVertex 6)
    at h6
  rw [hi, hj] at h6
  have hc := c.2.1 (facetOf thetaVertex 6)
  change (c.1 (facetOf thetaVertex 6)).card = 2 at hc
  have hji : j = i + 1 := by
    have two : ∀ i j : Fin 2, (({i} : Finset (Fin 2)) ∪ {j}).card = 2 → j = i + 1 := by decide
    exact two i j (h6.symm ▸ hc)
  have key : ∀ t : Fin 9, t ∈ FiniteCheck.reach (RegularAdj thetaVertex) 3
      ((![0, 3, 6] : Fin 3 → Fin 9) (thetaSheet t)) := by
    clear hi hj h6 hc hji c
    decide +kernel
  refine ⟨i, Subtype.ext (funext fun f => ?_)⟩
  induction f using Quot.ind with
  | _ t =>
    have hf : facetOf thetaVertex t =
        facetOf thetaVertex ((![0, 3, 6] : Fin 3 → Fin 9) (thetaSheet t)) :=
      (Quot.eqvGen_sound (FiniteCheck.eqvGen_of_mem_reach (RegularAdj thetaVertex) (key t))).symm
    show c.1 (facetOf thetaVertex t) = thetaSet i (i + 1) (thetaSheet t)
    rw [hf]
    subst hji
    obtain hr | hr | hr : thetaSheet t = 0 ∨ thetaSheet t = 1 ∨ thetaSheet t = 2 := by
      generalize thetaSheet t = r
      fin_cases r <;> simp
    all_goals rw [hr]
    · exact hi
    · exact hj
    · exact h6.symm

/-- A sum over the colourings of the theta foam has two terms. -/
theorem sum_thetaColourings {M : Type} [AddCommMonoid M] (f : Colouring 2 unitTheta → M) :
    ∑ c, f c = f (thetaColour 0) + f (thetaColour 1) := by
  classical
  have h : (Finset.univ : Finset (Colouring 2 unitTheta)) = {thetaColour 0, thetaColour 1} := by
    refine (Finset.eq_univ_of_forall fun c => ?_).symm
    obtain ⟨i, rfl⟩ := exists_thetaColour c
    fin_cases i <;> simp
  rw [h, Finset.sum_pair thetaColour_ne]

/-- A sum over the colourings of the sphere has a term for each pigment. -/
theorem sum_sphereColourings {N : ℕ} {M : Type} [AddCommMonoid M]
    (f : Colouring N unitSphere → M) : ∑ c, f c = ∑ i : Fin N, f (sphereColour i) := by
  refine (Function.Bijective.sum_comp (e := sphereColour) ⟨fun i j h => ?_, fun c => ?_⟩ f).symm
  · exact Finset.singleton_inj.1
      (congrArg (fun c : Colouring N unitSphere => c.1 (facetOf sphereVertex 0)) h)
  · obtain ⟨i, rfl⟩ := exists_sphereColour c
    exact ⟨i, rfl⟩

end GlFoam.Witness
