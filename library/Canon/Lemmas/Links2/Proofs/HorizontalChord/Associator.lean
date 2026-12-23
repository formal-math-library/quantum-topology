import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.Links2.Proofs.HorizontalChord.StrandBlocks
import Canon.Lemmas.Links2.Proofs.HorizontalChord.StrandMap
import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.Series
import Canon.Lemmas.StrandChord.TwistAssociator
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal
import Canon.Published2.ChordAssociator.Relations

/-!
# Associators made of horizontal chords

The proofs state the relations of a Drinfeld associator in the completed algebras of horizontal
chord diagrams, given by generators and relations. The official relations live in the completed
algebras of all chord diagrams on strands. Under the map that sends a horizontal chord to the
diagram with that chord, the two sides of the pentagon relation and of the hexagon relation are the
official ones, and so is the value `Φ(t₁₂, t₂₃)` of a series in two noncommuting variables.

## Main statements

* `Published2.Links.HorizontalChord.seriesToDiagrams`: series of horizontal chord diagrams as series
  of chord diagrams.
* `Published2.Links.HorizontalChord.seriesToDiagrams_onThreeStrands`: the value of a series in two
  variables on three strands.
* `Published2.Links.HorizontalChord.seriesToDiagrams_pentagonLeft`,
  `seriesToDiagrams_pentagonRight`, `seriesToDiagrams_hexagonLeft`, `seriesToDiagrams_hexagonRight`:
  the sides of the relations.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open StrandChord StrandChord.CompletedChordAlgebra Canon.FiniteType
open Canon.HorizontalChordAlgebra hiding strandMap
open KashiwaraVergne (completionEquiv completionEquiv_exp)

variable (R : Type*) [CommRing R] {m n : ℕ}

/-- A horizontal chord diagram with `d` chords goes to a combination of chord diagrams with `d`
chords. -/
theorem toDiagrams_mem_degreePart (d : ℕ) (x : Canon.HorizontalChordAlgebra R m)
    (hx : x ∈ degree R m d) : toDiagrams R x ∈ ChordAlgebra.degreePart R (Fin m) d := by
  have h1 : ∀ i j : Fin m, toDiagrams R (Canon.chord i j) ∈
      ChordAlgebra.degreePart R (Fin m) 1 := fun i j => by
    rw [toDiagrams, lift_chord, chordClass]
    split_ifs
    exacts [Submodule.zero_mem _, ChordAlgebra.of_chord_mem_degreePart R i j]
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact SetLike.algebraMap_mem_graded (ChordAlgebra.degreePart R (Fin m)) r
  | add x y i hx hy ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | mem_mul a ha i x hx ih =>
    rw [map_mul, Nat.succ_eq_one_add]
    refine SetLike.mul_mem_graded ?_ ih
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨p, rfl⟩ := ha; exact h1 p.1 p.2
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ _ iha

/-- The map from series of horizontal chord diagrams to series of all chord diagrams on the same
strands: a horizontal chord goes to the diagram with that chord. -/
def seriesToDiagrams :
    Canon.gradedCompletion (degree R m) →ₐ[R] CompletedChordAlgebra R (Fin m) :=
  (GradedCompletion.map (toDiagrams R) (toDiagrams_mem_degreePart R)).comp
    (completionEquiv (degree R m)).toAlgHom

/-- The terms of the image of a series are the images of its terms. -/
theorem component_seriesToDiagrams (d : ℕ) (x : Canon.gradedCompletion (degree R m)) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin m)) d (seriesToDiagrams R x) =
      toDiagrams R (Canon.GradedCompletion.component d x) :=
  GradedCompletion.component_map _ (toDiagrams_mem_degreePart R) d (completionEquiv _ x)

/-- The series with one chord between two different strands goes to the diagram with that chord. -/
theorem seriesToDiagrams_chordSeries {i j : Fin m} (h : i ≠ j) :
    seriesToDiagrams R (chordSeries i j) = ofDiagram R (Diagram.chord i j) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_seriesToDiagrams, chordSeries, Canon.GradedCompletion.component_of,
    component_ofDiagram, Diagram.degree_chord]
  split_ifs
  exacts [toDiagrams_chord R h, map_zero _]

/-- The strand maps of the proofs on series are the official cabling maps. -/
theorem seriesToDiagrams_strandMapSeries (f : Fin n → Option (Fin m))
    (x : Canon.gradedCompletion (degree R m)) :
    seriesToDiagrams R (strandMapSeries f x) = pull R f (seriesToDiagrams R x) :=
  GradedCompletion.ext fun d => by
    rw [component_seriesToDiagrams, strandMapSeries, Canon.GradedCompletion.component_map,
      toDiagrams_strandMap, pull, GradedCompletion.component_map, component_seriesToDiagrams]

/-- **The value `Φ(t₁₂, t₂₃)` of a series in two noncommuting variables** at the chords between the
first two and between the last two of three strands is the official one. -/
theorem seriesToDiagrams_onThreeStrands (Φ : Canon.FreeSeries R (Fin 2)) :
    seriesToDiagrams R (onThreeStrands Φ) = associatorOfSeries R (freeSeriesEquiv R (Fin 2) Φ) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_seriesToDiagrams, component_onThreeStrands, associatorOfSeries, evalChords,
    GradedCompletion.component_map]
  refine (AlgHom.comp_apply (toDiagrams R) _ _).symm.trans
    (DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun i => ?_)) _)
  fin_cases i <;> simp [toDiagrams_chord]

/-- The left-hand side `(id ⊗ Φ) · Δ₂Φ · (Φ ⊗ id)` of the pentagon relation is the official one. -/
theorem seriesToDiagrams_pentagonLeft (x : Canon.gradedCompletion (degree R 3)) :
    seriesToDiagrams R (pentagonLeft x) =
      ChordAssociator.pentagonLeft R (seriesToDiagrams R x) := by
  rw [pentagonLeft, map_mul, map_mul, seriesToDiagrams_strandMapSeries,
    seriesToDiagrams_strandMapSeries, seriesToDiagrams_strandMapSeries]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;>
    exact congrArg (fun f => pull R f (seriesToDiagrams R x)) (by decide)

/-- The right-hand side `Δ₃Φ · Δ₁Φ` of the pentagon relation is the official one. -/
theorem seriesToDiagrams_pentagonRight (x : Canon.gradedCompletion (degree R 3)) :
    seriesToDiagrams R (pentagonRight x) =
      ChordAssociator.pentagonRight R (seriesToDiagrams R x) := by
  rw [pentagonRight, map_mul, seriesToDiagrams_strandMapSeries, seriesToDiagrams_strandMapSeries]
  refine congrArg₂ _ ?_ ?_ <;>
    exact congrArg (fun f => pull R f (seriesToDiagrams R x)) (by decide)

section Exp

variable [Algebra ℚ R]

/-- The exponential of half a series without constant term. -/
theorem seriesToDiagrams_expHalf (t : Canon.gradedCompletion (degree R m))
    (ht : Canon.GradedCompletion.component 0 t = 0) :
    seriesToDiagrams R (expHalf t ht) =
      GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • seriesToDiagrams R t) := by
  rw [← one_div, ← map_smul, expHalf, seriesToDiagrams, AlgHom.comp_apply, AlgHom.comp_apply]
  refine Eq.trans ?_ (GradedCompletion.map_exp _ _ _)
  exact congrArg _ (completionEquiv_exp _ _)

/-- **The left-hand side `Φ²³¹ · exp((t₁₂ + t₁₃) / 2) · Φ` of the hexagon relation** is the official
one of the crossing with the value `exp(t₁₂ / 2)`. -/
theorem seriesToDiagrams_hexagonLeft (x : Canon.gradedCompletion (degree R 3)) :
    seriesToDiagrams R (hexagonLeft x) =
      ChordAssociator.hexagonLeft R (rMatrix R 0 1).val (seriesToDiagrams R x) := by
  have h : double R 1 (rMatrix R (0 : Fin 2) 1).val = GradedCompletion.exp (algebraMap ℚ R 2⁻¹ •
      (ofDiagram R (Diagram.chord (0 : Fin 3) 1) + ofDiagram R (Diagram.chord 0 2))) := by
    rw [double, pull_rMatrix, halfChord, map_smul, pull_ofDiagram,
      show Diagram.lifts _ (Diagram.chord (0 : Fin 2) 1) =
        {Diagram.chord (0 : Fin 3) 1, Diagram.chord 0 2} by decide, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
  rw [hexagonLeft, map_mul, map_mul, seriesToDiagrams_strandMapSeries, seriesToDiagrams_expHalf,
    map_add, seriesToDiagrams_chordSeries R (by decide), seriesToDiagrams_chordSeries R (by decide),
    ChordAssociator.hexagonLeft, h]
  exact congrArg (fun f => pull R f (seriesToDiagrams R x) * _ * _) (by decide)

/-- The right-hand side `exp(t₁₃ / 2) · Φ²¹³ · exp(t₁₂ / 2)` of the hexagon relation is the official
one of the crossing with the value `exp(t₁₂ / 2)`. -/
theorem seriesToDiagrams_hexagonRight (x : Canon.gradedCompletion (degree R 3)) :
    seriesToDiagrams R (hexagonRight x) =
      ChordAssociator.hexagonRight R (rMatrix R 0 1).val (seriesToDiagrams R x) := by
  have h1 : addStrand R 1 (rMatrix R (0 : Fin 2) 1).val = (rMatrix R (0 : Fin 3) 2).val :=
    pull_rMatrix_of_lifts R (by decide)
  have h2 : ChordAssociator.tensorId R (rMatrix R (0 : Fin 2) 1).val =
      (rMatrix R (0 : Fin 3) 1).val := pull_rMatrix_of_lifts R (by decide)
  rw [hexagonRight, map_mul, map_mul, seriesToDiagrams_strandMapSeries, seriesToDiagrams_expHalf,
    seriesToDiagrams_expHalf, seriesToDiagrams_chordSeries R (by decide),
    seriesToDiagrams_chordSeries R (by decide), ChordAssociator.hexagonRight, h1, h2]
  exact congrArg (fun f => _ * pull R f (seriesToDiagrams R x) * _) (by decide)

end Exp

end Published2.Links.HorizontalChord
