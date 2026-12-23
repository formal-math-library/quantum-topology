import Canon.Lemmas.GroupTheory.MagnusExpansion
import Canon.Lemmas.StrandChord.ChordIndependence
import Canon.Lemmas.StrandChord.Chords
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpValue
import Canon.StrandChord.KZConnection

/-!
# The connection of the hump

The value of the Kontsevich integral of the hump is computed with a connection on three strands. It
is `2πi` times the official Knizhnik–Zamolodchikov connection form, pulled back along the cross
ratio of the four points in which the hump meets a level.

## Main results

* `Published2.Links.Kontsevich.toCompletedChords`: a combination of horizontal chord diagrams, read
  in the official completed algebra of chord diagrams.
* `Published2.Links.Kontsevich.toCompletedChords_zigzagConnection`
* `Published2.Links.Kontsevich.eq_zigzagConnection_iff`
-/

noncomputable section

open StrandChord CompletedChordAlgebra

namespace Published2.Links.Kontsevich

variable (R : Type*) [CommRing R] (m : ℕ)

/-- The chord between two strands in the official algebra of chord diagrams, in degree one, with
zero for a chord from a strand to itself. -/
def chordOrZero (i j : Fin m) : ChordAlgebra.degreePart R (Fin m) 1 :=
  if i = j then 0 else ⟨ChordAlgebra.of R (Fin m) (Diagram.chord i j),
    ChordAlgebra.of_chord_mem_degreePart R i j⟩

variable {m}

/-- The value at two distinct strands. -/
theorem chordOrZero_of_ne {i j : Fin m} (h : i ≠ j) :
    (chordOrZero R m i j : ChordAlgebra R (Fin m)) =
      ChordAlgebra.of R (Fin m) (Diagram.chord i j) :=
  congrArg Subtype.val (if_neg h)

variable {R} in
/-- Homogeneous elements of degree one of a completed algebra commute if they do so in the
algebra. -/
theorem commute_ofHomogeneous {A : Type*} [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
    [SetLike.GradedMonoid 𝒜] {a b : 𝒜 1} (h : Commute (a : A) b) :
    Commute (GradedCompletion.ofHomogeneous 𝒜 1 a) (GradedCompletion.ofHomogeneous 𝒜 1 b) := by
  refine GradedCompletion.ext fun d ↦ ?_
  rw [GradedCompletion.ofHomogeneous_mul, GradedCompletion.ofHomogeneous_mul,
    GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
  exact congrArg (fun x ↦ if d = 1 + 1 then x else 0) h.eq

variable (m) in
/-- The official chords satisfy the infinitesimal pure braid relations in the completed algebra. -/
theorem isInfinitesimalBraidFamily_chordOrZero :
    Canon.IsInfinitesimalBraidFamily fun i j ↦
      GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R (Fin m)) 1 (chordOrZero R m i j)
    where
  symm i j := by
    congr 1
    by_cases h : i = j
    · rw [h]
    · exact Subtype.ext (by
        rw [chordOrZero_of_ne R h, chordOrZero_of_ne R (Ne.symm h), Diagram.chord_comm h])
  diag i := by rw [chordOrZero, if_pos rfl, map_zero]
  disjoint hij hkl hik hil hjk hjl := commute_ofHomogeneous (by
    rw [chordOrZero_of_ne R hij, chordOrZero_of_ne R hkl]
    exact ChordAlgebra.of_chord_mul_comm hij hkl hik hil hjk hjl)
  fourTerm hij hik hjk := by
    rw [← map_add]
    refine commute_ofHomogeneous ?_
    rw [Submodule.coe_add, chordOrZero_of_ne R hij, chordOrZero_of_ne R hik,
      chordOrZero_of_ne R hjk]
    exact ChordAlgebra.of_chord_mul_add hij hik hjk

variable (m) in
/-- A combination of horizontal chord diagrams of the proofs, read in the official completed algebra
of chord diagrams on the same strands. -/
def toCompletedChords :
    Canon.HorizontalChordAlgebra R m →ₐ[R] CompletedChordAlgebra R (Fin m) :=
  Canon.HorizontalChordAlgebra.lift _ (isInfinitesimalBraidFamily_chordOrZero R m)

/-- The chord between two distinct strands goes to the official chord between them. -/
theorem toCompletedChords_chord {i j : Fin m} (h : i ≠ j) :
    toCompletedChords R m (Canon.chord i j) = ofDiagram R (Diagram.chord i j) := by
  refine (Canon.HorizontalChordAlgebra.lift_chord _ _ i j).trans (GradedCompletion.ext fun d ↦ ?_)
  rw [GradedCompletion.component_ofHomogeneous, component_ofDiagram, chordOrZero_of_ne R h,
    Diagram.degree_chord]

/-- The connection with which the integral of the hump is computed is, at every level `t`, `2πi`
times the official connection form at the cross ratio of the four points of the level, on the
derivative of the cross ratio. -/
theorem toCompletedChords_zigzagConnection (t : ℝ) :
    toCompletedChords ℂ 3 (Canon.Kontsevich.zigzagConnection t) =
      (2 * (Real.pi : ℂ) * Complex.I) •
        kzConnectionForm (Canon.Kontsevich.crossRatio t) (Canon.Kontsevich.crossRatioDeriv t) := by
  have h : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have h01 := toCompletedChords_chord ℂ (m := 3) (i := 0) (j := 1) (by decide)
  have h12 := toCompletedChords_chord ℂ (m := 3) (i := 1) (j := 2) (by decide)
  rw [Canon.Kontsevich.zigzagConnection, Fin.sum_univ_two, map_add, map_smul, map_smul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h01, h12, Canon.Kontsevich.crossRatioForm,
    kzConnectionForm, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    LinearMap.id_apply, smul_add, smul_smul, smul_eq_mul]
  congr 2 <;>
  · push_cast
    field_simp

/-- The connection is the only combination of single chords with this property. -/
theorem eq_zigzagConnection_iff (t : ℝ) {x : Canon.HorizontalChordAlgebra ℂ 3}
    (hx : x ∈ Canon.HorizontalChordAlgebra.degree ℂ 3 1) :
    x = Canon.Kontsevich.zigzagConnection t ↔
      toCompletedChords ℂ 3 x = (2 * (Real.pi : ℂ) * Complex.I) •
        kzConnectionForm (Canon.Kontsevich.crossRatio t) (Canon.Kontsevich.crossRatioDeriv t) := by
  rw [← toCompletedChords_zigzagConnection]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have key : ∀ y ∈ Canon.HorizontalChordAlgebra.degree ℂ 3 1, ∃ a b c : ℂ,
      y = a • Canon.chord 0 1 + b • Canon.chord 0 2 + c • Canon.chord 1 2 := by
    intro y hy
    rw [Canon.HorizontalChordAlgebra.degree, pow_one] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hy
      fin_cases i <;> fin_cases j
      · exact ⟨0, 0, 0, by simp⟩
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨1, 0, 0, by simp [Canon.chord_comm (1 : Fin 3) 0]⟩
      · exact ⟨0, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
      · exact ⟨0, 1, 0, by simp [Canon.chord_comm (2 : Fin 3) 0]⟩
      · exact ⟨0, 0, 1, by simp [Canon.chord_comm (2 : Fin 3) 1]⟩
      · exact ⟨0, 0, 0, by simp⟩
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, b, c, rfl⟩ := hy
      obtain ⟨a', b', c', rfl⟩ := hz
      exact ⟨a + a', b + b', c + c', by module⟩
    | smul r y _ hy =>
      obtain ⟨a, b, c, rfl⟩ := hy
      exact ⟨r * a, r * b, r * c, by module⟩
  obtain ⟨a, b, c, rfl⟩ := key x hx
  obtain ⟨a', b', c', h'⟩ := key (Canon.Kontsevich.zigzagConnection t) (by
    rw [Canon.Kontsevich.zigzagConnection, Fin.sum_univ_two]
    exact add_mem (Submodule.smul_mem _ _ (Canon.HorizontalChordAlgebra.chord_mem_degree_one _ _))
      (Submodule.smul_mem _ _ (Canon.HorizontalChordAlgebra.chord_mem_degree_one _ _)))
  rw [h'] at h ⊢
  simp only [map_add, map_smul, toCompletedChords_chord ℂ (show (0 : Fin 3) ≠ 1 by decide),
    toCompletedChords_chord ℂ (show (0 : Fin 3) ≠ 2 by decide),
    toCompletedChords_chord ℂ (show (1 : Fin 3) ≠ 2 by decide)] at h
  obtain ⟨rfl, rfl, rfl⟩ := smul_chord_add_inj h
  rfl

end Published2.Links.Kontsevich

end
