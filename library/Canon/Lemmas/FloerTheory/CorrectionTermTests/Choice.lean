/-
Lemmas only: the bottom of a tower does not depend on the lift of the grading or on the path.
-/
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair

/-!
# The choices of a lift and of a generic path

Two lifts `deg x = M x + a` of one family of degrees differ by an integer, which moves the pieces
and not the degrees.  So the bottom of the tower is one number for each family of degrees,
diagram, system of orientations and path, and two numbers that are both read for generic paths are
read on a common path, hence equal.

## Main results

* `FloerTheory.CorrectionTermTests.levelTowerBottom_eq_of_lifts`: lifts give one bottom.
* `FloerTheory.CorrectionTermTests.isTowerBottom_unique`: one bottom at each path.
* `FloerTheory.CorrectionTermTests.eq_of_isReadFrom`: one number is read from a diagram.
* `FloerTheory.CorrectionTermTests.eq_of_holdsForGenericPath_modTwo`: the same modulo two.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.CorrectionTermTests

section Levels

variable {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R} {M M' : G → ℤ} {a a' d d' : ℚ}

/-- Without generators every homology of levels is zero. -/
theorem eq_zero_of_isEmpty [IsEmpty G] {L : Set ℤ} (g : levelHomology c L) : g = 0 := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ g
  have : v = 0 := (Module.AEval'.of (lowerLevel R G L)).symm.injective (Subsingleton.elim _ _)
  subst this
  rfl

/-- A tower with a bottom has a generator. -/
theorem nonempty_of_levelTowerBottom [Nontrivial R] (h : IsLevelTowerBottom c M a d) :
    Nonempty G := by
  obtain ⟨⟨k, g, -, -, hne, -⟩, -⟩ := h
  by_contra hG
  have : IsEmpty G := not_nonempty_iff.1 hG
  exact hne 1 one_ne_zero (by rw [eq_zero_of_isEmpty g, smul_zero])

/-- Raising the degrees of the generators by `s` raises the degrees of the pieces by `s`. -/
theorem levelPlusPiece_add {s : ℤ} (h : ∀ x, M' x = M x + s) (k : ℤ) :
    levelPlusPiece c M' (k + s) = levelPlusPiece c M k := by
  have hset : {p : G × plusPairLevels | levelDegree M' p = k + s} =
      {p | levelDegree M p = k} := by
    ext p
    simp only [levelDegree, mem_ofPred_eq, h]
    omega
  unfold levelPlusPiece homologyPiece
  rw [hset]

/-- The least free degree sees the lift only through the sum of piece degree and constant. -/
theorem levelTowerBottom_iff_of_shift {s : ℤ} (h : ∀ x, M' x = M x + s) (a d : ℚ) :
    IsLevelTowerBottom c M' (a - s) d ↔ IsLevelTowerBottom c M a d := by
  unfold IsLevelTowerBottom IsLeastFreeDegree
  refine iff_of_eq (congrArg (fun S => IsLeast S d) (Set.ext fun q => ⟨?_, ?_⟩))
  · rintro ⟨k, g, hg, hi, hne, rfl⟩
    refine ⟨k - s, g, ?_, hi, hne, by push_cast; ring⟩
    rwa [← levelPlusPiece_add h, sub_add_cancel]
  · rintro ⟨k, g, hg, hi, hne, rfl⟩
    exact ⟨k + s, g, by rwa [levelPlusPiece_add h], hi, hne, by push_cast; ring⟩

/-- Two lifts of one family of degrees give the same bottoms. -/
theorem levelTowerBottom_iff_of_lifts [Nonempty G] (h : ∀ x, (M x : ℚ) + a = M' x + a') (d : ℚ) :
    IsLevelTowerBottom c M a d ↔ IsLevelTowerBottom c M' a' d := by
  obtain ⟨x₀⟩ := ‹Nonempty G›
  have hs : ∀ x, M' x = M x + (M' x₀ - M x₀) := fun x => by
    have h₁ := h x
    have h₂ := h x₀
    have h₃ : (M' x : ℚ) = (M x : ℚ) + ((M' x₀ - M x₀ : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast h₃
  have ha : a' = a - ((M' x₀ - M x₀ : ℤ) : ℚ) := by
    have := h x₀
    push_cast
    linarith
  rw [ha, levelTowerBottom_iff_of_shift hs]

/-- **One bottom for all lifts**: two lifts of one family of degrees have equal bottoms. -/
theorem levelTowerBottom_eq_of_lifts [Nontrivial R] (h : ∀ x, (M x : ℚ) + a = M' x + a')
    (hd : IsLevelTowerBottom c M a d) (hd' : IsLevelTowerBottom c M' a' d') : d = d' := by
  have := nonempty_of_levelTowerBottom hd
  exact ((levelTowerBottom_iff_of_lifts h d).1 hd).unique hd'

end Levels

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {t : Manifold.VectorFieldClass (𝓡 3) Y} {d d' : ℚ}

/-- **One bottom at each path**, in degrees that agree on the generators of the structure. -/
theorem isTowerBottomIn_unique {deg deg' : DegreeFamily}
    (hagree : ∀ x ∈ D.spinGenerators t, deg D x = deg' D x) {or : D.Orientations}
    {J : D.StructurePath} (h : IsTowerBottomIn deg or J t d) (h' : IsTowerBottomIn deg' or J t d') :
    d = d' := by
  obtain ⟨M, a, hM, hb⟩ := h
  obtain ⟨M', a', hM', hb'⟩ := h'
  exact levelTowerBottom_eq_of_lifts
    (fun x : D.spinGenerators t => by
      rw [← hM.2 x x.2, ← hM'.2 x x.2, hagree x x.2]) hb hb'

/-- **One bottom at each path.** -/
theorem isTowerBottom_unique {or : D.Orientations} {J : D.StructurePath}
    (h : IsTowerBottom or J t d) (h' : IsTowerBottom or J t d') : d = d' := by
  obtain ⟨deg, hdeg⟩ := h.2.1
  exact isTowerBottomIn_unique (fun _ _ => rfl) (h.2.2 deg hdeg) (h'.2.2 deg hdeg)

/-- **One number is read from a diagram** over the integers, in gradings that agree on the generators
of the structure. -/
theorem eq_of_isReadFrom {deg deg' : DegreeFamily}
    (hagree : ∀ x ∈ D.spinGenerators t, deg D x = deg' D x) (or : D.Orientations)
    (h : IsReadFrom deg D t d) (h' : IsReadFrom deg' D t d') : d = d' := by
  obtain ⟨J, ⟨M, a, hM, hb⟩, M', a', hM', hb'⟩ := FlavourLevels.exists_path_and D (h.2 or) (h'.2 or)
  exact levelTowerBottom_eq_of_lifts
    (fun x : D.spinGenerators t => by
      rw [← hM.2 x x.2, ← hM'.2 x x.2, hagree x x.2]) hb hb'

/-- **One bottom for generic paths modulo two**, in gradings that agree on the generators. -/
theorem eq_of_holdsForGenericPath_modTwo {deg deg' : DegreeFamily}
    (hagree : ∀ x ∈ D.spinGenerators t, deg D x = deg' D x)
    (h : D.HoldsForGenericPath fun J => ∃ (M : D.Generator → ℤ) (a : ℚ),
      IsLiftedGrading deg D t M a ∧ IsTowerBottomModTwo
        (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
        (fun x => M x) a d)
    (h' : D.HoldsForGenericPath fun J => ∃ (M : D.Generator → ℤ) (a : ℚ),
      IsLiftedGrading deg' D t M a ∧ IsTowerBottomModTwo
        (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
        (fun x => M x) a d') :
    d = d' := by
  obtain ⟨J, ⟨M, a, hM, hb⟩, M', a', hM', hb'⟩ := FlavourLevels.exists_path_and D h h'
  exact levelTowerBottom_eq_of_lifts
    (fun x : D.spinGenerators t => by
      rw [← hM.2 x x.2, ← hM'.2 x x.2, hagree x x.2]) hb hb'

end FloerTheory.CorrectionTermTests

end
