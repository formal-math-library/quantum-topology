/-
The words of the discs that the product of a thin knot counts.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.LongWords
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductSlices

/-!
# The words of products

The product of a chord from the origin to a thin knot and one back to the origin counts discs with
two positive chords.  For structures near the model their words say where the long chords and the
short ones at wide slices lie.

## Main definition

* `KnotContact.Thin.AxisKnot.HasProductWords`: what is known of the words.

## Main result

* `KnotContact.Thin.AxisKnot.eventually_hasProductWords`
-/

open Filter Set Topology Braid

noncomputable section

namespace KnotContact.Thin

/-- The words of the discs with two positive chords between a thin knot and the origin, for the
structure `J`: where their long chords and their short chords at wide slices lie. -/
structure AxisKnot.HasProductWords {n m : ℕ} (A : AxisKnot n m) (β : Blocks n) (q : ℕ)
    (J : Phase → Phase →L[ℝ] Phase) : Prop where
  /-- There are long chords next to the opposite slice only. -/
  far : ∀ (E : LinkDisc A.knot 0 J) s t i j,
    IsProductDisc (A.axisName (.toWide s i)) (A.axisName (.fromNarrow t j)) E →
    ∀ a s' x y, E.chord a = (A.name (.c s' x y)).toLinkChord 0 → s = opposite t ∨ s + 1 = opposite t
  /-- Two chords next to one slice. -/
  near_left : ∀ (E : LinkDisc A.knot 0 J) s i j,
    IsProductDisc (A.axisName (.toWide s i)) (A.axisName (.fromNarrow s j)) E →
    ∀ a s' p, E.chord a = (A.name (.b s' p)).toLinkChord 0 → ∃ d : ℤ, |d| ≤ 3 ∧ s' = s + d
  /-- Two chords next to one slice, with the narrow one before it. -/
  near_right : ∀ (E : LinkDisc A.knot 0 J) s i j,
    IsProductDisc (A.axisName (.toNarrow (s + 1) i)) (A.axisName (.fromWide s j)) E → ∀ a,
    (∀ s' x y, E.chord a ≠ (A.name (.c s' x y)).toLinkChord 0) ∧
      ∀ s' p, E.chord a = (A.name (.b s' p)).toLinkChord 0 → ∃ d : ℤ, |d| ≤ 3 ∧ s' = s + d
  /-- Next to the opposite slice: a long chord with short ones is shorter than the one that is
  alone. -/
  long : ∀ (E : LinkDisc A.knot 0 J) s i j (w : Bool),
    IsProductDisc (A.axisName (bif w then .toWide (s + 1) (β.renumber q s i) else .toWide s i))
      (A.axisName (.fromNarrow (opposite (s + 1)) j)) E →
    ∀ a s' x y, E.chord a = (A.name (.c s' x y)).toLinkChord 0 →
      2 < E.arity ∧ (A.name (.c s' x y)).length <
          (A.name (.c (opposite (s + 1)) (β.renumber q s i) j)).length ∨
        E.arity = 2 ∧ s' = opposite (s + 1) ∧ x = β.renumber q s i ∧ y = j ∧
          ∀ γ γ' : Fin 1 → Multiplicative (ℤ × ℤ),
            E.HasKnotWord A.coordinates.normal A.coord 0 γ Fin.elim0 →
            E.HasKnotWord A.coordinates.normal A.coord 1 γ' Fin.elim0 →
            γ 0 = (bif w then 1 else (A.choice β fun _ _ => 1).passage s i) ∧ γ' 0 = 1

/-- **The words of products**, for structures near the model. -/
theorem AxisKnot.eventually_hasProductWords (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ β : Blocks n, β.IsClosed M → ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε →
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ j, IsCylindrical (J j)) → ∀ᶠ j in atTop, A.HasProductWords β q (J j) := by
  filter_upwards [eventually_near_words n hM δ b c, eventually_long_words n hM hδ b c]
    with q hnear hlong
  filter_upwards [hnear, hlong] with ε hnear hlong β hβ A hA hnd hK J hJ hJn
  filter_upwards [hnear β hβ A hA hnd hK J hJ hJn, hlong β hβ A hA hnd hK J hJ hJn] with j hj hj'
  exact ⟨fun E => (hj E).1, fun E => (hj E).2.1, fun E => (hj E).2.2, hj'⟩

end KnotContact.Thin

end
