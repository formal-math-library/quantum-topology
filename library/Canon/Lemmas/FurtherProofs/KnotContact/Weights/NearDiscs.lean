/-
The words of official discs for structures near a given one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilySetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.TorusDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.OntoWithVariations
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.NearStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.WordClass

/-!
# The words of official discs for near structures

The discs that the differential of a conormal torus counts have the framed chords of the capping
paths at their punctures.  If the structure is near a given one, then their words are words of
buildings for that one.

## Main definition

* `KnotContact.Compactness.Chord.toReebChord`: a chord of the cone over a conormal torus as a chord
  of the torus.

## Main result

* `KnotContact.StructureTendsto.eventually_isBuildingWord_disc`,
  `KnotContact.StructureTendsto.eventually_isBuildingWord_linkDisc`
-/

open Filter Set

noncomputable section

namespace KnotContact

open Compactness (Chord finite_chord isLagrangianCone_conormalCone mem_unitConormal stripCylinder)

variable {K : SpaceKnot}

/-- A chord of the cone over a conormal torus as a chord of the torus. -/
def Compactness.Chord.toReebChord (c : Chord (conormalCone K)) : ReebChord K where
  start := c.start
  length := c.length
  length_pos := c.length_pos
  start_mem := mem_unitConormal c.start_mem c.norm_start
  finish_mem := mem_unitConormal c.finish_mem c.norm_start

section Near

variable {p : Space} {S : LinkCoordinates K p} {R : ℝ} {J : ℕ → Phase → Phase →L[ℝ] Phase}
  {J₀ : Phase → Phase →L[ℝ] Phase} (hJ : StructureTendsto R J J₀) (hJn : ∀ n, IsCylindrical (J n))
  (hJ₀ : IsCylindrical J₀)
  (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
    J₀ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
  (hR : ∀ s, ‖K 0 s‖ ≤ R) (hK : HasMorseChords K)
include hJ hJn hJ₀ hstd hR hK

/-- The words of discs on the cone over the torus are words of buildings. -/
private theorem StructureTendsto.eventually_isBuildingWord_conormal
    {F : Chord (conormalCone K) → S.FramedChord}
    (hF : ∀ c, (F c).IsOver (stripCylinder (c, false))) :
    ∀ᶠ n in atTop, ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K))
      (A : Fin (k + 1) → Fin 3 → ℤ), S.IsDiscClass (J n) F c k e A →
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1)) (S.IsDiscClass J₀ F) c
        (arcWord (wordClass _) A fun i => (chordLetter (e i), 1)) := by
  have hR' : ∀ x ∈ conormalCone K, ‖x.1‖ ≤ R := by
    rintro x ⟨-, s, hs, -⟩
    exact hs ▸ hR s
  have hp : ∀ x ∈ conormalCone K, x.1 ≠ p := by
    rintro x ⟨-, s, hs, -⟩
    exact hs ▸ S.ne s
  have hset := (hJ.isFamily hJn hJ₀).isSetting (by
    rintro T (hT | ⟨n, hT⟩)
    exacts [⟨hJ₀.congr hT.1, hT.2⟩, ⟨(hJn n).congr hT.1, hT.2⟩])
    ⟨⟨J₀, fun x => ‖x.2‖⁻¹⟩, .inl ⟨eqOn_refl _ _, eqOn_refl _ _⟩⟩
    (isLagrangianCone_conormalCone K) hR' (finite_chord hK) (Chord.isNondegenerate hK)
  exact hJ.eventually_isBuildingWord subset_union_left hR' ((norm_nonneg _).trans (hR 0)) hJn hJ₀
    hstd hset (Chord.isNondegenerate hK) hF commute_wordClass (.inr hp) fun x => (chordLetter x, 1)

/-- **The words of official discs for near structures** are words of buildings. -/
theorem StructureTendsto.eventually_isBuildingWord_disc
    (path : ∀ c : ReebChord K, FramedPath K S.normal c) :
    ∀ᶠ n in atTop, ∀ (D : ConeDisc K (J n)) (A : Fin (D.arity + 1) → Fin 3 → ℤ),
      S.HasClasses D.toFun D.puncture (fun i => (path (D.negative i)).framedChord S)
        ((path D.positive).framedChord S) A →
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (S.IsDiscClass J₀ fun c => (path c.toReebChord).framedChord S) (.ofReebChord D.positive)
        (arcWord (wordClass _) A fun i => (chordLetter (.ofReebChord (D.negative i)), 1)) :=
  (hJ.eventually_isBuildingWord_conormal hJn hJ₀ hstd hR hK
    fun c => isOver_framedChord (path c.toReebChord)).mono fun _ hn D A hA =>
      hn _ _ _ A ⟨_, _, D.isDisc, hA⟩

/-- **The words of discs of a link with pure chords** are words of buildings, too. -/
theorem StructureTendsto.eventually_isBuildingWord_linkDisc {F : LinkChord K p → S.FramedChord}
    (hF : ∀ c, (F c).IsOver (c.cylinder false)) :
    ∀ᶠ n in atTop, ∀ (D : LinkDisc K p (J n)) (A : Fin (D.arity + 1) → Fin 3 → ℤ) (c : ReebChord K)
      (e : Fin D.arity → ReebChord K), D.IsDifferentialShape → D.top = c.toLinkChord p →
      (∀ i, D.chord i = (e i).toLinkChord p) →
      S.HasClasses D.toFun D.puncture (D.framedEnd F) (F D.top) A →
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (S.IsDiscClass J₀ fun c => F (c.toReebChord.toLinkChord p)) (.ofReebChord c)
        (arcWord (wordClass _) A fun i => (chordLetter (.ofReebChord (e i)), 1)) := by
  filter_upwards [hJ.eventually_isBuildingWord_conormal hJn hJ₀ hstd hR hK
    (F := fun c => F (c.toReebChord.toLinkChord p)) fun c => hF _] with n hn D A c e hD hc he hA
  have hdisc := D.isDisc
  have hb (s : ℝ) (hs : ∀ i, s ≠ D.puncture i) := D.mem_conormalCone S.ne
    (hc ▸ c.isPure_toLinkChord) (fun i => he i ▸ (e i).isPure_toLinkChord) hs
  have h1 : D.framedEnd F = fun i => F ((e i).toLinkChord p) := funext fun i => by
    rw [LinkDisc.framedEnd, hD i, he i, cond_false]
  simp only [hD _, he, hc] at hdisc
  rw [h1, hc] at hA
  exact hn _ _ _ A ⟨_, _, { hdisc with boundary := hb }, hA⟩

end Near

end KnotContact

end
