/-
The words of discs on a link for near structures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilySetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LinkChords
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.OntoWithVariations
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.MixedStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.NearStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.WordClass

/-!
# Discs on a link without positive punctures

The words of such discs for structures near a given one are words of buildings of such discs for
this one.  Powers of `U` do not matter here.

## Main definition

* `KnotContact.LinkCoordinates.IsNegativeClass`: the classes of these discs.

## Main result

* `KnotContact.StructureTendsto.eventually_isBuildingWord_negative`
-/

open Filter Set
open Multiplicative (ofAdd toAdd)

noncomputable section

namespace KnotContact

open Compactness (Chord stripCylinder isLagrangianCone_union finite_chord_union)

variable {K : SpaceKnot} {p : Space}

/-- Some disc on the link for the structure `J` with these ends, none of them positive, has the
classes `A`. -/
def LinkCoordinates.IsNegativeClass (S : LinkCoordinates K p) (J : Phase → Phase →L[ℝ] Phase)
    (F : LinkChord K p → S.FramedChord) (c : LinkChord K p) (k : ℕ) (e : Fin k → LinkChord K p)
    (A : Fin (k + 1) → Fin 3 → ℤ) : Prop :=
  S.IsLinkClass J F (c, false) k (fun i => (e i, false)) A

theorem LinkCoordinates.isNegativeClass_iff {S : LinkCoordinates K p}
    {J : Phase → Phase →L[ℝ] Phase} {F : LinkChord K p → S.FramedChord} {c : LinkChord K p} {k : ℕ}
    {e : Fin k → LinkChord K p} {A : Fin (k + 1) → Fin 3 → ℤ} : S.IsNegativeClass J F c k e A ↔
      ∃ (x : Fin k → ℝ) (u : ℂ → Phase),
        IsDisc (conormalCone K ∪ fibreCone p) J x u (c.cylinder false)
          (fun i => (e i).cylinder false) ∧ S.HasClasses u x (fun i => F (e i)) (F c) A :=
  .rfl

/-- Words without powers of `U` come from words with such powers. -/
theorem IsBuildingWord.exists_wordClass {X Y : Type} {g : Y → X}
    {discs : Y → ∀ k, (Fin k → Y) → (Fin (k + 1) → Fin 3 → ℤ) → Prop}
    {discs' : X → ∀ k, (Fin k → X) → (Fin (k + 1) → Fin 3 → ℤ) → Prop}
    (h : ∀ c k e A, discs c k e A → discs' (g c) k (fun i => g (e i)) A) {c : Y} {w : ChordWord X}
    (hw : IsBuildingWord ((MonoidHom.fst _ _).comp (wordClass X)) (fun x => chordLetter (g x)) discs
      c w) : ∃ m : ℤ, IsBuildingWord (wordClass X) (fun x => (chordLetter x, 1)) discs' (g c)
        (w, ofAdd m) := by
  induction hw with
  | letter c => exact ⟨0, .letter _⟩
  | @disc c k e A v mem word ih =>
    choose m hm using ih
    refine ⟨∑ j, A j 2 + ∑ i, m i, ?_⟩
    have h1 := IsBuildingWord.disc (h _ _ _ _ mem) hm
    rw [arcWord_wordClass] at h1
    exact h1

/-- The exponents of `U` in the word of a disc may be moved to the first arc. -/
theorem arcWord_eq_of_fst {X : Type} {k : ℕ} {A : Fin (k + 1) → Fin 3 → ℤ} {v : Fin k → ChordWord X}
    {m : ℤ} {w : ChordWord X}
    (hw : arcWord ((MonoidHom.fst _ _).comp (wordClass X)) A v = w) :
    ∃ A' : Fin (k + 1) → Fin 3 → ℤ, (∀ j, A' j 0 = A j 0 ∧ A' j 1 = A j 1) ∧
      (w, ofAdd m) = arcWord (wordClass X) A' fun i => (v i, 1) := by
  refine ⟨fun j => ![A j 0, A j 1, if j = 0 then m else 0], fun j => ⟨rfl, rfl⟩, ?_⟩
  have h1 := arcWord_wordClass (fun j => ![A j 0, A j 1, if j = 0 then m else 0]) v 0
  simp only [Pi.zero_apply, ofAdd_zero] at h1
  rw [h1, ← hw]
  refine Prod.ext rfl ?_
  simp

variable {S : LinkCoordinates K p}

/-- **The words of discs without positive punctures for near structures** are words of buildings,
up to powers of `U`. -/
theorem StructureTendsto.eventually_isBuildingWord_negative {R : ℝ}
    {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
    (hJ : StructureTendsto R J J₀) (hJn : ∀ n, IsCylindrical (J n)) (hJ₀ : IsCylindrical J₀)
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J₀ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (hR : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R) (h₀ : 0 ≤ R)
    (h : HasMorseLinkChords K p) {F : LinkChord K p → S.FramedChord}
    (hF : ∀ c, (F c).IsOver (c.cylinder false)) :
    ∀ᶠ n in atTop, ∀ (c : LinkChord K p) (k : ℕ) (e : Fin k → LinkChord K p)
      (A : Fin (k + 1) → Fin 3 → ℤ), S.IsNegativeClass (J n) F c k e A →
      ∃ A' : Fin (k + 1) → Fin 3 → ℤ, (∀ j, A' j 0 = A j 0 ∧ A' j 1 = A j 1) ∧
        IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1)) (S.IsNegativeClass J₀ F) c
          (arcWord (wordClass _) A' fun i => (chordLetter (e i), 1)) := by
  have hset := (hJ.isFamily hJn hJ₀).isSetting (by
    rintro T (hT | ⟨n, hT⟩)
    exacts [⟨hJ₀.congr hT.1, hT.2⟩, ⟨(hJn n).congr hT.1, hT.2⟩])
    ⟨⟨J₀, fun x => ‖x.2‖⁻¹⟩, .inl ⟨eqOn_refl _ _, eqOn_refl _ _⟩⟩
    (isLagrangianCone_union h.notMem) hR (finite_chord_union h) (Chord.isNondegenerate_union h)
  have h1 (n : ℤ) : (MonoidHom.fst _ _).comp (wordClass (LinkChord K p)) (ofAdd ![0, 0, n]) = 1 :=
    map_one Monoid.Coprod.inl
  filter_upwards [hJ.eventually_isBuildingWord (S := S) (F := fun c => F (Chord.linkEquiv.symm c))
    subset_rfl hR h₀ hJn hJ₀ hstd hset (Chord.isNondegenerate_union h)
    (fun c => hF (Chord.linkEquiv.symm c)) (κ := (MonoidHom.fst _ _).comp (wordClass _))
    (fun n w => h1 n ▸ Commute.one_left w) (.inl h1)
    fun x => chordLetter (Chord.linkEquiv.symm x)] with n hn c k e A hA
  obtain ⟨m, hm⟩ := (hn (.ofLinkChord c) k (fun i => .ofLinkChord (e i)) A hA).exists_wordClass
    (discs' := S.IsNegativeClass J₀ F) fun c k e A hA => hA
  obtain ⟨A', hA', h2⟩ := arcWord_eq_of_fst (m := m) (A := A) (v := fun i => chordLetter (e i)) rfl
  exact ⟨A', hA', h2 ▸ hm⟩

end KnotContact
