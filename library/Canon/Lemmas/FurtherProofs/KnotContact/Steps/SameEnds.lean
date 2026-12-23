/-
Official discs with the same ends, for converging structures.
-/
import Canon.Lemmas.KnotContact.StandardRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilySetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.OnePuncture
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.OntoWithVariations
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderMaps

/-!
# Discs with the same ends

Cylindrical structures that converge form one setting of compactness with their limit, and official
discs for them that have the same ends are discs of this setting with the same cylinders.

## Main definitions

* `KnotContact.LinkDisc.HasSameEnds D E`: discs with the same chords at their punctures.

## Main results

* `KnotContact.StructureTendsto.exists_isSetting`: the setting.
* `KnotContact.LinkDisc.HasSameEnds.halfMap_mem`: the discs as maps of the open half plane.
-/

open Set Filter Topology UpperHalfPlane
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {R : ℝ} {T : Target}

/-- The setting of compactness for converging structures. -/
theorem StructureTendsto.exists_isSetting {J : ℕ → Phase → Phase →L[ℝ] Phase}
    (hlim : StructureTendsto R J J₀) (hJ₀ : IsAdmissible J₀) (hJ : ∀ m, IsAdmissible (J m))
    (hnd : HasMorseLinkChords K p) :
    let 𝒯 := {T | T ∈ cylindricalTargets J₀ ∨ ∃ n, T ∈ cylindricalTargets (J n)}
    let L := conormalCone K ∪ fibreCone p
    ∃ R' : ℝ, 0 ≤ R' ∧ (∀ x ∈ L, ‖x.1‖ ≤ R') ∧
      (∀ x : Phase, x.2 ≠ 0 → R' < ‖x.1‖ → ∀ v : Phase,
        J₀ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) ∧
      (∀ n, ∀ x : Phase, x.2 ≠ 0 → R' < ‖x.1‖ → ∀ v : Phase,
        J n x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) ∧
      IsFamily 𝒯 ∧ IsSetting 𝒯 L R' (chordCylinders L) := by
  intro 𝒯 L
  obtain ⟨R₁, hR₁⟩ := exists_norm_fst_le K p
  obtain ⟨R₂, hR₂⟩ := hJ₀.2
  obtain ⟨R', hR'R, hR'R₁, hR'R₂, hR'0⟩ : ∃ R', R ≤ R' ∧ R₁ ≤ R' ∧ R₂ ≤ R' ∧ 0 ≤ R' :=
    ⟨max (max R R₁) (max R₂ 0), by simp⟩
  have hstd₀ : ∀ x : Phase, x.2 ≠ 0 → R' < ‖x.1‖ → ∀ v : Phase,
      J₀ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)) := fun x hx hxR => hR₂ x hx (hR'R₂.trans hxR.le)
  have hRL : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R' := fun x hx => (hR₁ x hx).trans hR'R₁
  have h𝒯 : IsFamily 𝒯 := hlim.isFamily (fun n => (hJ n).1) hJ₀.1
  refine ⟨R', hR'0, hRL, hstd₀, fun n x hx hxR v => ?_, h𝒯, h𝒯.isSetting ?_
    ⟨⟨J₀, fun x => ‖x.2‖⁻¹⟩, Or.inl ⟨eqOn_refl _ _, eqOn_refl _ _⟩⟩
    (isLagrangianCone_union hnd.notMem) hRL (finite_chord_union hnd)
      (Chord.isNondegenerate_union hnd)⟩
  · rw [hlim.far n x hx (hR'R.trans hxR.le), hstd₀ x hx hxR]
  · rintro T (hT | ⟨n, hT⟩)
    exacts [⟨hJ₀.1.congr hT.1, hT.2⟩, ⟨(hJ n).1.congr hT.1, hT.2⟩]

namespace LinkDisc

/-- The discs `D` and `E` have the same chords with the same signs at their punctures. -/
def HasSameEnds (D : LinkDisc K p J₀) (E : LinkDisc K p J₁) : Prop :=
  D.top = E.top ∧ ∃ h : D.arity = E.arity, ∀ i,
    D.chord i = E.chord (i.cast h) ∧ D.isPositive i = E.isPositive (i.cast h)

/-- Discs with the ends of `D` as maps of the open half plane. -/
theorem HasSameEnds.halfMap_mem {D : LinkDisc K p J₀} {E : LinkDisc K p J₁} (h : E.HasSameEnds D)
    (hT : T ∈ cylindricalTargets J₁) (h₀ : 0 ≤ R)
    (hR : ∀ z ∈ conormalCone K ∪ fibreCone p, ‖z.1‖ ≤ R)
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J₁ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) :
    E.isDisc.halfMap ∈ cylinderMaps T (conormalCone K ∪ fibreCone p) R (chordCylinders _)
      (.ofLinkChord D.top, false) fun i => (.ofLinkChord (D.chord i), D.isPositive i) := by
  obtain ⟨k, x, hx, s, u, c, a, h0, h1, h2, h3, h4, h5, h6, h7⟩ := E
  obtain ⟨l, x', hx', s', u', c', a', h0', h1', h2', h3', h4', h5', h6', h7'⟩ := D
  obtain ⟨h8, h9, h10⟩ := h
  obtain rfl : k = l := h9
  obtain rfl : c = c' := h8
  obtain rfl : a = a' := funext fun i => (h10 i).1
  obtain rfl : s = s' := funext fun i => (h10 i).2
  refine ⟨x, u, hx, ⟨hx.injective, Finset.univ.image x,
    Function.extend x (fun i => (.ofLinkChord (a i), s i)) fun _ => (.ofLinkChord c, false),
    by simp, fun i => hx.injective.extend_apply _ _ i, hasCylinderEnds_of_isDisc hT hR h₀ hstd
      (LinkDisc.isDisc ⟨k, x, hx, s, u, c, a, h0, h1, h2, h3, h4, h5, h6, h7⟩)
      fun i => hx.injective.extend_apply _ _ i⟩, fun z => rfl⟩

end LinkDisc

end KnotContact

end
