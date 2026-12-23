import Canon.KLR.WStendhalSpan.FreeModule
import Canon.Lemmas.KLR.WStendhalPicture.Stack
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The span of the drawn `w`-Stendhal diagrams

The formal combinations of drawn `w`-Stendhal diagrams up to isotopy are the elements of the free
module on the `w`-Stendhal diagrams.

## Main definitions

* `KLR.WStendhalPicture.Span k lam w ν`: the formal combinations of pictures up to isotopy.
* `KLR.WStendhalPicture.spanEquiv`: reading the pictures is an isomorphism to the module
  `KLR.WStendhalModule k lam w ν`.
-/

universe u v

namespace KLR.WStendhalPicture

open WStendhalModule (Index)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}
  {P P' : WStendhalPicture lam w ν}

/-- The triples at the bottom and at the top of a picture and the diagram that it shows. -/
noncomputable def toIndex (P : WStendhalPicture lam w ν) : Index lam w ν :=
  ⟨(P.row 0).triple P.label, (P.row 1).triple P.label, (P.exists_shows rfl rfl).choose⟩

theorem shows_toIndex (P : WStendhalPicture lam w ν) : P.Shows P.toIndex.2.2 :=
  (P.exists_shows rfl rfl).choose_spec

theorem Shows.toIndex_eq {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    {D : WStendhalDiagram lam w s t} (h : P.Shows D) : P.toIndex = ⟨s, t, D⟩ := by
  obtain rfl : (P.row 0).triple P.label = s := congrArg (StendhalTriple.relabel _) h.1
  obtain rfl : (P.row 1).triple P.label = t := h.2.1
  have h' := (P.shows_toIndex.isotopic_iff h).1 ((h.isotopic_iff h).2 rfl)
  exact congrArg (fun D => (⟨_, _, D⟩ : Index lam w ν)) h'

/-- Isotopic pictures have the same labels and the same rows at the bottom and at the top. -/
theorem Isotopic.row_eq (h : P.Isotopic P') :
    P'.label = P.label ∧ P'.row 0 = P.row 0 ∧ P'.row 1 = P.row 1 := by
  obtain ⟨L, hL⟩ := P.exists_weaklyReads
  obtain ⟨L', hL'⟩ := P'.exists_weaklyReads
  obtain ⟨h1, h2, h3⟩ := (hL.isotopic_iff hL').1 h
  refine ⟨h1, h2, ?_⟩
  obtain ⟨E', hE'⟩ := hL'.exists_run
  rw [h1, h2] at hE'
  have key : ∀ {M}, Relation.ReflTransGen StrandRow.Swap (L.map Prod.snd) M →
      ∃ E, WStrandRow.Run P.label (P.row 0) M E (P.row 1) := fun hM => by
    induction hM with
    | refl => exact hL.exists_run
    | tail _ hM ih =>
      obtain ⟨E, hE⟩ := ih
      obtain ⟨E₁, hE₁, -⟩ := hE.swap hM
      exact ⟨E₁, hE₁⟩
  obtain ⟨E, hE⟩ := key (StrandRow.swaps_of_filter_eq h3)
  exact (hE'.unique hE).2

/-- Pictures are isotopic exactly when they have the same triples and show the same diagram. -/
theorem isotopic_iff_toIndex_eq : P.Isotopic P' ↔ P.toIndex = P'.toIndex := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h.row_eq
    obtain ⟨D, hD⟩ := P'.exists_shows (s := P.toIndex.1) (t := P.toIndex.2.1)
      (by rw [h1, h2]; rfl) (by rw [h1, h3]; rfl)
    rw [hD.toIndex_eq, ← (P.shows_toIndex.isotopic_iff hD).1 h]
  · intro h
    have key : ∀ {x : Index lam w ν}, P'.toIndex = x → P'.Shows x.2.2 :=
      fun h => h ▸ P'.shows_toIndex
    exact (P.shows_toIndex.isotopic_iff (key h.symm)).2 rfl

/-- The formal combinations of drawn `w`-Stendhal diagrams up to isotopy. -/
abbrev Span (k : Type v) [CommRing k] {l : ℕ} (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l))
    (ν : Multiset I) : Type (max u v) :=
  Quot (Isotopic (lam := lam) (w := w) (ν := ν)) →₀ k

variable (k : Type v) [CommRing k]

/-- The picture `P`, up to isotopy. -/
noncomputable def draw (P : WStendhalPicture lam w ν) : Span k lam w ν :=
  Finsupp.single (Quot.mk _ P) 1

/-- **The span of the `w`-Stendhal diagrams** is the span of the pictures. -/
noncomputable def spanEquiv (k : Type v) [CommRing k] {l : ℕ} (lam : Fin l → I → ℕ)
    (w : Equiv.Perm (Fin l)) (ν : Multiset I) : Span k lam w ν ≃ₗ[k] WStendhalModule k lam w ν :=
  Finsupp.domLCongr (Equiv.ofBijective
    (Quot.lift toIndex fun _ _ => isotopic_iff_toIndex_eq.1) ⟨fun x y => by
      induction x using Quot.ind
      induction y using Quot.ind
      exact fun h => Quot.sound (isotopic_iff_toIndex_eq.2 h), fun ⟨_, _, D⟩ => by
      obtain ⟨P, hP⟩ := exists_picture D
      exact ⟨Quot.mk _ P, hP.toIndex_eq⟩⟩)

/-- A picture goes to the diagram that it shows. -/
theorem spanEquiv_draw {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    {D : WStendhalDiagram lam w s t} (h : P.Shows D) :
    spanEquiv k lam w ν (draw k P) = WStendhalModule.of ⟨s, t, D⟩ :=
  (Finsupp.domLCongr_single _ _ _).trans (congrArg (Finsupp.single · 1) h.toIndex_eq)

end KLR.WStendhalPicture
