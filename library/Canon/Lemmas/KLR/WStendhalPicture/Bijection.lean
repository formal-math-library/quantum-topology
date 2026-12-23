import Canon.Lemmas.KLR.WStendhalPicture.Span

/-!
# The `w`-Stendhal diagrams are the drawn diagrams up to isotopy

Reading a drawn `w`-Stendhal diagram gives a bijection from the isotopy classes of drawn diagrams to
the `w`-Stendhal diagrams.

## Main result

* `KLR.WStendhalPicture.exists_equiv`: the bijection.
-/

universe u

namespace KLR.WStendhalPicture

variable {I : Type u} {l : ℕ}

/-- **The `w`-Stendhal diagrams are the drawn diagrams up to isotopy.**  The triples along the
bottom and the top and the diagram between them correspond to the isotopy classes of pictures in the
strip, and the diagram of a class is the one that its pictures show. -/
theorem exists_equiv (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l)) (ν : Multiset I) :
    ∃ e : Quot (Isotopic (lam := lam) (w := w) (ν := ν)) ≃
        Σ (s : StendhalTriple (lam ∘ ⇑w⁻¹) ν) (t : StendhalTriple lam ν),
          WStendhalDiagram lam w s t,
      ∀ P s t (D : WStendhalDiagram lam w s t), e (Quot.mk _ P) = ⟨s, t, D⟩ ↔ P.Shows D := by
  refine ⟨.ofBijective (Quot.lift toIndex fun _ _ => isotopic_iff_toIndex_eq.1) ⟨?_, ?_⟩,
    fun P s t D => ⟨fun h => ?_, Shows.toIndex_eq⟩⟩
  · rintro ⟨P⟩ ⟨P'⟩ h
    exact Quot.sound (isotopic_iff_toIndex_eq.2 h)
  · rintro ⟨s, t, D⟩
    obtain ⟨P, hP⟩ := exists_picture D
    exact ⟨Quot.mk _ P, hP.toIndex_eq⟩
  · have key {x : WStendhalModule.Index lam w ν} (hx : P.toIndex = x) : P.Shows x.2.2 :=
      hx ▸ P.shows_toIndex
    exact key h

end KLR.WStendhalPicture
