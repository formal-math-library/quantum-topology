import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.RightOrthogonalEquivalence

/-!
# Functors carried along equivalences

Let `Ψ : I ⟶ Q` and `Φ : J ⟶ R` be equivalences.  A functor from `Q` to `R` that preserves small
colimits and carries one right orthogonal to another gives a functor from `I` to `J` that does so.

## Main result

* `InfinityCat.exists_areNaturallyEquivalent_comp`
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {I J Q R : SSet.{u}} {Ψ : I ⟶ Q} {Φ : J ⟶ R}

/-- A continuous functor is carried along equivalences, with the coconnective objects that it
keeps. -/
theorem exists_areNaturallyEquivalent_comp (hΨ : IsEquivalence Ψ) (hΦ : IsEquivalence Φ) {G : Q ⟶ R}
    (hG : SSet.PreservesSmallColimits.{w} G) {S : Set (Q _⦋0⦌)} {T : Set (R _⦋0⦌)}
    (hS : ∀ {x y : Q _⦋0⦌}, Nonempty (hoObj x ≅ hoObj y) → x ∈ S → y ∈ S)
    (hT : ∀ {x y : R _⦋0⦌}, Nonempty (hoObj x ≅ hoObj y) → x ∈ T → y ∈ T)
    (h : ∀ x ∈ rightOrthogonal Q S, G.app _ x ∈ rightOrthogonal R T) :
    ∃ F : I ⟶ J, (SSet.PreservesSmallColimits.{w} F ∧ ∀ x ∈ rightOrthogonal I {x | Ψ.app _ x ∈ S},
      F.app _ x ∈ rightOrthogonal J {y | Φ.app _ y ∈ T}) ∧
        AreNaturallyEquivalent (Ψ ≫ G) (F ≫ Φ) := by
  obtain ⟨_, _, -⟩ := id hΨ
  obtain ⟨_, _, K, h₁, h₂⟩ := id hΦ
  have hK : IsEquivalence K := ⟨inferInstance, inferInstance, Φ, h₂.symm, h₁.symm⟩
  have hK' (y) : Nonempty (hoObj (Φ.app _ (K.app _ y)) ≅ hoObj y) :=
    nonempty_hoObj_iso_of_areNaturallyEquivalent h₂ y
  refine ⟨Ψ ≫ G ≫ K, ⟨PresentableObj.preservesSmallColimits_comp hΨ.preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp hG hK.preservesSmallColimits), fun x hx => ?_⟩, ?_⟩
  · refine (hK.mem_rightOrthogonal_iff (P := T) (fun y => ⟨hT (hK' y), hT ⟨(hK' y).some.symm⟩⟩)
      (fun i => hT ⟨(hoFunctor.map Φ).toFunctor.mapIso i.some⟩) _).2
        (h _ ((hΨ.mem_rightOrthogonal_iff (fun _ => Iff.rfl) hS x).2 hx))
  · have e := h₂.comp_left (Ψ ≫ G)
    simp only [Category.assoc, Category.comp_id] at e ⊢
    exact e.symm

end InfinityCat
