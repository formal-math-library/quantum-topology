import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Values of maps naturally equivalent over a base

## Main results

* `InfinityCat.AreNaturallyEquivalentOver.exists_iso_hoObj`: they are isomorphic in the fibres.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace InfinityCat

variable {C D S : SSet.{u}} {q : D ⟶ S}

/-- Maps naturally equivalent over the base have isomorphic values in the fibres. -/
theorem AreNaturallyEquivalentOver.exists_iso_hoObj {F G : C ⟶ D}
    (h : AreNaturallyEquivalentOver q F G) (a : C _⦋0⦌) {s : S _⦋0⦌}
    (y : (fibre q s : SSet.{u}) _⦋0⦌) (hy : y.1 = F.app _ a) :
    ∃ y' : (fibre q s : SSet.{u}) _⦋0⦌, y'.1 = G.app _ a ∧ Nonempty (hoObj y ≅ hoObj y') := by
  have := h.innerFibration
  obtain ⟨-, H, h₀, h₁, -, hk⟩ := h
  obtain ⟨e, he, hinv⟩ := hk a
  have hs : (F ≫ q).app _ a = s := by
    rw [NatTrans.comp_app_apply, ← hy]
    exact (vertex_mem_fibre_iff _ _ _).1 y.2
  have key : ∀ {t : S _⦋0⦌} (e : (fibre q t : SSet.{u}) _⦋1⦌), t = s →
      D.δ 1 e.1 = F.app _ a → D.δ 0 e.1 = G.app _ a → IsInvertibleEdge (Edge.mk' e) →
      ∃ y' : (fibre q s : SSet.{u}) _⦋0⦌, y'.1 = G.app _ a ∧
        Nonempty (hoObj y ≅ hoObj y') := by
    intro t e ht hsrc htgt hi
    subst ht
    obtain rfl : y = (fibre q t : SSet.{u}).δ 1 e := Subtype.ext (hy.trans hsrc.symm)
    have := quasicategory_fibre q t
    have := (isInvertibleEdge_iff_isIso_class (Edge.mk' e)).1 hi
    exact ⟨_, htgt, ⟨@asIso _ _ _ _ _ this⟩⟩
  exact key e hs (by rw [he, δ_one_component, h₀]) (by rw [he, δ_zero_component, h₁]) hinv

end InfinityCat

end
