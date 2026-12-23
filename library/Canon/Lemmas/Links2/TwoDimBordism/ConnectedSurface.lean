/-
Connected two-dimensional bordisms are classified by their ends and their genus.
-/
import Canon.Lemmas.Checks.BordismB.ConnectedSurface

/-!
# Connected surfaces with given ends

A connected two-dimensional bordism is determined, up to equivalence, by its ends and its genus.
The other lemmas count the components and add the genera of surfaces which are built by joining
circles one after another with pairs of pants, or by splitting them.

## Main results

* `Published2.TwoDimBordism.equiv_of_genus_eq`: connected bordisms with the same ends and the same
  genus are equivalent.
* `Published2.TwoDimBordism.mk_eq_iff_of_counts`: the bordisms which represent a connected class.
* `Published2.TwoDimBordism.counts_whiskerLeft_comp_pants`,
  `Published2.TwoDimBordism.counts_copants_comp_whiskerLeft`: one more circle at an end.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.TwoDimBordism

open BordismB ClosedOrientedManifold

variable {M N L : ClosedOrientedManifold 1}

/-- The genus of a connected bordism does not change when its incoming end is bent to the outgoing
side. -/
theorem genus_bendIn (W : BordismB M N) [ConnectedSpace W.carrier]
    (c : ConnectedComponents W.carrier) (c' : ConnectedComponents W.bendIn.carrier) :
    genus W.bendIn c' = genus W c := by
  have h' : ConnectedSpace W.bendIn.carrier := ‹ConnectedSpace W.carrier›
  obtain ⟨-, h₁, h₀⟩ := finrank_H1_of_connectedSpace W c
  obtain ⟨-, h₁', h₀'⟩ := finrank_H1_of_connectedSpace W.bendIn c'
  have hr : Fintype.card (ConnectedComponents M.reverse.carrier) =
      Fintype.card (ConnectedComponents M.carrier) := rfl
  have hs := card_circles_tensorObj N M.reverse
  have hz := card_circles_unit
  change Fintype.card (ConnectedComponents (N.sum M.reverse).carrier) = _ at hs
  change Fintype.card (ConnectedComponents (empty 1).carrier) = _ at hz
  rw [endCount_of_connectedSpace] at h₁ h₀ h₁' h₀'
  rw [hs, hz, hr] at h₁' h₀'
  change _ → Module.finrank ℤ (Bruschlinsky.H1 W.carrier) + 1 = _ at h₁'
  change _ → Module.finrank ℤ (Bruschlinsky.H1 W.carrier) = _ at h₀'
  omega

/-- **Connected surfaces are classified by their ends and their genus**: two connected bordisms of
dimension two with the same ends and the same genus are equivalent. -/
theorem equiv_of_genus_eq (W W' : BordismB M N) [ConnectedSpace W.carrier]
    [ConnectedSpace W'.carrier] (h : ∀ c c', genus W c = genus W' c') : W.Equiv W' := by
  have h₁ : ConnectedSpace W.bendIn.carrier := ‹ConnectedSpace W.carrier›
  have h₂ : ConnectedSpace W'.bendIn.carrier := ‹ConnectedSpace W'.carrier›
  refine equiv_of_bendIn_equiv (BordismB.equiv_of_genus_eq W.bendIn W'.bendIn fun c c' => ?_)
  rw [genus_bendIn W c c, genus_bendIn W' c' c']
  exact h c c'

/-- A bordism represents a connected class of genus `g` if and only if it is connected of genus
`g`. -/
theorem mk_eq_iff_of_counts {f : M ⟶ N} {g : ℕ} (h₁ : Hom.compCount f = 1)
    (h₂ : Hom.genusSum f = g) (W : BordismB M N) :
    Hom.mk W = f ↔ ConnectedSpace W.carrier ∧ ∀ c, genus W c = g := by
  have key : ∀ {W : BordismB M N}, Hom.mk W = f →
      ConnectedSpace W.carrier ∧ ∀ c, genus W c = g := by
    rintro W rfl
    have := connectedSpace_of_card_connectedComponents_eq_one W h₁
    refine ⟨this, fun c => ?_⟩
    rw [Hom.genusSum_mk, Fintype.sum_subsingleton _ c] at h₂
    exact h₂
  refine ⟨key, fun ⟨h₃, h₄⟩ => ?_⟩
  obtain ⟨V, hV⟩ := Hom.exists_rep f
  obtain ⟨h₅, h₆⟩ := key hV
  rw [← hV]
  exact Hom.mk_eq_mk (equiv_of_genus_eq W V fun c c' => (h₄ c).trans (h₆ c').symm)

/-- A composite of two classes is connected if the second one is connected and every component of
the first one contains an outgoing circle. -/
theorem compCount_comp_eq_one {W : BordismB M N} (hW : Function.Surjective W.compOut) {g : N ⟶ L}
    (hg : Hom.compCount g = 1) : Hom.compCount ((Hom.mk W : M ⟶ N) ≫ g) = 1 := by
  obtain ⟨V, rfl⟩ := Hom.exists_rep g
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W V
  have hcomp : ((Hom.mk W : M ⟶ N) ≫ (Hom.mk V : N ⟶ L) : M ⟶ L) = (Hom.mk X : M ⟶ L) :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  rw [hcomp, Hom.compCount_mk]
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.1 hg
  refine Fintype.card_eq_one_iff.2 ⟨hX.compMap (Sum.inr v₀), fun c => ?_⟩
  obtain ⟨v, rfl⟩ := hX.compMap_surjective c
  rcases v with v | v
  · obtain ⟨e, rfl⟩ := hW v
    rw [hX.compMap_edge]
    exact congrArg (fun v => hX.compMap (Sum.inr v)) (hv₀ _)
  · exact congrArg (fun v => hX.compMap (Sum.inr v)) (hv₀ _)

/-- Every component of a connected bordism with a nonempty outgoing end contains an outgoing
circle. -/
theorem surjective_compOut {W : BordismB M N} (h : Hom.compCount (Hom.mk W : M ⟶ N) = 1)
    (hN : 0 < Fintype.card (ConnectedComponents N.carrier)) : Function.Surjective W.compOut := by
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.1 h
  obtain ⟨a⟩ := Fintype.card_pos_iff.1 hN
  exact fun c => ⟨a, (hv₀ _).trans (hv₀ c).symm⟩

/-- A connected surface with one outgoing circle, joined with one more circle by a pair of pants, is
connected and has the same genus. -/
theorem counts_whiskerLeft_comp_pants {f : M ⟶ circle} (h : Hom.compCount f = 1) :
    Hom.compCount ((circle ◁ f) ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle)) = 1 ∧
      Hom.genusSum ((circle ◁ f) ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle)) =
        Hom.genusSum f := by
  have hpos : 0 < Fintype.card (ConnectedComponents circle.carrier) := by
    rw [card_circles_circle]
    exact one_pos
  have hc : Hom.compCount ((circle ◁ f) ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle)) = 1 := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    exact compCount_comp_eq_one (W := (cylinder circle).sum W)
      (surjective_compIn_sum (W := (cylinder circle).reverse) (W' := W.reverse)
        (surjective_compOut ((Hom.compCount_id circle).trans card_circles_circle) hpos)
        (surjective_compOut h hpos)) compCount_mk_pants
  refine ⟨hc, ?_⟩
  have h₀ := Hom.genusSum_comp (circle ◁ f) (Hom.mk pants : circle ⊗ circle ⟶ circle)
  have h₁ := Hom.genusSum_tensorHom (𝟙 circle) f
  have h₂ := Hom.compCount_tensorHom (𝟙 circle) f
  rw [id_tensorHom] at h₁ h₂
  rw [hc, h₁, h₂, h, Hom.genusSum_id, Hom.compCount_id, card_circles_tensorObj,
    card_circles_circle, compCount_mk_pants, genusSum_mk_pants] at h₀
  omega

/-- One circle split off by a reversed pair of pants from the incoming circle of a connected
surface: the result is connected, it has an incoming circle, and the genus is the same. -/
theorem counts_copants_comp_whiskerLeft {f : circle ⟶ M} (h : Hom.IsInSurjective f)
    (h' : Hom.compCount f = 1) :
    Hom.IsInSurjective ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫ (circle ◁ f)) ∧
      Hom.compCount ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫ (circle ◁ f)) = 1 ∧
      Hom.genusSum ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫ (circle ◁ f)) =
        Hom.genusSum f := by
  have hs : Hom.IsInSurjective (circle ◁ f) := by
    rw [← id_tensorHom]
    exact (Hom.isInSurjective_id circle).tensorHom h
  have hc := Hom.compCount_comp_eq_one compCount_mk_copants hs
  refine ⟨isInSurjective_mk_copants.comp hs, hc, ?_⟩
  have h₀ := Hom.genusSum_comp (Hom.mk copants : circle ⟶ circle ⊗ circle) (circle ◁ f)
  have h₁ := Hom.genusSum_tensorHom (𝟙 circle) f
  have h₂ := Hom.compCount_tensorHom (𝟙 circle) f
  rw [id_tensorHom] at h₁ h₂
  rw [hc, h₁, h₂, h', Hom.genusSum_id, Hom.compCount_id, card_circles_tensorObj,
    card_circles_circle, compCount_mk_copants, genusSum_mk_copants] at h₀
  omega

end Published2.TwoDimBordism
