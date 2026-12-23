import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.PresentableTensor.Presented

/-!
# Presentations and equivalences of the source

Let `e : D ⟶ J` be an equivalence.  A generating map out of `D` gives one out of `J`, and a map out
of `J` is presented as soon as its restriction to `D` is.  So the source of a presentation may be
replaced by a small model of it.

See more: Lurie, *Higher topos theory*, Theorem 5.1.5.6 and Proposition 5.5.4.20.

## Main results

* `InfinityCat.IsGenerating.comp_of_isEquivalence`: generating maps.
* `InfinityCat.IsPresentedBy.of_comp_isEquivalence`: presented maps.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation
open InfinityCat.CatTransfer (isEquivalence_pre)

noncomputable section

namespace InfinityCat

variable {C D E J P : SSet.{u}}

/-- A generating map after an equivalence is generating. -/
theorem IsGenerating.comp_of_isEquivalence {g : J ⟶ D} (hg : IsEquivalence g) {y : D ⟶ P}
    (hy : IsGenerating.{w} y) : IsGenerating.{w} (g ≫ y) := fun E _ hE => by
  have h := (hy E hE).comp (isEquivalence_pre hg E).isFullEmbedding.1
  rwa [restrictionOn, Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map] at h

/-- Maps out of the source of an equivalence correspond to maps out of its target. -/
theorem natEquiv_comp_iff {e : D ⟶ J} {g : J ⟶ D} (h₁ : NatEquiv (e ≫ g) (𝟙 D))
    (h₂ : NatEquiv (g ≫ e) (𝟙 J)) {a : D ⟶ E} {b : J ⟶ E} :
    NatEquiv (g ≫ a) b ↔ NatEquiv a (e ≫ b) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := natEquiv_comp_right h₁ a
    rw [Category.assoc, Category.id_comp] at h'
    exact natEquiv_trans (natEquiv_symm h') (natEquiv_comp_left e h)
  · have h' := natEquiv_comp_right h₂ b
    rw [Category.assoc, Category.id_comp] at h'
    exact natEquiv_trans (natEquiv_comp_left g h) h'

/-- **Presentations and equivalences of the source.** -/
theorem IsPresentedBy.of_comp_isEquivalence {e : D ⟶ J} (he : IsEquivalence e) {i : J ⟶ C}
    {y : D ⟶ P} {S : P _⦋1⦌ → Prop} (h : IsPresentedBy.{w} (e ≫ i) y S) :
    ∃ z : J ⟶ P, IsPresentedBy.{w} i z S := by
  obtain ⟨hD, hJ, g, h₁, h₂⟩ := id he
  have hg : IsEquivalence g := ⟨hJ, hD, e, h₂.symm, h₁.symm⟩
  have heg := natEquiv_of_areNaturallyEquivalent h₁.symm
  have hge := natEquiv_of_areNaturallyEquivalent h₂
  have hi : NatEquiv (g ≫ e ≫ i) i := (natEquiv_comp_iff heg hge).2 ⟨Iso.refl _⟩
  refine ⟨g ≫ y, fun E _ hE => ?_, h.free.comp_of_isEquivalence hg, fun E _ hE f => ?_,
    fun E _ hE f => ?_⟩
  · exact (h.generating.comp_of_isEquivalence hg E hE).of_natEquiv
      (natEquiv_comp_left _ (natEquiv_pre hi E))
  · obtain ⟨F, hF, hFf⟩ := h.extends_ E hE (e ≫ f)
    exact ⟨F, hF, (Category.assoc g y F).symm ▸ (natEquiv_comp_iff heg hge).2 hFf⟩
  · refine Iff.trans ?_ ((h.mem_iff E hE (e ≫ f)).trans (forall₂_congr fun F _ => ?_))
    · simp only [mem_extendableMaps_iff, homOfVertex_diagramVertex_eq]
      refine exists_congr fun x => and_congr_right' ?_
      rw [Category.assoc, ← natEquiv_comp_iff heg hge]
      have h' := natEquiv_comp_right hi (homOfVertex x)
      simp only [Category.assoc] at h'
      exact ⟨natEquiv_trans h', natEquiv_trans (natEquiv_symm h')⟩
    · rw [Category.assoc, natEquiv_comp_iff heg hge]

end InfinityCat
