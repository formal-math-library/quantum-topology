import Canon.Lemmas.Jacobi.Forest.PolarTreeMap
import Canon.Lemmas.Jacobi.Forest.Rooted
import Canon.Lemmas.Jacobi.StackRestrict
import Canon.Lemmas.Kontsevich.Milnor.LogTreeAssembly

/-!
# Gluing the root of a tree back into a forest

A diagram with free legs and without cycles is a forest. Reading the tree of one of its legs `l`
from `l` gives a Lie word in the colours of the other legs of the tree; the rooted tree of this
word, with a root of the colour of `l`, is the tree again, and its disjoint union with the other
trees is the forest. This file states this for the gluing map

  `glue j : L ⊗ Q → Q`,  `w ⊗ [E] ↦ [rooted tree of w with a root of colour j, and E]`,

where `L` is the free Lie algebra on the colours and `Q` the space of diagrams with free legs
modulo the diagrams with a cycle.

## Main definitions

* `Jacobi.TangleSpace.stackQuot`: the stacking product with a fixed element, on the quotient by
  the diagrams with a cycle.
* `Jacobi.Forest.glue k S j`: the gluing map.

## Main results

* `Jacobi.Forest.stack_rootedLift_word`: the rooted tree of the word read from a leg of a forest,
  stacked with the forest without the tree of this leg, is the forest.
* `Jacobi.Forest.sum_glue_word`: summed over the legs, this gives the forest as many times as it
  has legs.
* `Jacobi.Forest.sum_glue_polarTreeMap`: the gluing maps after the polarised tree maps, summed
  over the colours, multiply the class of a diagram by the number of its legs.
* `Jacobi.Forest.glue_of_tmul_mk_of`: the rooted tree of a letter `j` with a root of colour `j`
  is a strut with both legs of colour `j`.
-/

noncomputable section

open TensorProduct

namespace Jacobi

open Diagram

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
  (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)

/-- The stacking product with a fixed element on the left, on the quotient of the space of
diagrams by the diagrams with a cycle: the diagrams with a cycle span an ideal. -/
def stackQuot : TangleSpace k κ →ₗ[k]
    (TangleSpace k κ ⧸ cyclePart k κ) →ₗ[k] TangleSpace k κ ⧸ cyclePart k κ :=
  (cyclePart k κ).mapQLinear (cyclePart k κ) ∘ₗ
    (stack k κ hκ).codRestrict ((cyclePart k κ).compatibleMaps (cyclePart k κ))
      fun x _ hy => stack_mem_cyclePart_right hκ x hy

variable {k κ}

end TangleSpace

namespace TangleDiagram

variable {S : Type}

/-- The vertices and legs of the component of a leg form a union of components. -/
theorem isPart_linked (D : TangleDiagram S) (l : D.L) :
    D.IsPart fun a => D.graph.Linked (Sum.inr l) a := fun x =>
  ⟨fun h => h.trans (D.graph.linked_pair x).symm, fun h => h.trans (D.graph.linked_pair x)⟩

/-- The component of a leg of a diagram without cycles is a tree. -/
theorem isTree_restrict_linked (D : TangleDiagram S) (hD : ¬ D.graph.HasCycle) (l : D.L)
    (P : D.V ⊕ D.L → Prop) [DecidablePred P] (hP : D.IsPart P)
    (hPl : ∀ a, P a ↔ D.graph.Linked (Sum.inr l) a) : (D.restrict P hP).IsTree := by
  refine ⟨⟨⟨Sum.inr ⟨l, (hPl _).mpr (Linked.refl _ _)⟩⟩, fun a b => ?_⟩,
    fun h => hD ((D.isReadingMap_partIncl P hP).hasCycle h)⟩
  have h : D.graph.Linked (D.partNode P a) (D.partNode P b) :=
    ((hPl _).mp (D.partNode_mem P a)).symm.trans ((hPl _).mp (D.partNode_mem P b))
  obtain ⟨b', hb', hab⟩ := D.linked_restrictGraph P hP h a rfl
  have hinj : Function.Injective (D.partNode P) :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  exact hinj hb' ▸ hab

/-- A leg of a union of components sits at the site at which it sits in the diagram. -/
theorem site_restrict (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) [DecidablePred P]
    (hP : D.IsPart P) (x : (D.restrict P hP).L) : (D.restrict P hP).site x = D.site x.1 :=
  (D.restrict P hP).site_eq_of_mem ((D.mem_restrict_legs P hP).mpr (D.mem_legs_site x.1))

/-- The word read from a leg of a union of components of a diagram without cycles is the word
read from this leg in the diagram. -/
theorem word_restrict (D : TangleDiagram S) (hD : ¬ D.graph.HasCycle) (P : D.V ⊕ D.L → Prop)
    [DecidablePred P] (hP : D.IsPart P) (R : Type*) [CommRing R] (x : (D.restrict P hP).L) :
    (D.restrict P hP).graph.word R (D.restrict P hP).site (Sum.inr x)
      = D.graph.word R D.site (Sum.inr x.1) := by
  have hs : (D.restrict P hP).site = D.site ∘ Subtype.val :=
    funext fun y => D.site_restrict P hP y
  rw [hs]
  exact ((D.isReadingMap_partIncl P hP).word hD R D.site (Sum.inr x)).symm

/-- The sites share out the legs of a diagram. -/
theorem sum_length_legs [Fintype S] (D : TangleDiagram S) :
    ∑ j, (D.legs j).length = Fintype.card D.L := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := D.site) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← List.toFinset_card_of_nodup (D.legs_nodup j)]
  congr 1
  ext l
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => D.site_eq_of_mem h, fun h => h ▸ D.mem_legs_site l⟩

end TangleDiagram

namespace Forest

open TangleDiagram TangleSpace

variable (k : Type*) [Field k] [CharZero k] (S : Type) [DecidableEq S]

/-- Gluing the root back into a forest: the tensor `w ⊗ [E]` of a Lie word and of a class of
diagrams with free legs modulo the diagrams with a cycle goes to the class of the disjoint union
of `E` and of the rooted tree of `w` with a root of the colour `j`. -/
def glue (j : S) :
    FreeLieAlgebra k S ⊗[k] (TangleSpace k (fun _ : S => SiteKind.asterisk) ⧸
        cyclePart k (fun _ : S => SiteKind.asterisk)) →ₗ[k]
      TangleSpace k (fun _ : S => SiteKind.asterisk) ⧸
        cyclePart k (fun _ : S => SiteKind.asterisk) :=
  TensorProduct.lift
    (stackQuot k (fun _ : S => SiteKind.asterisk) (fun _ => Or.inr rfl) ∘ₗ rootedLift k S j)

variable {k S}

/-- The gluing map on a pure tensor. -/
theorem glue_tmul_mk (j : S) (w : FreeLieAlgebra k S)
    (x : TangleSpace k (fun _ : S => SiteKind.asterisk)) :
    glue k S j (w ⊗ₜ[k] (cyclePart k (fun _ : S => SiteKind.asterisk)).mkQ x)
      = (cyclePart k (fun _ : S => SiteKind.asterisk)).mkQ
        (stack k (fun _ : S => SiteKind.asterisk) (fun _ => Or.inr rfl) (rootedLift k S j w) x) :=
  rfl

/-- **A forest from one of its legs.** In a diagram with free legs and without cycles, the
rooted tree of the word read from a leg `l`, with a root of the colour of `l`, is the component
of `l`; stacked with the other components it gives the diagram. The other components are given
as the restriction to any set `R` of vertices and legs that is the complement of the component
of `l`. -/
theorem stack_rootedLift_word {D : TangleDiagram S} (hD : ¬ D.graph.HasCycle) (l : D.L)
    (R : D.V ⊕ D.L → Prop) [DecidablePred R] (hR : D.IsPart R)
    (hRl : ∀ a, R a ↔ ¬ D.graph.Linked (Sum.inr l) a) :
    stack k (fun _ : S => SiteKind.asterisk) (fun _ => Or.inr rfl)
        (rootedLift k S (D.site l) (D.graph.word k D.site (Sum.inr l)))
        (of k (fun _ : S => SiteKind.asterisk) (D.restrict R hR))
      = of k (fun _ : S => SiteKind.asterisk) D := by
  classical
  have hP := D.isPart_linked l
  have hK := D.isTree_restrict_linked hD l _ hP fun _ => Iff.rfl
  have h1 := rootedLift_word (k := k) hK ⟨l, Linked.refl _ _⟩
  have e1 : (D.restrict _ hP).site ⟨l, Linked.refl _ _⟩ = D.site l := D.site_restrict _ hP _
  have e2 : (D.restrict _ hP).graph.word k (D.restrict _ hP).site
      (Sum.inr ⟨l, Linked.refl _ _⟩) = D.graph.word k D.site (Sum.inr l) :=
    D.word_restrict hD _ hP k _
  rw [e1, e2] at h1
  rw [h1, stack_of_of]
  exact (of_iso (iso_stack_restrict_restrict (fun _ => rfl) D _ R hP hR hRl)).symm

/-- The gluing map on the word read from a leg of a forest and the forest without the tree of
this leg gives the forest. -/
theorem glue_word_tmul {D : TangleDiagram S} (hD : ¬ D.graph.HasCycle) (l : D.L)
    (R : D.V ⊕ D.L → Prop) [DecidablePred R] (hR : D.IsPart R)
    (hRl : ∀ a, R a ↔ ¬ D.graph.Linked (Sum.inr l) a) :
    glue k S (D.site l) (D.graph.word k D.site (Sum.inr l) ⊗ₜ[k]
        (cyclePart k (fun _ : S => SiteKind.asterisk)).mkQ
          (of k (fun _ : S => SiteKind.asterisk) (D.restrict R hR)))
      = (cyclePart k (fun _ : S => SiteKind.asterisk)).mkQ
        (of k (fun _ : S => SiteKind.asterisk) D) := by
  rw [glue_tmul_mk, stack_rootedLift_word hD l R hR hRl]

/-- The gluing map on the word read from a leg of a forest and the components of the forest
away from this leg gives the forest. -/
theorem glue_word_tmul_away {D : TangleDiagram S} (hD : ¬ D.graph.HasCycle) (l : D.L) :
    glue k S (D.site l) (D.graph.word k D.site (Sum.inr l) ⊗ₜ[k]
        (cyclePart k (fun _ : S => SiteKind.asterisk)).mkQ
          (of k (fun _ : S => SiteKind.asterisk) (D.away (· = l))))
      = (cyclePart k (fun _ : S => SiteKind.asterisk)).mkQ
        (of k (fun _ : S => SiteKind.asterisk) D) := by
  refine @glue_word_tmul k _ _ S _ D hD l (fun a => D.Touches (· = l) a = False) _
    ((D.isNodeColoring_touches (· = l)).isPart False) fun a => ?_
  rw [eq_iff_iff, iff_false]
  refine not_congr ⟨?_, fun h => ⟨l, rfl, h.symm⟩⟩
  rintro ⟨l', rfl, h⟩
  exact h.symm

/-- **Gluing the roots back.** For a diagram with free legs and without cycles, the sum over its
legs of the gluing map on the word read from the leg and the components away from the leg is
the class of the diagram, as many times as it has legs. -/
theorem sum_glue_word [Fintype S] {D : TangleDiagram S} (hD : ¬ D.graph.HasCycle) :
    ∑ j, ((D.legs j).map fun l => glue k S j (D.graph.word k D.site (Sum.inr l) ⊗ₜ[k]
        (cyclePart k (fun _ : S => SiteKind.asterisk)).mkQ
          (of k (fun _ : S => SiteKind.asterisk) (D.away (· = l))))).sum
      = (Fintype.card D.L : k) • (cyclePart k (fun _ : S => SiteKind.asterisk)).mkQ
        (of k (fun _ : S => SiteKind.asterisk) D) := by
  have h : ∀ j, ((D.legs j).map fun l => glue k S j (D.graph.word k D.site (Sum.inr l) ⊗ₜ[k]
        (cyclePart k (fun _ : S => SiteKind.asterisk)).mkQ
          (of k (fun _ : S => SiteKind.asterisk) (D.away (· = l))))).sum
      = ((D.legs j).length : k) • (cyclePart k (fun _ : S => SiteKind.asterisk)).mkQ
        (of k (fun _ : S => SiteKind.asterisk) D) := by
    intro j
    rw [Nat.cast_smul_eq_nsmul k, ← List.sum_replicate, ← List.map_const']
    refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
    rw [← D.site_eq_of_mem hl]
    exact glue_word_tmul_away hD l
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_smul, ← Nat.cast_sum, D.sum_length_legs]

/-- The gluing map on a letter `j` with a root of the colour `j` adds a strut with both legs of
the colour `j`. -/
theorem glue_of_tmul_mk_of (j : S) (E : TangleDiagram S) :
    glue k S j (FreeLieAlgebra.of k j ⊗ₜ[k]
        (cyclePart k (fun _ : S => SiteKind.asterisk)).mkQ
          (of k (fun _ : S => SiteKind.asterisk) E))
      = (cyclePart k (fun _ : S => SiteKind.asterisk)).mkQ
        (of k (fun _ : S => SiteKind.asterisk) ((SmallDiagram.strandChord j j).stack E)) := by
  rw [glue_tmul_mk, rootedLift_of, stack_of_of]

/-- **Gluing after polarising.** Modulo the diagrams with a cycle, the gluing maps applied to
the polarised tree maps of the class of a diagram, summed over the colours, give the class as
many times as the diagram has legs. -/
theorem sum_glue_polarTreeMap {m : ℕ} (D : TangleDiagram (Fin m)) :
    ∑ j, glue k (Fin m) j (polarTreeMap k m j (of k (fun _ : Fin m => SiteKind.asterisk) D))
      = (Fintype.card D.L : k) • (cyclePart k (fun _ : Fin m => SiteKind.asterisk)).mkQ
        (of k (fun _ : Fin m => SiteKind.asterisk) D) := by
  by_cases hD : D.graph.HasCycle
  · have h0 : (cyclePart k (fun _ : Fin m => SiteKind.asterisk)).mkQ
        (of k (fun _ : Fin m => SiteKind.asterisk) D) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨D, hD, rfl⟩)
    rw [h0, smul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [polarTreeMap_of, if_pos hD, map_zero]
  · rw [← sum_glue_word hD]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [polarTreeMap_of, if_neg hD, map_list_sum, List.map_map]
    rfl

end Forest

end Jacobi

end
