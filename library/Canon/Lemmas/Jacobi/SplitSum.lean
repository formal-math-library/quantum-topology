import Canon.Lemmas.Jacobi.PartSumIso
import Canon.Lemmas.Jacobi.PartSumSwap
import Canon.Lemmas.Jacobi.TangleSpace

/-!
# Sums over the splittings of a Jacobi diagram in two parts

A colouring of the vertices and legs of a diagram with the colours `0` and `1` that is constant
along the edges splits the diagram in two parts, each a union of connected components of the
graph. For a bilinear map `β` on the space of diagrams, the split sum of a diagram is the sum,
over these colourings, of the values of `β` on the classes of the two parts. For the tensor
product in the place of `β` this is the coproduct of the diagram.

The split sum takes equal values on identified diagrams and respects the AS and IHX relations:
the diagrams of a relation have the same colourings, the part that contains the vertices of the
relation runs through the diagrams of the same relation, and the other part is the same in all
of them.

## Main definitions and results

* `Jacobi.TangleDiagram.splitSum β D`: the split sum.
* `Jacobi.TangleDiagram.splitSum_flip`: it is symmetric in the two parts.
* `Jacobi.TangleDiagram.splitSum_iso`, `splitSum_swapSlots`, `splitSum_ihx`: it is compatible
  with the relations.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- The restriction of a diagram to a part does not depend on the way in which the part is
described. -/
theorem restrict_congr (D : TangleDiagram S) {P Q : D.V ⊕ D.L → Prop} [iP : DecidablePred P]
    [iQ : DecidablePred Q] (hP : D.IsPart P) (hQ : D.IsPart Q) (h : ∀ a, P a ↔ Q a) :
    D.restrict P hP = D.restrict Q hQ := by
  obtain rfl : P = Q := funext fun a => propext (h a)
  cases Subsingleton.elim iP iQ
  rfl

/-- A colouring followed by an injective map of the colours is constant along the edges
exactly if the colouring is. -/
theorem isNodeColoring_comp_iff_of_injective (D : TangleDiagram S) {ι ι' : Type*} {σ : ι → ι'}
    (hσ : Function.Injective σ) (c : D.V ⊕ D.L → ι) :
    D.IsNodeColoring (fun a => σ (c a)) ↔ D.IsNodeColoring c :=
  ⟨fun h x => hσ (h x), fun h x => congrArg σ (h x)⟩

/-- The part of the colour `σ i` for a colouring followed by an injective map `σ` of the
colours is the part of the colour `i`. -/
theorem part_comp_of_injective (D : TangleDiagram S) {ι ι' : Type*} [DecidableEq ι]
    [DecidableEq ι'] {σ : ι → ι'} (hσ : Function.Injective σ) (c : D.V ⊕ D.L → ι)
    (h : D.IsNodeColoring c) (h' : D.IsNodeColoring fun a => σ (c a)) (i : ι) :
    D.part (fun a => σ (c a)) h' (σ i) = D.part c h i :=
  D.restrict_congr _ _ fun _ => hσ.eq_iff

variable {k : Type*} [CommRing k] {κ : S → SiteKind} {M : Type*} [AddCommGroup M] [Module k M]
  (β : TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] M)

/-- The split sum of a diagram `D` for a bilinear map `β` on the space of diagrams: the sum,
over the colourings of the vertices and legs of `D` with the colours `0` and `1` that are
constant along the edges, of the value of `β` on the class of the part of colour `0` and the
class of the part of colour `1`. The colourings correspond to the sets of connected components
of the graph of `D`, the components of colour `0`. -/
def splitSum (D : TangleDiagram S) : M :=
  ∑ c : D.V ⊕ D.L → Fin 2, if h : D.IsNodeColoring c then
    β (TangleSpace.of k κ (D.part c h 0)) (TangleSpace.of k κ (D.part c h 1)) else 0

/-- The split sum is symmetric: exchanging the two arguments of the bilinear map does not
change it, since the two colours can be exchanged. -/
theorem splitSum_flip (D : TangleDiagram S) : splitSum β.flip D = splitSum β D := by
  have hσ : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap (0 : Fin 2) 1).injective
  unfold splitSum
  refine Fintype.sum_equiv ((Equiv.refl (D.V ⊕ D.L)).arrowCongr (Equiv.swap (0 : Fin 2) 1)) _ _
    fun c => ?_
  change _ = if h : D.IsNodeColoring (fun a => Equiv.swap (0 : Fin 2) 1 (c a)) then
    β (TangleSpace.of k κ (D.part (fun a => Equiv.swap (0 : Fin 2) 1 (c a)) h 0))
      (TangleSpace.of k κ (D.part (fun a => Equiv.swap (0 : Fin 2) 1 (c a)) h 1)) else 0
  by_cases hc : D.IsNodeColoring c
  · have hc' := (D.isNodeColoring_comp_iff_of_injective hσ c).2 hc
    rw [dif_pos hc, dif_pos hc']
    have h0 := D.part_comp_of_injective hσ c hc hc' 1
    have h1 := D.part_comp_of_injective hσ c hc hc' 0
    rw [Equiv.swap_apply_right] at h0
    rw [Equiv.swap_apply_left] at h1
    rw [h0, h1]
    rfl
  · rw [dif_neg hc, dif_neg fun h => hc ((D.isNodeColoring_comp_iff_of_injective hσ c).1 h)]

/-- The two values of a colouring with two colours. -/
private theorem eq_zero_or_eq_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The split sum takes equal values on identified diagrams. -/
theorem splitSum_iso {D E : TangleDiagram S} (h : Iso κ D E) :
    splitSum β E = splitSum β D := by
  obtain ⟨f, e, hg, hl⟩ := h
  unfold splitSum
  refine Fintype.sum_equiv ((Equiv.sumCongr f e).arrowCongr (Equiv.refl (Fin 2))).symm _ _
    fun c => ?_
  change _ = if h : D.IsNodeColoring (fun a => c (Sum.map f e a)) then
    β (TangleSpace.of k κ (D.part (fun a => c (Sum.map f e a)) h 0))
      (TangleSpace.of k κ (D.part (fun a => c (Sum.map f e a)) h 1)) else 0
  by_cases hc : E.IsNodeColoring c
  · have hc' := (isNodeColoring_comp_iff hg c).2 hc
    have e' : ∀ i : Fin 2, TangleSpace.of k κ (E.part c hc i) =
        TangleSpace.of k κ (D.part (fun a => c (Sum.map f e a)) hc' i) := fun i =>
      TangleSpace.of_iso (iso_restrict_of_graph_eq hg hl _ _ _ _ fun a => Iff.rfl)
    rw [dif_pos hc, dif_pos hc', e' 0, e' 1]
  · rw [dif_neg hc, dif_neg fun h => hc ((isNodeColoring_comp_iff hg c).1 h)]

/-- The split sum respects the AS relation: the part that contains the vertex changes its
sign, the other part does not change. -/
theorem splitSum_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (hij : i ≠ j) :
    splitSum β (D.swapSlots v i j) = - splitSum β D := by
  have key : ∀ c : D.V ⊕ D.L → Fin 2,
      (fun c' : (D.swapSlots v i j).V ⊕ (D.swapSlots v i j).L → Fin 2 =>
        if h : (D.swapSlots v i j).IsNodeColoring c' then
          β (TangleSpace.of k κ ((D.swapSlots v i j).part c' h 0))
            (TangleSpace.of k κ ((D.swapSlots v i j).part c' h 1)) else 0) c =
      -(if h : D.IsNodeColoring c then
          β (TangleSpace.of k κ (D.part c h 0)) (TangleSpace.of k κ (D.part c h 1)) else 0) := by
    intro c
    beta_reduce
    by_cases h : D.IsNodeColoring c
    · have h' : (D.swapSlots v i j).IsNodeColoring c :=
        (isNodeColoring_swapSlots_iff D v i j c).2 h
      have e0 : TangleSpace.of k κ ((D.swapSlots v i j).part c h' (c (Sum.inl v))) =
          - TangleSpace.of k κ (D.part c h (c (Sum.inl v))) :=
        (TangleSpace.of_iso (iso_part_swapSlots D v i j c h h')).trans
          (TangleSpace.of_swapSlots _ _ hij)
      have e1 : ∀ i' : Fin 2, i' ≠ c (Sum.inl v) →
          TangleSpace.of k κ ((D.swapSlots v i j).part c h' i') =
            TangleSpace.of k κ (D.part c h i') := fun i' hi' =>
        TangleSpace.of_iso (iso_part_swapSlots_of_ne D v i j c h h' hi')
      rw [dif_pos h', dif_pos h]
      rcases eq_zero_or_eq_one (c (Sum.inl v)) with hv | hv
      · rw [hv] at e0 e1
        rw [e0, e1 1 (by decide), map_neg, LinearMap.neg_apply]
      · rw [hv] at e0 e1
        rw [e0, e1 0 (by decide), map_neg]
    · have h' : ¬ (D.swapSlots v i j).IsNodeColoring c :=
        fun h' => h ((isNodeColoring_swapSlots_iff D v i j c).1 h')
      rw [dif_neg h', dif_neg h, neg_zero]
  calc splitSum β (D.swapSlots v i j)
      = ∑ c : D.V ⊕ D.L → Fin 2,
          -(if h : D.IsNodeColoring c then
            β (TangleSpace.of k κ (D.part c h 0)) (TangleSpace.of k κ (D.part c h 1)) else 0) :=
        Finset.sum_congr rfl fun c _ => key c
    _ = - splitSum β D := Finset.sum_neg_distrib _

/-- The split sum respects the IHX relation: the part that contains the edge runs through the
three diagrams of the relation, the other part is the same in all three. -/
theorem splitSum_ihx (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    splitSum β D =
      splitSum β (D.ihxSwap v w 1 hD (by decide)) +
        splitSum β (D.ihxSwap v w 2 hD (by decide)) := by
  have key : ∀ c : D.V ⊕ D.L → Fin 2,
      (if h : D.IsNodeColoring c then
        β (TangleSpace.of k κ (D.part c h 0)) (TangleSpace.of k κ (D.part c h 1)) else 0) =
        (fun c' : (D.ihxSwap v w 1 hD (by decide)).V ⊕ (D.ihxSwap v w 1 hD (by decide)).L →
            Fin 2 =>
          if h : (D.ihxSwap v w 1 hD (by decide)).IsNodeColoring c' then
            β (TangleSpace.of k κ ((D.ihxSwap v w 1 hD (by decide)).part c' h 0))
              (TangleSpace.of k κ ((D.ihxSwap v w 1 hD (by decide)).part c' h 1)) else 0) c +
        (fun c' : (D.ihxSwap v w 2 hD (by decide)).V ⊕ (D.ihxSwap v w 2 hD (by decide)).L →
            Fin 2 =>
          if h : (D.ihxSwap v w 2 hD (by decide)).IsNodeColoring c' then
            β (TangleSpace.of k κ ((D.ihxSwap v w 2 hD (by decide)).part c' h 0))
              (TangleSpace.of k κ ((D.ihxSwap v w 2 hD (by decide)).part c' h 1)) else 0) c := by
    intro c
    beta_reduce
    by_cases h : D.IsNodeColoring c
    · have hcw : c (Sum.inl w) = c (Sum.inl v) := (h.apply_eq_of_pair hD).symm
      have hD' := part_pair_zero D v w hD c h hcw
      have h₁ : (D.ihxSwap v w 1 hD (by decide)).IsNodeColoring c :=
        (isNodeColoring_ihxSwap_iff D v w 1 hD (by decide) c).2 h
      have h₂ : (D.ihxSwap v w 2 hD (by decide)).IsNodeColoring c :=
        (isNodeColoring_ihxSwap_iff D v w 2 hD (by decide) c).2 h
      have hne : (⟨v, rfl⟩ : (D.part c h (c (Sum.inl v))).V) ≠ ⟨w, hcw⟩ :=
        fun e => hvw (congrArg Subtype.val e)
      have e0 : TangleSpace.of k κ (D.part c h (c (Sum.inl v))) =
          TangleSpace.of k κ ((D.ihxSwap v w 1 hD (by decide)).part c h₁ (c (Sum.inl v))) +
            TangleSpace.of k κ ((D.ihxSwap v w 2 hD (by decide)).part c h₂ (c (Sum.inl v))) :=
        (TangleSpace.of_ihx (D.part c h (c (Sum.inl v))) hD' hne).trans (congrArg₂ (· + ·)
          (TangleSpace.of_iso (iso_part_ihxSwap D v w 1 hD (by decide) c h h₁ hcw hD')).symm
          (TangleSpace.of_iso (iso_part_ihxSwap D v w 2 hD (by decide) c h h₂ hcw hD')).symm)
      have e1 : ∀ (j : Fin 3) (hj : j ≠ 0) (hj' : (D.ihxSwap v w j hD hj).IsNodeColoring c)
          (i' : Fin 2), i' ≠ c (Sum.inl v) →
          TangleSpace.of k κ ((D.ihxSwap v w j hD hj).part c hj' i') =
            TangleSpace.of k κ (D.part c h i') := fun j hj hj' i' hi' =>
        TangleSpace.of_iso (iso_part_ihxSwap_of_ne D v w j hD hj c h hj' hi' (hcw ▸ hi'))
      rw [dif_pos h, dif_pos h₁, dif_pos h₂]
      rcases eq_zero_or_eq_one (c (Sum.inl v)) with hv | hv
      · rw [hv] at e0 e1
        rw [e0, e1 1 (by decide) h₁ 1 (by decide), e1 2 (by decide) h₂ 1 (by decide), map_add,
          LinearMap.add_apply]
      · rw [hv] at e0 e1
        rw [e0, e1 1 (by decide) h₁ 0 (by decide), e1 2 (by decide) h₂ 0 (by decide), map_add]
    · have h₁ : ¬ (D.ihxSwap v w 1 hD (by decide)).IsNodeColoring c :=
        fun h' => h ((isNodeColoring_ihxSwap_iff D v w 1 hD (by decide) c).1 h')
      have h₂ : ¬ (D.ihxSwap v w 2 hD (by decide)).IsNodeColoring c :=
        fun h' => h ((isNodeColoring_ihxSwap_iff D v w 2 hD (by decide) c).1 h')
      rw [dif_neg h, dif_neg h₁, dif_neg h₂, add_zero]
  exact (Finset.sum_congr rfl fun c _ => key c).trans Finset.sum_add_distrib

end TangleDiagram

end Jacobi
