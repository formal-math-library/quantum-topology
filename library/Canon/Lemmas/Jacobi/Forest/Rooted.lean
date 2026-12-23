import Canon.Lemmas.Jacobi.Forest.RootedForest
import Canon.Lemmas.Jacobi.SymmetrizationInjective
import Canon.Lemmas.Jacobi.Wheeling.RecolourAll
import Canon.Lemmas.Jacobi.TreeMapValues
import Canon.Lemmas.Jacobi.TreeCount

/-!
# Rooted trees of Lie words

A Lie word in the colours `S` and a colour `j` give a combination of trees with legs of plain
colours: the binary tree of a Lie monomial, whose leaves are legs of the colours of its letters,
with one further leg of the colour `j` at its root. The map is built from the map
`Jacobi.Forest.strutLie`, which puts the root on a strand: the left inverse of the
symmetrization map takes the root off the strand, and the root then gets the colour `j`.

## Main definitions

* `Jacobi.Forest.unroot k S j`: gluing the root back at the colour `j`, from the space of
  diagrams on a strand and the plain colours `S` to the space of diagrams with legs of the plain
  colours `S`.
* `Jacobi.Forest.rootedLift k S j`: the rooted tree of a Lie word with a root of the colour `j`.
* `Jacobi.Forest.rootedGlue k S`: the map `a_j ⊗ w ↦ rootedLift k S j w`.
* `Jacobi.Forest.legCountWeight k S g`: the operator that multiplies a diagram with `n` legs by
  `g n`.

## Main statements

* `Jacobi.Forest.unroot_of`: gluing back the root of a diagram with one leg on the strand.
* `Jacobi.Forest.unroot_of_rootAt`: moving a leg to the strand and gluing it back at its colour
  gives back the diagram.
* `Jacobi.Forest.rootedLift_of`: the rooted tree of a letter `i` with a root of the colour `j`
  is the chord between `j` and `i`.
* `Jacobi.Forest.rootedLift_word`: for a tree and one of its legs, the rooted tree of the Lie
  word read from the leg, with a root of the colour of the leg, is the tree.
* `Jacobi.Forest.sum_rootedLift_word`: the rooted trees of the Lie words read from the legs of a
  tree add up to the tree as many times as it has legs.
* `Jacobi.Forest.legCountWeight_rootedGlue_treeMap`: on the span of the trees, gluing the roots
  back and dividing by the number of legs is a left inverse of the map from tree diagrams to the
  free Lie algebra.
* `Jacobi.Forest.eq_zero_of_treeMap_eq_zero`: that map is injective on the span of the trees.
-/

noncomputable section

namespace Jacobi

section potential

variable {α M : Type*} [AddCommGroup M] (k : Type*) [Field k] [CharZero k] [Module k M]

/-- A list with one entry has one ordering, and the normalised value there is zero. -/
theorem potentialValue_singleton (τ : List α → α → α → List α → M) (a : α) :
    potentialValue k τ [a] = 0 := by
  have h : IsPotential τ [a] fun _ => (0 : M) := fun u x y v huv => by
    have := huv.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  rw [potentialValue_eq h]
  simp

end potential

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ : S → SiteKind} {s : S}

/-- On a diagram with one leg at `s` the left inverse of the symmetrization map at `s` is the
class of the diagram with that leg free. -/
theorem pbwSection_of_legs_eq_singleton {D : TangleDiagram S} {q : D.L} (h : D.legs s = [q]) :
    pbwSection k κ s D = of k κ D := by
  rw [pbwSection_eq, h, potentialValue_singleton, add_zero]

end TangleSpace

namespace Forest

open TangleDiagram TangleSpace TensorProduct

section weight

variable (k : Type*) [CommRing k] (S : Type)

/-- The operator on the space of diagrams with legs of plain colours that multiplies the class
of a diagram by `g n`, where `n` is the number of its legs. The antisymmetry and IHX relations
keep the legs, so the operator is well defined. -/
def legCountWeight (g : ℕ → k) : TangleSpace k (fun _ : S => SiteKind.asterisk) →ₗ[k]
    TangleSpace k (fun _ : S => SiteKind.asterisk) :=
  TangleSpace.lift (fun D => g (Fintype.card D.L) • of k (fun _ : S => SiteKind.asterisk) D)
    (fun D E h => by
      obtain ⟨f, e, hg, hl⟩ := h
      rw [← Fintype.card_congr e, of_iso ⟨f, e, hg, hl⟩])
    (fun D v i j hij => by
      have h : Fintype.card (D.swapSlots v i j).L = Fintype.card D.L := rfl
      rw [h, of_swapSlots D v hij, smul_neg])
    (fun D v w hD hvw => by
      have h1 : Fintype.card (D.ihxSwap v w 1 hD (by decide)).L = Fintype.card D.L := rfl
      have h2 : Fintype.card (D.ihxSwap v w 2 hD (by decide)).L = Fintype.card D.L := rfl
      rw [h1, h2, ← smul_add, ← of_ihx D hD hvw])
    (fun D s l₁ l₂ p q hpq hs hl => by
      rcases hs with hs | hs <;> exact absurd hs (by decide))
    (fun D s ℓ hs hℓ => absurd hs (by decide))

variable {k S}

/-- The value of `legCountWeight` on the class of a diagram. -/
@[simp]
theorem legCountWeight_of (g : ℕ → k) (D : TangleDiagram S) :
    legCountWeight k S g (of k (fun _ : S => SiteKind.asterisk) D)
      = g (Fintype.card D.L) • of k (fun _ : S => SiteKind.asterisk) D :=
  lift_of _ _ _ _ _ _ D

end weight

variable (k : Type*) [Field k] [CharZero k] (S : Type) [DecidableEq S]

/-- Gluing the root back at the colour `j`: the left inverse of the symmetrization map at the
strand makes the legs on the strand free legs of a colour of their own, which then become legs
of the colour `j`. The class of a diagram with one leg on the strand goes to the class of the
diagram in which that leg has the colour `j`. -/
def unroot (j : S) : TangleSpace k (strandRootKinds fun _ : S => SiteKind.asterisk) →ₗ[k]
    TangleSpace k (fun _ : S => SiteKind.asterisk) :=
  TangleSpace.dropRoot k (fun _ : S => SiteKind.asterisk) (hκ := ⟨fun _ => Or.inr rfl⟩) ∘ₗ
    TangleSpace.recolourAll (rootKinds fun _ : S => SiteKind.asterisk) none (some j)
      (rootKinds_none _) (rootKinds_some _ j) (Option.some_ne_none j).symm ∘ₗ
    TangleSpace.pbwLift k none (rootKinds fun _ : S => SiteKind.asterisk)
      (strandRootKinds fun _ : S => SiteKind.asterisk) (rootKinds_none _)
      (strandRootKinds_none _)
      (fun t ht => by
        cases t with
        | none => exact absurd rfl ht
        | some s => rfl)
      (fun t => by
        cases t with
        | none => exact fun h => SiteKind.noConfusion h
        | some s => exact fun h => SiteKind.noConfusion h)

variable {k S}

/-- Gluing the root back on the class of a diagram with one leg on the strand. -/
theorem unroot_of (j : S) {E : TangleDiagram (Option S)} {q : E.L} (hq : E.legs none = [q]) :
    unroot k S j (of k (strandRootKinds fun _ : S => SiteKind.asterisk) E)
      = of k (fun _ : S => SiteKind.asterisk) (E.rootTo j q hq) := by
  have h0 : (E.recolour none (some j) Finset.univ).numLegs none = 0 := by
    change (E.recolourLegs none (some j) Finset.univ none).length = 0
    rw [recolourLegs_univ, if_pos rfl, if_neg (Option.some_ne_none j).symm]
    rfl
  have e1 : unroot k S j (of k (strandRootKinds fun _ : S => SiteKind.asterisk) E)
      = of k (fun _ : S => SiteKind.asterisk)
        ((E.recolour none (some j) Finset.univ).dropRoot h0) := by
    change TangleSpace.dropRoot k (fun _ : S => SiteKind.asterisk) (hκ := ⟨fun _ => Or.inr rfl⟩)
      (TangleSpace.recolourAll (rootKinds fun _ : S => SiteKind.asterisk) none (some j)
        (rootKinds_none _) (rootKinds_some _ j) (Option.some_ne_none j).symm
        (TangleSpace.pbwLift k none _ _ _ _ _ _ (of k _ E))) = _
    rw [pbwLift_of, pbwSection_of_legs_eq_singleton hq, recolourAll_of, dropRoot_of, dif_pos h0]
  rw [e1]
  refine of_iso (Iso.of_sameLegs (V := E.V) (L := E.L) rfl (fun t => ?_) ..)
  change (E.recolourLegs none (some j) Finset.univ (some t)).Perm
    ((if t = j then [q] else []) ++ E.legs (some t))
  rw [recolourLegs_univ, if_neg (Option.some_ne_none t), hq]
  by_cases ht : t = j
  · rw [if_pos ht, if_pos (congrArg some ht)]
    exact List.perm_append_comm
  · rw [if_neg ht, if_neg fun e => ht (Option.some_injective _ e)]
    exact List.perm_append_comm

/-- Moving a leg of a diagram with legs of plain colours to the strand and gluing it back at
its colour gives back the class of the diagram. -/
theorem unroot_of_rootAt (D : TangleDiagram S) (l : D.L) :
    unroot k S (D.site l) (of k (strandRootKinds fun _ : S => SiteKind.asterisk) (D.rootAt l))
      = of k (fun _ : S => SiteKind.asterisk) D := by
  rw [unroot_of (D.site l) (D.rootAt_legs_none l)]
  cases D with
  | mk V L graph legs h1 h2 h3 h4 =>
    refine (of_iso (Iso.of_sameLegs (V := V) (L := L) rfl (fun t => ?_) ..)).symm
    change (legs t).Perm
      ((if t = TangleDiagram.site ⟨V, L, graph, legs, h1, h2, h3, h4⟩ l then [l] else [])
        ++ (legs t).filter (· ≠ l))
    have hl : l ∈ legs (TangleDiagram.site ⟨V, L, graph, legs, h1, h2, h3, h4⟩ l) :=
      mem_legs_site ⟨V, L, graph, legs, h1, h2, h3, h4⟩ l
    by_cases ht : t = TangleDiagram.site ⟨V, L, graph, legs, h1, h2, h3, h4⟩ l
    · have e : (legs t).filter (· ≠ l) = (legs t).erase l := by
        rw [(h1 t).erase_eq_filter l]
        exact List.filter_congr fun x _ => by by_cases hx : x = l <;> simp [hx]
      rw [if_pos ht, e]
      exact List.perm_cons_erase (ht ▸ hl)
    · rw [if_neg ht, List.nil_append, List.filter_eq_self.mpr]
      intro a ha
      have : a ≠ l := fun e => h2 t _ ht ha (e ▸ hl)
      simpa using this

variable (k S)

/-- The rooted tree of a Lie word in the colours, with a root leg of the colour `j`, as a class
of diagrams with legs of plain colours: a Lie monomial goes to the class of its binary tree,
whose leaves are legs of the colours of its letters and whose root is one further leg, of the
colour `j`. -/
def rootedLift (j : S) :
    FreeLieAlgebra k S →ₗ[k] TangleSpace k (fun _ : S => SiteKind.asterisk) :=
  unroot k S j ∘ₗ strutLie k S

variable {k S}

/-- The rooted tree of a letter `i` with a root of the colour `j` is the chord between the
colours `j` and `i`. -/
theorem rootedLift_of (j i : S) :
    rootedLift k S j (FreeLieAlgebra.of k i)
      = of k (fun _ : S => SiteKind.asterisk) (SmallDiagram.strandChord j i) := by
  change unroot k S j (strutLie k S (FreeLieAlgebra.of k i)) = _
  rw [strutLie_of,
    unroot_of j (q := Sum.inl 0) (struts_legs_left none (some i) (Option.some_ne_none i).symm 1)]
  refine (of_iso (Iso.of_pair (Equiv.refl Empty) (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
    ?_ fun s => SiteKind.SameLegs.of_eq _ ?_)).symm
  · rintro (⟨v, _⟩ | l | l)
    · exact v.elim
    · fin_cases l
      rfl
    · fin_cases l
      rfl
  · change (if s = j then [(0 : Fin 2)] else []) ++ (if s = i then [1] else [])
      = ((if s = j then [(Sum.inl 0 : Fin 1 ⊕ Fin 1)] else [])
        ++ (if some s = none then (List.finRange 1).map Sum.inl
          else if some s = some i then (List.finRange 1).map Sum.inr else [])).map
        (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
    rw [if_neg (Option.some_ne_none s)]
    by_cases h1 : s = j <;> by_cases h2 : s = i
    · rw [if_pos h1, if_pos h2, if_pos h1, if_pos (congrArg some h2)]
      rfl
    · rw [if_pos h1, if_neg h2, if_pos h1, if_neg fun e => h2 (Option.some_injective _ e)]
      rfl
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos (congrArg some h2)]
      rfl
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg fun e => h2 (Option.some_injective _ e)]
      rfl

variable (k S)

/-- Gluing the roots back: the tensor `a_j ⊗ w` of a colour and a Lie word goes to the rooted
tree of `w` with a root of the colour `j`. -/
def rootedGlue : (S →₀ k) ⊗[k] FreeLieAlgebra k S →ₗ[k]
    TangleSpace k (fun _ : S => SiteKind.asterisk) :=
  TensorProduct.lift
    (Finsupp.lsum k fun j : S => LinearMap.toSpanSingleton k _ (rootedLift k S j))

variable {k S}

/-- Gluing the root back on a pure tensor. -/
@[simp]
theorem rootedGlue_single_tmul (j : S) (c : k) (w : FreeLieAlgebra k S) :
    rootedGlue k S (Finsupp.single j c ⊗ₜ[k] w) = c • rootedLift k S j w := by
  simp [rootedGlue]

/-- Gluing the root back: for a tree and one of its legs, the rooted tree of the Lie word read
from the leg, with a root of the colour of the leg, is the tree. -/
theorem rootedLift_word {D : TangleDiagram S} (hD : D.IsTree) (l : D.L) :
    rootedLift k S (D.site l) (D.graph.word k D.site (Sum.inr l))
      = of k (fun _ : S => SiteKind.asterisk) D := by
  change unroot k S (D.site l) (strutLie k S _) = _
  rw [← of_rootAt (k := k) hD l, unroot_of_rootAt]

/-- The rooted trees of the Lie words of a tree, read from its legs, add up to the tree as
many times as it has legs. -/
theorem sum_rootedLift_word {D : TangleDiagram S} (hD : D.IsTree) :
    ∑ l : D.L, rootedLift k S (D.site l) (D.graph.word k D.site (Sum.inr l))
      = Fintype.card D.L • of k (fun _ : S => SiteKind.asterisk) D := by
  rw [Finset.sum_congr rfl fun l _ => rootedLift_word hD l, Finset.sum_const, Finset.card_univ]

/-- Gluing the roots back in the tensor of a tree gives the tree as many times as it has
legs. -/
theorem rootedGlue_treeTensor {D : TangleDiagram S} (hD : D.IsTree) :
    rootedGlue k S (D.treeTensor k)
      = Fintype.card D.L • of k (fun _ : S => SiteKind.asterisk) D := by
  rw [← sum_rootedLift_word hD, treeTensor, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rootedGlue_single_tmul, one_smul]
  rfl

/-- On the span of the classes of the trees, the map from tree diagrams to the free Lie algebra
has a left inverse: glue the roots back and divide by the number of legs. -/
theorem legCountWeight_rootedGlue_treeMap {m : ℕ}
    {x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ Submodule.span k
      {y | ∃ D : TangleDiagram (Fin m), D.IsTree ∧ y = of k _ D}) :
    legCountWeight k (Fin m) (fun n => (n : k)⁻¹) (rootedGlue k (Fin m) (treeMap k m x)) = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    have h0 : (Fintype.card D.L : k) ≠ 0 := by
      have := hD.card_add_two_eq_card
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [treeMap_of_isTree k m hD, rootedGlue_treeTensor hD, map_nsmul,
      legCountWeight_of, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_inv_cancel₀ h0, one_smul]
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, map_smul, ha]

/-- The map from tree diagrams to the free Lie algebra is injective on the span of the classes
of the trees. -/
theorem eq_zero_of_treeMap_eq_zero {m : ℕ}
    {x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ Submodule.span k
      {y | ∃ D : TangleDiagram (Fin m), D.IsTree ∧ y = of k _ D})
    (h : treeMap k m x = 0) : x = 0 := by
  rw [← legCountWeight_rootedGlue_treeMap hx, h, map_zero, map_zero]

end Forest

end Jacobi

end
