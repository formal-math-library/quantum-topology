import Canon.Lemmas.Jacobi.SplitSum
import Canon.Lemmas.Jacobi.LowDegree
import Canon.Jacobi.Operations
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.Linked
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.VertexFree

/-!
# Values of the split sum

The split sum of the empty diagram has one term, in which both parts are empty. A connected
diagram has two splittings: the diagram on the left and nothing on the right, and the other way
round.

## Main results

* `Jacobi.TangleDiagram.splitSum_empty`: the split sum of the empty diagram.
* `Jacobi.TangleDiagram.splitSum_of_connected`: the split sum of a connected diagram.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- A colouring of the vertices and legs that is constant along the edges takes one value on the
two ends of a chain of edges. -/
theorem IsNodeColoring.eq_of_linked {D : TangleDiagram S} {ι : Type*} {c : D.V ⊕ D.L → ι}
    (hc : D.IsNodeColoring c) {a b : D.V ⊕ D.L} (h : D.graph.Linked a b) : c a = c b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨x, hx, hxc⟩ := hbc
    rw [ih, ← hx, ← hxc, hc x]

/-- The legs of a list that satisfy a condition which holds for all of them, with the proof
forgotten, are the list. -/
private theorem map_val_filterMap_of_forall {L : Type*} (Q : L → Prop) [DecidablePred Q]
    (h : ∀ l, Q l) (ls : List L) :
    (ls.filterMap fun l => if h' : Q l then some (⟨l, h'⟩ : {l : L // Q l}) else none).map
      Subtype.val = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.filterMap_cons, dif_pos (h l), List.map_cons, ih]

/-- A diagram restricted to a part that contains all its vertices and legs is identified with
the diagram. -/
theorem iso_restrict_of_forall {κ : S → SiteKind} (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop)
    [DecidablePred P] (hP : D.IsPart P) (h : ∀ a, P a) : Iso κ (D.restrict P hP) D := by
  have e : ∀ y, halfEdgeEquiv (Equiv.subtypeUnivEquiv fun v => h (Sum.inl v))
      (Equiv.subtypeUnivEquiv fun l => h (Sum.inr l)) y = D.partIncl P y := by
    rintro (⟨v, i⟩ | l) <;> rfl
  refine Iso.of_pair (D := D.restrict P hP) (E := D)
    (Equiv.subtypeUnivEquiv fun v => h (Sum.inl v))
    (Equiv.subtypeUnivEquiv fun l => h (Sum.inr l)) (fun x => ?_) (fun s => ?_)
  · exact (congrArg D.graph.pair (e x)).trans
      ((D.partIncl_restrictGraph_pair P hP x).symm.trans (e _).symm)
  · exact SiteKind.SameLegs.of_eq _
      (map_val_filterMap_of_forall (fun l => P (Sum.inr l)) (fun l => h (Sum.inr l))
        (D.legs s)).symm

/-- A diagram restricted to a part that contains none of its vertices and legs is the empty
diagram. -/
theorem iso_empty_restrict_of_forall_not {κ : S → SiteKind} (D : TangleDiagram S)
    (P : D.V ⊕ D.L → Prop) [DecidablePred P] (hP : D.IsPart P) (h : ∀ a, ¬ P a) :
    Iso κ (empty S) (D.restrict P hP) := by
  refine iso_empty_of_degree_eq_zero _ ?_
  have hV : Fintype.card {v : D.V // P (Sum.inl v)} = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun v => h _ v.2⟩
  have hL : Fintype.card {l : D.L // P (Sum.inr l)} = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun l => h _ l.2⟩
  change (Fintype.card {v : D.V // P (Sum.inl v)} +
    Fintype.card {l : D.L // P (Sum.inr l)}) / 2 = 0
  rw [hV, hL]

variable {k : Type*} [CommRing k] {κ : S → SiteKind} {M : Type*} [AddCommGroup M] [Module k M]
  (β : TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] M)

/-- The class of the part of a colour that a colouring does not take is the class of the empty
diagram. -/
theorem of_part_of_forall_ne (D : TangleDiagram S) {ι : Type*} [DecidableEq ι]
    (c : D.V ⊕ D.L → ι) (hc : D.IsNodeColoring c) (i : ι) (h : ∀ a, c a ≠ i) :
    TangleSpace.of k κ (D.part c hc i) = TangleSpace.of k κ (empty S) :=
  TangleSpace.of_iso (iso_empty_restrict_of_forall_not D _ (hc.isPart i) h)

/-- The class of the part of a colour that a colouring takes everywhere is the class of the
diagram. -/
theorem of_part_of_forall_eq (D : TangleDiagram S) {ι : Type*} [DecidableEq ι]
    (c : D.V ⊕ D.L → ι) (hc : D.IsNodeColoring c) (i : ι) (h : ∀ a, c a = i) :
    TangleSpace.of k κ (D.part c hc i) = TangleSpace.of k κ D :=
  (TangleSpace.of_iso (iso_restrict_of_forall D _ (hc.isPart i) h)).symm

/-- The split sum of the empty diagram: there is one colouring, and both parts are empty. -/
theorem splitSum_empty :
    splitSum β (empty S) = β (TangleSpace.of k κ (empty S)) (TangleSpace.of k κ (empty S)) := by
  have hc : ∀ c : (empty S).V ⊕ (empty S).L → Fin 2, (empty S).IsNodeColoring c := by
    intro c x
    rcases x with ⟨v, _⟩ | l
    · exact v.elim
    · exact l.elim
  have hne : ∀ (c : (empty S).V ⊕ (empty S).L → Fin 2) (i : Fin 2) (a : (empty S).V ⊕ (empty S).L),
      c a ≠ i := by
    intro c i a
    rcases a with v | l
    · exact v.elim
    · exact l.elim
  have : Unique ((empty S).V ⊕ (empty S).L → Fin 2) :=
    { default := fun a => 0
      uniq := fun c => funext fun a => by
        rcases a with v | l
        · exact v.elim
        · exact l.elim }
  unfold splitSum
  rw [Fintype.sum_unique, dif_pos (hc _), of_part_of_forall_ne _ _ _ _ (hne _ 0),
    of_part_of_forall_ne _ _ _ _ (hne _ 1)]

/-- The split sum of a connected diagram `D` has two terms: `D` on the left and the empty
diagram on the right, and the empty diagram on the left and `D` on the right. -/
theorem splitSum_of_connected (D : TangleDiagram S) (hD : D.graph.Connected) :
    splitSum β D =
      β (TangleSpace.of k κ D) (TangleSpace.of k κ (empty S)) +
        β (TangleSpace.of k κ (empty S)) (TangleSpace.of k κ D) := by
  obtain ⟨⟨a₀⟩, hlink⟩ := hD
  have hconst : ∀ i : Fin 2, D.IsNodeColoring (fun _ : D.V ⊕ D.L => i) := fun i x => rfl
  have hne : (fun _ : D.V ⊕ D.L => (0 : Fin 2)) ≠ fun _ => 1 := fun h =>
    absurd (congrFun h a₀) (by decide)
  unfold splitSum
  rw [Finset.sum_eq_add (fun _ : D.V ⊕ D.L => (0 : Fin 2)) (fun _ => 1) hne]
  · rw [dif_pos (hconst 0), dif_pos (hconst 1),
      of_part_of_forall_eq D _ (hconst 0) 0 (fun _ => rfl),
      of_part_of_forall_ne D _ (hconst 0) 1 (fun _ => by decide),
      of_part_of_forall_ne D _ (hconst 1) 0 (fun _ => by decide),
      of_part_of_forall_eq D _ (hconst 1) 1 (fun _ => rfl)]
  · intro c _ hc
    rw [dif_neg]
    intro h
    have h1 : ∀ a, c a = c a₀ := fun a => h.eq_of_linked (hlink a a₀)
    have h2 : c a₀ = 0 ∨ c a₀ = 1 := by
      rcases Fin.exists_fin_two.mp ⟨c a₀, rfl⟩ with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases h2 with h2 | h2
    · exact hc.1 (funext fun a => (h1 a).trans h2)
    · exact hc.2 (funext fun a => (h1 a).trans h2)
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The split sum against the functional that is `1` on the empty diagram and `0` on the other
diagrams returns the diagram: only the splitting with nothing on the left contributes. This is
the counit law for the coproduct. -/
theorem splitSum_vertexFree_smul (D : TangleDiagram S) :
    splitSum ((LinearMap.lsmul k (TangleSpace k κ)).comp (TangleSpace.vertexFree k κ 0)) D =
      TangleSpace.of k κ D := by
  have hconst : D.IsNodeColoring (fun _ : D.V ⊕ D.L => (1 : Fin 2)) := fun x => rfl
  unfold splitSum
  rw [Finset.sum_eq_single (fun _ : D.V ⊕ D.L => (1 : Fin 2))]
  · rw [dif_pos hconst, of_part_of_forall_ne D _ hconst 0 (fun _ => by decide),
      of_part_of_forall_eq D _ hconst 1 (fun _ => rfl)]
    change TangleSpace.vertexFree k κ 0 (TangleSpace.of k κ (empty S)) • TangleSpace.of k κ D =
      TangleSpace.of k κ D
    rw [TangleSpace.vertexFree_of, if_pos ⟨rfl, rfl⟩, one_smul]
  · intro c _ hc
    by_cases h : D.IsNodeColoring c
    · rw [dif_pos h]
      obtain ⟨a, ha⟩ : ∃ a, c a = 0 := by
        by_contra hne
        refine hc (funext fun a => ?_)
        rcases Fin.exists_fin_two.mp ⟨c a, rfl⟩ with h0 | h1
        · exact absurd ⟨a, h0⟩ hne
        · exact h1
      change TangleSpace.vertexFree k κ 0 (TangleSpace.of k κ (D.part c h 0)) •
        TangleSpace.of k κ (D.part c h 1) = 0
      rw [TangleSpace.vertexFree_of, if_neg, zero_smul]
      rintro ⟨hV, hL⟩
      rcases a with v | l
      · exact (Fintype.card_eq_zero_iff.mp hV).elim ⟨v, ha⟩
      · exact (Fintype.card_eq_zero_iff.mp hL).elim ⟨l, ha⟩
    · rw [dif_neg h]
  · exact fun h => absurd (Finset.mem_univ _) h

end TangleDiagram

namespace SmallDiagram

/-- The strut is connected. -/
theorem connected_strut : strut.graph.Connected := by
  have h01 : strut.graph.Linked (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) :=
    Diagram.linked_pair strut.graph (Sum.inr (0 : Fin 2))
  refine ⟨⟨Sum.inr (0 : Fin 2)⟩, ?_⟩
  rintro (v | a) (w | b)
  · exact v.elim
  · exact v.elim
  · exact w.elim
  · fin_cases a <;> fin_cases b
    · exact Diagram.Linked.refl _ _
    · exact h01
    · exact h01.symm
    · exact Diagram.Linked.refl _ _

open TensorProduct in
/-- The tensor square of the class of the strut is not zero in the tensor square of a space of
diagrams with one site: the functional that is `1` on the diagrams with two legs and no
trivalent vertex, applied to both factors, is `1` on it. -/
theorem of_strut_tmul_of_strut_ne_zero (k : Type*) [CommRing k] [Nontrivial k]
    (κ : Unit → SiteKind) :
    TangleSpace.of k κ strut ⊗ₜ[k] TangleSpace.of k κ strut ≠ 0 := by
  intro h
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂
    (TangleSpace.vertexFree k κ 2) (TangleSpace.vertexFree k κ 2))) h
  rw [TensorProduct.lift.tmul, map_zero, LinearMap.compl₁₂_apply, TangleSpace.vertexFree_of,
    if_pos ⟨rfl, rfl⟩, LinearMap.mul_apply', mul_one] at h1
  exact one_ne_zero h1

open TensorProduct in
/-- The sum of the class of the strut tensor the class of the empty diagram and the class of the
empty diagram tensor the class of the strut is not zero: the functional that is `1` on the
diagrams with two legs and no trivalent vertex, applied to the left factor, with the functional
that is `1` on the empty diagram, applied to the right factor, is `1` on it. -/
theorem of_strut_tmul_of_empty_add_ne_zero (k : Type*) [CommRing k] [Nontrivial k]
    (κ : Unit → SiteKind) :
    TangleSpace.of k κ strut ⊗ₜ[k] TangleSpace.of k κ (TangleDiagram.empty Unit) +
      TangleSpace.of k κ (TangleDiagram.empty Unit) ⊗ₜ[k] TangleSpace.of k κ strut ≠ 0 := by
  intro h
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂
    (TangleSpace.vertexFree k κ 2) (TangleSpace.vertexFree k κ 0))) h
  rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul, map_zero,
    LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, TangleSpace.vertexFree_of,
    TangleSpace.vertexFree_of, TangleSpace.vertexFree_of, TangleSpace.vertexFree_of,
    if_pos (⟨rfl, rfl⟩ : Fintype.card strut.V = 0 ∧ Fintype.card strut.L = 2),
    if_pos (⟨rfl, rfl⟩ : Fintype.card (TangleDiagram.empty Unit).V = 0 ∧
      Fintype.card (TangleDiagram.empty Unit).L = 0),
    if_neg (fun h => absurd h.2 (by decide) :
      ¬ (Fintype.card (TangleDiagram.empty Unit).V = 0 ∧
        Fintype.card (TangleDiagram.empty Unit).L = 2)),
    LinearMap.mul_apply', LinearMap.mul_apply', mul_one, zero_mul, add_zero] at h1
  exact one_ne_zero h1

end SmallDiagram

end Jacobi

