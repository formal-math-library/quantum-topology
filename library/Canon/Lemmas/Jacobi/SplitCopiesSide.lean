import Canon.Lemmas.Jacobi.SplitCopies
import Canon.Lemmas.Jacobi.Join

/-!
# The two sides of two diagrams placed side by side

For two diagrams `D` and `E` on the same set of sites, the graph of the diagram `D.beside E` on
two copies of the sites does not join the two copies: the colouring with the colour `0` on the
vertices and legs of `D` and the colour `1` on those of `E` is constant along the edges. The part
of `D.beside E` that is not joined to the second copy is `D`, on the first copy, and the part
joined to the second copy is `E`, on the second copy.

## Main statements

* `Jacobi.TangleDiagram.not_linked_beside`: the graph does not join the two copies.
* `Jacobi.TangleDiagram.firstCopy_part_copyColoring_beside`,
  `Jacobi.TangleDiagram.secondCopy_part_copyColoring_beside`: the two parts of `D.beside E`.
-/

noncomputable section

namespace Jacobi

open TensorProduct

namespace TangleDiagram

variable {S : Type}

/-- Keeping the elements of one colour in the image of a list under a map all of whose values
have that colour. -/
private theorem filterMap_map_eq_map {α β : Type*} (c : β → Fin 2) (i : Fin 2) (φ : α → β)
    (h : ∀ a, c (φ a) = i) (l : List α) :
    (l.map φ).filterMap (fun x => if hx : c x = i then some (⟨x, hx⟩ : {x // c x = i}) else none) =
      l.map fun a => ⟨φ a, h a⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.filterMap_cons, dif_pos (h a), ih, List.map_cons]

/-- The colouring of the vertices and legs of two diagrams side by side with the colour `0` on
those of the first diagram and the colour `1` on those of the second. -/
def sideColoring (D E : TangleDiagram S) : (D.beside E).V ⊕ (D.beside E).L → Fin 2 :=
  Sum.elim (Sum.elim (fun _ : D.V => 0) fun _ : E.V => 1)
    (Sum.elim (fun _ : D.L => 0) fun _ : E.L => 1)

/-- The colouring by the sides has the colour `0` on the first diagram. -/
theorem sideColoring_inl (D E : TangleDiagram S) (a : D.V ⊕ D.L) :
    sideColoring D E (Sum.map Sum.inl Sum.inl a) = 0 := by
  rcases a with v | l <;> rfl

/-- The colouring by the sides has the colour `1` on the second diagram. -/
theorem sideColoring_inr (D E : TangleDiagram S) (a : E.V ⊕ E.L) :
    sideColoring D E (Sum.map Sum.inr Sum.inr a) = 1 := by
  rcases a with v | l <;> rfl

/-- The colouring by the sides is constant along the edges. -/
theorem isNodeColoring_sideColoring (D E : TangleDiagram S) :
    (D.beside E).IsNodeColoring (sideColoring D E) := by
  have h0 : ∀ z : HalfEdge D.V D.L, sideColoring D E
      (Diagram.vertexOf (Diagram.sumEquiv D.V E.V D.L E.L (Sum.inl z))) = 0 := fun z => by
    rcases z with ⟨v, i⟩ | l <;> rfl
  have h1 : ∀ z : HalfEdge E.V E.L, sideColoring D E
      (Diagram.vertexOf (Diagram.sumEquiv D.V E.V D.L E.L (Sum.inr z))) = 1 := fun z => by
    rcases z with ⟨v, i⟩ | l <;> rfl
  intro x
  obtain ⟨y, rfl⟩ := (Diagram.sumEquiv D.V E.V D.L E.L).surjective x
  rcases y with y | y
  · exact (congrArg (fun z => sideColoring D E (Diagram.vertexOf z))
      (beside_pair_inl D E y)).trans ((h0 _).trans (h0 _).symm)
  · exact (congrArg (fun z => sideColoring D E (Diagram.vertexOf z))
      (beside_pair_inr D E y)).trans ((h1 _).trans (h1 _).symm)

/-- The legs of two diagrams side by side on the first copy of a site are the legs of the first
diagram at that site. -/
theorem legs_beside_inl (D E : TangleDiagram S) (s : S) :
    (D.beside E).legs (Sum.inl s) = (D.legs s).map (Sum.inl : D.L → D.L ⊕ E.L) := by
  change ([s].flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E.L)
    ++ (([] : List S).flatMap E.legs).map (Sum.inr : E.L → D.L ⊕ E.L) = _
  simp

/-- The legs of two diagrams side by side on the second copy of a site are the legs of the
second diagram at that site. -/
theorem legs_beside_inr (D E : TangleDiagram S) (s : S) :
    (D.beside E).legs (Sum.inr s) = (E.legs s).map (Sum.inr : E.L → D.L ⊕ E.L) := by
  change (([] : List S).flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E.L)
    ++ ([s].flatMap E.legs).map (Sum.inr : E.L → D.L ⊕ E.L) = _
  simp

/-- A leg of two diagrams side by side that lies on the first copy of a site is a leg of the
first diagram at that site. -/
theorem mem_legs_beside_inl {D E : TangleDiagram S} {l : (D.beside E).L} {s : S}
    (hl : l ∈ (D.beside E).legs (Sum.inl s)) : ∃ m ∈ D.legs s, l = Sum.inl m := by
  have hl' : l ∈ (D.legs s).map (Sum.inl : D.L → D.L ⊕ E.L) :=
    (congrArg (fun ls : List (D.L ⊕ E.L) => l ∈ ls) (legs_beside_inl D E s)).mp hl
  obtain ⟨m, hm, hml⟩ := List.mem_map.mp hl'
  exact ⟨m, hm, hml.symm⟩

/-- A leg of two diagrams side by side that lies on the second copy of a site is a leg of the
second diagram at that site. -/
theorem mem_legs_beside_inr {D E : TangleDiagram S} {l : (D.beside E).L} {s : S}
    (hl : l ∈ (D.beside E).legs (Sum.inr s)) : ∃ m ∈ E.legs s, l = Sum.inr m := by
  have hl' : l ∈ (E.legs s).map (Sum.inr : E.L → D.L ⊕ E.L) :=
    (congrArg (fun ls : List (D.L ⊕ E.L) => l ∈ ls) (legs_beside_inr D E s)).mp hl
  obtain ⟨m, hm, hml⟩ := List.mem_map.mp hl'
  exact ⟨m, hm, hml.symm⟩

/-- The graph of two diagrams side by side does not join the two copies: no leg on the first
copy is joined by a chain of edges to a leg on the second copy. -/
theorem not_linked_beside (D E : TangleDiagram S) {l l' : (D.beside E).L} {s s' : S}
    (hl : l ∈ (D.beside E).legs (Sum.inl s)) (hl' : l' ∈ (D.beside E).legs (Sum.inr s')) :
    ¬ (D.beside E).graph.Linked (Sum.inr l) (Sum.inr l') := by
  intro h
  obtain ⟨m, -, rfl⟩ := mem_legs_beside_inl hl
  obtain ⟨m', -, rfl⟩ := mem_legs_beside_inr hl'
  have h2 : (0 : Fin 2) = 1 := (isNodeColoring_sideColoring D E).eq_of_linked h
  exact absurd h2 (by decide)

/-- For two diagrams side by side the colouring by the copies is the colouring by the sides. -/
theorem copyColoring_beside (D E : TangleDiagram S) :
    (D.beside E).copyColoring = sideColoring D E := by
  classical
  funext a
  obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ : (∃ b : D.V ⊕ D.L, a = Sum.map Sum.inl Sum.inl b) ∨
      ∃ b : E.V ⊕ E.L, a = Sum.map Sum.inr Sum.inr b := by
    rcases a with (v | v) | (l | l)
    · exact Or.inl ⟨Sum.inl v, rfl⟩
    · exact Or.inr ⟨Sum.inl v, rfl⟩
    · exact Or.inl ⟨Sum.inr l, rfl⟩
    · exact Or.inr ⟨Sum.inr l, rfl⟩
  · refine (if_neg ?_).trans (sideColoring_inl D E b).symm
    rintro ⟨l, s, hl, h⟩
    obtain ⟨m, -, rfl⟩ := mem_legs_beside_inr hl
    have h2 : (0 : Fin 2) = 1 := (sideColoring_inl D E b).symm.trans
      ((isNodeColoring_sideColoring D E).eq_of_linked h)
    exact absurd h2 (by decide)
  · refine (if_pos ?_).trans (sideColoring_inr D E b).symm
    obtain ⟨m, hm⟩ : ∃ m : E.L, E.graph.Linked b (Sum.inr m) := by
      rcases b with v | l
      · exact E.linked_leg v
      · exact ⟨l, Diagram.Linked.refl _ _⟩
    obtain ⟨s, hs⟩ := E.legs_cover m
    exact ⟨Sum.inr m, s, (congrArg (fun ls : List (D.L ⊕ E.L) => Sum.inr m ∈ ls)
      (legs_beside_inr D E s)).mpr (List.mem_map_of_mem hs), Diagram.Linked.sum_inr D.graph hm⟩

/-- Every leg of the part of colour `0` of two diagrams side by side lies on the first copy. -/
theorem exists_mem_legs_part_sideColoring_zero (D E : TangleDiagram S)
    (l : ((D.beside E).part (sideColoring D E) (isNodeColoring_sideColoring D E) 0).L) :
    ∃ t, l ∈ ((D.beside E).part (sideColoring D E)
      (isNodeColoring_sideColoring D E) 0).legs (Sum.inl t) := by
  obtain ⟨l, hl⟩ := l
  rcases l with m | m
  · obtain ⟨s, hs⟩ := D.legs_cover m
    exact ⟨s, ((D.beside E).mem_legs_restrict _ _ _ _).mpr
      ((congrArg (fun ls : List (D.L ⊕ E.L) => Sum.inl m ∈ ls) (legs_beside_inl D E s)).mpr
        (List.mem_map_of_mem hs))⟩
  · exact absurd (show (1 : Fin 2) = 0 from hl) (by decide)

/-- Every leg of the part of colour `1` of two diagrams side by side lies on the second copy. -/
theorem exists_mem_legs_part_sideColoring_one (D E : TangleDiagram S)
    (l : ((D.beside E).part (sideColoring D E) (isNodeColoring_sideColoring D E) 1).L) :
    ∃ t, l ∈ ((D.beside E).part (sideColoring D E)
      (isNodeColoring_sideColoring D E) 1).legs (Sum.inr t) := by
  obtain ⟨l, hl⟩ := l
  rcases l with m | m
  · exact absurd (show (0 : Fin 2) = 1 from hl) (by decide)
  · obtain ⟨s, hs⟩ := E.legs_cover m
    exact ⟨s, ((D.beside E).mem_legs_restrict _ _ _ _).mpr
      ((congrArg (fun ls : List (D.L ⊕ E.L) => Sum.inr m ∈ ls) (legs_beside_inr D E s)).mpr
        (List.mem_map_of_mem hs))⟩

/-- The part of colour `0` of two diagrams side by side, read as a diagram on the first copy, is
the first diagram. -/
theorem iso_part_sideColoring_zero (κ : S → SiteKind) (D E : TangleDiagram S) :
    Iso κ D (((D.beside E).part (sideColoring D E) (isNodeColoring_sideColoring D E) 0).restrictSites
      Sum.inl_injective (exists_mem_legs_part_sideColoring_zero D E)) := by
  let f : D.V ≃ {v : D.V ⊕ E.V // sideColoring D E (Sum.inl v) = 0} :=
    Equiv.ofBijective (fun v => ⟨Sum.inl v, rfl⟩)
      ⟨fun a b hab => Sum.inl_injective (congrArg Subtype.val hab), fun ⟨v, hv⟩ => by
        rcases v with v | v
        · exact ⟨v, rfl⟩
        · exact absurd (show (1 : Fin 2) = 0 from hv) (by decide)⟩
  let g : D.L ≃ {l : D.L ⊕ E.L // sideColoring D E (Sum.inr l) = 0} :=
    Equiv.ofBijective (fun l => ⟨Sum.inl l, rfl⟩)
      ⟨fun a b hab => Sum.inl_injective (congrArg Subtype.val hab), fun ⟨l, hl⟩ => by
        rcases l with l | l
        · exact ⟨l, rfl⟩
        · exact absurd (show (1 : Fin 2) = 0 from hl) (by decide)⟩
  refine Iso.of_pair f g (fun x => ?_) (fun s => ?_)
  · have key : ∀ z : HalfEdge D.V D.L,
        (D.beside E).partIncl (fun a => sideColoring D E a = 0) (halfEdgeEquiv f g z) =
          Diagram.sumEquiv D.V E.V D.L E.L (Sum.inl z) := fun z => by
      rcases z with ⟨v, i⟩ | l <;> rfl
    apply (D.beside E).partIncl_injective (fun a => sideColoring D E a = 0)
    refine ((D.beside E).partIncl_restrictGraph_pair _ _ _).trans ?_
    exact (congrArg (D.beside E).graph.pair (key x)).trans
      ((beside_pair_inl D E x).trans (key _).symm)
  · refine SiteKind.SameLegs.of_eq _ ?_
    change ((D.beside E).legs (Sum.inl s)).filterMap
      (fun l => if h : sideColoring D E (Sum.inr l) = 0 then
        some (⟨l, h⟩ : {l : D.L ⊕ E.L // sideColoring D E (Sum.inr l) = 0}) else none) =
      (D.legs s).map g
    rw [legs_beside_inl]
    exact filterMap_map_eq_map (fun l : D.L ⊕ E.L => sideColoring D E (Sum.inr l)) 0 Sum.inl
      (fun _ => rfl) (D.legs s)

/-- The part of colour `1` of two diagrams side by side, read as a diagram on the second copy,
is the second diagram. -/
theorem iso_part_sideColoring_one (κ : S → SiteKind) (D E : TangleDiagram S) :
    Iso κ E (((D.beside E).part (sideColoring D E) (isNodeColoring_sideColoring D E) 1).restrictSites
      Sum.inr_injective (exists_mem_legs_part_sideColoring_one D E)) := by
  let f : E.V ≃ {v : D.V ⊕ E.V // sideColoring D E (Sum.inl v) = 1} :=
    Equiv.ofBijective (fun v => ⟨Sum.inr v, rfl⟩)
      ⟨fun a b hab => Sum.inr_injective (congrArg Subtype.val hab), fun ⟨v, hv⟩ => by
        rcases v with v | v
        · exact absurd (show (0 : Fin 2) = 1 from hv) (by decide)
        · exact ⟨v, rfl⟩⟩
  let g : E.L ≃ {l : D.L ⊕ E.L // sideColoring D E (Sum.inr l) = 1} :=
    Equiv.ofBijective (fun l => ⟨Sum.inr l, rfl⟩)
      ⟨fun a b hab => Sum.inr_injective (congrArg Subtype.val hab), fun ⟨l, hl⟩ => by
        rcases l with l | l
        · exact absurd (show (0 : Fin 2) = 1 from hl) (by decide)
        · exact ⟨l, rfl⟩⟩
  refine Iso.of_pair f g (fun x => ?_) (fun s => ?_)
  · have key : ∀ z : HalfEdge E.V E.L,
        (D.beside E).partIncl (fun a => sideColoring D E a = 1) (halfEdgeEquiv f g z) =
          Diagram.sumEquiv D.V E.V D.L E.L (Sum.inr z) := fun z => by
      rcases z with ⟨v, i⟩ | l <;> rfl
    apply (D.beside E).partIncl_injective (fun a => sideColoring D E a = 1)
    refine ((D.beside E).partIncl_restrictGraph_pair _ _ _).trans ?_
    exact (congrArg (D.beside E).graph.pair (key x)).trans
      ((beside_pair_inr D E x).trans (key _).symm)
  · refine SiteKind.SameLegs.of_eq _ ?_
    change ((D.beside E).legs (Sum.inr s)).filterMap
      (fun l => if h : sideColoring D E (Sum.inr l) = 1 then
        some (⟨l, h⟩ : {l : D.L ⊕ E.L // sideColoring D E (Sum.inr l) = 1}) else none) =
      (E.legs s).map g
    rw [legs_beside_inr]
    exact filterMap_map_eq_map (fun l : D.L ⊕ E.L => sideColoring D E (Sum.inr l)) 1 Sum.inr
      (fun _ => rfl) (E.legs s)

variable (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- For two diagrams side by side, the part that is not joined to the second copy, projected to
the first copy, is the first diagram. -/
theorem firstCopy_part_copyColoring_beside (D E : TangleDiagram S) :
    TangleSpace.firstCopy k κ (TangleSpace.of k _ ((D.beside E).part (D.beside E).copyColoring
      (D.beside E).isNodeColoring_copyColoring 0)) = TangleSpace.of k κ D := by
  classical
  have h0 : (D.beside E).part (D.beside E).copyColoring
      (D.beside E).isNodeColoring_copyColoring 0 =
      (D.beside E).part (sideColoring D E) (isNodeColoring_sideColoring D E) 0 :=
    (D.beside E).restrict_congr _ _ fun a => by rw [copyColoring_beside]
  rw [h0]
  unfold TangleSpace.firstCopy
  rw [TangleSpace.restrictSites_of, dif_pos (exists_mem_legs_part_sideColoring_zero D E)]
  exact TangleSpace.of_iso (iso_part_sideColoring_zero κ D E)

/-- For two diagrams side by side, the part that is joined to the second copy, projected to the
second copy, is the second diagram. -/
theorem secondCopy_part_copyColoring_beside (D E : TangleDiagram S) :
    TangleSpace.secondCopy k κ (TangleSpace.of k _ ((D.beside E).part (D.beside E).copyColoring
      (D.beside E).isNodeColoring_copyColoring 1)) = TangleSpace.of k κ E := by
  classical
  have h1 : (D.beside E).part (D.beside E).copyColoring
      (D.beside E).isNodeColoring_copyColoring 1 =
      (D.beside E).part (sideColoring D E) (isNodeColoring_sideColoring D E) 1 :=
    (D.beside E).restrict_congr _ _ fun a => by rw [copyColoring_beside]
  rw [h1]
  unfold TangleSpace.secondCopy
  rw [TangleSpace.restrictSites_of, dif_pos (exists_mem_legs_part_sideColoring_one D E)]
  exact TangleSpace.of_iso (iso_part_sideColoring_one κ D E)

end TangleDiagram

namespace SmallDiagram

variable (k : Type*) [CommRing k] (κ : Unit → SiteKind)

/-- The functional on the tensor square of a space of diagrams with one site that is `1` on the
tensors of a diagram with two legs and no trivalent vertex and the empty diagram. -/
private def strutEmpty : TangleSpace k κ ⊗[k] TangleSpace k κ →ₗ[k] k :=
  TensorProduct.lift ((LinearMap.mul k k).compl₁₂
    (TangleSpace.vertexFree k κ 2) (TangleSpace.vertexFree k κ 0))

private theorem strutEmpty_strut_empty :
    strutEmpty k κ (TangleSpace.of k κ strut ⊗ₜ[k] TangleSpace.of k κ (TangleDiagram.empty Unit))
      = 1 := by
  rw [strutEmpty, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, TangleSpace.vertexFree_of,
    TangleSpace.vertexFree_of,
    if_pos (⟨rfl, rfl⟩ : Fintype.card strut.V = 0 ∧ Fintype.card strut.L = 2),
    if_pos (⟨rfl, rfl⟩ : Fintype.card (TangleDiagram.empty Unit).V = 0 ∧
      Fintype.card (TangleDiagram.empty Unit).L = 0),
    LinearMap.mul_apply', mul_one]

variable [Nontrivial k]

/-- The class of the strut tensor the class of the empty diagram is not zero. -/
theorem of_strut_tmul_of_empty_ne_zero :
    TangleSpace.of k κ strut ⊗ₜ[k] TangleSpace.of k κ (TangleDiagram.empty Unit) ≠ 0 := by
  intro h
  have h1 := strutEmpty_strut_empty k κ
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The class of the strut tensor the class of the empty diagram is not the class of the empty
diagram tensor the class of the strut: the order of the two factors matters. -/
theorem of_strut_tmul_of_empty_ne_of_empty_tmul_of_strut :
    TangleSpace.of k κ strut ⊗ₜ[k] TangleSpace.of k κ (TangleDiagram.empty Unit) ≠
      TangleSpace.of k κ (TangleDiagram.empty Unit) ⊗ₜ[k] TangleSpace.of k κ strut := by
  intro h
  have h1 := strutEmpty_strut_empty k κ
  rw [h, strutEmpty, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, TangleSpace.vertexFree_of,
    if_neg (fun h => absurd h.2 (by decide) :
      ¬ (Fintype.card (TangleDiagram.empty Unit).V = 0 ∧
        Fintype.card (TangleDiagram.empty Unit).L = 2)),
    LinearMap.mul_apply', zero_mul] at h1
  exact zero_ne_one h1

end SmallDiagram

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The functional that is `1` on the empty diagram and `0` on the other diagrams vanishes on the
part of degree `n` of the space of diagrams, for `n ≠ 0`. -/
theorem vertexFree_zero_of_mem_degreePart {n : ℕ} (hn : n ≠ 0) {a : TangleSpace k κ}
    (ha : a ∈ degreePart k κ n) : vertexFree k κ 0 a = 0 := by
  have hle : degreePart k κ n ≤ LinearMap.ker (vertexFree k κ 0) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of, if_neg]
    rintro ⟨hV, hL⟩
    apply hn
    rw [← hD]
    unfold TangleDiagram.degree
    rw [hV, hL]
  exact LinearMap.mem_ker.mp (hle ha)

/-- The functional on the tensor square of the space of diagrams whose value on `a ⊗ b` is the
product of the coefficients of the empty diagram in `a` and in `b`. -/
def emptyCoeff : TangleSpace k κ ⊗[k] TangleSpace k κ →ₗ[k] k :=
  TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (vertexFree k κ 0) (vertexFree k κ 0))

/-- The functional is `1` on `∅ ⊗ ∅`. -/
theorem emptyCoeff_empty_tmul_empty :
    emptyCoeff k κ (of k κ (TangleDiagram.empty S) ⊗ₜ[k] of k κ (TangleDiagram.empty S)) = 1 := by
  rw [emptyCoeff, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, vertexFree_of,
    if_pos (⟨rfl, rfl⟩ : Fintype.card (TangleDiagram.empty S).V = 0 ∧
      Fintype.card (TangleDiagram.empty S).L = 0),
    LinearMap.mul_apply', mul_one]

/-- The functional vanishes on `a ⊗ b` when `a` has degree `i`, `b` has degree `j` and
`i + j ≠ 0`. -/
theorem emptyCoeff_tmul_of_mem_degreePart {i j : ℕ} (hij : i + j ≠ 0) {a b : TangleSpace k κ}
    (ha : a ∈ degreePart k κ i) (hb : b ∈ degreePart k κ j) :
    emptyCoeff k κ (a ⊗ₜ[k] b) = 0 := by
  rw [emptyCoeff, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  by_cases hi : i = 0
  · rw [vertexFree_zero_of_mem_degreePart k κ (n := j) (by omega) hb, mul_zero]
  · rw [vertexFree_zero_of_mem_degreePart k κ hi ha, zero_mul]

end TangleSpace

end Jacobi

end
