import Canon.Lemmas.LanglandsTheory.UnitAssociative.PartValues

/-!
# Properties of single leaves along edges over the parts

A property of modules in tuples that is kept by quasi-isomorphisms over a constant algebra is kept
along the edges of a section that change the part and keep the level and the algebra.  Vanishing
of homology in a degree is one.

## Main results

* `LanglandsTheory.homologyVanishes_iff_of_isQuasiIsoAt`: vanishing;
* `LanglandsTheory.leaves_single_of_eq`: leaves where the level stays;
* `LanglandsTheory.iff_of_edge`, `LanglandsTheory.iff_of_levelEdge`: the edges.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

/-- A quasi-isomorphism at a position with one input keeps the degrees with homology. -/
theorem homologyVanishes_iff_of_isQuasiIsoAt {k : Type u} [CommRing k] {A B : ModuleTuple.{u} k}
    (G : A ⟶ B) {i : Fin A.index.card} {j : Fin B.index.card}
    (hi : fibre G.indexHom j = {i}) (hq : (G.maps j).IsQuasiIsoAt i) (n : ℤ) :
    (A.obj i).HomologyVanishes n ↔ (B.obj j).HomologyVanishes n := by
  have single : ∀ (x : (A.obj i).carrier) (hx : x ∈ (A.obj i).deg n),
      (G.maps j).single i n x hx = positionHom G hi x := fun x hx =>
    (ModuleTuple.unaryPart_homog G rfl hi x hx).symm
  refine ⟨fun h y hy => ?_, fun h x hx => (hq n).2 x hx (h ?_)⟩
  · obtain ⟨x, hx, hxy⟩ := (hq n).1 y hy
    rw [single] at hxy
    simpa using sub_mem (positionHom_mem_boundaries G hi (h hx)) hxy
  · rw [single]
    exact positionHom_mem_cycles G hi hx

/-- A member of the leaves is a leaf. -/
theorem exists_leaf_eq {α : Type*} [LinearOrder α] {s : Finset α} {a : α} (ha : a ∈ s) :
    ∃ d, s.orderEmbOfFin rfl d = a :=
  ⟨_, congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨a, ha⟩)⟩

/-- In a set with a single member every position is the first. -/
theorem val_eq_zero_of_subset_singleton {α : Type*} {s : Finset α} {a : α}
    (hs : s ⊆ {a}) (d : Fin s.card) : (d : ℕ) = 0 := by
  have h := Finset.card_le_card hs
  rw [Finset.card_singleton] at h
  omega

section Leaves

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n : ℕ}
  {σ : ComposableArrows O n} {i i' l j j' : Fin (n + 1)} {hil : i ≤ l} {hlj : l ≤ j}
  {r : Fin (π.obj (σ.obj j)).card} {hil' : i' ≤ l} {hlj' : l ≤ j'}
  {r' : Fin (π.obj (σ.obj j')).card}
  (h : (⟨i, l, j, hil, hlj, r⟩ : SubOperation π σ) ⟶ ⟨i', l, j', hil', hlj', r'⟩)

/-- Where the level stays the one leaf over a leaf has its position. -/
theorem leaves_single_of_eq {c : Fin (⟨i, l, j, hil, hlj, r⟩ : SubOperation π σ).leaves.card}
    {d : Fin (⟨i', l, j', hil', hlj', r'⟩ : SubOperation π σ).leaves.card}
    (hcd : (⟨i, l, j, hil, hlj, r⟩ : SubOperation π σ).leaves.orderEmbOfFin rfl c =
      (⟨i', l, j', hil', hlj', r'⟩ : SubOperation π σ).leaves.orderEmbOfFin rfl d) :
    ({c' | SubOperation.leavesMap h c' = some d} : Finset _) = {c} := by
  obtain ⟨c₀, hc₀⟩ := exists_leaves_single h d
  rw [Finset.mem_singleton.1 (hc₀.subset (Finset.mem_filter.2 ⟨Finset.mem_univ c,
    (leavesMap_eq_some_iff h).2 ((positionMap_levelEq h _).trans (congrArg some hcd))⟩)), hc₀]

end Leaves

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k} {n : ℕ}
  {σ : ComposableArrows O n} {s : partPoints ω σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s) {x y : SubOperation π σ}

include hs in
/-- The algebras of the value of a section are those of the space. -/
theorem moduleFamilyToAlgebra_section {d : ℕ} (e : (partPoints ω σ) _⦋d⦌) :
    (moduleFamilyToAlgebra k).app _ (s.app _ e) =
      β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e) :=
  (congrArg Prod.fst (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋d⦌)) e) :)

variable {Pr : ∀ v : (moduleFamily k) _⦋0⦌, Fin (vertexTuple v).index.card → Prop}
  (hPr : ∀ {v w : (moduleFamily k) _⦋0⦌} (e : SSet.Edge v w) {i j},
    fibre (levelEdgeMap e).indexHom j = {i} → ((levelEdgeMap e).maps j).IsQuasiIsoAt i →
      (moduleFamilyToAlgebra k).app _ e.edge =
        (DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _ v) → (Pr v i ↔ Pr w j))
  {P : PartPoint ω σ x} {Q : PartPoint ω σ y} {e : SSet.Edge P.point Q.point} {f : x ⟶ y}

include hPr in
/-- **A leaf with one leaf over it along an edge over a constant algebra.** -/
theorem iff_of_edge
    (he : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge =
      ComposableArrows.mk₁ f)
    (hβ : β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge) =
      (DGAlgebra k).σ 0 (β.app _ P.val))
    {c : Fin x.leaves.card} {d : Fin y.leaves.card}
    (hc : ({c' | SubOperation.leavesMap f c' = some d} : Finset _) = {c})
    (hq : ((levelEdgeMap (e.map s)).maps (leafPosition hs Q d)).IsQuasiIsoAt (leafPosition hs P c)) :
    Pr (s.app _ P.point) (leafPosition hs P c) ↔ Pr (s.app _ Q.point) (leafPosition hs Q d) := by
  refine hPr (e.map s) ?_ hq ?_
  · rw [fibre_eq_leaves hs he, hc, Finset.map_singleton]
    rfl
  · exact (moduleFamilyToAlgebra_section hs e.edge).trans
      (hβ.trans (congrArg ((DGAlgebra k).σ 0) (moduleFamilyToAlgebra_section hs P.point).symm))

include hPr in
/-- **A leaf along an edge that keeps the level and the algebra.** -/
theorem iff_of_levelEdge [Algebra ℚ k]
    (he : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge =
      ComposableArrows.mk₁ f)
    (hl : x.level = y.level)
    (hβ : β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge) =
      (DGAlgebra k).σ 0 (β.app _ P.val))
    {c : Fin x.leaves.card} {d : Fin y.leaves.card}
    (hc : ({c' | SubOperation.leavesMap f c' = some d} : Finset _) = {c}) :
    Pr (s.app _ P.point) (leafPosition hs P c) ↔ Pr (s.app _ Q.point) (leafPosition hs Q d) := by
  refine iff_of_edge hs hPr he hβ hc (isQuasiIsoAt_of_levelEdge hs he hl hβ ?_)
  rw [fibre_eq_leaves hs he, hc, Finset.map_singleton]
  rfl

end LanglandsTheory

end
