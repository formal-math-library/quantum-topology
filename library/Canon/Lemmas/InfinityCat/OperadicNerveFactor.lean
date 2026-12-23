/-
Factorization through a coCartesian edge of an operadic nerve.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration

/-!
# Factorization through a coCartesian edge of an operadic nerve

* `InfinityCat.IsCoCartesianEdge.exists_edge`: an edge `h` with the source of a coCartesian
  edge `e`, over the composite of the image of `e` with an edge of the base, is the composite
  of `e` with an edge over that edge of the base.
* `InfinityCat.OperadicNerve.exists_hom_of_isCoCartesianEdge`: in a simplicial subset of an
  operadic nerve, a morphism of families `G : X ⟶ Z` whose index map factors through that of
  a coCartesian morphism `F : X ⟶ Y` by a map `β` gives a morphism `Y ⟶ Z` with index map
  `β`.
* `InfinityCat.OperadicNerve.exists_index_eq_some_of_isCoCartesianEdge`: a member with a
  point of the target of a coCartesian morphism of families receives a member with a point.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

/-- Factorization through a coCartesian edge: let `e` be a `p`-coCartesian edge, `h` an edge
with the same source, and `τ` a `2`-simplex of the base whose faces opposite to the vertices
`2` and `1` are the images of `e` and of `h`.  Then there is an edge from the target of `e` to
the target of `h` over the remaining face of `τ`. -/
theorem IsCoCartesianEdge.exists_edge {X S : SSet.{u}} {p : X ⟶ S} {e : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) (h : X _⦋1⦌) (hs : X.δ 1 h = X.δ 1 e) (τ : S _⦋2⦌)
    (h₂ : S.δ 2 τ = p.app _ e) (h₁ : S.δ 1 τ = p.app _ h) :
    ∃ g : X _⦋1⦌, X.δ 1 g = X.δ 0 e ∧ X.δ 0 g = X.δ 0 h ∧ p.app _ g = S.δ 0 τ := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := he.exists_two_simplex h hs τ h₂ h₁
  refine ⟨X.δ 0 σ, ?_, ?_, SSet.δ_naturality_apply p 0 σ⟩
  · exact (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).symm
  · exact (SSet.δ_comp_δ_apply (i := 0) (j := 0) (by decide) σ).symm

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- Let `A` be a simplicial subset of an operadic nerve and `F : X ⟶ Y` a morphism of
families whose edge is coCartesian in `A`.  A morphism `G : X ⟶ Z` of `A` whose index map is
that of `F` followed by a map `β` of pointed sets gives a morphism `Y ⟶ Z` with index map
`β`. -/
theorem exists_hom_of_isCoCartesianEdge (A : (OperadicNerve U hC).Subcomplex)
    {X Y Z : Fam U hC} (F : X ⟶ Y) (G : X ⟶ Z) (β : Fin Y.1 → Option (Fin Z.1))
    (hF : edge F ∈ A.obj (op ⦋1⦌)) (hG : edge G ∈ A.obj (op ⦋1⦌))
    (he : IsCoCartesianEdge (A.ι ≫ proj U hC) (⟨edge F, hF⟩ : (A : SSet.{u + 1}) _⦋1⦌))
    (hβ : ∀ i, Fam.Hom.index G i = (Fam.Hom.index F i).bind β) :
    ∃ H : Y ⟶ Z, Fam.Hom.index H = β := by
  let α : FinPtd.of.{u + 1} X.1 ⟶ FinPtd.of Y.1 := Fam.Hom.index F
  let β' : FinPtd.of.{u + 1} Y.1 ⟶ FinPtd.of Z.1 := β
  have hs : (A : SSet.{u + 1}).δ 1 (⟨edge G, hG⟩ : (A : SSet.{u + 1}) _⦋1⦌) =
      (A : SSet.{u + 1}).δ 1 (⟨edge F, hF⟩ : (A : SSet.{u + 1}) _⦋1⦌) :=
    Subtype.ext ((δ_one_edge G).trans (δ_one_edge F).symm)
  have h₂ : (NFin.{u + 1}).δ 2 (ComposableArrows.mk₂ α β') =
      (A.ι ≫ proj U hC).app _ (⟨edge F, hF⟩ : (A : SSet.{u + 1}) _⦋1⦌) :=
    (nerve.δ₂_mk₂_eq α β').trans (proj_app_edge F).symm
  have h₁ : (NFin.{u + 1}).δ 1 (ComposableArrows.mk₂ α β') =
      (A.ι ≫ proj U hC).app _ (⟨edge G, hG⟩ : (A : SSet.{u + 1}) _⦋1⦌) := by
    refine (nerve.δ₁_mk₂_eq α β').trans (Eq.trans ?_ (proj_app_edge G).symm)
    exact congrArg ComposableArrows.mk₁ (funext fun i => (hβ i).symm)
  obtain ⟨g, hg₁, hg₀, hg⟩ := he.exists_edge _ hs _ h₂ h₁
  obtain ⟨Y', Z', H, hH⟩ := exists_edge_eq g.1
  have hY : Y' = Y := vertex_injective
    ((δ_one_edge H).symm.trans ((congrArg _ hH.symm).trans
      ((congrArg Subtype.val hg₁).trans (δ_zero_edge F))))
  have hZ : Z' = Z := vertex_injective
    ((δ_zero_edge H).symm.trans ((congrArg _ hH.symm).trans
      ((congrArg Subtype.val hg₀).trans (δ_zero_edge G))))
  subst hY hZ
  refine ⟨H, ?_⟩
  have h3 : ComposableArrows.mk₁ (X₀ := FinPtd.of.{u + 1} Y'.1) (X₁ := FinPtd.of Z'.1)
      (Fam.Hom.index H) = ComposableArrows.mk₁ β' :=
    (proj_app_edge H).symm.trans ((congrArg _ hH.symm).trans
      (hg.trans (nerve.δ₀_mk₂_eq α β')))
  exact mk₁_injective h3

/-- The members of the target of a coCartesian edge are covered by the members of the source:
let `F : X ⟶ Y` be a morphism of families whose edge is coCartesian in a simplicial subset
`A` of an operadic nerve, and suppose that `A` contains the morphisms from `X` to the family
of an object `E` with no points, to which every object with no points has a morphism.  Then a
member `Y j` with a point receives a member `X i` with a point. -/
theorem exists_index_eq_some_of_isCoCartesianEdge (A : (OperadicNerve U hC).Subcomplex)
    {X Y : Fam U hC} (F : X ⟶ Y) (hF : edge F ∈ A.obj (op ⦋1⦌))
    (he : IsCoCartesianEdge (A.ι ≫ proj U hC) (⟨edge F, hF⟩ : (A : SSet.{u + 1}) _⦋1⦌))
    (E : C) (hE : IsEmpty (U.obj E)) (hE' : ∀ M : C, IsEmpty (U.obj M) → Nonempty (M ⟶ E))
    (hA : ∀ G : X ⟶ Fam.singleObj U hC E, edge G ∈ A.obj (op ⦋1⦌))
    (j : Fin Y.1) (hj : Nonempty (U.obj (Y.2 j))) :
    ∃ i, Fam.Hom.index F i = some j ∧ Nonempty (U.obj (X.2 i)) := by
  by_contra hne
  have hne' : ∀ i, Fam.Hom.index F i = some j → IsEmpty (U.obj (X.2 i)) := fun i hi =>
    not_nonempty_iff.1 fun h => hne ⟨i, hi, h⟩
  let comp : ∀ i : Fin X.1, Fam.Component X (Fam.singleObj U hC E) i := fun i =>
    if h : Fam.Hom.index F i = some j then Sum.inr ⟨0, (hE' _ (hne' i h)).some⟩
    else Sum.inl PUnit.unit
  have hcomp : ∀ (i : Fin X.1) (m : Fin 1) (f : X.2 i ⟶ E), comp i = Sum.inr ⟨m, f⟩ →
      IsEmpty (U.obj (X.2 i)) := by
    intro i m f hf
    by_cases h : Fam.Hom.index F i = some j
    · exact hne' i h
    · simp [comp, h] at hf
  let G : X ⟶ Fam.singleObj U hC E :=
    ⟨comp, fun i m f hf => by
      have := hcomp i m f hf
      exact Function.injective_of_subsingleton _,
    fun i i' m f f' _ hf _ => by
      have := hcomp i m f hf
      rw [Set.range_eq_empty]
      exact Set.empty_disjoint _⟩
  let β : Fin Y.1 → Option (Fin 1) := fun j' => if j' = j then some 0 else none
  have hG : ∀ i, Fam.Hom.index G i = (Fam.Hom.index F i).bind β := by
    intro i
    by_cases h : Fam.Hom.index F i = some j
    · have h1 : Fam.Hom.index G i = some 0 := by
        change Sum.elim (fun _ => none) (fun p => some p.1) (comp i) = some 0
        simp [comp, h]
      rw [h1, h]
      simp [β]
    · have h1 : Fam.Hom.index G i = none := by
        change Sum.elim (fun _ => none) (fun p => some p.1) (comp i) = none
        simp [comp, h]
      rw [h1]
      rcases hi : Fam.Hom.index F i with _ | j'
      · rfl
      · have hj' : j' ≠ j := fun hjj' => h (hi.trans (congrArg some hjj'))
        simp [β, hj']
  obtain ⟨H, hH⟩ := exists_hom_of_isCoCartesianEdge A F G β hF (hA G) he hG
  obtain ⟨f, -⟩ := Fam.Hom.exists_of_index_eq_some H (a := j) (b := 0) (by rw [hH]; simp [β])
  obtain ⟨y⟩ := hj
  exact hE.false (U.map f y)

end OperadicNerve

end InfinityCat
