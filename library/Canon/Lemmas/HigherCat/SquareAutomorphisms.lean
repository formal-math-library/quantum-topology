import Canon.Lemmas.HigherCat.SquareLoops

/-!
# Squares with contractible sides and automorphisms

A homotopy cartesian square of Kan complexes with contractible sides identifies the path components
of the corner with the loops of the base at the image of a point.  A path from another vertex `v` to
this image carries these loops to loops at `v`, whose classes are the automorphisms of `v` in the
homotopy category.

## Main definitions and results

* `HigherCat.squareAutEquiv`: the components of the corner as automorphisms.
* `HigherCat.squareAutEquiv_map`: they are natural in maps of squares.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

/-- Loops carried to another vertex are natural in maps. -/
theorem edgeHom_comp_π₀LoopClass_map {M M' : SSet.{u}} {v : M _⦋0⦌} {q : Δ[0] ⟶ M}
    {γ : SSet.Edge v (SSet.yonedaEquiv q)} {q' : Δ[0] ⟶ M'} {δ : M ⟶ M'}
    {γ' : SSet.Edge (δ.app _ v) (SSet.yonedaEquiv q')} (hγ : γ'.edge = δ.app _ γ.edge)
    (h : q ≫ δ = 𝟙 Δ[0] ≫ q') [IsIso (edgeHom γ)] [IsIso (edgeHom γ')]
    (s : SSet.π₀ (hoPullback q q)) :
    edgeHom γ' ≫ π₀LoopClass q' q' (SSet.mapπ₀ (hoPullback.map (𝟙 _) (𝟙 _) δ h h) s) ≫
        inv (edgeHom γ') =
      (hoMap δ).map (edgeHom γ ≫ π₀LoopClass q q s ≫ inv (edgeHom γ)) := by
  obtain rfl : q' = q ≫ δ := (Category.id_comp _).symm.trans h.symm
  obtain rfl : γ' = γ.map δ := SSet.Edge.ext hγ
  refine (Category.assoc _ _ _).symm.trans ((IsIso.comp_inv_eq _).2 ?_)
  refine (congrArg (edgeHom (γ.map δ) ≫ ·) (π₀LoopClass_mapπ₀ δ s)).trans ?_
  refine ((hoMap δ).map_comp (edgeHom γ) _).symm.trans
    (.trans ?_ ((hoMap δ).map_comp _ (edgeHom γ)))
  simp

variable {A L R M : SSet.{u}} {a : A ⟶ L} {b : A ⟶ R} {f : L ⟶ M} {g : R ⟶ M}
  [SSet.KanComplex L] [SSet.KanComplex R] [SSet.KanComplex M] (w : a ≫ f = b ≫ g)
  (hw : IsWeakEquivalence (hoPullback.lift w)) (hL : IsWeakEquivalence (toUnit L))
  (hR : IsWeakEquivalence (toUnit R)) (z : Δ[0] ⟶ A) {v : M _⦋0⦌}
  (γ : SSet.Edge v (SSet.yonedaEquiv (z ≫ a ≫ f)))

/-- The components of the corner are the automorphisms of a vertex `v` of the base in its homotopy
category: the path `γ` from `v` to the image of a point carries the loops there to loops at `v`. -/
def squareAutEquiv : SSet.π₀ A ≃ Aut (hoVertex v) :=
  have (m : hoVertex v ⟶ hoVertex v) : IsIso m := isIso_of_kanComplex m
  have : IsIso (edgeHom γ) := isIso_of_kanComplex _
  (squareLoopsEquiv w hw hL hR z rfl).trans
    ((Equiv.ofBijective _ (bijective_π₀LoopClass _ _)).trans
      { toFun := fun m => asIso (edgeHom γ ≫ m ≫ inv (edgeHom γ))
        invFun := fun m => inv (edgeHom γ) ≫ m.hom ≫ edgeHom γ
        left_inv := fun m => by simp
        right_inv := fun m => by ext; simp })

variable {A' L' R' M' : SSet.{u}} [SSet.KanComplex L'] [SSet.KanComplex R'] [SSet.KanComplex M']
  {a' : A' ⟶ L'} {b' : A' ⟶ R'} {f' : L' ⟶ M'} {g' : R' ⟶ M'} (w' : a' ≫ f' = b' ≫ g')
  (hw' : IsWeakEquivalence (hoPullback.lift w')) (hL' : IsWeakEquivalence (toUnit L'))
  (hR' : IsWeakEquivalence (toUnit R'))

/-- **The automorphisms are natural in maps of squares.** -/
theorem squareAutEquiv_map {ω : A ⟶ A'} {α : L ⟶ L'} {β : R ⟶ R'} {δ : M ⟶ M'}
    (ha : ω ≫ a' = a ≫ α) (hb : ω ≫ b' = b ≫ β) (hf : f ≫ δ = α ≫ f') (hg : g ≫ δ = β ≫ g')
    {z' : Δ[0] ⟶ A'} (hz : z ≫ ω = z')
    {γ' : SSet.Edge (δ.app _ v) (SSet.yonedaEquiv (z' ≫ a' ≫ f'))}
    (hγ : γ'.edge = δ.app _ γ.edge) (c : SSet.π₀ A) :
    squareAutEquiv w' hw' hL' hR' z' γ' (SSet.mapπ₀ ω c) =
      (hoMap δ).mapAut (hoVertex v) (squareAutEquiv w hw hL hR z γ c) := by
  have h : (z ≫ a ≫ f) ≫ δ = 𝟙 Δ[0] ≫ z' ≫ a' ≫ f' := by
    rw [← hz, Category.id_comp, Category.assoc, Category.assoc, Category.assoc, hf, reassoc_of% ha]
  have : IsIso (edgeHom γ) := isIso_of_kanComplex _
  have : IsIso (edgeHom γ') := isIso_of_kanComplex _
  refine Iso.ext (.trans ?_ (edgeHom_comp_π₀LoopClass_map hγ h _))
  exact congrArg (fun s => edgeHom γ' ≫ π₀LoopClass _ _ s ≫ inv (edgeHom γ'))
    (squareLoopsEquiv_map w hw hL hR w' hw' hL' hR' ha hb hf hg z rfl z' hz rfl h c)

end HigherCat

end
