import Canon.HigherCat.CoherentNat

/-!
# Functoriality of homotopy coherent natural transformations

Identities for the maps `HigherCat.coherentNat.precomp`, `HigherCat.coherentNat.postcomp`,
`HigherCat.coherentNat.ofNatTrans` and `HigherCat.coherentNat.evalAt`, first for coherent
families over an arbitrary parameter object and then for the simplicial set of homotopy coherent
natural transformations.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D]

/-- Precomposing a family with the identity transformation does nothing. -/
theorem CoherentFamily.precomp_id {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    (φ : CoherentFamily F G K) : φ.precomp (𝟙 F) = φ := by
  funext n σ
  simp [CoherentFamily.precomp]

/-- Precomposing a family with a composite is precomposing twice. -/
theorem CoherentFamily.precomp_comp {F F' F'' G : D ⥤ SSet.{u}} {K : SSet.{u}} (α : F'' ⟶ F')
    (β : F' ⟶ F) (φ : CoherentFamily F G K) :
    φ.precomp (α ≫ β) = (φ.precomp β).precomp α := by
  funext n σ
  simp [CoherentFamily.precomp]

/-- Postcomposing a family with the identity transformation does nothing. -/
theorem CoherentFamily.postcomp_id {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    (φ : CoherentFamily F G K) : φ.postcomp (𝟙 G) = φ := by
  funext n σ
  simp [CoherentFamily.postcomp]

/-- Postcomposing a family with a composite is postcomposing twice. -/
theorem CoherentFamily.postcomp_comp {F G G' G'' : D ⥤ SSet.{u}} {K : SSet.{u}} (β : G ⟶ G')
    (γ : G' ⟶ G'') (φ : CoherentFamily F G K) :
    φ.postcomp (β ≫ γ) = (φ.postcomp β).postcomp γ := by
  funext n σ
  simp [CoherentFamily.postcomp]

/-- Precomposition and postcomposition of families commute. -/
theorem CoherentFamily.precomp_postcomp {F F' G G' : D ⥤ SSet.{u}} {K : SSet.{u}} (α : F' ⟶ F)
    (β : G ⟶ G') (φ : CoherentFamily F G K) :
    (φ.postcomp β).precomp α = (φ.precomp α).postcomp β := by
  funext n σ
  simp [CoherentFamily.precomp, CoherentFamily.postcomp]

/-- Precomposing the family of a natural transformation gives the family of the composite. -/
theorem CoherentFamily.precomp_ofNatTrans {F F' G : D ⥤ SSet.{u}} (β : F' ⟶ F) (α : F ⟶ G)
    (K : SSet.{u}) :
    (CoherentFamily.ofNatTrans α K).precomp β = CoherentFamily.ofNatTrans (β ≫ α) K := by
  funext n σ
  simp only [CoherentFamily.precomp, CoherentFamily.ofNatTrans, NatTrans.comp_app]
  rw [whiskerRight_fst_assoc, β.naturality_assoc]

/-- Postcomposing the family of a natural transformation gives the family of the composite. -/
theorem CoherentFamily.postcomp_ofNatTrans {F G G' : D ⥤ SSet.{u}} (α : F ⟶ G) (β : G ⟶ G')
    (K : SSet.{u}) :
    (CoherentFamily.ofNatTrans α K).postcomp β = CoherentFamily.ofNatTrans (α ≫ β) K := by
  funext n σ
  simp [CoherentFamily.postcomp, CoherentFamily.ofNatTrans]

set_option backward.isDefEq.respectTransparency false in
/-- The value of the family of a natural transformation `α` at a vertex `x` is the constant
map at the vertex `α x`. -/
theorem CoherentFamily.evalAt_ofNatTrans {F G : D ⥤ SSet.{u}} (α : F ⟶ G) (K : SSet.{u})
    (d : D) (x : F.obj d _⦋0⦌) :
    (CoherentFamily.ofNatTrans α K).evalAt d x = SSet.const ((α.app d).app _ x) := by
  simp only [CoherentFamily.evalAt, CoherentFamily.ofNatTrans]
  erw [lift_fst_assoc, F.map_id, Category.id_comp, SSet.const_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The value of a precomposed family at a vertex is the value of the family at the image of
the vertex. -/
theorem CoherentFamily.evalAt_precomp {F F' G : D ⥤ SSet.{u}} {K : SSet.{u}} (β : F' ⟶ F)
    (d : D) (x : F'.obj d _⦋0⦌) (φ : CoherentFamily F G K) :
    (φ.precomp β).evalAt d x = φ.evalAt d ((β.app d).app _ x) := by
  simp only [CoherentFamily.evalAt, CoherentFamily.precomp]
  erw [lift_whiskerRight_assoc, SSet.const_comp]
  rfl

/-- The value of a postcomposed family at a vertex is the value of the family followed by the
component of the transformation. -/
theorem CoherentFamily.evalAt_postcomp {F G G' : D ⥤ SSet.{u}} {K : SSet.{u}} (β : G ⟶ G')
    (d : D) (x : F.obj d _⦋0⦌) (φ : CoherentFamily F G K) :
    (φ.postcomp β).evalAt d x = φ.evalAt d x ≫ β.app d := by
  simp only [CoherentFamily.evalAt, CoherentFamily.postcomp]
  rfl

/-- Precomposition with the identity transformation is the identity map. -/
theorem coherentNat.precomp_id (F G : D ⥤ SSet.{u}) :
    coherentNat.precomp (𝟙 F) G = 𝟙 _ := by
  ext Δ φ
  exact Subtype.ext (CoherentFamily.precomp_id φ.1)

/-- Precomposition is contravariantly functorial in the source diagram. -/
theorem coherentNat.precomp_comp {F F' F'' : D ⥤ SSet.{u}} (α : F'' ⟶ F') (β : F' ⟶ F)
    (G : D ⥤ SSet.{u}) :
    coherentNat.precomp (α ≫ β) G = coherentNat.precomp β G ≫ coherentNat.precomp α G := by
  ext Δ φ
  exact Subtype.ext (CoherentFamily.precomp_comp α β φ.1)

/-- Postcomposition with the identity transformation is the identity map. -/
theorem coherentNat.postcomp_id (F G : D ⥤ SSet.{u}) :
    coherentNat.postcomp F (𝟙 G) = 𝟙 _ := by
  ext Δ φ
  exact Subtype.ext (CoherentFamily.postcomp_id φ.1)

/-- Postcomposition is functorial in the target diagram. -/
theorem coherentNat.postcomp_comp (F : D ⥤ SSet.{u}) {G G' G'' : D ⥤ SSet.{u}} (β : G ⟶ G')
    (γ : G' ⟶ G'') :
    coherentNat.postcomp F (β ≫ γ) = coherentNat.postcomp F β ≫ coherentNat.postcomp F γ := by
  ext Δ φ
  exact Subtype.ext (CoherentFamily.postcomp_comp β γ φ.1)

/-- Precomposition and postcomposition commute. -/
theorem coherentNat.precomp_postcomp {F F' G G' : D ⥤ SSet.{u}} (α : F' ⟶ F) (β : G ⟶ G') :
    coherentNat.postcomp F β ≫ coherentNat.precomp α G' =
      coherentNat.precomp α G ≫ coherentNat.postcomp F' β := by
  ext Δ φ
  exact Subtype.ext (CoherentFamily.precomp_postcomp α β φ.1)

/-- Precomposition maps the vertex of a natural transformation to the vertex of the
composite. -/
theorem coherentNat.precomp_ofNatTrans {F F' G : D ⥤ SSet.{u}} (β : F' ⟶ F) (α : F ⟶ G) :
    (coherentNat.precomp β G).app _ (coherentNat.ofNatTrans α) =
      coherentNat.ofNatTrans (β ≫ α) :=
  Subtype.ext (CoherentFamily.precomp_ofNatTrans β α _)

/-- Postcomposition maps the vertex of a natural transformation to the vertex of the
composite. -/
theorem coherentNat.postcomp_ofNatTrans {F G G' : D ⥤ SSet.{u}} (α : F ⟶ G) (β : G ⟶ G') :
    (coherentNat.postcomp F β).app _ (coherentNat.ofNatTrans α) =
      coherentNat.ofNatTrans (α ≫ β) :=
  Subtype.ext (CoherentFamily.postcomp_ofNatTrans α β _)

/-- Evaluating the vertex of a natural transformation `α` at a vertex `x` gives `α x`. -/
theorem coherentNat.evalAt_ofNatTrans {F G : D ⥤ SSet.{u}} (α : F ⟶ G) (d : D)
    (x : F.obj d _⦋0⦌) :
    (coherentNat.evalAt d x).app _ (coherentNat.ofNatTrans α) = (α.app d).app _ x :=
  (congrArg SSet.yonedaEquiv (CoherentFamily.evalAt_ofNatTrans α _ d x)).trans
    (SSet.yonedaEquiv_const _)

/-- Evaluation after precomposition is evaluation at the image vertex. -/
theorem coherentNat.precomp_evalAt {F F' G : D ⥤ SSet.{u}} (β : F' ⟶ F) (d : D)
    (x : F'.obj d _⦋0⦌) :
    coherentNat.precomp β G ≫ coherentNat.evalAt d x =
      coherentNat.evalAt d ((β.app d).app _ x) := by
  ext Δ φ
  exact congrArg SSet.yonedaEquiv (CoherentFamily.evalAt_precomp β d x φ.1)

/-- Evaluation is natural in the target diagram. -/
theorem coherentNat.postcomp_evalAt {F G G' : D ⥤ SSet.{u}} (β : G ⟶ G') (d : D)
    (x : F.obj d _⦋0⦌) :
    coherentNat.postcomp F β ≫ coherentNat.evalAt d x = coherentNat.evalAt d x ≫ β.app d := by
  ext Δ φ
  exact (congrArg SSet.yonedaEquiv (CoherentFamily.evalAt_postcomp β d x φ.1)).trans
    (SSet.yonedaEquiv_comp _ _)

end HigherCat
