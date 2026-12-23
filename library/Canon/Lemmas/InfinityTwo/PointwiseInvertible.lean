import Canon.Lemmas.InfinityTwo.Bifibrant

/-!
# Invertible edges of the simplicial sets of maps

For a Reedy fibrant simplicial object in simplicial sets, an edge of the quasicategory of maps from
a simplicial set `K` is invertible when its values at all simplices of `K` are invertible.

## Main definitions and results

* `AdditionalLemmas.InfinityTwo.levelIso`: the maps from a simplex are a level.
* `AdditionalLemmas.InfinityTwo.IsReedyFibrant.isInvertibleEdge_shapeSpace_iff`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet HigherFusion FoundationalLemmas.Joyal

namespace AdditionalLemmas.InfinityTwo

variable {H : SimplicialObject SSet.{u}} {K : SSet.{u}}

/-- The value of the maps out of `K` at a simplex of `K`. -/
def valueAt (H : SimplicialObject SSet.{u}) {a : SimplexCategoryᵒᵖ} (x : K.obj a) :
    shapeSpace K H ⟶ H.obj a where
  app q := ↾fun s => shapeSpace.value s x

/-- The maps out of a simplex are the values at this simplex. -/
noncomputable def levelIso (H : SimplicialObject SSet.{u}) (n : ℕ) :
    shapeSpace (Δ[n] : SSet.{u}) H ≅ H _⦋n⦌ :=
  shapeIso (Checks.FunctorSpace.simplexIso n).symm H ≪≫ shapeSpace.evalIso (op ⦋n⦌) H

/-- The isomorphism is the value at the simplex itself. -/
theorem levelIso_hom (n : ℕ) : (levelIso H n).hom = valueAt H (SSet.yonedaEquiv (𝟙 Δ[n])) := by
  rfl

/-- The invertible edges of the levels. -/
def invertibleEdges (H : SimplicialObject SSet.{u}) : Subfunctor (H.flip.obj (op ⦋1⦌)) where
  obj a := {e | (H.obj a).IsInvertibleEdge e}
  map θ e he := by
    obtain ⟨I⟩ := he
    exact ⟨(I.map (H.map θ)).ofEq rfl⟩

/-- The edge that a map out of the interval of the Joyal model structure names. -/
noncomputable abbrev edgeOf {X : SSet.{u}} (v : freeInversionInterval.{u} ⟶ X) : X _⦋1⦌ :=
  SSet.yonedaEquiv (freeInversionInterval.edge ≫ v)

/-- The maps out of the interval of the Joyal model structure name invertible edges. -/
noncomputable def intervalEdge (hH : ∀ a, Quasicategory (H.obj a)) :
    H ⋙ coyoneda.obj (op freeInversionInterval.{u}) ⟶ (invertibleEdges H).toFunctor where
  app a := ↾fun v : freeInversionInterval.{u} ⟶ H.obj a => ⟨edgeOf v, by
    have := hH a
    exact isInvertibleEdge_edge_comp v⟩
  naturality a b θ := by
    ext v
    exact Subtype.ext ((congrArg SSet.yonedaEquiv (Category.assoc freeInversionInterval.edge
      (v : freeInversionInterval.{u} ⟶ H.obj a) (H.map θ)).symm).trans (SSet.yonedaEquiv_comp _ _))

variable (hH : IsReedyFibrant H)

include hH

/-- The maps out of a simplicial set form a quasicategory. -/
theorem IsReedyFibrant.quasicategory_shapeSpace (K : SSet.{u}) : Quasicategory (shapeSpace K H) :=
  (hH.isIsofibration (𝟙 K)).1

/-- The levels are quasicategories. -/
theorem IsReedyFibrant.quasicategory (a : SimplexCategoryᵒᵖ) : Quasicategory (H.obj a) :=
  have := hH.quasicategory_shapeSpace Δ[a.unop.len]
  InfinityCat.quasicategory_of_iso (levelIso H a.unop.len)

/-- Every family of invertible edges of the levels comes from maps out of the interval. -/
theorem IsReedyFibrant.rlp_intervalEdge :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (intervalEdge hH.quasicategory) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {v w} sq => ?_⟩
  let e : (shapeSpace (Δ[n] : SSet.{u}) H) _⦋1⦌ := w ≫ (invertibleEdges H).ι
  have he : (shapeSpace (Δ[n] : SSet.{u}) H).IsInvertibleEdge e := by
    obtain ⟨I⟩ := (w.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 Δ[n]))).2
    refine ⟨(I.map (levelIso H n).inv).ofEq ?_⟩
    exact congrArg (fun t : shapeSpace (Δ[n] : SSet.{u}) H ⟶ _ => t.app _ e)
      (levelIso H n).hom_inv_id
  obtain ⟨l, hl, hlv⟩ := exists_lift_freeInversionInterval
    (hH.isIsofibration (∂Δ[n] : SSet.Subcomplex _).ι)
    ((Checks.FunctorSpace.homEquiv _ H _).symm v) he
    (shapeSpace.hom_ext fun a x => congrArg Subtype.val (congrArg
      (fun t : (∂Δ[n] : SSet.{u}) ⟶ (invertibleEdges H).toFunctor => t.app a x) sq.w).symm)
  refine ⟨⟨{ l := Checks.FunctorSpace.homEquiv _ H _ l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · exact congrArg (Checks.FunctorSpace.homEquiv _ H _) hlv
  · ext a x
    exact Subtype.ext (congrArg (fun s : (shapeSpace (Δ[n] : SSet.{u}) H) _⦋1⦌ =>
      shapeSpace.value s x) hl)

/-- **Pointwise invertible edges are invertible.** -/
theorem IsReedyFibrant.isInvertibleEdge_shapeSpace_iff (e : (shapeSpace K H) _⦋1⦌) :
    (shapeSpace K H).IsInvertibleEdge e ↔
      ∀ (a : SimplexCategoryᵒᵖ) (x : K.obj a),
        (H.obj a).IsInvertibleEdge (shapeSpace.value e x) := by
  refine ⟨fun ⟨I⟩ a x => ⟨(I.map (valueAt H x)).ofEq rfl⟩, fun h => ?_⟩
  let w : K ⟶ (invertibleEdges H).toFunctor := Subfunctor.lift (e : K ⟶ H.flip.obj (op ⦋1⦌)) (by
    rintro a _ ⟨x, rfl⟩
    exact h a x)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : K.Subcomplex).ι
    (intervalEdge hH.quasicategory) w := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  have := hH.rlp_intervalEdge (⊥ : K.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  let l := (Checks.FunctorSpace.homEquiv _ H _).symm sq.lift
  have hl : edgeOf l = e := shapeSpace.hom_ext fun a x => congrArg Subtype.val (congrArg
    (fun t : K ⟶ (invertibleEdges H).toFunctor => t.app a x) sq.fac_right)
  have := hH.quasicategory_shapeSpace K
  exact hl ▸ isInvertibleEdge_edge_comp l

end AdditionalLemmas.InfinityTwo
