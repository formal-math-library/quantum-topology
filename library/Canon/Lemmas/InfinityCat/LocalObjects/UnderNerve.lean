import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.NerveCriterion

/-!
# Arrows out of an object of a category

In the nerve of a category the arrows out of an object are the morphisms out of it: the fat slice
under the object is the nerve of the category of structured arrows.

## Main definitions and results

* `InfinityCat.altSliceUnder.nerveIso`: the isomorphism, over the nerve of the category.
* `InfinityCat.altSliceUnder.edge_nerveIso_hom`: a morphism goes to itself as an edge.
* `InfinityCat.altSliceUnder.nerveIso_inv_id`: the trivial arrow is the identity.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

noncomputable section

namespace InfinityCat.altSliceUnder

section

variable {C Z : SSet.{u}} {x : C _⦋0⦌}

/-- The tautological cylinder at the map of a homotopy. -/
theorem mk_cylinder (G : Z ⊗ Δ[1] ⟶ C) (h : ι₀ ≫ G = SSet.const x) :
    (mk G h ▷ Δ[1]) ≫ altSlice.cylinder x = G := by
  rw [mk, altSlice.lift_cylinder, ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight,
    Category.id_comp]

/-- The edge of a vertex is read off the tautological cylinder. -/
theorem edge_eq (v : (altSliceUnder x) _⦋0⦌) :
    edge v = lift (SSet.const v) (𝟙 Δ[1]) ≫ altSlice.cylinder x := by
  obtain ⟨G, h, hG⟩ := exists_mk_eq (𝟙 (altSliceUnder x))
  have hc := mk_cylinder G h
  rw [hG, id_whiskerRight, Category.id_comp] at hc
  rw [hc, ← edge_mk G h v, hG]
  rfl

end

variable {K : Type max u v} [Category.{v} K] (X : (nerve K) _⦋0⦌)

/-- The morphisms out of an object start at it. -/
theorem ι₀_structuredArrowHom :
    ι₀ ≫ nerveHomotopy (structuredArrowHom (nerveEquiv X) (𝟭 K)) = SSet.const X := by
  rw [ι₀_nerveHomotopy, nerveMap_const]
  exact congrArg SSet.const (nerveEquiv.symm_apply_apply X)

/-- A chain of morphisms out of an object as a simplex of arrows out of it. -/
def ofStructuredArrow : nerve (StructuredArrow (nerveEquiv X) (𝟭 K)) ⟶ altSliceUnder X :=
  mk _ (ι₀_structuredArrowHom X)

/-- A chain of morphisms out of an object ends at its chain of targets. -/
theorem ofStructuredArrow_forget :
    ofStructuredArrow X ≫ altSlice.forget _ = nerveMap (StructuredArrow.proj _ _) :=
  (mk_forget _ _).trans (ι₁_nerveHomotopy _)

/-- In the nerve of a category every simplex of arrows out of an object is one chain of morphisms
out of it. -/
theorem exists_inverse_ofStructuredArrow :
    ∃ r, ofStructuredArrow X ≫ r = 𝟙 _ ∧ r ≫ ofStructuredArrow X = 𝟙 _ := by
  obtain ⟨r, hr, hr'⟩ := exists_lift_structuredArrow (nerveEquiv X) (𝟭 K) (altSlice.forget _)
    (altSlice.cylinder X)
    (altSlice.ι₀_cylinder.trans (congrArg SSet.const (nerveEquiv.symm_apply_apply X).symm))
    altSlice.ι₁_cylinder
  refine ⟨r, structuredArrow_hom_ext ?_ ?_, altSlice.hom_ext_cylinder ?_ ?_⟩
  · rw [Category.assoc, hr, ofStructuredArrow_forget, Category.id_comp]
  · rw [comp_whiskerRight_assoc, hr', ofStructuredArrow, mk_cylinder, id_whiskerRight,
      Category.id_comp]
  · rw [comp_whiskerRight_assoc, ofStructuredArrow, mk_cylinder, hr', id_whiskerRight,
      Category.id_comp]
  · rw [Category.assoc, ofStructuredArrow_forget, hr, Category.id_comp]

/-- In the nerve of a category the arrows out of an object are the nerve of the category of the
morphisms out of it. -/
def nerveIso : nerve (StructuredArrow (nerveEquiv X) (𝟭 K)) ≅ altSliceUnder X where
  hom := ofStructuredArrow X
  inv := (exists_inverse_ofStructuredArrow X).choose
  hom_inv_id := (exists_inverse_ofStructuredArrow X).choose_spec.1
  inv_hom_id := (exists_inverse_ofStructuredArrow X).choose_spec.2

/-- The isomorphism lies over the nerve of the category. -/
@[reassoc]
theorem nerveIso_hom_forget :
    (nerveIso X).hom ≫ altSlice.forget _ = nerveMap (StructuredArrow.proj _ _) :=
  ofStructuredArrow_forget X

/-- The inverse isomorphism lies over the nerve of the category. -/
@[reassoc]
theorem nerveIso_inv_proj :
    (nerveIso X).inv ≫ nerveMap (StructuredArrow.proj _ _) = altSlice.forget _ :=
  (Iso.inv_comp_eq _).2 (nerveIso_hom_forget X).symm

/-- A morphism out of an object goes to itself as an edge. -/
theorem edge_nerveIso_hom (f : StructuredArrow (nerveEquiv X) (𝟭 K)) :
    SSet.yonedaEquiv (edge ((nerveIso X).hom.app _ (nerveEquiv.symm f))) =
      ComposableArrows.mk₁ f.hom :=
  (congrArg SSet.yonedaEquiv (edge_mk _ (ι₀_structuredArrowHom X) _)).trans
    (component_nerveHomotopy _ f)

/-- The morphisms of the chains of the inverse isomorphism are the arrows out of the object. -/
theorem nerveIso_inv_structuredArrowHom :
    ((nerveIso X).inv ▷ Δ[1]) ≫ nerveHomotopy (structuredArrowHom (nerveEquiv X) (𝟭 K)) =
      altSlice.cylinder X := by
  rw [← mk_cylinder _ (ι₀_structuredArrowHom X), ← comp_whiskerRight_assoc]
  exact (congrArg (fun φ => (φ ▷ Δ[1]) ≫ altSlice.cylinder X) (nerveIso X).inv_hom_id).trans
    (by rw [id_whiskerRight, Category.id_comp])

/-- An arrow out of an object goes to itself as a morphism. -/
theorem hom_nerveIso_inv (v : (altSliceUnder X) _⦋0⦌) :
    ComposableArrows.mk₁ (nerveEquiv ((nerveIso X).inv.app _ v)).hom =
      SSet.yonedaEquiv (edge v) := by
  rw [edge_eq, ← nerveIso_inv_structuredArrowHom, lift_whiskerRight_assoc, SSet.const_comp]
  exact (component_nerveHomotopy (structuredArrowHom (nerveEquiv X) (𝟭 K)) _).symm.trans
    (congrArg (fun w => SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ _))
      (nerveEquiv.symm_apply_apply _))

/-- The trivial arrow is the identity. -/
theorem nerveIso_inv_id :
    nerveEquiv ((nerveIso X).inv.app _ (id X)) =
      StructuredArrow.mk (T := 𝟭 K) (Y := nerveEquiv X) (𝟙 _) := by
  have h := hom_nerveIso_inv X (id X)
  rw [edge_id] at h
  have h' : SSet.yonedaEquiv (SSet.const X : Δ[1] ⟶ nerve K) =
      ComposableArrows.mk₁ (𝟙 (nerveEquiv X)) :=
    (congrArg (fun α : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (nerve K).map α.op X)
      (Subsingleton.elim _ (SimplexCategory.σ 0))).trans
        ((congrArg ((nerve K).σ 0) (nerveEquiv.symm_apply_apply X).symm).trans
          (nerve.σ₀_mk₀_eq (nerveEquiv X)))
  obtain ⟨_, hr, e⟩ := (mk₁_eq_mk₁_iff _ _).1 (h.trans h')
  exact StructuredArrow.obj_ext _ _ hr (by simp [e])

end InfinityCat.altSliceUnder
