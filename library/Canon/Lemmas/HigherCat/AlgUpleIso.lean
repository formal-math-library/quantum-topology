import Canon.HigherCat.AlgUple
import Canon.Lemmas.InfinityCat.CompositeIso
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# The uple space of composite algebras along an isomorphism over the base

An isomorphism `e : C ≅ D` over the base `N((Δⁿ)ᵒᵖ)` identifies the simplicial sets of
composite algebras of `p` and of `q`, hence the spaces of chains of composite algebras, and
the uple spaces of composite algebras: being the uple space of composite algebras depends only
on the isomorphism class over the base.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace HigherCat

variable {n : ℕ} {C D : SSet.{u}} {p : C ⟶ NDelta.{u} n} {q : D ⟶ NDelta.{u} n}

/-- The vertex of the composite of a map with `φ` is the image of the vertex of the map. -/
theorem homVertexEquiv_comp {X : SSet.{u}} (A : X ⟶ C) (φ : C ⟶ D) :
    homVertexEquiv X D (A ≫ φ) = ((ihom X).map φ).app _ (homVertexEquiv X C A) :=
  rfl

/-- The map of the image of a vertex under composition with `φ` is the composite. -/
theorem homVertexEquiv_symm_map {X : SSet.{u}} (φ : C ⟶ D) (v : ((ihom X).obj C) _⦋0⦌) :
    (homVertexEquiv X D).symm (((ihom X).map φ).app _ v) = (homVertexEquiv X C).symm v ≫ φ := by
  apply (homVertexEquiv X D).injective
  rw [Equiv.apply_symm_apply, homVertexEquiv_comp, Equiv.apply_symm_apply]

/-- Composition with an isomorphism over the base sends the simplices of the simplicial set of
composite algebras of `p` to those of `q`. -/
theorem map_mem_compositeAlg (e : C ≅ D) (h : e.hom ≫ q = p) (I : Fin n → SimplexCategory)
    {Δ : SimplexCategoryᵒᵖ} (x : ((ihom (NDelta.over.{u} I)).obj C).obj Δ)
    (hx : x ∈ (compositeAlg p I).obj Δ) :
    ((ihom (NDelta.over.{u} I)).map e.hom).app Δ x ∈ (compositeAlg q I).obj Δ := by
  obtain ⟨⟨hfib, halg⟩, hcomp⟩ := hx
  have hnat : ∀ v : ⦋0⦌ ⟶ Δ.unop,
      ((ihom (NDelta.over.{u} I)).obj D).map v.op
          (((ihom (NDelta.over.{u} I)).map e.hom).app Δ x) =
        ((ihom (NDelta.over.{u} I)).map e.hom).app _
          (((ihom (NDelta.over.{u} I)).obj C).map v.op x) :=
    fun v => (NatTrans.naturality_apply ((ihom (NDelta.over.{u} I)).map e.hom) v.op x).symm
  refine ⟨⟨?_, fun v => ?_⟩, fun v => ?_⟩
  · have hq : ((ihom (NDelta.over.{u} I)).map q).app Δ
        (((ihom (NDelta.over.{u} I)).map e.hom).app Δ x) =
        ((ihom (NDelta.over.{u} I)).map p).app Δ x := by
      rw [← h, Functor.map_comp]
      rfl
    have hfib' : ((ihom (NDelta.over.{u} I)).map p).app Δ x ∈
        (Subcomplex.ofSimplex (homVertexEquiv _ _ (NDelta.overProj.{u} I))).obj Δ := hfib
    have hgoal : ((ihom (NDelta.over.{u} I)).map q).app Δ
        (((ihom (NDelta.over.{u} I)).map e.hom).app Δ x) ∈
        (Subcomplex.ofSimplex (homVertexEquiv _ _ (NDelta.overProj.{u} I))).obj Δ := by
      rw [hq]
      exact hfib'
    exact hgoal
  · change IsDeltaAlg _ q ((homVertexEquiv _ _).symm _)
    rw [hnat v, homVertexEquiv_symm_map]
    exact IsDeltaAlg.comp_iso_over e h (halg v)
  · change DeltaAlg.IsComposite q I ((homVertexEquiv _ _).symm _)
    rw [hnat v, homVertexEquiv_symm_map]
    exact DeltaAlg.IsComposite.comp_iso_over e h (hcomp v)

/-- The inverse of an isomorphism over the base is an isomorphism over the base. -/
theorem iso_symm_over (e : C ≅ D) (h : e.hom ≫ q = p) : e.symm.hom ≫ p = q := by
  rw [Iso.symm_hom, ← h, e.inv_hom_id_assoc]

/-- Composition with an isomorphism over the base maps the simplicial set of composite algebras
of `p` into that of `q`. -/
theorem range_comp_map_le_compositeAlg (e : C ≅ D) (h : e.hom ≫ q = p)
    (I : Fin n → SimplexCategory) :
    Subcomplex.range ((compositeAlg p I).ι ≫ (ihom (NDelta.over.{u} I)).map e.hom) ≤
      compositeAlg q I := by
  rintro Δ _ ⟨x, rfl⟩
  exact map_mem_compositeAlg e h I x.1 x.2

/-- The isomorphism between the simplicial sets of composite algebras of shape `I` of two maps
to the base that are isomorphic over the base, given by composition with the isomorphism. -/
noncomputable def compositeAlgIso (e : C ≅ D) (h : e.hom ≫ q = p)
    (I : Fin n → SimplexCategory) :
    (compositeAlg p I : SSet.{u}) ≅ (compositeAlg q I : SSet.{u}) where
  hom := Subcomplex.lift ((compositeAlg p I).ι ≫ (ihom (NDelta.over.{u} I)).map e.hom)
    (range_comp_map_le_compositeAlg e h I)
  inv := Subcomplex.lift ((compositeAlg q I).ι ≫ (ihom (NDelta.over.{u} I)).map e.symm.hom)
    (range_comp_map_le_compositeAlg e.symm (iso_symm_over e h) I)
  hom_inv_id := by
    rw [← cancel_mono (compositeAlg p I).ι, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, Category.assoc, ← Functor.map_comp, Iso.symm_hom, e.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (compositeAlg q I).ι, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, Category.assoc, ← Functor.map_comp, Iso.symm_hom, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

/-- The isomorphism between the simplicial sets of composite algebras is composition with the
isomorphism over the base. -/
theorem compositeAlgIso_hom_ι (e : C ≅ D) (h : e.hom ≫ q = p) (I : Fin n → SimplexCategory) :
    (compositeAlgIso e h I).hom ≫ (compositeAlg q I).ι =
      (compositeAlg p I).ι ≫ (ihom (NDelta.over.{u} I)).map e.hom :=
  rfl

/-- Composition with an isomorphism over the base carries the space of chains of `m`
composable maps of composite algebras of shape `I` of `p` onto that of `q`. -/
theorem algLevel_image_iso (e : C ≅ D) (h : e.hom ≫ q = p) (I : Fin n → SimplexCategory)
    (m : SimplexCategory) :
    (algLevel p I m).image
        ((ihom (stdSimplex.{u}.obj m)).map ((ihom (NDelta.over.{u} I)).map e.hom)) =
      algLevel q I m := by
  have key : ((core ((ihom (stdSimplex.{u}.obj m)).obj (compositeAlg p I : SSet.{u}))).ι ≫
      (ihom (stdSimplex.{u}.obj m)).map (compositeAlg p I).ι) ≫
        (ihom (stdSimplex.{u}.obj m)).map ((ihom (NDelta.over.{u} I)).map e.hom) =
      coreMap ((ihom (stdSimplex.{u}.obj m)).map (compositeAlgIso e h I).hom) ≫
        (core ((ihom (stdSimplex.{u}.obj m)).obj (compositeAlg q I : SSet.{u}))).ι ≫
          (ihom (stdSimplex.{u}.obj m)).map (compositeAlg q I).ι := by
    rw [← Category.assoc, coreMap_ι, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, compositeAlgIso_hom_ι]
  have hiso : IsIso (coreMap ((ihom (stdSimplex.{u}.obj m)).map (compositeAlgIso e h I).hom)) :=
    ⟨⟨coreMap ((ihom (stdSimplex.{u}.obj m)).map (compositeAlgIso e h I).inv), by
      rw [← coreMap_comp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        coreMap_id], by
      rw [← coreMap_comp, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        coreMap_id]⟩⟩
  unfold algLevel
  rw [← Subcomplex.range_comp]
  refine (congrArg Subcomplex.range key).trans ?_
  rw [Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top]
  rfl

/-- A map that embeds an uple space as the uple space of composite algebras of `p`, followed by
composition with an isomorphism over the base, embeds it as that of `q`. -/
theorem IsAlgEmbedding.comp_iso_over (e : C ≅ D) (h : e.hom ≫ q = p)
    {Y : NUpleSimplicialSpace.{u} (n + 1)} {ι : Y ⟶ (algAmbient n).obj C}
    (hι : IsAlgEmbedding p ι) : IsAlgEmbedding q (ι ≫ (algAmbient n).map e.hom) := by
  intro K
  have hm := (hι K).1
  have hiso : IsIso (((algAmbient n).map e.hom).app (op K)) := inferInstance
  refine ⟨?_, ?_⟩
  · rw [NatTrans.comp_app]
    infer_instance
  · rw [NatTrans.comp_app, Subcomplex.range_comp, (hι K).2]
    exact algLevel_image_iso e h _ _

/-- Being the uple space of composite algebras depends only on the isomorphism class, over the
base, of the infinity-category with `n` compatible tensor products. -/
theorem isAlgUple_iff_of_iso_over (e : C ≅ D) (h : e.hom ≫ q = p)
    (Y : NUpleSimplicialSpace.{u} (n + 1)) : IsAlgUple p Y ↔ IsAlgUple q Y :=
  ⟨fun ⟨_, hι⟩ => ⟨_, hι.comp_iso_over e h⟩,
    fun ⟨_, hι⟩ => ⟨_, hι.comp_iso_over e.symm (iso_symm_over e h)⟩⟩

end HigherCat
