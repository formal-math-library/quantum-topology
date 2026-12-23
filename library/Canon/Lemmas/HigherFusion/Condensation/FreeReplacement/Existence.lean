import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.Cells
import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.SegalShapes

/-!
# Free complete n-fold Segal spaces on n-uple simplicial spaces, functorially

Strict maps into the coherent resolution of a complete n-fold Segal space are coherent
transformations, so the resolution is again complete n-fold Segal and restricts to subshapes by
fibrations.  The replacement by cells of horns along subshapes and of boundaries along spines,
first vertices and pairs of retraction triangles is therefore a complete n-fold Segal space with
the universal property of the one freely generated.

## Main results

* `HigherFusion.exists_functor_free_replacement`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat

universe u

namespace HigherFusion

section Resolution

variable {D : Type} [SmallCategory D] {S T : D ⥤ Type u} {G : D ⥤ SSet.{u}} {K : SSet.{u}}

/-- A map into the space of maps of a shape into a resolution as a coherent transformation with
parameters. -/
noncomputable def shapeSpaceToNat (f : K ⟶ shapeSpace S (coherentRan (𝟭 D) G)) :
    K ⟶ coherentNat (S ⋙ discrete) G :=
  HigherCat.coherentNat.ofFamily (coherentRan.toFamily (shapeSpace.homEquiv _ _ _ f))
    (coherentRan.toFamily_isCoherent _)

/-- A coherent transformation with parameters as a map into the space of maps of a shape into
the resolution. -/
noncomputable def natToShapeSpace (φ : K ⟶ coherentNat (S ⋙ discrete) G) :
    K ⟶ shapeSpace S (coherentRan (𝟭 D) G) :=
  (shapeSpace.homEquiv _ _ _).symm ((coherentRan.homEquiv (𝟭 D) (S ⋙ discrete) G K).symm
    ⟨(HigherCat.coherentNat.universal (S ⋙ discrete) G).comap φ,
      (HigherCat.coherentNat.universal_isCoherent (S ⋙ discrete) G).comap φ⟩)

/-- Reading a map into a shape space as a coherent transformation loses nothing. -/
theorem natToShapeSpace_shapeSpaceToNat (f : K ⟶ shapeSpace S (coherentRan (𝟭 D) G)) :
    natToShapeSpace (shapeSpaceToNat f) = f := by
  refine (shapeSpace.homEquiv _ _ _).symm_apply_eq.2 ?_
  refine (Equiv.symm_apply_eq _).2 (Subtype.ext ?_)
  exact coherentNat.universal_comap_ofFamily _ _

/-- Every coherent transformation is read from a map into the shape space. -/
theorem shapeSpaceToNat_natToShapeSpace (φ : K ⟶ coherentNat (S ⋙ discrete) G) :
    shapeSpaceToNat (natToShapeSpace φ) = φ := by
  refine HigherCat.coherentNat.hom_ext_universal
    ((coherentNat.universal_comap_ofFamily _ _).trans ?_)
  exact (congrArg coherentRan.toFamily ((shapeSpace.homEquiv _ _ _).apply_symm_apply _)).trans
    (congrArg Subtype.val ((coherentRan.homEquiv (𝟭 D) (S ⋙ discrete) G K).apply_symm_apply _))

/-- The reading is natural in the source. -/
theorem shapeSpaceToNat_comp {L : SSet.{u}} (j : L ⟶ K)
    (f : K ⟶ shapeSpace S (coherentRan (𝟭 D) G)) :
    shapeSpaceToNat (j ≫ f) = j ≫ shapeSpaceToNat f := by
  refine HigherCat.coherentNat.hom_ext_universal
    ((coherentNat.universal_comap_ofFamily _ _).trans ?_)
  rw [CoherentFamily.comap_comp]
  unfold shapeSpaceToNat
  rw [coherentNat.universal_comap_ofFamily]
  funext m σ
  ext q ⟨a, t, x⟩
  rfl

/-- The reading commutes with restriction of shapes. -/
theorem shapeSpaceToNat_res (α : S ⟶ T) (f : K ⟶ shapeSpace T (coherentRan (𝟭 D) G)) :
    shapeSpaceToNat (f ≫ shapeSpace.res α _) =
      shapeSpaceToNat f ≫ HigherCat.coherentNat.res α G := by
  refine HigherCat.coherentNat.hom_ext_universal
    ((coherentNat.universal_comap_ofFamily _ _).trans ?_)
  rw [CoherentFamily.comap_comp, ← HigherCat.coherentNat.universal_precomp,
    ← CoherentFamily.precomp_comap]
  unfold shapeSpaceToNat
  rw [coherentNat.universal_comap_ofFamily]
  funext m σ
  ext q ⟨a, t, x⟩
  rfl

variable (S G) in
/-- Strict maps of a shape into a resolution are coherent transformations out of the shape. -/
noncomputable def shapeSpaceResolutionIso :
    shapeSpace S (coherentRan (𝟭 D) G) ≅ coherentNat (S ⋙ discrete) G where
  hom := shapeSpaceToNat (𝟙 _)
  inv := natToShapeSpace (𝟙 _)
  hom_inv_id := by
    refine (Function.LeftInverse.injective natToShapeSpace_shapeSpaceToNat) ?_
    rw [shapeSpaceToNat_comp]
    have e := shapeSpaceToNat_natToShapeSpace (S := S) (G := G) (𝟙 _)
    rw [e]
    exact Category.comp_id _
  inv_hom_id := by
    rw [← shapeSpaceToNat_comp, Category.comp_id, shapeSpaceToNat_natToShapeSpace]

/-- Restriction of maps into a resolution is restriction of coherent transformations. -/
theorem res_comp_shapeSpaceResolutionIso (α : S ⟶ T) :
    shapeSpace.res α (coherentRan (𝟭 D) G) ≫ (shapeSpaceResolutionIso S G).hom =
      (shapeSpaceResolutionIso T G).hom ≫ HigherCat.coherentNat.res α G :=
  ((shapeSpaceToNat_comp _ _).symm.trans (congrArg shapeSpaceToNat
    ((Category.comp_id _).trans (Category.id_comp _).symm))).trans (shapeSpaceToNat_res α (𝟙 _))

/-- Restriction of maps into the resolution of a diagram of Kan complexes along subshapes is a
fibration. -/
theorem hasFibrantRestrictions_coherentRan (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    HasFibrantRestrictions (coherentRan (𝟭 D) G) := by
  intro c U
  have : ∀ d, Mono ((Functor.whiskerRight U.ι discrete).app d) := fun d =>
    (NatTrans.mono_iff_mono_app _).2 fun q => (mono_iff_injective _).2 fun p p' h => Subtype.ext h
  have := HigherCat.coherentNat.fibration_precomp_of_mono (Functor.whiskerRight U.ι discrete) hG
  rw [show shapeSpace.res U.ι (coherentRan (𝟭 D) G) = (shapeSpaceResolutionIso _ G).hom ≫
      HigherCat.coherentNat.res U.ι G ≫ (shapeSpaceResolutionIso _ G).inv by
    rw [← Category.assoc, Iso.eq_comp_inv, res_comp_shapeSpaceResolutionIso]]
  infer_instance

end Resolution

section Free

variable {n : ℕ}

/-- The coherent resolution of a complete n-fold Segal space is one. -/
theorem isCompleteNFoldSegal_coherentRan {C : NUpleSimplicialSpace.{u} n}
    (hC : IsCompleteNFoldSegal C) : IsCompleteNFoldSegal (coherentRan (𝟭 _) C) := by
  have hK : ∀ d : (Fin n → SimplexCategory)ᵒᵖ, SSet.KanComplex (C.obj d) := fun d => hC.2.1 d.unop
  have hK' := (hasFibrantRestrictions_coherentRan hK).kanComplex
  exact (isCompleteNFoldSegal_iff_of_isWeakEquivalence (cobar.unit C)
    (fun _ => cobar.isWeakEquivalence_unit_app C _) (fun _ => hK _) (fun _ => hK' _)).1 hC

/-- The indices of the spines, of the first vertices after frozen directions, and of the pairs of
retraction triangles. -/
abbrev SegalShapeIndex (n : ℕ) : Type :=
  (Fin n × (Fin n → SimplexCategory) × ℕ × ℕ) ⊕
    (Fin n × (Fin n → SimplexCategory) × (Fin n → SimplexCategory)) ⊕
      Fin n × (Fin n → SimplexCategory)

/-- The maps of shapes along which complete n-fold Segal spaces restrict by trivial
fibrations. -/
noncomputable def segalShape :
    SegalShapeIndex n → Arrow ((Fin n → SimplexCategory)ᵒᵖ ⥤ Type u)
  | .inl (i, k, m, j) => Arrow.mk (spineShape i k m j).ι
  | .inr (.inl (i, k, l)) => Arrow.mk (constancyShape i k l).ι
  | .inr (.inr (i, k)) => Arrow.mk (completenessVertex i k)

/-- A diagram with fibrant restrictions is a complete n-fold Segal space exactly when it
restricts along the Segal shapes by trivial fibrations. -/
theorem isCompleteNFoldSegal_iff_segalShape {H : NUpleSimplicialSpace.{u} n}
    (hH : HasFibrantRestrictions H) :
    IsCompleteNFoldSegal H ↔ ∀ t : SegalShapeIndex n,
      (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res (segalShape t).hom H) := by
  rw [isCompleteNFoldSegal_iff_rlp hH hH.kanComplex]
  constructor
  · rintro ⟨hs, hc, hv⟩ (⟨i, k, m, j⟩ | ⟨i, k, l⟩ | ⟨i, k⟩)
    exacts [hs i k m j, hc i k l, hv i k]
  · intro h
    exact ⟨fun i k m j => h (.inl (i, k, m, j)), fun i k l => h (.inr (.inl (i, k, l))),
      fun i k => h (.inr (.inr (i, k)))⟩

/-- **Functorial free complete n-fold Segal spaces.**  There is a functor of n-uple simplicial
spaces with a natural map into complete n-fold Segal spaces, restriction of coherent maps along
which is a weak homotopy equivalence into every complete n-fold Segal space. -/
theorem exists_functor_free_replacement (n : ℕ) :
    ∃ (R : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n) (η : 𝟭 _ ⟶ R),
      ∀ P, IsCompleteNFoldSegal (R.obj P) ∧
        ∀ C : NUpleSimplicialSpace.{u} n, IsCompleteNFoldSegal C →
          IsWeakEquivalence (HigherCat.coherentNat.precomp (η.app P) C) := by
  obtain ⟨R, η, h⟩ := exists_replacement.{u} (segalShape.{u} (n := n))
  refine ⟨R, η, fun P => ⟨(isCompleteNFoldSegal_iff_segalShape (h P).1.1).2 (h P).1.2,
    fun C hC => ?_⟩⟩
  have hH := hasFibrantRestrictions_coherentRan (G := C) fun d => hC.2.1 d.unop
  exact isWeakEquivalence_of_rlp_monomorphisms ((h P).2 C hH
    ((isCompleteNFoldSegal_iff_segalShape hH).1 (isCompleteNFoldSegal_coherentRan hC)))

end Free

end HigherFusion
