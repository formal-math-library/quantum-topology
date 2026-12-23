import Canon.InfinityCat.PrLAlgebra
import Canon.Lemmas.InfinityCat.CatInftyTimes.SingleMember
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.EdgeSubcomplexEquivalence
import Canon.Lemmas.InfinityCat.FamilyColimitCocomplete.Proofs.CocompleteColimit
import Canon.Lemmas.InfinityCat.FamilyColimitPrL.Proofs.Subcategory
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.PrLTensor.Subcategory
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# The infinity-category under the operad of presentable infinity-categories

The fibre of the operad of presentable infinity-categories over the pointed set with one point
besides the base point is the subcategory of the infinity-category of infinity-categories on the
presentable ones and the functors that preserve small colimits.  So a colimit cocone in the fibre is
universal for the functors that preserve small colimits.

See more: Lurie, *Higher algebra*, Section 4.8.1.

## Main results

* `InfinityCat.PrLTensor.exists_isEquivalence_underlyingCategory`: the comparison of the fibre with
  the subcategory.
* `InfinityCat.PrLTensor.isEquivalenceBetween_of_isColimitCocone`: functors out of colimits in the
  fibre.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

open CatFamily CoherentNerve

/-- The functor from an infinity-category to the product of the family with this one member. -/
def CatFamily.toProduct (C : CatObj.{u}) :
    (EnrichedFunctor.id SSet.{u} CatObj.{u}).obj C ⟶ (single.comp SSet product).obj C :=
  (piSSetLift fun _ => 𝟙 C.carrier : C.carrier ⟶ piSSet (singleObj C).member)

theorem CatFamily.isNatural_toProduct : IsNatural toProduct.{u} := fun _ _ _ _ =>
  Subtype.ext (Functor.functorHom_ext fun _ _ => rfl)

theorem CatFamily.isEquivalence_toProduct (C : CatObj.{u}) :
    IsEquivalence (piSSetLift fun _ => 𝟙 C.carrier : C.carrier ⟶ piSSet (singleObj C).member) := by
  have : IsIso (piSSetLift fun _ => 𝟙 C.carrier : C.carrier ⟶ piSSet (singleObj C).member) :=
    ⟨piSSetProj (X := (singleObj C).member) (0 : Fin 1), rfl, piSSet_hom_ext fun i => by
      obtain rfl : (0 : Fin 1) = i := Subsingleton.elim (α := Fin 1) _ _
      rfl⟩
  exact isEquivalence_of_isIso _

namespace CatInftyTimes

/-- An infinity-category is naturally equivalent to the product of the family with this one
member. -/
theorem areNaturallyEquivalent_single_product :
    AreNaturallyEquivalent (𝟙 CatInfty.{u}) (single ≫ CatInftyTimes.product) := by
  refine ⟨transformation toProduct isNatural_toProduct, ?_, ?_, fun x => ?_⟩
  · exact (ι₀_comp_transformation _ _).trans mapOfEnriched_id
  · exact (ι₁_comp_transformation _ _).trans (mapOfEnriched_comp _ _)
  · refine isInvertibleEdge_of_edge_eq ?_
      (CatObj.isInvertibleEdge_ofNerve (toProduct (EnrichedFunctor.obj x ⟨⟨0⟩⟩))
        (isEquivalence_toProduct _))
    have hid : yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})) = stdSimplex.objMk₁ 1 :=
      SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
    exact ((component_eq_app_σ _ x).trans ((congrArg (fun t => (transformation toProduct
      isNatural_toProduct).app (op ⦋1⦌) (CatInfty.{u}.σ 0 x, t)) hid).trans
        (transformation_app_edge _ isNatural_toProduct x))).symm

end CatInftyTimes

theorem CatFamily.operation_single {C D : CatObj.{u}} (f : C ⟶ D) (j : Fin 1) :
    operation ((CoherentNerve.underlying single).map f) j =
      singleProj C j ≫ (show C.carrier ⟶ D.carrier from f) := by
  apply (homEquiv' ((singleObj C).inputs (fun i => some i) j) D.carrier).injective
  exact ((homEquiv' _ _).apply_symm_apply _).trans rfl

/-- The morphism of families with one member given by a functor preserves small colimits separately
in its one variable when the functor preserves small colimits. -/
theorem CatFamily.isMultilinear_single_iff {C D : CatObj.{u}} (f : C ⟶ D) :
    PresentableFamily.IsMultilinear.{w} ((CoherentNerve.underlying single).map f) ↔
      SSet.PreservesSmallColimits.{w} (show C.carrier ⟶ D.carrier from f) := by
  have key : ∀ (j : Fin 1) (x : ∀ i' : {i : Fin 1 // some i = some j}, i' ≠ ⟨j, rfl⟩ →
      ((singleObj C).member i'.1) _⦋0⦌),
      piSSetInsert (X := fun i : {i : Fin 1 // some i = some j} => (singleObj C).member i.1)
        ⟨j, rfl⟩ x ≫ operation ((CoherentNerve.underlying single).map f) j =
          (show C.carrier ⟶ D.carrier from f) := fun j x =>
    (congrArg (_ ≫ ·) (operation_single f j)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (show C.carrier ⟶ D.carrier from f)) (piSSetInsert_proj_self _ x)).trans
        (Category.id_comp _)))
  constructor
  · intro h
    exact key (0 : Fin 1) (fun i' hi' => absurd (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _))
      hi') ▸ h (0 : Fin 1) ⟨(0 : Fin 1), rfl⟩ _
  · rintro h j ⟨i, hi⟩ x
    obtain rfl : i = j := Option.some.inj hi
    exact (key i x).symm ▸ h

open BarRealization in
/-- The edges of a coherent diagram of infinity-categories that are functors preserving small
colimits, between infinity-categories of a given class. -/
theorem map_mem_cocontinuousEdges_iff {Q : SSet.{u} → Prop} {n : ℕ}
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) CatObj.{u})
    (θ : ⦋1⦌ ⟶ ⦋n⦌) :
    CatInfty.{u}.map θ.op S ∈ cocontinuousEdges.{w} Q ↔
      Q (S.obj ⟨⟨θ.toOrderHom 0⟩⟩).carrier ∧ Q (S.obj ⟨⟨θ.toOrderHom 1⟩⟩).carrier ∧
        SSet.PreservesSmallColimits.{w} (show (S.obj ⟨⟨θ.toOrderHom 0⟩⟩).carrier ⟶
          (S.obj ⟨⟨θ.toOrderHom 1⟩⟩).carrier from (CoherentNerve.underlying S).map
            (edgePath (⟨θ.toOrderHom 0⟩ : ULift.{u} (Fin (n + 1))) ⟨θ.toOrderHom 1⟩
              (θ.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))))) := by
  refine and_congr_right fun _ => and_congr_right fun _ => iff_of_eq ?_
  have h : (CoherentNerve.underlying ((SimplicialThickening.functor
      θ.toOrderHom.uliftMap).comp SSet S)).map
        (edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
      (CoherentNerve.underlying S).map (edgePath (⟨θ.toOrderHom 0⟩ : ULift.{u} (Fin (n + 1)))
        ⟨θ.toOrderHom 1⟩ (θ.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))) := by
    rw [underlying_comp_map, underlying_functor_map_edgePath]
    rfl
  exact congrArg (fun f => SSet.PreservesSmallColimits.{w}
    (show (S.obj ⟨⟨θ.toOrderHom 0⟩⟩).carrier ⟶ (S.obj ⟨⟨θ.toOrderHom 1⟩⟩).carrier from f)) h

/-- An infinity-category as a family with one member belongs to the operad of presentable
infinity-categories when it is presentable, and a functor when it preserves small colimits. -/
theorem PrLTensor.single_mem_range_inclusion_iff {n : ℕ} (U : CatInfty.{u} _⦋n⦌) :
    CatInftyTimes.single.app _ U ∈ Set.range (PrLTensor.inclusion.{w, u}.app (op ⦋n⦌)) ↔
      U ∈ presentableSubcategory.{w, u}.obj (op ⦋n⦌) := by
  rw [PrLTensor.mem_range_inclusion_iff]
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) CatObj.{u} := U
  have hS : ∀ (i j : ULift.{u} (Fin (n + 1))) (h : i ≤ j), PresentableFamily.IsMultilinear.{w}
      ((CoherentNerve.underlying (S.comp SSet single)).map (edgePath i j h)) ↔
        SSet.PreservesSmallColimits.{w} (show (S.obj ⟨i⟩).carrier ⟶ (S.obj ⟨j⟩).carrier from
          (CoherentNerve.underlying S).map (edgePath i j h)) := fun i j h => by
    rw [underlying_comp_map]
    exact isMultilinear_single_iff _
  constructor
  · rintro ⟨h₀, h₁⟩ θ
    exact (map_mem_cocontinuousEdges_iff S θ).2 ⟨⟨inferInstance, h₀ ⟨θ.toOrderHom 0⟩ (0 : Fin 1)⟩,
      ⟨inferInstance, h₀ ⟨θ.toOrderHom 1⟩ (0 : Fin 1)⟩, (hS _ _ _).1 (h₁ _ _ _)⟩
  · intro h
    have h' := fun (i j : Fin (n + 1)) (hij : i ≤ j) =>
      (map_mem_cocontinuousEdges_iff S (SimplexCategory.mkOfLe i j hij)).1 (h _)
    exact ⟨fun i _ => (h' i.down i.down le_rfl).1.2, fun i j hij =>
      (hS i j hij).2 (h' i.down j.down hij).2.2⟩

open BarRealization

/-- The invertible edges out of a presentable infinity-category are functors preserving small
colimits between presentable infinity-categories. -/
theorem mem_cocontinuousEdges_of_isInvertibleEdge {a b : CatInfty.{u} _⦋0⦌} (e : Edge a b)
    (he : IsInvertibleEdge e)
    (ha : CatInfty.{u}.σ 0 a ∈ cocontinuousEdges.{w} IsPresentableCategory.{w}) :
    e.edge ∈ cocontinuousEdges.{w} IsPresentableCategory.{w} ∧
      CatInfty.{u}.σ 0 b ∈ cocontinuousEdges.{w} IsPresentableCategory.{w} := by
  have hF := CatTransfer.isEquivalence_functor he
  have := hF.1
  have := hF.2.1
  obtain ⟨_, ha⟩ := ((edge_mem_cocontinuousEdges (Edge.id a)).1 ha).1
  have hb : IsPresentableCategory.{w} (CatInfty.obj b).obj :=
    ⟨inferInstance, hF.isPresentable_iff.1 ha⟩
  refine ⟨(edge_mem_cocontinuousEdges e).2 ⟨⟨_, ha⟩, hb, hF.preservesSmallColimits⟩,
    (edge_mem_cocontinuousEdges (Edge.id b)).2 ⟨hb, hb, ?_⟩⟩
  rw [CatTransfer.functor_edgeId]
  exact PresentableObj.preservesSmallColimits_id _

/-- Naturally equivalent diagrams of infinity-categories have presentable values and cocontinuous
functors together. -/
theorem mem_cocontinuousEdges_of_areNaturallyEquivalent {K : SSet.{u + 1}} {F G : K ⟶ CatInfty.{u}}
    (h : AreNaturallyEquivalent F G) (e : K _⦋1⦌)
    (he : G.app _ e ∈ cocontinuousEdges.{w} IsPresentableCategory.{w}) :
    F.app _ e ∈ cocontinuousEdges.{w} IsPresentableCategory.{w} := by
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  obtain ⟨ε, ε₀, ε₁, hε⟩ := h
  let e' : Edge _ _ := Edge.mk' e
  have hε' : ∀ y, IsInvertibleEdge (MapEdge.component ε ε₀ ε₁ y) := fun y =>
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hε y)
  have hid : ∀ x : CatInfty.{u} _⦋0⦌, IsPresentableCategory.{w} (CatInfty.obj x).obj →
      CatInfty.{u}.σ 0 x ∈ cocontinuousEdges.{w} IsPresentableCategory.{w} := fun x hx =>
    (edge_mem_cocontinuousEdges (Edge.id x)).2 ⟨hx, hx,
      (CatTransfer.functor_edgeId x).symm ▸ PresentableObj.preservesSmallColimits_id _⟩
  have he' := (edge_mem_cocontinuousEdges (e'.map G)).1 he
  exact mem_of_invertible_square cocontinuousEdges_comp mem_cocontinuousEdges_of_isInvertibleEdge
    (e := e'.map F) (e' := e'.map G) (i := MapEdge.component ε ε₀ ε₁ _)
    (j := MapEdge.component ε ε₀ ε₁ _) (hε' _) (hε' _)
    (MapEdge.edgeClass_component_natural ε ε₀ ε₁ e') (hid _ he'.1) (hid _ he'.2.1) he

/-- **Presentable infinity-categories as the fibre of their operad** over the pointed set with one
point besides the base point. -/
theorem PrLTensor.exists_iso_underlying :
    ∃ s : (underlying PrLTensor.proj.{w, u} : SSet.{u + 1}) ≅ presentableSubcategory.{w, u},
      s.hom ≫ presentableSubcategory.ι ≫ CatInftyTimes.single =
        (underlying PrLTensor.proj.{w, u}).ι ≫ PrLTensor.inclusion := by
  have : ∀ d, Mono (PrLTensor.inclusion.{w, u}.app d) := fun d =>
    (mono_iff_injective _).2 (PrLTensor.inclusion_app_injective d)
  have : ∀ d, Mono (CatInftyTimes.single.{u}.app d) := fun d =>
    (mono_iff_injective _).2 (CatInftyTimes.single_app_injective d)
  have : Mono PrLTensor.inclusion.{w, u} := NatTrans.mono_of_mono_app _
  have : Mono CatInftyTimes.single.{u} := NatTrans.mono_of_mono_app _
  let i := (underlying PrLTensor.proj.{w, u}).ι ≫ PrLTensor.inclusion
  let j := presentableSubcategory.{w, u}.ι ≫ CatInftyTimes.single
  have h : Subcomplex.range i = Subcomplex.range j := by
    refine le_antisymm ?_ ?_
    · rintro ⟨n⟩ _ ⟨T, rfl⟩
      obtain ⟨U, hU⟩ :=
        CatInftyTimes.exists_single_eq (S := PrLTensor.inclusion.app (op n) T.1) T.2
      exact ⟨⟨U, (PrLTensor.single_mem_range_inclusion_iff U).1 ⟨_, hU.symm⟩⟩, hU⟩
    · rintro ⟨n⟩ _ ⟨U, rfl⟩
      obtain ⟨T, hT⟩ := (PrLTensor.single_mem_range_inclusion_iff U.1).2 U.2
      refine ⟨⟨T, ?_⟩, hT⟩
      exact (congrArg (· ∈ (underlying CatInftyTimes.proj.{u}).obj (op n)) hT).mpr
        (CatInftyTimes.range_single_le _ ⟨_, rfl⟩)
  refine ⟨asIso (Subcomplex.toRange i) ≪≫ Subcomplex.eqToIso h ≪≫
    (asIso (Subcomplex.toRange j)).symm, ?_⟩
  have hj : inv (Subcomplex.toRange j) ≫ j = (Subcomplex.range j).ι :=
    (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι j).symm
  change (Subcomplex.toRange i ≫ (Subcomplex.eqToIso h).hom ≫ inv (Subcomplex.toRange j)) ≫ j = i
  rw [Category.assoc, Category.assoc, hj]
  exact Subcomplex.toRange_ι i

/-- **The category underlying an object of `Pr^L`**, the fibre of the operad of presentable
infinity-categories over the pointed set with one point besides the base point, identifies this
fibre with the subcategory of presentable infinity-categories and functors preserving small
colimits. -/
theorem PrLTensor.exists_isEquivalence_underlyingCategory :
    ∃ E : (underlying PrLTensor.proj.{w, u} : SSet.{u + 1}) ⟶ presentableSubcategory.{w, u},
      E ≫ presentableSubcategory.ι = PrLTensor.underlyingCategory ∧ IsEquivalence E := by
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  have e := CatInftyTimes.areNaturallyEquivalent_single_product.{u}
  have hF : IsEquivalence (CatInftyTimes.single.{u} ≫ CatInftyTimes.product) :=
    (isEquivalence_of_isIso (𝟙 CatInfty.{u})).of_areNaturallyEquivalent e
  obtain ⟨s, hs⟩ := PrLTensor.exists_iso_underlying.{w, u}
  obtain ⟨F, hF, hF'⟩ := hF.exists_restrict_edgeSubcomplex
    (P := cocontinuousEdges.{w} IsPresentableCategory.{w})
    (Q := cocontinuousEdges.{w} IsPresentableCategory.{w})
    (Set.ext fun x => ⟨mem_cocontinuousEdges_of_areNaturallyEquivalent e.symm x,
      mem_cocontinuousEdges_of_areNaturallyEquivalent e x⟩)
    cocontinuousEdges_comp mem_cocontinuousEdges_of_isInvertibleEdge
  have := hF'.1
  have := (isEquivalence_of_isIso s.inv).2.1
  refine ⟨s.hom ≫ F, ?_, (isEquivalence_of_isIso s.hom).comp hF'⟩
  rw [Category.assoc, hF, ← Category.assoc presentableSubcategory.ι, ← Category.assoc, hs,
    Category.assoc]
  rfl

section Colimits

variable {K : SSet.{w + 1}}
  {h : SSet.uliftFunctor.{w + 2, w + 1}.obj K ⊗ (Δ[1] : SSet.{w + 2}) ⟶
    (underlying PrLTensor.proj.{w, w + 1} : SSet.{w + 2})}
  {y : (underlying PrLTensor.proj.{w, w + 1} : SSet.{w + 2}) _⦋0⦌}
  {q : SSet.uliftFunctor.{w + 2, w + 1}.obj K ⟶ CatInfty.{w + 1}} {T : CatObj.{w + 1}}

/-- **Functors out of colimits of presentable infinity-categories**, for colimit cocones in the
fibre of their operad: restriction along the functor out of the elements of the diagram that gives
the cocone is an equivalence from the functors that preserve small colimits, for all targets with
small colimits. -/
theorem PrLTensor.isEquivalenceBetween_of_isColimitCocone [Quasicategory K]
    (hK : ∀ n, Small.{w} (K.obj n)) (hy : IsColimitCocone h y)
    (hT : PrLTensor.underlyingCategory.app _ y = CoherentNerve.vertexOf (C := CatObj.{w + 1}) T)
    (h₀ : ι₀ ≫ h ≫ PrLTensor.underlyingCategory = q)
    (h₁ : ι₁ ≫ h ≫ PrLTensor.underlyingCategory =
      SSet.const (CoherentNerve.vertexOf (C := CatObj.{w + 1}) T))
    {i : catElements q ⟶ T.carrier} (hi : InvertsTransport q i)
    (e : Edge (altSlice.coconeVertexOf (h ≫ PrLTensor.underlyingCategory) _ h₀ h₁)
      (altSlice.coconeVertexOf (mapCocone q i hi) _ (ι₀_mapCocone q i hi) (ι₁_mapCocone q i hi)))
    (he : (altSlice.forget q).app _ e.edge =
      CatInfty.{w + 1}.σ 0 (CoherentNerve.vertexOf (C := CatObj.{w + 1}) T))
    {E : SSet.{w + 1}} (hE : IsCocompleteCategory.{w} E) :
    IsEquivalenceBetween ((MonoidalClosed.pre i).app E) (cocontinuousMaps.{w} T.carrier E)
      (cocontinuousOnValues.{w} q E) := by
  have : Quasicategory CatInfty.{w + 1} := Straightening.quasicategory_catInfty
  obtain ⟨F, hF, hF'⟩ := PrLTensor.exists_isEquivalence_underlyingCategory.{w, w + 1}
  have hFy : (F.app _ y).1 = CoherentNerve.vertexOf (C := CatObj.{w + 1}) T :=
    (congrArg (fun φ : _ ⟶ CatInfty.{w + 1} => φ.app _ y) hF).trans hT
  have hT' : CoherentNerve.vertexOf (C := CatObj.{w + 1}) T ∈
      presentableSubcategory.{w, w + 1}.obj (op ⦋0⦌) := hFy ▸ (F.app _ y).2
  have hc : IsColimitCocone (h ≫ F) ⟨_, hT'⟩ := by
    have := (hF'.isColimitCocone_comp_iff hy.1).2 hy
    rwa [show F.app _ y = ⟨_, hT'⟩ from Subtype.ext hFy] at this
  have hq : Subcomplex.range q ≤ presentableSubcategory.{w, w + 1} := by
    rw [← h₀, ← hF]
    rintro _ _ ⟨z, rfl⟩
    exact ((ι₀ ≫ h ≫ F).app _ z).2
  have key : ∀ (m : SSet.uliftFunctor.{w + 2, w + 1}.obj K ⊗ Δ[1] ⟶ CatInfty.{w + 1}),
      (h ≫ F) ≫ presentableSubcategory.ι = m → ∀ (h₀ : ι₀ ≫ m = q) (h₁ : ι₁ ≫ m =
        SSet.const (CoherentNerve.vertexOf (C := CatObj.{w + 1}) T))
      (e : Edge (altSlice.coconeVertexOf m _ h₀ h₁) (altSlice.coconeVertexOf (mapCocone q i hi) _
        (ι₀_mapCocone q i hi) (ι₁_mapCocone q i hi))),
      (altSlice.forget q).app _ e.edge =
        CatInfty.{w + 1}.σ 0 (CoherentNerve.vertexOf (C := CatObj.{w + 1}) T) →
      ∃ c : SSet.uliftFunctor.{w + 2, w + 1}.obj K ⊗ Δ[1] ⟶
        (presentableSubcategory.{w, w + 1} : SSet.{w + 2}),
        c ≫ presentableSubcategory.ι = mapCocone q i hi ∧ IsColimitCocone c ⟨_, hT'⟩ := by
    rintro _ rfl h₀ h₁ e he
    exact exists_isColimitCocone_of_edge cocontinuousEdges_comp cocontinuousEdges_of_constant hc
      h₀ h₁ (ι₀_mapCocone q i hi) (ι₁_mapCocone q i hi) e he
  exact isEquivalenceBetween_of_isColimitCocone_mapCocone hK hq hT' i hi
    (key _ ((Category.assoc _ _ _).trans (congrArg (h ≫ ·) hF)) h₀ h₁ e he) hE

end Colimits

end InfinityCat
