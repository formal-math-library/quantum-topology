import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.IntegralTransform.Surface.Proofs.MappingLoops
import Canon.Lemmas.IntegralTransform.Surface.Proofs.SurfaceStacks

/-!
# Mapping stacks out of spaces with finite good covers

For a map of prestacks `f : X ⟶ S`, a property of prestacks that is invariant under equivalence,
is inherited by fibre products and holds of `X` and `S` holds of the mapping stack over `S` out
of every space with a finite open cover whose intersections are empty or contractible: by open
gluing such a mapping stack is an iterated fibre product.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Proposition
3.24 and Section 6.

## Main results

* `IntegralTransform.Surface.prop_mappingStackOver_of_contractible`
* `IntegralTransform.Surface.prop_mappingStackOver_of_goodCover`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat InfinityCat DerivedGeometry
open DerivedGeometry.Prestack Set

noncomputable section

namespace IntegralTransform.Surface

/-- The singular simplicial set of a contractible space is weakly a point. -/
theorem isWeakEquivalence_singular_from (Z : TopCat.{0}) [ContractibleSpace Z] :
    HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (singular.{u}.obj Z)) := by
  let φ : C(Z, PUnit.{1}) := ⟨fun _ => PUnit.unit, continuous_const⟩
  have hφ : φ.IsHomotopyEquiv := by
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Z
    refine ⟨⟨fun _ => e.invFun (), continuous_const⟩, ?_, ?_⟩
    · convert e.left_inv using 1
      ext z
      exact congrArg e.invFun (Subsingleton.elim () (e.toFun z))
    · convert ContinuousMap.Homotopic.refl (ContinuousMap.id PUnit.{1}) using 1
      ext
  have h₁ := isWeakEquivalence_singular_map.{u}
    (CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv
      (TopCat.ofHom φ : Z ⟶ TopCat.of PUnit) hφ)
  let pt := SSet.stdSimplex.isTerminalObj₀.from (singular.{u}.obj (TopCat.of PUnit.{1}))
  have : IsIso pt := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun c => (isIso_iff_bijective _).2 ⟨fun x y _ => ?_,
      fun y => ⟨⟨((TopCat.of PUnit.{1}).toSSetObjEquiv c).symm ⟨fun _ => PUnit.unit,
        continuous_const⟩⟩, SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩⟩
    exact ULift.ext _ _ (((TopCat.of PUnit.{1}).toSSetObjEquiv c).injective
      (ContinuousMap.ext fun _ => rfl))
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext (singular.{u}.map (TopCat.ofHom φ) ≫ pt)
    (SSet.stdSimplex.isTerminalObj₀.from _) ▸ h₁.comp (@isWeakEquivalence_of_isIso _ _ pt this)

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S) {P : Prestack k → Prop}

/-- A property invariant under equivalence that holds of `X` holds of the mapping stack out of
a contractible space. -/
theorem prop_mappingStackOver_of_contractible
    (hequiv : ∀ {Y Z : Prestack k} (e : Y.obj ⟶ Z.obj),
      IsEquivalenceOver Y.obj.hom Z.obj.hom e.left → (P Y ↔ P Z))
    (hX : P X) (Z : TopCat.{0}) [ContractibleSpace Z] :
    P (mappingStackOver (singular.{u}.obj Z) f) := by
  have := animatedAlgebras.quasicategory k
  exact (hequiv (constMap f (singular.{u}.obj Z)).hom
    (isEquivalenceOver_of_isWeakEquivalence_fibres X.property
      (mappingStackOver (singular.{u}.obj Z) f).property _ fun s =>
        isWeakEquivalence_constMap_fibre f s (isWeakEquivalence_singular_from.{u} Z))).1 hX

/-- **Mapping stacks out of good covers.** A property of prestacks invariant under equivalence,
stable under fibre products and true of `X` and `S` is true of the mapping stack over `S` out of
a space with a finite open cover whose intersections are empty or contractible. -/
theorem prop_mappingStackOver_of_goodCover
    (hequiv : ∀ {Y Z : Prestack k} (e : Y.obj ⟶ Z.obj),
      IsEquivalenceOver Y.obj.hom Z.obj.hom e.left → (P Y ↔ P Z))
    (hprod : ∀ {Y Z W : Prestack k} (a : Y ⟶ W) (b : Z ⟶ W), P Y → P Z → P W →
      P (fibreProduct a b))
    (hX : P X) (hS : P S) (Z : TopCat.{0}) {ι : Type} [Finite ι] (U : ι → Set Z)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (hgood : ∀ s : Set ι, s.Nonempty →
      IsEmpty ↥(⋂ i ∈ s, U i) ∨ ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    P (mappingStackOver (singular.{u}.obj Z) f) := by
  have := animatedAlgebras.quasicategory k
  have hempty : ∀ (A : TopCat.{0}), IsEmpty A → P (mappingStackOver (singular.{u}.obj A) f) :=
    fun A hA => (hequiv (mappingStackOver.proj (singular.{u}.obj A) f).hom
      (isEquivalenceOver_of_isWeakEquivalence_fibres (mappingStackOver _ f).property S.property _
        fun s => isWeakEquivalence_proj_fibre_of_isEmpty f s fun c => ⟨fun σ =>
          hA.false (A.toSSetObjEquiv c σ.down (Classical.arbitrary _))⟩)).2 hS
  have hiso : ∀ {A B : TopCat.{0}} (e : A ≃ₜ B), P (mappingStackOver (singular.{u}.obj A) f) →
      P (mappingStackOver (singular.{u}.obj B) f) := fun {A B} e h =>
    (hequiv (mappingMap f (singular.{u}.mapIso (TopCat.isoOfHomeo e)).hom).hom
      (isEquivalenceOver_mappingMap f (@isWeakEquivalence_of_isIso _ _
        (singular.{u}.mapIso (TopCat.isoOfHomeo e)).hom (Iso.isIso_hom _)))).2 h
  have main : ∀ (m : ℕ) (U : Fin m → Set Z), (∀ i, IsOpen (U i)) →
      (∀ s : Set (Fin m), s.Nonempty →
        IsEmpty ↥(⋂ i ∈ s, U i) ∨ ContractibleSpace ↥(⋂ i ∈ s, U i)) →
      P (mappingStackOver (singular.{u}.obj (TopCat.of ↥(⋃ i, U i))) f) := by
    intro m
    induction m with
    | zero =>
      intro U _ _
      exact hempty _ ⟨fun x => (mem_iUnion.1 x.2).choose.elim0⟩
    | succ m ih =>
      intro U hU hgood
      let A : Set Z := U (Fin.last m)
      let B : Set Z := ⋃ i : Fin m, U i.castSucc
      have hB : P (mappingStackOver (singular.{u}.obj (TopCat.of B)) f) := by
        refine ih _ (fun i => hU _) fun s hs => ?_
        have h := hgood (Fin.castSucc '' s) (hs.image _)
        rwa [biInter_image] at h
      have hA : P (mappingStackOver (singular.{u}.obj (TopCat.of A)) f) := by
        have h := hgood {Fin.last m} (singleton_nonempty _)
        rw [biInter_singleton] at h
        rcases h with h | h
        · exact hempty _ h
        · exact prop_mappingStackOver_of_contractible f hequiv hX (TopCat.of A)
      have hAB : P (mappingStackOver (singular.{u}.obj (TopCat.of ↥(A ∩ B))) f) := by
        have h := ih (fun i => A ∩ U i.castSucc) (fun i => (hU _).inter (hU _)) fun s hs => by
          have h := hgood (insert (Fin.last m) (Fin.castSucc '' s)) (insert_nonempty _ _)
          rw [biInter_insert, biInter_image] at h
          rwa [inter_biInter hs]
        exact hiso (Homeomorph.setCongr (inter_iUnion _ _).symm) h
      have key : P (mappingStackOver (singular.{u}.obj (TopCat.of ↥(A ∪ B))) f) := by
        have sq := IsPushout.of_hasPushout (singIncl (inter_subset_left : A ∩ B ⊆ A))
          (singIncl (inter_subset_right : A ∩ B ⊆ B))
        let r := sq.desc (singIncl subset_union_left) (singIncl subset_union_right) rfl
        have hr := isWeakEquivalence_desc_union ((hU _).preimage continuous_subtype_val)
          ((isOpen_iUnion fun i => hU _).preimage continuous_subtype_val) sq r
          (sq.inl_desc _ _ _) (sq.inr_desc _ _ _)
        have := mono_singIncl (inter_subset_left : A ∩ B ⊆ A)
        have : Mono (SSet.uliftFunctor.{u + 1, 0}.map
            (singIncl (inter_subset_left : A ∩ B ⊆ A))) :=
          (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun _ _ he =>
            ULift.down_injective.eq_iff.1
              ((mono_iff_injective _).1 inferInstance (congrArg ULift.down he))
        have v : mappingMap f (SSet.uliftFunctor.{u + 1, 0}.map
              (singIncl (subset_union_left : A ⊆ A ∪ B))) ≫
            mappingMap f (SSet.uliftFunctor.{u + 1, 0}.map
              (singIncl (inter_subset_left : A ∩ B ⊆ A))) =
            mappingMap f (SSet.uliftFunctor.{u + 1, 0}.map
              (singIncl (subset_union_right : B ⊆ A ∪ B))) ≫
            mappingMap f (SSet.uliftFunctor.{u + 1, 0}.map
              (singIncl (inter_subset_right : A ∩ B ⊆ B))) := by
          simp only [← mappingMap_comp, ← Functor.map_comp]
          rfl
        exact (hequiv (fibreProduct.lift _ _ v).hom
          (isEquivalenceOver_lift_mappingMap f (sq.map SSet.uliftFunctor.{u + 1, 0}) _
            ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
              ((SSet.Ulift.isWeakEquivalence_map_iff.{u + 1} r).2
                ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 hr)))
            ((SSet.uliftFunctor.{u + 1, 0}.map_comp _ _).symm.trans
              (congrArg SSet.uliftFunctor.{u + 1, 0}.map (sq.inl_desc _ _ _)))
            ((SSet.uliftFunctor.{u + 1, 0}.map_comp _ _).symm.trans
              (congrArg SSet.uliftFunctor.{u + 1, 0}.map (sq.inr_desc _ _ _))) v)).2
          (hprod _ _ hA hB hAB)
      refine hiso (Homeomorph.setCongr ?_) key
      ext x
      simp only [A, B, mem_union, mem_iUnion, Fin.exists_fin_succ' (P := fun i => x ∈ U i)]
      exact or_comm
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have h := main m (fun i => U (e.symm i)) (fun i => hU _) fun s hs => by
    have h := hgood (e.symm '' s) (hs.image _)
    rwa [biInter_image] at h
  refine hiso ?_ h
  have hc : (⋃ i, U (e.symm i)) = univ := by rw [← hcover]; exact e.symm.surjective.iUnion_comp U
  exact (Homeomorph.setCongr hc).trans (Homeomorph.Set.univ Z)

end IntegralTransform.Surface
