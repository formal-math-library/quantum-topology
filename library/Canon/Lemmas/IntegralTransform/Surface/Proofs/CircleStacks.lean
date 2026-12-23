import Canon.Lemmas.IntegralTransform.Surface.Proofs.MappingLoops
import Canon.Lemmas.IntegralTransform.Surface.Proofs.SurfaceStacks
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The mapping stack of a circle

For a map of prestacks `X ⟶ S` the mapping stack over `S` out of a space homeomorphic to a circle
is the loop stack of `X` over `S`, compatibly with the maps to `S`: the circle is the union of two
arcs that meet in two arcs.
This is the value at the circle in the field theory of surfaces of Ben-Zvi, Francis and Nadler.

## Main results

* `IntegralTransform.Surface.exists_isEquivalenceOver_loopStackOver_of_circle`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat InfinityCat DerivedGeometry
open DerivedGeometry.Prestack

noncomputable section

namespace IntegralTransform.Surface

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)

/-- The singular simplicial set of a contractible space is weakly a point. -/
theorem isWeakEquivalence_singular_toPoint (A : TopCat.{0}) [ContractibleSpace A] :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (singular.{u}.obj A)) := by
  let c : A ⟶ TopCat.of PUnit.{1} := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  have hc : c.hom.IsHomotopyEquiv := by
    obtain ⟨x₀, hx₀⟩ := id_nullhomotopic A
    exact ⟨⟨fun _ => x₀, continuous_const⟩, hx₀.symm,
      ContinuousMap.Homotopic.refl _ |>.trans (by rfl)⟩
  have hw : IsWeakEquivalence (singular.{u}.map c) := isWeakEquivalence_singular_map
    (CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv c hc)
  have hp : ∀ c, Subsingleton ((singular.{u}.obj (TopCat.of PUnit.{1})).obj c) ∧
      Nonempty ((singular.{u}.obj (TopCat.of PUnit.{1})).obj c) := fun c =>
    ⟨⟨fun a b => ULift.down_injective (((TopCat.of PUnit.{1}).toSSetObjEquiv c).injective
      (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩,
      ⟨ULift.up (((TopCat.of PUnit.{1}).toSSetObjEquiv c).symm
        ⟨fun _ => PUnit.unit, continuous_const⟩)⟩⟩
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (singular.{u}.obj (TopCat.of PUnit.{1}))) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => (hp d).1.elim a b, fun y => ⟨(hp d).2.some,
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))⟩⟩
  rw [← SSet.stdSimplex.isTerminalObj₀.hom_ext (singular.{u}.map c ≫
    SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _)]
  exact hw.comp (isWeakEquivalence_of_isIso _)

/-- The mapping stack out of a space covered by two contractible open sets meeting in two disjoint
contractible ones is the loop stack, by maps over the base to one prestack over it. -/
theorem exists_isEquivalenceOver_loopStackOver_of_arcs {T : Type} [TopologicalSpace T]
    {U V W₁ W₂ : Set T} (hU : IsOpen U) (hV : IsOpen V) (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hcover : U ∪ V = Set.univ) (hW : U ∩ V = W₁ ∪ W₂) (hd : Disjoint W₁ W₂) [ContractibleSpace U]
    [ContractibleSpace V] [ContractibleSpace W₁] [ContractibleSpace W₂] (M : TopCat.{0})
    (e : M ≃ₜ T) :
    ∃ (G : Prestack k) (g : G ⟶ S) (a : mappingStackOver (singular.{u}.obj M) f ⟶ G)
      (b : loopStackOver f ⟶ G),
      a ≫ g = mappingStackOver.proj (singular.{u}.obj M) f ∧ b ≫ g = loopStackOver.proj f ∧
        IsEquivalenceOver (mappingStackOver (singular.{u}.obj M) f).obj.hom G.obj.hom a.hom.left ∧
        IsEquivalenceOver (loopStackOver f).obj.hom G.obj.hom b.hom.left := by
  have hW₁' : W₁ ⊆ U ∩ V := hW.symm ▸ Set.subset_union_left
  have hW₂' : W₂ ⊆ U ∩ V := hW.symm ▸ Set.subset_union_right
  have mono : ∀ {A B : Set T} (h : A ⊆ B),
      Mono (SSet.uliftFunctor.{u + 1, 0}.map (singIncl h)) := fun h =>
    have := mono_singIncl h
    (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun _ _ he =>
      ULift.down_injective.eq_iff.1
        ((mono_iff_injective _).1 inferInstance (congrArg ULift.down he))
  have := mono (Set.inter_subset_left : U ∩ V ⊆ U)
  have := mono (Set.inter_subset_left : W₁ ∩ W₂ ⊆ W₁)
  -- the two arcs
  have sq := IsPushout.of_hasPushout (singIncl (Set.inter_subset_left : U ∩ V ⊆ U))
    (singIncl (Set.inter_subset_right : U ∩ V ⊆ V))
  let r := sq.desc (singIncl Set.subset_union_left) (singIncl Set.subset_union_right) rfl
  have hr := isWeakEquivalence_desc_union (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) sq r (sq.inl_desc _ _ _) (sq.inr_desc _ _ _)
  -- their two common arcs
  have sq₀ := IsPushout.of_hasPushout (singIncl (Set.inter_subset_left : W₁ ∩ W₂ ⊆ W₁))
    (singIncl (Set.inter_subset_right : W₁ ∩ W₂ ⊆ W₂))
  let r₀ := sq₀.desc (singIncl Set.subset_union_left) (singIncl Set.subset_union_right) rfl
  have hr₀ := isWeakEquivalence_desc_union (hW₁.preimage continuous_subtype_val)
    (hW₂.preimage continuous_subtype_val) sq₀ r₀ (sq₀.inl_desc _ _ _) (sq₀.inr_desc _ _ _)
  let toT : ↥(U ∪ V) ≃ₜ M :=
    (Homeomorph.setCongr hcover).trans ((Homeomorph.Set.univ T).trans e.symm)
  let toW : ↥(W₁ ∪ W₂) ≃ₜ ↥(U ∩ V) := Homeomorph.setCongr hW.symm
  let iM := (TopCat.toSSet ⋙ SSet.uliftFunctor.{u + 1, 0}).mapIso (TopCat.isoOfHomeo (X := TopCat.of ↥(U ∪ V)) (Y := M) toT)
  let iW := (TopCat.toSSet ⋙ SSet.uliftFunctor.{u + 1, 0}).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of ↥(W₁ ∪ W₂)) (Y := TopCat.of ↥(U ∩ V)) toW)
  have lift : ∀ {A B : SSet.{0}} {g : A ⟶ B}, IsWeakEquivalence g →
      IsWeakEquivalence (SSet.uliftFunctor.{u + 1, 0}.map g) := fun hg =>
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      ((SSet.Ulift.isWeakEquivalence_map_iff.{u + 1} _).2
        ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 hg))
  have hempty : ∀ c, IsEmpty ((SSet.uliftFunctor.{u + 1, 0}.obj (TopCat.toSSet.obj
      (TopCat.of ↥(W₁ ∩ W₂)))).obj c) := fun c => ⟨fun σ => by
    obtain ⟨y, hy⟩ :=
      (TopCat.of ↥(W₁ ∩ W₂)).toSSetObjEquiv c σ.down (Classical.arbitrary _)
    exact hd.ne_of_mem hy.1 hy.2 rfl⟩
  exact exists_isEquivalenceOver_loopStackOver f (sq.map SSet.uliftFunctor.{u + 1, 0})
    (SSet.uliftFunctor.{u + 1, 0}.map r ≫ iM.hom)
    ((lift hr).comp (isWeakEquivalence_of_isIso _)) hempty
    (sq₀.map SSet.uliftFunctor.{u + 1, 0}) (SSet.uliftFunctor.{u + 1, 0}.map r₀ ≫ iW.hom)
    ((lift hr₀).comp (isWeakEquivalence_of_isIso _))
    (isWeakEquivalence_singular_toPoint (TopCat.of U))
    (isWeakEquivalence_singular_toPoint (TopCat.of V))
    (isWeakEquivalence_singular_toPoint (TopCat.of W₁))
    (isWeakEquivalence_singular_toPoint (TopCat.of W₂))

/-- An open interval of length at most one has a contractible image in the circle. -/
theorem contractibleSpace_coe_image {a c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hd : d ≤ a + 1) :
    ContractibleSpace ↥(((↑) : ℝ → UnitAddCircle) '' Set.Ioo c d) := by
  have : ContractibleSpace ↥(Set.Ioo c d) :=
    (convex_Ioo c d).contractibleSpace (Set.nonempty_Ioo.2 hcd)
  exact ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).homeomorphOfImageSubsetSource
    (Set.Ioo_subset_Ioo hac hd) rfl).symm.contractibleSpace

/-- **The mapping stack of a circle is the loop stack**, by maps over the base to one prestack
over it. -/
theorem exists_isEquivalenceOver_loopStackOver_of_circle (M : TopCat.{0})
    (e : M ≃ₜ UnitAddCircle) :
    ∃ (G : Prestack k) (g : G ⟶ S) (a : mappingStackOver (singular.{u}.obj M) f ⟶ G)
      (b : loopStackOver f ⟶ G),
      a ≫ g = mappingStackOver.proj (singular.{u}.obj M) f ∧ b ≫ g = loopStackOver.proj f ∧
        IsEquivalenceOver (mappingStackOver (singular.{u}.obj M) f).obj.hom G.obj.hom a.hom.left ∧
        IsEquivalenceOver (loopStackOver f).obj.hom G.obj.hom b.hom.left := by
  let P : ℝ → OpenPartialHomeomorph ℝ UnitAddCircle := fun a =>
    AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  let I : ℝ → ℝ → Set UnitAddCircle := fun c d => ((↑) : ℝ → UnitAddCircle) '' Set.Ioo c d
  have hI : ∀ a : ℝ, I a (a + 1) = {(a : UnitAddCircle)}ᶜ := fun a => (P a).image_source_eq_target
  have hopen : ∀ c d, IsOpen (I c d) := fun c d =>
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have h01 : ((0 : ℝ) : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := fun h => by
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩).1 h
    norm_num at this
  have : ContractibleSpace ↥(I 0 (0 + 1)) :=
    contractibleSpace_coe_image le_rfl (by norm_num) le_rfl
  have : ContractibleSpace ↥(I (1 / 2) (1 / 2 + 1)) :=
    contractibleSpace_coe_image le_rfl (by norm_num) le_rfl
  have : ContractibleSpace ↥(I 0 (1 / 2)) :=
    contractibleSpace_coe_image (a := 0) le_rfl (by norm_num) (by norm_num)
  have : ContractibleSpace ↥(I (1 / 2) 1) :=
    contractibleSpace_coe_image (a := 0) (by norm_num) (by norm_num) (by norm_num)
  refine exists_isEquivalenceOver_loopStackOver_of_arcs f (U := I 0 (0 + 1))
    (V := I (1 / 2) (1 / 2 + 1)) (W₁ := I 0 (1 / 2)) (W₂ := I (1 / 2) 1)
    (hopen _ _) (hopen _ _) (hopen _ _) (hopen _ _) ?_ ?_ ?_ M e
  · rw [hI, hI]
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : x = ((0 : ℝ) : UnitAddCircle)
    · exact Or.inr fun h => h01 (hx.symm.trans h)
    · exact Or.inl hx
  · ext x
    constructor
    · rintro ⟨hx, hx'⟩
      rw [hI] at hx'
      obtain ⟨t, ht, rfl⟩ := hx
      rcases lt_trichotomy t (1 / 2) with h | h | h
      · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
      · exact absurd (congrArg _ h) hx'
      · exact Or.inr ⟨t, ⟨h, by linarith [ht.2]⟩, rfl⟩
    · have hne : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → t ≠ 1 / 2 →
          (t : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := fun t ht hne h =>
        hne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
          ⟨ht.1.le, by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩).1 h)
      rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩, ?_⟩
        rw [hI]
        exact hne t ⟨ht.1, by linarith [ht.2]⟩ ht.2.ne
      · refine ⟨⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, ?_⟩
        rw [hI]
        exact hne t ⟨by linarith [ht.1], ht.2⟩ ht.1.ne'
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨t', ht', h⟩ := hx'
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ ⟨ht.1.le, by linarith [ht.2]⟩).1 h
    linarith [ht.2, ht'.1]

end IntegralTransform.Surface
