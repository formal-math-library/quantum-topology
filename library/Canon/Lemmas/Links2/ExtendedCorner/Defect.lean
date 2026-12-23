/-
Additivity of the defect of the weights over the parts of the middle surface.
-/
import Canon.Lemmas.Links2.ExtendedCorner.Componentwise
import Canon.Lemmas.Links2.ExtendedCorner.MaslovParts
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Published2.ExtendedCorner.Bordism

/-!
# The defect of the weights, part by part

When two extended bordisms with corners between componentwise extended surfaces are glued, the
defect over the whole middle surface is the sum of the defects over its parts in the components of
the glued manifold.  So the weights of the components of the composite add up to the sum of all
weights minus the defect over the middle surface.

## Main statements

* `Published2.ExtendedTwoBordism.gluingDefect_union`: the defect is additive.
* `Published2.ExtendedTwoBordism.isVerticalGluing_iff`: vertical composites between componentwise
  extended surfaces.
-/

open AlgebraicTopology BordismB Set Published2.ClopenHomology
open scoped Manifold

namespace Published2

variable {M N : ClosedOrientedManifold 1}

section Surface

variable {S T : BordismB M N} {A A' : Set S.carrier}

/-- A subspace that contains the parts of its classes over two disjoint unions of components splits
over them. -/
theorem inf_supportedClasses_union (hA : IsClopen A) (hA' : IsClopen A') (hd : Disjoint A A')
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (h : ∀ x ∈ L, cohomologyPart ℝ ℝ hA 1 x ∈ L) (h' : ∀ x ∈ L, cohomologyPart ℝ ℝ hA' 1 x ∈ L) :
    L ⊓ Bordism.supportedClasses S 1 (A ∪ A') =
      L ⊓ Bordism.supportedClasses S 1 A ⊔ L ⊓ Bordism.supportedClasses S 1 A' := by
  refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_left _ (supportedClasses_le
    subset_union_left)) (inf_le_inf_left _ (supportedClasses_le subset_union_right)))
  rw [← cohomologyPart_add_of_disjoint hA hA' hd hx.2]
  exact Submodule.add_mem_sup ⟨h x hx.1, cohomologyPart_mem_supportedClasses hA hx.2.1⟩
    ⟨h' x hx.1, cohomologyPart_mem_supportedClasses hA' hx.2.1⟩

/-- For subspaces that contain the parts of their classes the Maslov index of the parts over two
disjoint unions of components is additive. -/
theorem maslovIndexB_union (hA : IsClopen A) (hA' : IsClopen A') (hd : Disjoint A A')
    {L : Fin 3 → Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (h : ∀ i, ∀ x ∈ L i, cohomologyPart ℝ ℝ hA 1 x ∈ L i)
    (h' : ∀ i, ∀ x ∈ L i, cohomologyPart ℝ ℝ hA' 1 x ∈ L i) :
    let part (B : Set S.carrier) (i : Fin 3) := (L i ⊓ Bordism.supportedClasses S 1 B).submoduleOf
      (Bordism.interiorCohomology S 1)
    let μ (B : Set S.carrier) :=
      (Bordism.interiorCupForm S).maslovIndexB (part B 0) (part B 1) (part B 2)
    μ (A ∪ A') = μ A + μ A' := by
  intro part μ
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡∂ 2) _
  have hsup (i : Fin 3) : part (A ∪ A') i = part A i ⊔ part A' i :=
    (congrArg (Submodule.submoduleOf · (Bordism.interiorCohomology S 1))
      (inf_supportedClasses_union hA hA' hd (h i) (h' i))).trans
        (Submodule.submoduleOf_sup_of_le (fun x hx => hx.2.1) fun x hx => hx.2.1)
  simp only [μ]
  rw [hsup, hsup, hsup]
  have hle (B : Set S.carrier) (i : Fin 3) : part B i ≤
      (Bordism.supportedClasses S 1 B).submoduleOf (Bordism.interiorCohomology S 1) :=
    fun x hx => hx.2
  refine maslovIndexB_sup (P := (Bordism.supportedClasses S 1 A).submoduleOf _)
    (P' := (Bordism.supportedClasses S 1 A').submoduleOf _) ?_ (fun x hx y hy =>
      ⟨interiorCupForm_eq_zero_of_disjoint S hA hA' hd hx hy,
        interiorCupForm_eq_zero_of_disjoint S hA' hA hd.symm hy hx⟩)
    (hle A 0) (hle A 1) (hle A 2) (hle A' 0) (hle A' 1) (hle A' 2)
  exact Submodule.disjoint_def.2 fun x hx hx' => Subtype.ext
    (Submodule.disjoint_def.1 (disjoint_supportedClasses hA hd) x.1 hx hx')

/-- The relation of a bordism with corners relates the parts of related classes. -/
theorem cohomologyPart_mem_interiorRelation {W : BordismB.TwoBordism S T} {P : Set W.carrier}
    (hP : IsClopen P) {a : singularCohomologyB ℝ S.carrier ℝ 1}
    {b : singularCohomologyB ℝ T.carrier ℝ 1} (h : (a, b) ∈ TwoBordism.interiorRelation W)
    {A : Set S.carrier} {B : Set T.carrier} (hA : IsClopen A) (hB : IsClopen B)
    (hPA : ∀ p, TwoBordism.horizontalInclusion W (Sum.inl p) ∈ P ↔ p ∈ A)
    (hPB : ∀ p, TwoBordism.horizontalInclusion W (Sum.inr p) ∈ P ↔ p ∈ B) :
    (cohomologyPart ℝ ℝ hA 1 a, cohomologyPart ℝ ℝ hB 1 b) ∈ TwoBordism.interiorRelation W := by
  obtain rfl : {p | TwoBordism.horizontalInclusion W (Sum.inl p) ∈ P} = A := Set.ext hPA
  obtain rfl : {p | TwoBordism.horizontalInclusion W (Sum.inr p) ∈ P} = B := Set.ext hPB
  obtain ⟨w, hw, h⟩ := h
  refine ⟨cohomologyPart ℝ ℝ hP 1 w, ?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_cohomologyPart_eq, LinearMap.mem_ker.1 hw, map_zero]
  · obtain rfl : singularCohomologyB.map ℝ ℝ 1
        ((TwoBordism.horizontalInclusion W).comp ⟨Sum.inl, continuous_inl⟩) w = a :=
      congrArg Prod.fst h
    obtain rfl : singularCohomologyB.map ℝ ℝ 1
        ((TwoBordism.horizontalInclusion W).comp ⟨Sum.inr, continuous_inr⟩) w = b :=
      congrArg Prod.snd h
    exact Prod.ext (map_cohomologyPart_eq hP _ w) (map_cohomologyPart_eq hP _ w)

end Surface

/-- Two functions of the open and closed subsets of a space with finitely many components that are
additive on disjoint subsets and agree on the components have the same value on the whole space. -/
theorem eq_univ_of_forall_component {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {f g : Set X → ℤ}
    (hf : ∀ C C', IsClopen C → IsClopen C' → Disjoint C C' → f (C ∪ C') = f C + f C')
    (hg : ∀ C C', IsClopen C → IsClopen C' → Disjoint C C' → g (C ∪ C') = g C + g C')
    (h : ∀ c : ConnectedComponents X, f (ConnectedComponents.mk ⁻¹' {c}) =
      g (ConnectedComponents.mk ⁻¹' {c})) : f univ = g univ := by
  classical
  have := Fintype.ofFinite (ConnectedComponents X)
  have hcl (F : Set (ConnectedComponents X)) : IsClopen (ConnectedComponents.mk ⁻¹' F) :=
    (isClopen_discrete F).preimage ConnectedComponents.continuous_coe
  have h0 {f : Set X → ℤ}
      (hf : ∀ C C', IsClopen C → IsClopen C' → Disjoint C C' → f (C ∪ C') = f C + f C') :
      f ∅ = 0 := by
    have := hf ∅ ∅ isClopen_empty isClopen_empty disjoint_bot_left
    rw [union_self] at this
    omega
  have key (F : Finset (ConnectedComponents X)) :
      f (ConnectedComponents.mk ⁻¹' F) = g (ConnectedComponents.mk ⁻¹' F) := by
    induction F using Finset.induction_on with
    | empty => rw [Finset.coe_empty, preimage_empty, h0 hf, h0 hg]
    | insert c F hc ih =>
      have hd : Disjoint (ConnectedComponents.mk ⁻¹' {c} : Set X) (ConnectedComponents.mk ⁻¹' F) :=
        Disjoint.preimage _ (disjoint_singleton_left.2 hc)
      rw [Finset.coe_insert, insert_eq, preimage_union, hf _ _ (hcl _) (hcl _) hd,
        hg _ _ (hcl _) (hcl _) hd, h c, ih]
  have := key Finset.univ
  rwa [Finset.coe_univ, preimage_univ] at this

namespace ExtendedTwoBordism

variable {S T U : ExtendedSurfaceBordism M N} {W₁ : ExtendedTwoBordism S T}
  {W₂ : ExtendedTwoBordism T U} {X : BordismB.TwoBordism S.surface U.surface}
  {j₁ : W₁.toTwoBordism.carrier → X.carrier} {j₂ : W₂.toTwoBordism.carrier → X.carrier}

/-- **The defect is additive.**  Between componentwise extended surfaces the defect over the part of
the middle surface in a union of components of the glued manifold is the sum of the defects. -/
theorem gluingDefect_union (hS : S.IsComponentwise) (hT : T.IsComponentwise)
    (hU : U.IsComponentwise) (h : W₁.toTwoBordism.IsVerticalGluing W₂.toTwoBordism X j₁ j₂)
    {C C' : Set X.carrier} (hC : IsClopen C) (hC' : IsClopen C') (hd : Disjoint C C') :
    let part (C : Set X.carrier) : Set T.surface.carrier :=
      {p | j₁ (TwoBordism.horizontalInclusion W₁.toTwoBordism (Sum.inr p)) ∈ C}
    gluingDefect W₁ W₂ (part (C ∪ C')) = gluingDefect W₁ W₂ (part C) +
      gluingDefect W₁ W₂ (part C') := by
  intro part
  obtain ⟨⟨⟨hc₁, hc₂⟩, -, ⟨-, hseam⟩, -⟩, -⟩ := h
  have hpart {D : Set X.carrier} (hD : IsClopen D) : IsClopen (part D) :=
    hD.preimage (hc₁.comp ((TwoBordism.horizontalInclusion W₁.toTwoBordism).continuous.comp
      continuous_inr))
  let L : Fin 3 → Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
    ![Export.relationImage (TwoBordism.interiorRelation W₁.toTwoBordism) S.lagrangian, T.lagrangian,
      Export.relationPreimage (TwoBordism.interiorRelation W₂.toTwoBordism) U.lagrangian]
  have key {D : Set X.carrier} (hD : IsClopen D) :
      ∀ i, ∀ x ∈ L i, cohomologyPart ℝ ℝ (hpart hD) 1 x ∈ L i := by
    intro i
    fin_cases i
    · rintro _ ⟨⟨a, b⟩, ⟨hab, ha, -⟩, rfl⟩
      have hP := hD.preimage hc₁
      have hA := hP.preimage ((TwoBordism.horizontalInclusion W₁.toTwoBordism).continuous.comp
        continuous_inl)
      exact ⟨_, ⟨cohomologyPart_mem_interiorRelation hP hab hA (hpart hD) (fun _ => Iff.rfl)
        fun _ => Iff.rfl, hS.cohomologyPart_mem hA ha, trivial⟩, rfl⟩
    · exact fun x hx => hT.cohomologyPart_mem (hpart hD) hx
    · rintro _ ⟨⟨a, b⟩, ⟨hab, -, hb⟩, rfl⟩
      have hP := hD.preimage hc₂
      have hB := hP.preimage ((TwoBordism.horizontalInclusion W₂.toTwoBordism).continuous.comp
        continuous_inr)
      refine ⟨_, ⟨cohomologyPart_mem_interiorRelation hP hab (hpart hD) hB (fun p => ?_)
        fun _ => Iff.rfl, trivial, hU.cohomologyPart_mem hB hb⟩, rfl⟩
      exact iff_of_eq (congrArg (· ∈ D) ((hseam _ _).2 ⟨p, rfl, rfl⟩).symm)
  exact maslovIndexB_union (hpart hC) (hpart hC') (hd.preimage _) (L := L) (key hC) (key hC')

/-- The sum of the weights of the components in a set is additive on disjoint open and closed
sets. -/
theorem finsum_mem_image_mk_union {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [LocallyConnectedSpace Y] (w : ConnectedComponents Y → ℤ) {C C' : Set Y} (hC : IsClopen C)
    (hd : Disjoint C C') :
    ∑ᶠ a ∈ ConnectedComponents.mk '' (C ∪ C'), w a =
      ∑ᶠ a ∈ ConnectedComponents.mk '' C, w a + ∑ᶠ a ∈ ConnectedComponents.mk '' C', w a := by
  rw [image_union]
  refine finsum_mem_union (disjoint_left.2 ?_) (toFinite _) (toFinite _)
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact disjoint_left.1 hd (hC.connectedComponent_subset hx
    (ConnectedComponents.coe_eq_coe'.1 hxy)) hy

/-- **Vertical composites between componentwise extended surfaces.**  It is enough that the weight
of each component of the composite is the sum of the weights of the components in it minus the
defect over the part of the middle surface in it: the sum of all weights is then right, too. -/
theorem isVerticalGluing_iff (hS : S.IsComponentwise) (hT : T.IsComponentwise)
    (hU : U.IsComponentwise) {X : ExtendedTwoBordism S U}
    {j₁ : W₁.toTwoBordism.carrier → X.toTwoBordism.carrier}
    {j₂ : W₂.toTwoBordism.carrier → X.toTwoBordism.carrier} :
    IsVerticalGluing W₁ W₂ X j₁ j₂ ↔
      W₁.toTwoBordism.IsVerticalGluing W₂.toTwoBordism X.toTwoBordism j₁ j₂ ∧
        ∀ c : ConnectedComponents X.toTwoBordism.carrier,
          let C := (ConnectedComponents.mk ⁻¹' {c} : Set X.toTwoBordism.carrier)
          X.weight c = ∑ᶠ a ∈ ConnectedComponents.mk '' (j₁ ⁻¹' C), W₁.weight a +
            ∑ᶠ b ∈ ConnectedComponents.mk '' (j₂ ⁻¹' C), W₂.weight b -
              gluingDefect W₁ W₂
                {p | j₁ (TwoBordism.horizontalInclusion W₁.toTwoBordism (Sum.inr p)) ∈ C} := by
  have hw (c : ConnectedComponents X.toTwoBordism.carrier) : ∑ᶠ a ∈ ConnectedComponents.mk ''
      (ConnectedComponents.mk ⁻¹' {c} : Set X.toTwoBordism.carrier), X.weight a = X.weight c := by
    rw [image_preimage_eq _ ConnectedComponents.surjective_coe, finsum_mem_singleton]
  constructor
  · exact fun h => ⟨h.1, fun c => (hw c).symm.trans (h.2.2 hS hT hU c)⟩
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_, fun _ _ _ c => (hw c).trans (hc c)⟩
    have hH : LocallyConnectedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 2)) :=
      inferInstanceAs (LocallyConnectedSpace (EuclideanHalfSpace 1 × EuclideanHalfSpace 2))
    have hlc {S T : BordismB M N} (W : BordismB.TwoBordism S T) : LocallyConnectedSpace W.carrier :=
      ChartedSpace.locallyConnectedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 2)) _
    have := hlc X.toTwoBordism
    have := hlc W₁.toTwoBordism
    have := hlc W₂.toTwoBordism
    refine eq_univ_of_forall_component
      (f := fun C => ∑ᶠ a ∈ ConnectedComponents.mk '' C, X.weight a)
      (g := fun C => ∑ᶠ a ∈ ConnectedComponents.mk '' (j₁ ⁻¹' C), W₁.weight a +
        ∑ᶠ b ∈ ConnectedComponents.mk '' (j₂ ⁻¹' C), W₂.weight b - gluingDefect W₁ W₂
          {p | j₁ (TwoBordism.horizontalInclusion W₁.toTwoBordism (Sum.inr p)) ∈ C})
      (fun C C' hC _ hd => finsum_mem_image_mk_union _ hC hd) (fun C C' hC hC' hd => ?_)
      fun c => (hw c).trans (hc c)
    have h₁ := finsum_mem_image_mk_union W₁.weight (hC.preimage h.1.1.1) (hd.preimage j₁)
    have h₂ := finsum_mem_image_mk_union W₂.weight (hC.preimage h.1.1.2) (hd.preimage j₂)
    have h₃ := gluingDefect_union hS hT hU h hC hC' hd
    simp only [preimage_union] at h₁ h₂ h₃ ⊢
    rw [h₁, h₂, h₃]
    ring

end ExtendedTwoBordism

end Published2
