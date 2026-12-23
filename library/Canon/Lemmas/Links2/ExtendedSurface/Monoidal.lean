/-
The laws of the disjoint union of morphisms of extended surfaces.
-/
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.Links2.ExtendedSurface.MappingCylinder

/-!
# The laws of the disjoint union of morphisms of extended surfaces

Gluing defects add up under disjoint unions, so the disjoint union of morphisms of extended
surfaces is a functor of two variables.  The canonical diffeomorphisms of disjoint unions
preserve the Lagrangian subspaces.

## Main results

* `Published2.ExtendedSurface.gluingDefect_tensor`: defects add up.
* `Published2.ExtendedSurface.tensor_comp_tensor`: the interchange law.
* `Published2.ExtendedSurface.IsStrict`: the classes of mapping cylinders of diffeomorphisms which
  preserve the Lagrangian subspaces; they are determined by their bordisms.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB ClosedOrientedManifold

noncomputable section

namespace Published2.ExtendedSurface

variable {S T U S' T' U' : ExtendedSurface}

/-- The intersection form of a disjoint union is the orthogonal sum of the intersection forms. -/
theorem intersectionForm_sum (S S' : ExtendedSurface) :
    (S.sum S').intersectionForm =
      singularCohomologyB.sumForm S.intersectionForm S'.intersectionForm :=
  (S.sum S').isIntersectionForm_intersectionForm.eq (k := 1)
    (S.isIntersectionForm_intersectionForm.sum S'.isIntersectionForm_intersectionForm)

/-- **Gluing defects add up under disjoint unions.** -/
theorem gluingDefect_tensor (f : Hom S T) (g : Hom T U) (f' : Hom S' T') (g' : Hom T' U') :
    gluingDefect (f.tensor f') (g.tensor g') = gluingDefect f g + gluingDefect f' g' := by
  obtain ⟨f, a⟩ := f
  obtain ⟨g, b⟩ := g
  obtain ⟨f', a'⟩ := f'
  obtain ⟨g', b'⟩ := g'
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨W₁', rfl⟩ := f'.exists_rep
  obtain ⟨W₂', rfl⟩ := g'.exists_rep
  have : FiniteDimensional ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : FiniteDimensional ℝ (singularCohomologyB ℝ T'.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have e₁ : (W₁.sum W₁').pushLagrangian (S.sum S').lagrangian =
      sumLagrangian (W₁.pushLagrangian S.lagrangian) (W₁'.pushLagrangian S'.lagrangian) :=
    map_comap_map_inEnd_sum W₁ W₁' S.lagrangian S'.lagrangian
  have e₂ : (W₂.sum W₂').pullLagrangian (U.sum U').lagrangian =
      sumLagrangian (W₂.pullLagrangian U.lagrangian) (W₂'.pullLagrangian U'.lagrangian) :=
    map_comap_map_outEnd_sum W₂ W₂' U.lagrangian U'.lagrangian
  show (T.sum T').intersectionForm.maslovIndexB ((W₁.sum W₁').pushLagrangian (S.sum S').lagrangian)
    (T.sum T').lagrangian ((W₂.sum W₂').pullLagrangian (U.sum U').lagrangian) = _
  rw [e₁, e₂, intersectionForm_sum]
  exact maslovIndex_sumForm_sumLagrangian _ _ _ _ _ _ _ _

/-- **The interchange law.** -/
theorem tensor_comp_tensor (f : Hom S T) (g : Hom T U) (f' : Hom S' T') (g' : Hom T' U') :
    (f.tensor f').comp (g.tensor g') = (f.comp g).tensor (f'.comp g') := by
  refine Hom.ext (BordismB.Hom.tensor_comp_tensor _ _ _ _) ?_
  have := gluingDefect_tensor f g f' g'
  simp only [Hom.comp, Hom.tensor] at this ⊢
  linarith

/-- The disjoint union of two isomorphisms is an isomorphism. -/
theorem isIsomorphism_sumCongr
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {f' : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier}
    (hf : IsIsomorphism S T f.toHomeomorph) (hf' : IsIsomorphism S' T' f'.toHomeomorph) :
    IsIsomorphism (S.sum S') (T.sum T') (sumCongr f f').toHomeomorph := by
  refine isIsomorphism_toHomeomorph (preserves_sumCongr hf.preserves_coe hf'.preserves_coe) ?_
  show (sumLagrangian S.lagrangian S'.lagrangian).comap (singularCohomologyB.map ℝ ℝ 1
    (⟨sumCongr f f', (sumCongr f f').continuous⟩ :
      C((S.surface.sum S'.surface).carrier, (T.surface.sum T'.surface).carrier))) =
    sumLagrangian T.lagrangian T'.lagrangian
  rw [← hf.comap_lagrangian, ← hf'.comap_lagrangian]
  ext a
  have e₁ : singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInl : C(S.surface.carrier, (S.surface.sum S'.surface).carrier))
      (singularCohomologyB.map ℝ ℝ 1 (⟨sumCongr f f', (sumCongr f f').continuous⟩ :
        C((S.surface.sum S'.surface).carrier, (T.surface.sum T'.surface).carrier)) a) =
      singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩ (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(T.surface.carrier, (T.surface.sum T'.surface).carrier)) a) :=
    (map_map_singularCohomology _ _ a).trans (map_map_singularCohomology
      (⟨f, f.continuous⟩ : C(S.surface.carrier, T.surface.carrier))
      (ContinuousMap.sumInl : C(T.surface.carrier, (T.surface.sum T'.surface).carrier)) a).symm
  have e₂ : singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInr : C(S'.surface.carrier, (S.surface.sum S'.surface).carrier))
      (singularCohomologyB.map ℝ ℝ 1 (⟨sumCongr f f', (sumCongr f f').continuous⟩ :
        C((S.surface.sum S'.surface).carrier, (T.surface.sum T'.surface).carrier)) a) =
      singularCohomologyB.map ℝ ℝ 1 ⟨f', f'.continuous⟩ (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(T'.surface.carrier, (T.surface.sum T'.surface).carrier)) a) :=
    (map_map_singularCohomology _ _ a).trans (map_map_singularCohomology
      (⟨f', f'.continuous⟩ : C(S'.surface.carrier, T'.surface.carrier))
      (ContinuousMap.sumInr : C(T'.surface.carrier, (T.surface.sum T'.surface).carrier)) a).symm
  rw [Submodule.mem_comap, mem_sumLagrangian_iff, mem_sumLagrangian_iff, Submodule.mem_comap,
    Submodule.mem_comap]
  exact and_congr (iff_of_eq (congrArg (· ∈ S.lagrangian) e₁))
    (iff_of_eq (congrArg (· ∈ S'.lagrangian) e₂))

/-- A morphism of extended surfaces is *strict* when it is the class of the mapping cylinder of an
isomorphism. -/
def IsStrict (f : Hom S T) : Prop :=
  ∃ (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsIsomorphism S T φ.toHomeomorph),
    f = Hom.of (ExtendedBordismB.mappingCylinder φ hφ.preserves_coe)

/-- Strict morphisms with the same class of bordisms are equal: both have the weight zero. -/
theorem IsStrict.ext {f g : Hom S T} (hf : IsStrict f) (hg : IsStrict g)
    (h : f.bordism = g.bordism) : f = g := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  obtain ⟨ψ, hψ, rfl⟩ := hg
  exact Hom.ext h rfl

/-- The class of the cylinder is strict. -/
theorem isStrict_id (S : ExtendedSurface) :
    IsStrict (Hom.of (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)) :=
  ⟨_, isIsomorphism_refl S, (of_mappingCylinder_refl S).symm⟩

/-- A composite of strict morphisms is strict. -/
theorem IsStrict.comp {f : Hom S T} {g : Hom T U} (hf : IsStrict f) (hg : IsStrict g) :
    IsStrict (f.comp g) := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  obtain ⟨ψ, hψ, rfl⟩ := hg
  exact ⟨_, hφ.trans hψ, of_mappingCylinder_comp_of_mappingCylinder φ hφ ψ hψ⟩

/-- A disjoint union of strict morphisms is strict. -/
theorem IsStrict.tensor {f : Hom S T} {f' : Hom S' T'} (hf : IsStrict f) (hf' : IsStrict f') :
    IsStrict (f.tensor f') := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  obtain ⟨φ', hφ', rfl⟩ := hf'
  refine ⟨sumCongr φ φ', isIsomorphism_sumCongr hφ hφ', ?_⟩
  rw [of_mappingCylinder, of_mappingCylinder]
  refine Eq.trans ?_ (of_mappingCylinder (S := S.sum S') (T := T.sum T') (sumCongr φ φ')
    (isIsomorphism_sumCongr hφ hφ').preserves_coe).symm
  exact Hom.ext (BordismB.Hom.ofDiffeo_tensor_ofDiffeo φ hφ.preserves_coe φ' hφ'.preserves_coe)
    (add_zero 0)

/-! ### The canonical isomorphisms of disjoint unions -/

/-- The unweighted cylinder. -/
def idHom (S : ExtendedSurface) : Hom S S :=
  Hom.of (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)

/-- The class of the mapping cylinder of the associativity diffeomorphism. -/
def assocHom (S T U : ExtendedSurface) : Hom ((S.sum T).sum U) (S.sum (T.sum U)) :=
  Hom.of (ExtendedBordismB.mappingCylinder (S := (S.sum T).sum U) (S' := S.sum (T.sum U))
    (sumAssoc S.surface T.surface U.surface) (preserves_sumAssoc _ _ _))

/-- The class of the mapping cylinder of the inverse of the associativity diffeomorphism. -/
def assocInv (S T U : ExtendedSurface) : Hom (S.sum (T.sum U)) ((S.sum T).sum U) :=
  Hom.of (ExtendedBordismB.mappingCylinder (S := S.sum (T.sum U)) (S' := (S.sum T).sum U)
    (sumAssoc S.surface T.surface U.surface).symm (preserves_sumAssoc_symm _ _ _))

/-- The class of the mapping cylinder of the left unit diffeomorphism. -/
def emptySumHom (S : ExtendedSurface) : Hom (ExtendedSurface.empty.sum S) S :=
  Hom.of (ExtendedBordismB.mappingCylinder (S := ExtendedSurface.empty.sum S) (S' := S)
    (emptySum S.surface) (preserves_emptySum _))

/-- The class of the mapping cylinder of the right unit diffeomorphism. -/
def sumEmptyHom (S : ExtendedSurface) : Hom (S.sum ExtendedSurface.empty) S :=
  Hom.of (ExtendedBordismB.mappingCylinder (S := S.sum ExtendedSurface.empty) (S' := S)
    (sumEmpty S.surface) (preserves_sumEmpty _))

/-- The class of the mapping cylinder of the exchange of the two sides of a disjoint union. -/
def commHom (S T : ExtendedSurface) : Hom (S.sum T) (T.sum S) :=
  Hom.of (ExtendedBordismB.mappingCylinder (S := S.sum T) (S' := T.sum S)
    (sumComm S.surface T.surface) (preserves_sumComm _ _))

/-- The associativity diffeomorphism is an isomorphism. -/
theorem isIsomorphism_sumAssoc (S T U : ExtendedSurface) :
    IsIsomorphism ((S.sum T).sum U) (S.sum (T.sum U))
      (sumAssoc S.surface T.surface U.surface).toHomeomorph :=
  isIsomorphism_toHomeomorph (preserves_sumAssoc _ _ _)
    (sumLagrangian_comap_sumAssoc S.lagrangian T.lagrangian U.lagrangian)

/-- The left unit diffeomorphism is an isomorphism. -/
theorem isIsomorphism_emptySum (S : ExtendedSurface) :
    IsIsomorphism (ExtendedSurface.empty.sum S) S (emptySum S.surface).toHomeomorph :=
  isIsomorphism_toHomeomorph (preserves_emptySum _) (sumLagrangian_comap_emptySum S.lagrangian)

/-- The right unit diffeomorphism is an isomorphism. -/
theorem isIsomorphism_sumEmpty (S : ExtendedSurface) :
    IsIsomorphism (S.sum ExtendedSurface.empty) S (sumEmpty S.surface).toHomeomorph :=
  isIsomorphism_toHomeomorph (preserves_sumEmpty _) (sumLagrangian_comap_sumEmpty S.lagrangian)

/-- The exchange of the two sides of a disjoint union is an isomorphism. -/
theorem isIsomorphism_sumComm (S T : ExtendedSurface) :
    IsIsomorphism (S.sum T) (T.sum S) (sumComm S.surface T.surface).toHomeomorph :=
  isIsomorphism_toHomeomorph (preserves_sumComm _ _)
    (sumLagrangian_comap_sumComm S.lagrangian T.lagrangian)

theorem isStrict_idHom (S : ExtendedSurface) : IsStrict (idHom S) := isStrict_id S

theorem isStrict_assocHom (S T U : ExtendedSurface) : IsStrict (assocHom S T U) :=
  ⟨_, isIsomorphism_sumAssoc S T U, rfl⟩

theorem isStrict_assocInv (S T U : ExtendedSurface) : IsStrict (assocInv S T U) :=
  ⟨_, (isIsomorphism_sumAssoc S T U).symm, rfl⟩

theorem isStrict_emptySumHom (S : ExtendedSurface) : IsStrict (emptySumHom S) :=
  ⟨_, isIsomorphism_emptySum S, rfl⟩

theorem isStrict_sumEmptyHom (S : ExtendedSurface) : IsStrict (sumEmptyHom S) :=
  ⟨_, isIsomorphism_sumEmpty S, rfl⟩

theorem isStrict_commHom (S T : ExtendedSurface) : IsStrict (commHom S T) :=
  ⟨_, isIsomorphism_sumComm S T, rfl⟩

theorem bordism_idHom (S : ExtendedSurface) :
    (idHom S).bordism = BordismB.Hom.id S.surface := rfl

theorem bordism_assocHom (S T U : ExtendedSurface) : (assocHom S T U).bordism =
    BordismB.Hom.ofDiffeo (sumAssoc S.surface T.surface U.surface) (preserves_sumAssoc _ _ _) :=
  congrArg Hom.bordism (of_mappingCylinder (S := (S.sum T).sum U) (T := S.sum (T.sum U)) _ _)

theorem bordism_assocInv (S T U : ExtendedSurface) : (assocInv S T U).bordism =
    BordismB.Hom.ofDiffeo (sumAssoc S.surface T.surface U.surface).symm
      (preserves_sumAssoc_symm _ _ _) :=
  congrArg Hom.bordism (of_mappingCylinder (S := S.sum (T.sum U)) (T := (S.sum T).sum U) _ _)

theorem bordism_emptySumHom (S : ExtendedSurface) : (emptySumHom S).bordism =
    BordismB.Hom.ofDiffeo (emptySum S.surface) (preserves_emptySum _) :=
  congrArg Hom.bordism (of_mappingCylinder (S := ExtendedSurface.empty.sum S) (T := S) _ _)

theorem bordism_sumEmptyHom (S : ExtendedSurface) : (sumEmptyHom S).bordism =
    BordismB.Hom.ofDiffeo (sumEmpty S.surface) (preserves_sumEmpty _) :=
  congrArg Hom.bordism (of_mappingCylinder (S := S.sum ExtendedSurface.empty) (T := S) _ _)

theorem bordism_commHom (S T : ExtendedSurface) : (commHom S T).bordism =
    BordismB.Hom.ofDiffeo (sumComm S.surface T.surface) (preserves_sumComm _ _) :=
  congrArg Hom.bordism (of_mappingCylinder (S := S.sum T) (T := T.sum S) _ _)

/-- Composition with a strict morphism does not change the weight. -/
theorem IsStrict.comp_left {f : Hom S T} (hf : IsStrict f) (g : Hom T U) :
    f.comp g = ⟨f.bordism.comp g.bordism, g.weight⟩ := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  rw [of_mappingCylinder_comp φ hφ, of_mappingCylinder]

/-- Composition with a strict morphism does not change the weight. -/
theorem IsStrict.comp_right {g : Hom T U} (hg : IsStrict g) (f : Hom S T) :
    f.comp g = ⟨f.bordism.comp g.bordism, f.weight⟩ := by
  obtain ⟨φ, hφ, rfl⟩ := hg
  rw [comp_of_mappingCylinder f φ hφ, of_mappingCylinder]

/-- The associativity isomorphisms are natural. -/
theorem tensor_comp_assocHom (f : Hom S S') (g : Hom T T') (h : Hom U U') :
    ((f.tensor g).tensor h).comp (assocHom S' T' U') =
      (assocHom S T U).comp (f.tensor (g.tensor h)) := by
  rw [(isStrict_assocHom _ _ _).comp_left, (isStrict_assocHom _ _ _).comp_right, bordism_assocHom,
    bordism_assocHom]
  exact Hom.ext (BordismB.Hom.tensor_comp_associator _ _ _) (add_assoc _ _ _)

/-- The left unit isomorphisms are natural. -/
theorem tensor_comp_emptySumHom (f : Hom S T) :
    ((idHom ExtendedSurface.empty).tensor f).comp (emptySumHom T) = (emptySumHom S).comp f := by
  rw [(isStrict_emptySumHom _).comp_left, (isStrict_emptySumHom _).comp_right, bordism_emptySumHom,
    bordism_emptySumHom]
  exact Hom.ext (BordismB.Hom.tensor_comp_leftUnitor _) (zero_add _)

/-- The right unit isomorphisms are natural. -/
theorem tensor_comp_sumEmptyHom (f : Hom S T) :
    (f.tensor (idHom ExtendedSurface.empty)).comp (sumEmptyHom T) = (sumEmptyHom S).comp f := by
  rw [(isStrict_sumEmptyHom _).comp_left, (isStrict_sumEmptyHom _).comp_right, bordism_sumEmptyHom,
    bordism_sumEmptyHom]
  exact Hom.ext (BordismB.Hom.tensor_comp_rightUnitor _) (add_zero _)

/-- The exchange is natural. -/
theorem tensor_comp_commHom (f : Hom S T) (g : Hom S' T') :
    (f.tensor g).comp (commHom T T') = (commHom S S').comp (g.tensor f) := by
  rw [(isStrict_commHom _ _).comp_left, (isStrict_commHom _ _).comp_right, bordism_commHom,
    bordism_commHom]
  exact Hom.ext (BordismB.Hom.tensor_comp_braiding _ _) (add_comm _ _)

/-- The disjoint union of two units is the unit of the disjoint union. -/
theorem idHom_tensor_idHom (S T : ExtendedSurface) :
    (idHom S).tensor (idHom T) = idHom (S.sum T) :=
  ((isStrict_idHom S).tensor (isStrict_idHom T)).ext (isStrict_idHom (S.sum T))
    (BordismB.Hom.id_tensor_id _ _)

/-- The pentagon identity. -/
theorem pentagon (R S T U : ExtendedSurface) :
    ((assocHom R S T).tensor (idHom U)).comp
        ((assocHom R (S.sum T) U).comp ((idHom R).tensor (assocHom S T U))) =
      (assocHom (R.sum S) T U).comp (assocHom R S (T.sum U)) := by
  refine IsStrict.ext (((isStrict_assocHom _ _ _).tensor (isStrict_idHom _)).comp
      ((isStrict_assocHom _ _ _).comp ((isStrict_idHom _).tensor (isStrict_assocHom _ _ _))))
    ((isStrict_assocHom _ _ _).comp (isStrict_assocHom _ _ _)) ?_
  simp only [Hom.comp, Hom.tensor, bordism_assocHom, bordism_idHom]
  exact BordismB.Hom.pentagon _ _ _ _

/-- The triangle identity. -/
theorem triangle (S T : ExtendedSurface) :
    (assocHom S ExtendedSurface.empty T).comp ((idHom S).tensor (emptySumHom T)) =
      (sumEmptyHom S).tensor (idHom T) := by
  refine IsStrict.ext ((isStrict_assocHom _ _ _).comp
      ((isStrict_idHom _).tensor (isStrict_emptySumHom _)))
    ((isStrict_sumEmptyHom _).tensor (isStrict_idHom _)) ?_
  simp only [Hom.comp, Hom.tensor, bordism_assocHom, bordism_idHom, bordism_emptySumHom,
    bordism_sumEmptyHom]
  exact BordismB.Hom.triangle _ _

/-- Two exchanges are the identity. -/
theorem commHom_comp_commHom (S T : ExtendedSurface) :
    (commHom S T).comp (commHom T S) = idHom (S.sum T) := by
  refine IsStrict.ext ((isStrict_commHom _ _).comp (isStrict_commHom _ _)) (isStrict_idHom _) ?_
  simp only [Hom.comp, bordism_idHom, bordism_commHom]
  exact BordismB.Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm (sumComm S.surface T.surface) _ _

/-- The first hexagon identity. -/
theorem hexagon_forward (S T U : ExtendedSurface) :
    (assocHom S T U).comp ((commHom S (T.sum U)).comp (assocHom T U S)) =
      ((commHom S T).tensor (idHom U)).comp
        ((assocHom T S U).comp ((idHom T).tensor (commHom S U))) := by
  refine IsStrict.ext ((isStrict_assocHom _ _ _).comp
      ((isStrict_commHom _ _).comp (isStrict_assocHom _ _ _)))
    (((isStrict_commHom _ _).tensor (isStrict_idHom _)).comp
      ((isStrict_assocHom _ _ _).comp ((isStrict_idHom _).tensor (isStrict_commHom _ _)))) ?_
  simp only [Hom.comp, Hom.tensor, bordism_assocHom, bordism_idHom, bordism_commHom]
  exact BordismB.Hom.hexagon_forward _ _ _

/-- The second hexagon identity. -/
theorem hexagon_reverse (S T U : ExtendedSurface) :
    (assocInv S T U).comp ((commHom (S.sum T) U).comp (assocInv U S T)) =
      ((idHom S).tensor (commHom T U)).comp
        ((assocInv S U T).comp ((commHom S U).tensor (idHom T))) := by
  refine IsStrict.ext ((isStrict_assocInv _ _ _).comp
      ((isStrict_commHom _ _).comp (isStrict_assocInv _ _ _)))
    (((isStrict_idHom _).tensor (isStrict_commHom _ _)).comp
      ((isStrict_assocInv _ _ _).comp ((isStrict_commHom _ _).tensor (isStrict_idHom _)))) ?_
  simp only [Hom.comp, Hom.tensor, bordism_assocInv, bordism_idHom, bordism_commHom]
  exact BordismB.Hom.hexagon_reverse _ _ _

/-! ### Weighted cylinders -/

/-- The cylinder over `S` with the weight `n`. -/
def weighted (S : ExtendedSurface) (n : ℤ) : Hom S S :=
  ⟨BordismB.Hom.id S.surface, n⟩

/-- Weighted cylinders compose by adding the weights. -/
theorem weighted_comp (n : ℤ) (f : Hom S T) :
    (weighted S n).comp f = ⟨f.bordism, n + f.weight⟩ := by
  refine Hom.ext (BordismB.Hom.id_comp _) ?_
  show n + f.weight - gluingDefect (weighted S n) f = n + f.weight
  rw [sub_eq_self]
  exact gluingDefect_eq_zero_left (cylinder S.surface) n f
    (map_comap_map_inEnd_cylinder S.surface S.lagrangian)

/-- The product of two weighted cylinders over the empty surface. -/
theorem weighted_mul (a b : ℤ) : weighted ExtendedSurface.empty (a + b) =
    (weighted ExtendedSurface.empty b).comp (weighted ExtendedSurface.empty a) := by
  rw [weighted_comp, add_comm]
  rfl

/-- The disjoint union with the weighted empty bordism changes only the weight. -/
theorem weighted_tensor_comp (n : ℤ) (f : Hom S T) :
    ((weighted ExtendedSurface.empty n).tensor f).comp (emptySumHom T) =
      (emptySumHom S).comp ⟨f.bordism, n + f.weight⟩ := by
  rw [(isStrict_emptySumHom _).comp_left, (isStrict_emptySumHom _).comp_right, bordism_emptySumHom,
    bordism_emptySumHom]
  exact Hom.ext (BordismB.Hom.tensor_comp_leftUnitor _) rfl

end Published2.ExtendedSurface

end
