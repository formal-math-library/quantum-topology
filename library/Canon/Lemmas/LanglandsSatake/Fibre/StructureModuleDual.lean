import Canon.Lemmas.ClassicalLanglands.DModule.StructureSimple
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointDualCommutes
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointModules
import Canon.Lemmas.ClassicalLanglands.SixOperations.SupportDualitySheaf
import Canon.Lemmas.LanglandsSatake.Fibre.PointCorepresentability
import Canon.Lemmas.LanglandsSatake.Fibre.SupportedClasses
import Canon.Lemmas.LanglandsSatake.Weight.SelfDual
import Canon.Lemmas.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ClopenSummand

/-!
# The structure module is its own dual

In the perverse normalisation duality fixes `O` of a point, hence `O_X` for `X` smooth by
commuting with the inverse image along the map to the point, hence each part `O_n` on the
components of dimension `n`.

## Main results

* `LanglandsSatake.nonempty_duality_structureModule_point`
* `LanglandsSatake.nonempty_duality_structureModuleOfDim`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite
  TopologicalSpace LanglandsStatement ClassicalLanglands.ProperComparison DerivedCategory

namespace LanglandsSatake

/-- A contravariant additive functor takes a decomposition of the identity to one. -/
theorem map_op_comp_add_map_op_comp {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : Cᵒᵖ ⥤ D) [F.Additive] {A B B' : C} {i : B ⟶ A} {r : A ⟶ B} {i' : B' ⟶ A}
    {r' : A ⟶ B'} (h : r ≫ i + r' ≫ i' = 𝟙 A) :
    F.map i.op ≫ F.map r.op + F.map i'.op ≫ F.map r'.op = 𝟙 (F.obj (op A)) := by
  rw [← F.map_comp, ← F.map_comp, ← F.map_add, ← op_comp, ← op_comp, ← op_add, h, op_id, F.map_id]

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

section Point

/-- The point is smooth over the field. -/
local instance smooth_dualPoint : Smooth (Point.point k).hom := inferInstanceAs (Smooth (𝟙 _))

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (Point.point k)))]

omit [IsAlgClosed k] in
/-- **Duality fixes `O` of the point.** -/
theorem nonempty_duality_structureModule_point :
    Nonempty ((duality (Point.point k)).obj
        (op ((singleFunctor _ 0).obj (structureModule (Point.point k)))) ≅
      (singleFunctor _ 0).obj (structureModule (Point.point k))) := by
  have : IrreducibleSpace (Point.point k).left :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum k))
  have hO := isHolonomicDModule_structureModule (X := Point.point k)
  obtain ⟨hqO, hsO⟩ := isSimpleDModule_structureModule (Z := Point.point k)
  obtain ⟨M', hM', ⟨e⟩⟩ := exists_isHolonomicDModule_iso_duality hO
  obtain ⟨hq', hs'⟩ := isSimpleDModule_of_iso_duality hO ⟨hqO, hsO⟩ hM' e
  obtain ⟨m, hm⟩ : ∃ m : M'.val.obj (op ⊤), m ≠ 0 := by
    by_contra h
    push Not at h
    exact Simple.not_isZero (⟨M', hq'⟩ : DModule (Point.point k)) ((IsZero.iff_id_eq_zero _).2
      (ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero _).1 (Point.isZero_of_subsingleton
        (subsingleton_of_forall_eq 0 h)))))
  let φ : (⟨_, hqO⟩ : DModule (Point.point k)) ⟶ ⟨M', hq'⟩ :=
    ObjectProperty.homMk (Point.homOfSection m)
  have hne : φ ≠ 0 := fun h => hm (by
    rw [← Point.sectionOfHom_homOfSection m, show Point.homOfSection m = 0 from congrArg (·.hom) h]
    rfl)
  have : Mono φ := (isQuasicoherentDModule (Point.point k)).ι.mono_of_mono_map
    (Point.mono_homOfSection hm)
  have : IsIso φ := isIso_of_mono_of_nonzero hne
  exact ⟨e ≪≫ (singleFunctor _ 0).mapIso
    ((isQuasicoherentDModule (Point.point k)).ι.mapIso (asIso φ)).symm⟩

end Point

section Transport

variable {X Y : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [Smooth X.hom] [Smooth Y.hom]

omit [IsAlgClosed k] in
/-- Duality fixes `O` where it commutes with the inverse image from a point. -/
theorem nonempty_duality_structureModule_of_eq (hY : Y = Point.point k) (f : X ⟶ Y)
    (c : Nonempty ((duality X).obj
        (op ((derivedInverseImage f).obj ((singleFunctor _ 0).obj (structureModule Y)))) ≅
      (derivedInverseImage f).obj
        ((duality Y).obj (op ((singleFunctor _ 0).obj (structureModule Y)))))) :
    Nonempty ((duality X).obj (op ((singleFunctor _ 0).obj (structureModule X))) ≅
      (singleFunctor _ 0).obj (structureModule X)) := by
  subst hY
  obtain ⟨c⟩ := c
  obtain ⟨d⟩ := nonempty_duality_structureModule_point (k := k)
  let a := Point.derivedInverseImageStructureIso f
  exact ⟨(duality X).mapIso a.op ≪≫ c ≪≫ (derivedInverseImage f).mapIso d ≪≫ a⟩

end Transport

variable [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

/-- **Duality fixes `O` of a smooth variety.** -/
theorem nonempty_duality_structureModule (X : SmoothVariety k) :
    Nonempty ((duality X.obj).obj (op ((singleFunctor _ 0).obj (structureModule X.obj))) ≅
      (singleFunctor _ 0).obj (structureModule X.obj)) := by
  obtain ⟨hc⟩ := HolonomicPreservation.nonempty_pointDual holonomicPreservation
    (fun f d hf => haveI : SmoothOfRelativeDimension d f.hom.left := hf
      nonempty_duality_derivedInverseImage_iso_of_smoothOfRelativeDimension f.hom d) X
  exact nonempty_duality_structureModule_of_eq (Y := (point (k := k)).obj) rfl (toPoint X).hom
    ⟨hc.app (op holUnit)⟩

variable (X : SmoothVariety k)

/-- **Duality fixes each part `O_n`.** -/
theorem nonempty_duality_structureModuleOfDim (n : ℕ) :
    Nonempty ((duality X.obj).obj (op ((singleFunctor _ 0).obj (structureModuleOfDim X.obj n))) ≅
      (singleFunctor _ 0).obj (structureModuleOfDim X.obj n)) := by
  let := fun W : X.obj.left.Opens => HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf X.obj)))
  let V := dimensionLocus X.obj n
  let V' : X.obj.left.Opens :=
    ⟨(V : Set X.obj.left)ᶜ, (isClosed_dimensionLocus' X.obj n).isOpen_compl⟩
  have hd : Disjoint V V' := disjoint_iff.2 (Opens.ext (Set.inter_compl_self _))
  have hc : V ⊔ V' = ⊤ := Opens.ext (Set.union_compl_self _)
  let O := structureModule X.obj
  obtain ⟨r, h₁, h₂⟩ := exists_retraction_sectionsSupportedIn hd hc O
  obtain ⟨r', h₁', h₂'⟩ :=
    exists_retraction_sectionsSupportedIn hd.symm (by rw [sup_comm]; exact hc) O
  have hsum := retraction_add_retraction hc h₁ h₂ h₁' h₂'
  let ι := sectionsSupportedInι O V
  let ι' := sectionsSupportedInι O V'
  obtain ⟨L, hL, ⟨e⟩⟩ := exists_isHolonomicDModule_iso_duality
    (isHolonomicDModule_structureModuleOfDim (X := X.obj) n)
  obtain ⟨c⟩ := nonempty_duality_structureModule X
  let s := singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X.obj)) 0
  let D := fun {A B : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (g : A ⟶ B) =>
    (duality X.obj).map (s.map g).op
  let φ : L ⟶ O := s.preimage (e.inv ≫ D r ≫ c.hom)
  let ψ : O ⟶ L := s.preimage (c.inv ≫ D ι ≫ e.hom)
  have hφψ : φ ≫ ψ = 𝟙 L := s.map_injective (by
    have h : D r ≫ D ι = 𝟙 _ := by
      simp only [D, ← Functor.map_comp, ← op_comp]
      rw [show ι ≫ r = 𝟙 _ from h₁]
      simp
    simp only [φ, ψ, Functor.map_comp, Functor.map_preimage, Category.assoc, Iso.hom_inv_id_assoc,
      reassoc_of% h, Iso.inv_hom_id, CategoryTheory.Functor.map_id])
  -- `1 - ψφ` is supported off `V`
  have hrest : FactorsOutside V (s.map (𝟙 O - ψ ≫ φ)) := by
    refine ⟨(duality X.obj).obj (op (s.obj (sectionsSupportedIn O V'))), c.inv ≫ D ι', D r' ≫ c.hom,
      supportOutside_duality X.obj V (supportOutside_single_of_isZero_stalkAb fun x hx =>
        isZero_stalkAb_sectionsSupportedIn O (notMem_of_mem_of_disjoint hd hx)), ?_⟩
    have h : D ι' ≫ D r' + D ι ≫ D r = 𝟙 _ :=
      map_op_comp_add_map_op_comp (s.op ⋙ duality X.obj) ((add_comm _ _).trans hsum)
    simp only [ψ, φ, Functor.map_sub, Functor.map_comp, Functor.map_preimage, Category.assoc,
      Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id]
    rw [eq_sub_iff_add_eq]
    have h' := congrArg (fun g => c.inv ≫ g ≫ c.hom) h
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc] at h'
    exact h'.trans ((congrArg (c.inv ≫ ·) (Category.id_comp c.hom)).trans c.inv_hom_id)
  refine ⟨e ≪≫ s.mapIso (@asIso _ _ _ _ (ι ≫ ψ) (SheafOfModules.isIso_of_stalkAb _ fun x => ?_)).symm⟩
  let F := SheafOfModules.stalkAb (differentialOperatorSheaf X.obj) x
  by_cases hx : x ∈ V
  · have := isIso_stalkAb_sectionsSupportedInι O hx
    have : IsIso (F.map ψ) := ⟨F.map φ, sub_eq_zero.1 (by
      have := stalkAb_map_eq_zero_of_factorsOutside _ hrest hx
      rw [Functor.map_sub, Functor.map_comp, CategoryTheory.Functor.map_id] at this
      rw [← neg_eq_zero, neg_sub]
      exact this), by rw [← Functor.map_comp, hφψ, CategoryTheory.Functor.map_id]⟩
    rw [Functor.map_comp]
    infer_instance
  · have hL0 : IsZero (F.obj L) := by
      have hx' : x ∈ V' := hx
      have h : supportOutside V' _ (s.obj L) := (supportOutside V' _).prop_of_iso e
        (supportOutside_duality X.obj V' (supportOutside_single_of_isZero_stalkAb fun y hy =>
          isZero_stalkAb_sectionsSupportedIn O hy))
      refine (IsZero.iff_id_eq_zero _).2 ((F.map_id L).symm.trans ?_)
      exact stalkAb_map_eq_zero_of_factorsOutside (𝟙 L)
        ⟨s.obj L, 𝟙 _, 𝟙 _, h, (Category.id_comp _).trans (s.map_id L).symm⟩ hx'
    exact ⟨0, (isZero_stalkAb_sectionsSupportedIn O hx).eq_of_src _ _, hL0.eq_of_src _ _⟩

end LanglandsSatake

end
