import Canon.Lemmas.GeometricCanonicalBasis.Duality.DirectSum
import Canon.Lemmas.GeometricCanonicalBasis.Duality.SelfExtension

/-!
# The action of a natural extension on shifted complexes

The action of a natural extension on the derived category, a natural morphism `K ⟶ K⟦1⟧`,
anticommutes with shifts. So the direct sum decompositions that are described by the action pass to
the shifts of a complex.

## Main results

* `triangleOfSESδ_shift`: the connecting morphism of a shifted exact sequence of complexes.
* `SelfExtension.action_app_shift`, `SelfExtension.actionPlus_app_shift`: the action on shifted
  complexes.
* `SelfExtension.isDirectSum_shift`: the direct sum decompositions of shifted complexes.
-/

open CategoryTheory Limits Pretriangulated DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {C D : Type*} [Category* C] [Category* D]

/-- Direct sums do not change under isomorphisms of the summands. -/
theorem isDirectSum_comp [Preadditive C] [HasBinaryBiproducts C] {X Y X' Y' Z : C} (a : X' ⟶ X)
    [IsIso a] (b : Y' ⟶ Y) [IsIso b] {u : X ⟶ Z} {v : Y ⟶ Z} (h : IsDirectSum u v) :
    IsDirectSum (a ≫ u) (b ≫ v) := by
  have e : biprod.desc (a ≫ u) (b ≫ v) =
      (biprod.mapIso (asIso a) (asIso b)).hom ≫ biprod.desc u v := by
    apply biprod.hom_ext' <;> simp
  rw [IsDirectSum, e]
  infer_instance

variable [HasShift C ℤ] [HasShift D ℤ] (n : ℤ)

/-- The shifts of a morphism `X ⟶ Y⟦1⟧` are compatible with functors that commute with shifts. -/
theorem shiftedHom_map_shift_comp (F : C ⥤ D) [F.CommShift ℤ] {X Y : C}
    (f : ShiftedHom X Y (1 : ℤ)) : ShiftedHom.map (f⟦n⟧' ≫
      (shiftFunctorComm C (1 : ℤ) n).hom.app Y : ShiftedHom (X⟦n⟧) (Y⟦n⟧) (1 : ℤ)) F ≫
        ((F.commShiftIso n).hom.app Y)⟦(1 : ℤ)⟧' = (F.commShiftIso n).hom.app X ≫
          (f.map F)⟦n⟧' ≫ (shiftFunctorComm D (1 : ℤ) n).hom.app (F.obj Y) := by
  rw [ShiftedHom.map, ShiftedHom.map, F.map_comp, F.map_shiftFunctorComm_hom_app]
  simp [(shiftFunctor D n).map_comp]

/-- Let `α : K ⟶ K⟦1⟧` be a natural transformation that anticommutes with shifts. If the unit of an
adjunction at `N` and its composition with `α` are complements, then so they are at the shifts of
`N`. -/
theorem isDirectSum_unit_shift [Preadditive C] [Preadditive D] [HasBinaryBiproducts C]
    [(shiftFunctor C n).Additive] (α : 𝟭 D ⟶ shiftFunctor D (1 : ℤ)) {L : C ⥤ D} {R : D ⥤ C}
    [L.CommShift ℤ] [R.CommShift ℤ] [R.Additive] (adj : L ⊣ R) [adj.CommShift ℤ] (N : C)
    (hα : α.app ((L.obj N)⟦n⟧) = n.negOnePow • ((α.app (L.obj N))⟦n⟧' ≫
      (shiftFunctorComm D (1 : ℤ) n).hom.app (L.obj N)))
    (h : IsDirectSum ((adj.unit.app N)⟦(1 : ℤ)⟧' )
      (adj.unit.app N ≫ ShiftedHom.map (α.app (L.obj N) : ShiftedHom _ _ (1 : ℤ)) R)) :
    IsDirectSum ((adj.unit.app (N⟦n⟧))⟦(1 : ℤ)⟧' ) (adj.unit.app (N⟦n⟧) ≫
      ShiftedHom.map (α.app (L.obj (N⟦n⟧)) : ShiftedHom _ _ (1 : ℤ)) R) := by
  let β (K : D) : ShiftedHom (R.obj K) (R.obj K) (1 : ℤ) :=
    ShiftedHom.map (α.app K : ShiftedHom K K (1 : ℤ)) R
  let c := shiftFunctorComm C (1 : ℤ) n
  let i : L.obj (N⟦n⟧) ⟶ (L.obj N)⟦n⟧ := (L.commShiftIso n).hom.app N
  let j : R.obj ((L.obj N)⟦n⟧) ⟶ (R.obj (L.obj N))⟦n⟧ := (R.commShiftIso n).hom.app (L.obj N)
  have h₁ : adj.unit.app (N⟦n⟧) ≫ R.map i ≫ j = (adj.unit.app N)⟦n⟧' :=
    (congrArg (_ ≫ ·) (Functor.commShiftIso_comp_hom_app _ _ _ _).symm).trans
      (adj.unit_app_commShiftIso_hom_app ℤ n N)
  have h₂ : R.map i ≫ β ((L.obj N)⟦n⟧) = β (L.obj (N⟦n⟧)) ≫ (R.map i)⟦(1 : ℤ)⟧' :=
    (Functor.whiskerRight α R ≫ (R.commShiftIso (1 : ℤ)).hom).naturality _
  have h₃ : β ((L.obj N)⟦n⟧) ≫ j⟦(1 : ℤ)⟧' =
      n.negOnePow • (j ≫ (β (L.obj N))⟦n⟧' ≫ c.hom.app _) := by
    refine Eq.trans ?_ (congrArg _ (shiftedHom_map_shift_comp n R (α.app (L.obj N))))
    simp only [β, j, hα, ShiftedHom.map, Functor.map_units_smul, Linear.units_smul_comp]
  have h₄ : ((adj.unit.app N)⟦n⟧' )⟦(1 : ℤ)⟧' =
      c.inv.app N ≫ ((adj.unit.app N)⟦(1 : ℤ)⟧' )⟦n⟧' ≫ c.hom.app _ :=
    ((Iso.inv_comp_eq (c.app N)).2 (c.hom.naturality (adj.unit.app N))).symm
  have h₅ : (adj.unit.app (N⟦n⟧) ≫ β (L.obj (N⟦n⟧))) ≫ (R.map i ≫ j)⟦(1 : ℤ)⟧' =
      (n.negOnePow • Iso.refl (N⟦n⟧)).hom ≫ (adj.unit.app N ≫ β (L.obj N))⟦n⟧' ≫ c.hom.app _ := by
    rw [Functor.map_comp, Category.assoc, ← reassoc_of% h₂, h₃, Functor.map_comp, ← h₁]
    simp
  have h₆ := isDirectSum_map ((adj.unit.app N)⟦(1 : ℤ)⟧' ) (adj.unit.app N ≫ β (L.obj N))
    (shiftFunctor C n)
  rw [← isDirectSum_iff_comp _ _ ((R.map i ≫ j)⟦(1 : ℤ)⟧' ), ← Functor.map_comp, h₁, h₄, h₅]
  exact isDirectSum_comp _ _ ((isDirectSum_iff_comp _ _ _).2 h₆)

end

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

section

open CochainComplex (mappingCone)
open CochainComplex.mappingCone

variable (S : ShortComplex (CochainComplex A ℤ)) (n : ℤ) (h : S.f⟦n⟧' ≫ S.g⟦n⟧' = 0)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The quasi-isomorphism from the mapping cone to the quotient is compatible with shifts. -/
theorem shiftIso_comp_descShortComplex : (shiftIso S.f n).hom ≫
    descShortComplex (.mk (S.f⟦n⟧' ) (S.g⟦n⟧' ) h) = (descShortComplex S)⟦n⟧' := by
  rw [← Iso.eq_inv_comp]
  ext p
  have h₁ := inl_v_descShortComplex_f (.mk (S.f⟦n⟧' ) (S.g⟦n⟧' ) h) (p + 1) p (by lia)
  have h₂ := inr_f_descShortComplex_f (.mk (S.f⟦n⟧' ) (S.g⟦n⟧' ) h) p
  refine (ext_from_iff _ (p + 1) _ rfl _ _).2 ⟨h₁.trans ?_, h₂.trans ?_⟩ <;>
    simp [shiftIso, CochainComplex.HomComplex.Cochain.shift_v']

variable [HasDerivedCategory A] {S} (hS : S.ShortExact)
  (hS' : (ShortComplex.mk (S.f⟦n⟧' ) (S.g⟦n⟧' ) h).ShortExact)

/-- The connecting morphism of a shifted short exact sequence of complexes. -/
theorem triangleOfSESδ_shift :
    triangleOfSESδ hS' ≫ ((Q.commShiftIso n).hom.app S.X₁)⟦(1 : ℤ)⟧' = n.negOnePow •
      ((Q.commShiftIso n).hom.app S.X₃ ≫ (triangleOfSESδ hS)⟦n⟧' ≫
        (shiftFunctorComm _ (1 : ℤ) n).hom.app _) := by
  have := quasiIso_descShortComplex hS
  let m : mappingCone S.f ⟶ S.X₁⟦(1 : ℤ)⟧ := (triangle S.f).mor₃
  let m' : mappingCone (S.f⟦n⟧' ) ⟶ S.X₁⟦n⟧⟦(1 : ℤ)⟧ := (triangle (S.f⟦n⟧' )).mor₃
  have h₁ : (shiftIso S.f n).hom ≫ m' =
      n.negOnePow • m⟦n⟧' ≫ (shiftFunctorComm _ (1 : ℤ) n).hom.app S.X₁ :=
    (shiftTriangleIso S.f n).hom.comm₃.symm.trans (comp_map_id _)
  have h₂ : Q.map m' ≫ (Q.commShiftIso 1).hom.app _ = Q.map (descShortComplex (.mk _ _ h)) ≫
    triangleOfSESδ hS' := (descShortComplex_triangleOfSESδ hS').symm
  have h₃ : Q.map m ≫ (Q.commShiftIso 1).hom.app _ = Q.map (descShortComplex S) ≫
    triangleOfSESδ hS := (descShortComplex_triangleOfSESδ hS).symm
  rw [← cancel_epi (Q.map ((descShortComplex S)⟦n⟧' )), Linear.comp_units_smul,
    Q.commShiftIso_hom_naturality_assoc, ← Functor.map_comp_assoc, ← h₃,
    ← shiftIso_comp_descShortComplex S n h, Q.map_comp, Category.assoc, ← reassoc_of% h₂,
    ← Q.map_comp_assoc, h₁, Functor.map_comp, Category.assoc,
    ← Q.commShiftIso_hom_naturality_assoc, Functor.map_units_smul, Q.map_comp,
    Linear.units_smul_comp, Category.assoc, Q.map_shiftFunctorComm_hom_app]
  simp

end

namespace SelfExtension

section

variable [HasDerivedCategory A] (E : SelfExtension A)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The extension of a shifted complex is the shift of the extension. -/
noncomputable def shortComplexShift (K : CochainComplex A ℤ) (n : ℤ) :
    E.shortComplex (K⟦n⟧) ⟶ (E.shortComplex K).map (shiftFunctor _ n) where
  τ₁ := 𝟙 _
  τ₂ := ((E.functor.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app K
  τ₃ := 𝟙 _
  comm₁₂ := by
    ext p
    simp
  comm₂₃ := by
    ext p
    simp

/-- The action of a natural extension on the derived category anticommutes with shifts. -/
theorem action_app_shift (K : DerivedCategory A) (n : ℤ) :
    E.action.app (K⟦n⟧) = n.negOnePow • ((E.action.app K)⟦n⟧' ≫
      (shiftFunctorComm (DerivedCategory A) (1 : ℤ) n).hom.app K) := by
  suffices h : ∀ K : CochainComplex A ℤ, E.action.app ((Q.obj K)⟦n⟧) = n.negOnePow •
      ((E.action.app (Q.obj K))⟦n⟧' ≫ (shiftFunctorComm _ (1 : ℤ) n).hom.app _) by
    let e := Q.objObjPreimageIso K
    have h₁ := E.action.naturality (e.hom⟦n⟧' )
    have h₂ := congrArg (shiftFunctor _ n).map (E.action.naturality e.hom)
    have h₃ := (shiftFunctorComm (DerivedCategory A) (1 : ℤ) n).hom.naturality e.hom
    rw [← cancel_epi (e.hom⟦n⟧' )]
    refine h₁.trans ?_
    rw [h, Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc]
    rw [Functor.map_comp, Functor.map_comp] at h₂
    exact congrArg _ ((congrArg _ h₃.symm).trans ((reassoc_of% h₂) _).symm)
  intro K
  have hK := E.shortExact_shortComplex K
  have h₁ := triangleOfSESδ_naturality (E.shortExact_shortComplex (K⟦n⟧))
    (hK.map_of_exact (shiftFunctor _ n)) (E.shortComplexShift K n)
  have h₂ : E.action.app (Q.obj (K⟦n⟧)) = triangleOfSESδ (hK.map_of_exact (shiftFunctor _ n)) := by
    refine (E.action_app_Q_obj _).trans ((comp_map_id _).symm.trans ?_)
    refine (congrArg (fun f ↦ _ ≫ f⟦(1 : ℤ)⟧' ) (Q.map_id _).symm).trans (h₁.trans ?_)
    exact (congrArg (· ≫ _) (Q.map_id _)).trans (Category.id_comp _)
  rw [← cancel_epi ((Q.commShiftIso n).hom.app K), Linear.comp_units_smul, E.action_app_Q_obj K]
  exact (E.action.naturality ((Q.commShiftIso n).hom.app K)).trans
    ((congrArg (· ≫ _) h₂).trans (triangleOfSESδ_shift n _ hK _))

/-- The action of a natural extension on the bounded below derived category anticommutes with
shifts. -/
theorem actionPlus_app_shift (K : Plus A) (n : ℤ) :
    E.actionPlus.app (K⟦n⟧) = n.negOnePow • ((E.actionPlus.app K)⟦n⟧' ≫
      (shiftFunctorComm (Plus A) (1 : ℤ) n).hom.app K) := by
  refine shiftedHom_map_injective Plus.ι ((E.actionPlus_app_map_ι (K⟦n⟧)).trans ?_)
  have h₁ := E.action.naturality ((Plus.ι.commShiftIso n).hom.app K)
  have h₂ := E.action_app_shift (Plus.ι.obj K) n
  rw [← E.actionPlus_app_map_ι K] at h₂
  rw [← cancel_mono (((Plus.ι.commShiftIso n).hom.app K)⟦(1 : ℤ)⟧' )]
  refine h₁.symm.trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  rw [ShiftedHom.map, ShiftedHom.map, Functor.map_units_smul, Linear.comp_units_smul,
    Linear.units_smul_comp, Linear.units_smul_comp]
  exact congrArg _ (shiftedHom_map_shift_comp n Plus.ι (E.actionPlus.app K)).symm

end

/-- If the unit at `N` and its composition with the action are complements, then so they are at the
shifts of `N`. -/
theorem isDirectSum_shift [HasDerivedCategory A] [HasDerivedCategory B] (E : SelfExtension B)
    {L : Plus A ⥤ Plus B} {R : Plus B ⥤ Plus A} [L.CommShift ℤ] [R.CommShift ℤ] (adj : L ⊣ R)
    [adj.CommShift ℤ] (N : Plus A) (n : ℤ) (h : IsDirectSum ((adj.unit.app N)⟦(1 : ℤ)⟧' )
      (adj.unit.app N ≫ ShiftedHom.map (E.actionPlus.app (L.obj N) : ShiftedHom _ _ (1 : ℤ)) R)) :
    IsDirectSum ((adj.unit.app (N⟦n⟧))⟦(1 : ℤ)⟧' ) (adj.unit.app (N⟦n⟧) ≫
      ShiftedHom.map (E.actionPlus.app (L.obj (N⟦n⟧)) : ShiftedHom _ _ (1 : ℤ)) R) := by
  have := adj.rightAdjoint_preservesLimits
  have : R.Additive := R.additive_of_preserves_binary_products
  exact isDirectSum_unit_shift n E.actionPlus adj N (E.actionPlus_app_shift _ n) h

end SelfExtension

end ComparisonTheorems.GeometricCanonicalBasis
