import Canon.Lemmas.Algebra.Homology.DoubleConeResolution

/-!
# The cohomology of the cone of a map of two-term complexes

Let `φ : S ⟶ T` be a map of short complexes `E → A → B`, `E' → A' → B'` and `F` an additive functor
to modules.  The cone of the image of the map of two-term complexes is the complex
`F A → F B × F A' → F B'`, in degrees `-1`, `0`, `1`.  So its cohomology is the common kernel in
degree `-1`, the kernel of the second map modulo the image of the first in degree `0`, and
vanishes outside these three degrees.

## Main results

* `LanglandsSpectral.nonempty_cone_homology_negOne_equiv`
* `LanglandsSpectral.nonempty_cone_homology_zero_equiv`
* `LanglandsSpectral.isZero_cone_homology`
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex CochainComplex

namespace LanglandsSpectral

variable {C : Type*} [Category* C] [Abelian C] {R : Type*} [Ring R] (F : C ⥤ ModuleCat R)
  [F.Additive] {S T : ShortComplex C} (φ : S ⟶ T)

/-- The cone of the image of the map of two-term complexes. -/
abbrev twoTermCone : CochainComplex (ModuleCat R) ℤ :=
  mappingCone ((F.mapHomologicalComplex _).map (ShortComplex.twoTermMap φ))

/-- The first map of the cone, into the pairs. -/
abbrev coneFirst : F.obj S.X₂ →ₗ[R] F.obj S.X₃ × F.obj T.X₂ :=
  (-(F.map S.g).hom).prod (F.map φ.τ₂).hom

/-- The second map of the cone, out of the pairs. -/
abbrev coneSecond : F.obj S.X₃ × F.obj T.X₂ →ₗ[R] F.obj T.X₃ :=
  (F.map φ.τ₃).hom.coprod (F.map T.g).hom

omit [F.Additive] in
/-- The two maps compose to zero. -/
theorem coneSecond_comp_coneFirst : coneSecond F φ ∘ₗ coneFirst F φ = 0 := by
  have h : F.map φ.τ₂ ≫ F.map T.g = F.map S.g ≫ F.map φ.τ₃ := by
    rw [← F.map_comp, ← F.map_comp, φ.comm₂₃]
  refine LinearMap.ext fun a => ?_
  have ha := ConcreteCategory.congr_hom h a
  simp only [ModuleCat.comp_apply] at ha
  simp [ha]

/-- The identification of the degree zero term of the cone with the pairs. -/
theorem exists_pairs_iso :
    ∃ x : ModuleCat.of R (F.obj S.X₃ × F.obj T.X₂) ≅ (twoTermCone F φ).X 0,
      ∃ y : F.obj S.X₂ ≅ (twoTermCone F φ).X (-1), ∃ z : F.obj T.X₃ ≅ (twoTermCone F φ).X 1,
        y.hom ≫ (twoTermCone F φ).d (-1) 0 = ModuleCat.ofHom (coneFirst F φ) ≫ x.hom ∧
          x.hom ≫ (twoTermCone F φ).d 0 1 = ModuleCat.ofHom (coneSecond F φ) ≫ z.hom := by
  let ψ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (ShortComplex.twoTermMap φ)
  have hS : ∀ i, i ≠ 0 → i ≠ 1 → IsZero ((F.mapTwoTerm S).X i) := fun i h₀ h₁ =>
    F.map_isZero (isZero_double_X _ _ _ h₀ h₁)
  have hT : ∀ i, i ≠ 0 → i ≠ 1 → IsZero ((F.mapTwoTerm T).X i) := fun i h₀ h₁ =>
    F.map_isZero (isZero_double_X _ _ _ h₀ h₁)
  have f₀ : ψ.f 0 = (F.mapTwoTermXIso₀ S).hom ≫ F.map φ.τ₂ ≫ (F.mapTwoTermXIso₀ T).inv := by
    change F.map ((ShortComplex.twoTermMap φ).f 0) = _
    rw [ShortComplex.twoTermMap, mkHomFromDouble_f₀, F.map_comp, F.map_comp]
    rfl
  have f₁ : ψ.f 1 = (F.mapTwoTermXIso₁ S).hom ≫ F.map φ.τ₃ ≫ (F.mapTwoTermXIso₁ T).inv := by
    change F.map ((ShortComplex.twoTermMap φ).f 1) = _
    rw [ShortComplex.twoTermMap, mkHomFromDouble_f₁, F.map_comp, F.map_comp]
    rfl
  have dS := F.mapTwoTerm_d S
  have dT := F.mapTwoTerm_d T
  revert f₀ f₁ dS dT
  generalize F.mapTwoTermXIso₀ S = iS₀
  generalize F.mapTwoTermXIso₁ S = iS₁
  generalize F.mapTwoTermXIso₀ T = iT₀
  generalize F.mapTwoTermXIso₁ T = iT₁
  intro f₀ f₁ dS dT
  let y : F.obj S.X₂ ≅ (twoTermCone F φ).X (-1) :=
    { hom := iS₀.inv ≫ (mappingCone.inl ψ).v 0 (-1) (by simp)
      inv := (mappingCone.fst ψ).1.v (-1) 0 (by simp) ≫ iS₀.hom
      hom_inv_id := by
        rw [Category.assoc, mappingCone.inl_v_fst_v_assoc, Iso.inv_hom_id]
      inv_hom_id := by
        rw [mappingCone.ext_from_iff _ 0 (-1) (by simp)]
        exact ⟨by simp [ψ], IsZero.eq_of_src (hT _ (by omega) (by omega)) _ _⟩ }
  let z : F.obj T.X₃ ≅ (twoTermCone F φ).X 1 :=
    { hom := iT₁.inv ≫ (mappingCone.inr ψ).f 1
      inv := (mappingCone.snd ψ).v 1 1 (add_zero _) ≫ iT₁.hom
      hom_inv_id := by
        rw [Category.assoc, mappingCone.inr_f_snd_v_assoc, Iso.inv_hom_id]
      inv_hom_id := by
        rw [mappingCone.ext_from_iff _ 2 1 (by simp)]
        exact ⟨IsZero.eq_of_src (hS _ (by omega) (by omega)) _ _, by simp [ψ]⟩ }
  let a : F.obj S.X₃ ⟶ (twoTermCone F φ).X 0 :=
    iS₁.inv ≫ (mappingCone.inl ψ).v 1 0 (by simp)
  let b : F.obj T.X₂ ⟶ (twoTermCone F φ).X 0 :=
    iT₀.inv ≫ (mappingCone.inr ψ).f 0
  let p : (twoTermCone F φ).X 0 ⟶ F.obj S.X₃ :=
    (mappingCone.fst ψ).1.v 0 1 (by simp) ≫ iS₁.hom
  let q : (twoTermCone F φ).X 0 ⟶ F.obj T.X₂ :=
    (mappingCone.snd ψ).v 0 0 (add_zero _) ≫ iT₀.hom
  have hap : a ≫ p = 𝟙 _ := by simp [a, p]
  have haq : a ≫ q = 0 := by simp [a, q]
  have hbp : b ≫ p = 0 := by simp [b, p]
  have hbq : b ≫ q = 𝟙 _ := by simp [b, q]
  have hpq : p ≫ a + q ≫ b = 𝟙 _ := by
    simp only [p, q, a, b, Category.assoc, Iso.hom_inv_id_assoc]
    exact (mappingCone.id_X ψ 0 1 (by simp))
  let x : ModuleCat.of R (F.obj S.X₃ × F.obj T.X₂) ≅ (twoTermCone F φ).X 0 :=
    { hom := ModuleCat.ofHom (a.hom.coprod b.hom)
      inv := ModuleCat.ofHom (p.hom.prod q.hom)
      hom_inv_id := by
        refine ModuleCat.hom_ext (LinearMap.prod_ext ?_ ?_) <;>
          refine LinearMap.ext fun v => Prod.ext ?_ ?_
        · change p.hom (a.hom v + b.hom 0) = v
          rw [map_zero, add_zero]
          exact ConcreteCategory.congr_hom hap v
        · change q.hom (a.hom v + b.hom 0) = 0
          rw [map_zero, add_zero]
          exact ConcreteCategory.congr_hom haq v
        · change p.hom (a.hom 0 + b.hom v) = 0
          rw [map_zero, zero_add]
          exact ConcreteCategory.congr_hom hbp v
        · change q.hom (a.hom 0 + b.hom v) = v
          rw [map_zero, zero_add]
          exact ConcreteCategory.congr_hom hbq v
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun v => by
        change a.hom (p.hom v) + b.hom (q.hom v) = v
        exact ConcreteCategory.congr_hom hpq v) }
  have ha : a ≫ (twoTermCone F φ).d 0 1 = F.map φ.τ₃ ≫ z.hom := by
    simp only [a, z, Category.assoc]
    rw [mappingCone.inl_v_d ψ 1 0 2 (by simp) (by simp), F.mapTwoTerm_d_one, zero_comp, sub_zero,
      f₁]
    simp
  have hb : b ≫ (twoTermCone F φ).d 0 1 = F.map T.g ≫ z.hom := by
    simp only [b, z, Category.assoc]
    rw [mappingCone.inr_f_d, dT]
    simp
  have hy : y.hom ≫ (twoTermCone F φ).d (-1) 0 = -(F.map S.g ≫ a) + F.map φ.τ₂ ≫ b := by
    simp only [y, a, b, Category.assoc]
    rw [mappingCone.inl_v_d ψ 0 (-1) 1 (by simp) (by simp), dS, f₀]
    simp only [Category.assoc, Preadditive.comp_sub, Iso.inv_hom_id_assoc]
    exact sub_eq_neg_add _ _
  refine ⟨x, y, z, hy.trans (ModuleCat.hom_ext (LinearMap.ext fun v => ?_)), ?_⟩
  · change -(a.hom ((F.map S.g).hom v)) + b.hom ((F.map φ.τ₂).hom v) =
      a.hom (-(F.map S.g).hom v) + b.hom ((F.map φ.τ₂).hom v)
    rw [map_neg]
  · refine ModuleCat.hom_ext (LinearMap.prod_ext (LinearMap.ext fun v => ?_)
      (LinearMap.ext fun v => ?_))
    · change ((twoTermCone F φ).d 0 1).hom (a.hom v + b.hom 0) =
        z.hom.hom ((F.map φ.τ₃).hom v + (F.map T.g).hom 0)
      rw [map_zero, map_zero, add_zero, add_zero]
      exact ConcreteCategory.congr_hom ha v
    · change ((twoTermCone F φ).d 0 1).hom (a.hom 0 + b.hom v) =
        z.hom.hom ((F.map φ.τ₃).hom 0 + (F.map T.g).hom v)
      rw [map_zero, map_zero, zero_add, zero_add]
      exact ConcreteCategory.congr_hom hb v

/-- **The first cohomology of the cone**: the common kernel. -/
theorem nonempty_cone_homology_negOne_equiv :
    Nonempty (((twoTermCone F φ).homology (-1) : Type _) ≃ₗ[R]
      LinearMap.ker (coneFirst F φ)) := by
  obtain ⟨x, y, -, h₁, -⟩ := exists_pairs_iso F φ
  let M := twoTermCone F φ
  have hzero : IsZero (M.X (-2)) := (mappingCone.isZero_X_iff _ _).2
    ⟨F.map_isZero (isZero_double_X _ _ _ (by omega) (by omega)),
      F.map_isZero (isZero_double_X _ _ _ (by omega) (by omega))⟩
  let e := (M.homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)) ≪≫
    (M.sc' (-2) (-1) 0).moduleCatHomologyIso
  have hr : LinearMap.range (M.sc' (-2) (-1) 0).moduleCatToCycles = ⊥ :=
    LinearMap.range_eq_bot.2 (LinearMap.ext fun v => by
      rw [show v = 0 from (ModuleCat.subsingleton_of_isZero hzero).elim _ _, map_zero, map_zero])
  refine ⟨e.toLinearEquiv.trans ((Submodule.quotEquivOfEqBot _ hr).trans
    (LinearEquiv.ofSubmodules y.symm.toLinearEquiv _ _ ?_))⟩
  refine le_antisymm ?_ fun v hv => ⟨y.hom v, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine (ModuleCat.mono_iff_injective x.hom).1 inferInstance ?_
    rw [map_zero]
    refine Eq.trans (ConcreteCategory.congr_hom h₁ (y.inv v)).symm ?_
    exact (congrArg (M.d (-1) 0) (y.inv_hom_id_apply v)).trans hv
  · exact ((ConcreteCategory.congr_hom h₁ v).trans
      ((congrArg x.hom (show coneFirst F φ v = 0 from hv)).trans (map_zero _)))
  · exact y.hom_inv_id_apply v

/-- **The middle cohomology of the cone**: the kernel of the second map modulo the first. -/
theorem nonempty_cone_homology_zero_equiv :
    Nonempty (((twoTermCone F φ).homology 0 : Type _) ≃ₗ[R]
      LinearMap.ker (coneSecond F φ) ⧸
        (LinearMap.range (coneFirst F φ)).comap (LinearMap.ker (coneSecond F φ)).subtype) := by
  obtain ⟨x, y, z, h₁, h₂⟩ := exists_pairs_iso F φ
  let M := twoTermCone F φ
  let Z : ShortComplex (ModuleCat R) := ShortComplex.mk (ModuleCat.ofHom (coneFirst F φ))
    (ModuleCat.ofHom (coneSecond F φ)) (ModuleCat.hom_ext (coneSecond_comp_coneFirst F φ))
  let i : Z ≅ M.sc' (-1) 0 1 := ShortComplex.isoMk y x z h₁ h₂
  let e := (M.homologyIsoSc' (-1) 0 1 (by simp) (by simp)) ≪≫
    ShortComplex.homologyMapIso i.symm ≪≫ Z.moduleCatHomologyIso
  refine ⟨e.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ ?_)⟩
  ext v
  exact ⟨fun ⟨a, ha⟩ => ⟨a, congrArg Subtype.val ha⟩, fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

/-- **The cone has cohomology in three degrees only.** -/
theorem isZero_cone_homology {n : ℤ} (hn : n < -1 ∨ 1 < n) :
    IsZero ((twoTermCone F φ).homology n) :=
  ExactAt.isZero_homology <| ExactAt.of_isZero ((mappingCone.isZero_X_iff _ _).2
    ⟨F.map_isZero (isZero_double_X _ _ _ (by omega) (by omega)),
      F.map_isZero (isZero_double_X _ _ _ (by omega) (by omega))⟩)

end LanglandsSpectral
