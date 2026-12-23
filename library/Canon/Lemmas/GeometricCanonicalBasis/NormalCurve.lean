import Canon.Lemmas.GeometricCanonicalBasis.AdicAbelian
import Canon.Lemmas.GeometricCanonicalBasis.Dimension.Points
import Canon.Lemmas.GeometricCanonicalBasis.Generation.GenericFibre
import Canon.Lemmas.GeometricCanonicalBasis.Line.SingleTarget
import Canon.Lemmas.GeometricCanonicalBasis.PerversePoint
import Canon.Lemmas.GeometricCanonicalBasis.Support

/-!
# The constant sheaf on a normal curve

On an irreducible curve the constant sheaf, placed in degree `-1`, is perverse. On a normal scheme
the constant sheaf is the direct image of the constant sheaf of the generic point, so on a normal
curve the perverse sheaf is simple.

## Main results

* `isPerverse_constant_curve`, `isSimplePerverse_constant_curve`.
* `isGE_of_isPerverse`: the degrees of perverse sheaves.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated DerivedCategory
  TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- A morphism of sheaves is an isomorphism if it is bijective on the sections over affine
schemes. -/
theorem isIso_of_forall_isAffine {F G : AdicSheaf ℓ X} (φ : F ⟶ G)
    (h : ∀ V : X.ProEt, IsAffine V.left → Function.Bijective (φ.val.app (op V))) : IsIso φ := by
  have hcov {V : X.ProEt} (S : Sieve V)
      (hS : ∀ W : V.left.affineOpens, S (proEtOpenι V W.1)) : S ∈ Scheme.ProEt.topology X V := by
    refine mem_topology_of_opens (fun W : V.left.affineOpens ↦ W.1) (fun v ↦ ?_) S hS
    obtain ⟨W, hW, h, -⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) trivial
    exact ⟨⟨W, hW⟩, h⟩
  have h₁ : Sheaf.IsLocallyInjective ((SheafOfModules.toSheaf _).map φ) := by
    refine ⟨fun {V} x y hxy ↦ hcov _ fun W ↦ (h (proEtOpen V.unop W.1) W.2).1 ?_⟩
    exact (PresheafOfModules.naturality_apply φ.val (proEtOpenι V.unop W.1).op x).trans
      ((congrArg (G.val.map (proEtOpenι V.unop W.1).op) hxy).trans
        (PresheafOfModules.naturality_apply φ.val (proEtOpenι V.unop W.1).op y).symm)
  have h₂ : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf _).map φ) :=
    ⟨fun {V} s ↦ hcov _ fun W ↦ (h (proEtOpen V W.1) W.2).2 _⟩
  have : IsIso ((SheafOfModules.toSheaf _).map φ) :=
    (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨h₁, h₂⟩
  exact isIso_of_reflects_iso φ (SheafOfModules.toSheaf _)

set_option backward.isDefEq.respectTransparency false in
/-- On a normal affine scheme the constant sheaf is the direct image of the constant sheaf of the
generic point. -/
theorem isIso_unit_app_unit (A K : Type u) [CommRing A] [Field K] [Algebra A K]
    [IsIntegrallyClosedIn A K] : IsIso ((AdicSheaf.pullbackPushforwardAdjunction ℓ
      (Spec.map (CommRingCat.ofHom (algebraMap A K)))).unit.app (SheafOfModules.unit _)) := by
  let η := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have h₁ : IsIso (SheafOfModules.unitToPushforwardObjUnit (coefficientMap ℓ η)) :=
    isIso_of_forall_isAffine _ fun V hV ↦
      bijective_adicFunctionsComp_of_isPullback ℓ (IsPullback.of_hasPullback V.hom η)
  have h₂ := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    (F := proEtBaseChange η) (coefficientMap ℓ η)
  rw [Adjunction.homEquiv_unit] at h₂
  exact IsIso.of_isIso_fac_right h₂

section Constant

/-- On a scheme of dimension `d`, the support condition for the shifted constant sheaf is an
inequality for `d`. -/
theorem supportLE_constant_iff {d : ℕ} (hd : topologicalKrullDim X = d) {m n : ℤ} :
    AdicComplex.SupportLE ((AdicComplex.constant ℓ X)⟦n⟧) m ↔ d ≤ m + n := by
  have h : topologicalKrullDim
      (AdicSheaf.support (SheafOfModules.unit (coefficientSheaf ℓ X))) = d := by
    rw [support_unit, ← hd]
    exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph
  rw [supportLE_shift_iff, AdicComplex.constant, supportLE_single_iff, h, sub_zero]
  exact ⟨fun h ↦ h d le_rfl, fun h d' hd' ↦ (Int.ofNat_le.2 (by exact_mod_cast hd')).trans h⟩

/-- The shifts of the constant sheaf are constructible complexes. -/
theorem isConstructible_constant_shift (n : ℤ) :
    AdicComplex.IsConstructible ((AdicComplex.constant ℓ X)⟦n⟧) :=
  isConstructible_shift (isConstructible_single
    (isConstructible_of_iso unitIsoFree.symm (isConstructible_free _)) 0) n

/-- On an irreducible scheme of dimension `d ≤ 1`, the constant sheaf placed in degree `-d` is
perverse. -/
theorem isPerverse_constant_curve [IrreducibleSpace X] {d : ℕ} (hd : topologicalKrullDim X = d)
    (hd' : d ≤ 1) : AdicComplex.IsPerverse ((AdicComplex.constant ℓ X)⟦(d : ℤ)⟧) where
  isConstructible := isConstructible_constant_shift _
  supportLE := (supportLE_constant_iff hd).2 (by lia)
  eq_zero L f hL hL' := by
    have := isLE_of_supportLE hL'
    have : L.IsLE (-d) := Plus.TStructure.t.isLE_of_le L (-1) (-d) (by lia)
    have : Plus.IsGE ((AdicComplex.constant ℓ X)⟦(d : ℤ)⟧) (-d) :=
      Plus.TStructure.t.isGE_shift ((Plus.singleFunctor _ 0).obj _) 0 d (-d) (by lia)
    refine plus_eq_zero_of_homologyMap_eq_zero (-d) f ?_
    rw [← cancel_mono (homologyConstantIso (d : ℤ)).hom, zero_comp]
    refine eq_zero_of_support_ne_univ (fun h ↦ ?_) _
    have h' := hL' (-d) d (by
      rw [h, ← hd]
      exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph).ge)
    lia

end Constant

section Degrees

variable {K : AdicComplex ℓ X} {n : ℤ} {d : ℕ} (hd : topologicalKrullDim X ≤ d)
include hd

/-- On a scheme of dimension at most `d`, a complex in degrees at most `n - d` satisfies the support
condition shifted by `n`. -/
theorem supportLE_of_isLE (h : K.IsLE (n - d)) : K.SupportLE n := fun i d' hd' ↦ by
  by_contra hi
  have : d' ≤ d := by exact_mod_cast (hd'.trans (topologicalKrullDim_subspace_le _ _)).trans hd
  have h₀ := support_eq_empty_iff.2 ((plus_isLE_iff K _).1 h i (by lia))
  have := Set.isEmpty_coe_sort.2 h₀
  rw [topologicalKrullDim_of_isEmpty] at hd'
  simp at hd'

/-- On a scheme of dimension at most `d`, a perverse sheaf lies in degrees at least `-d`. -/
theorem isGE_of_isPerverse (h : K.IsPerverse) : K.IsGE (-d) :=
  isGE_of_truncLTι_eq_zero Plus.TStructure.t (h.eq_zero _ _
    (isConstructible_truncLT h.isConstructible _)
    (supportLE_of_isLE hd (Plus.TStructure.t.isLE_truncLT_obj K (-d) (-1 - d) (by lia))))

end Degrees

section Triangle

variable {A P B : AdicComplex ℓ X} {f : A ⟶ P} {g : P ⟶ B} {h : B ⟶ A⟦(1 : ℤ)⟧}
  (hT : Triangle.mk f g h ∈ distTriang (AdicComplex ℓ X)) (hA : A.IsPerverse) (hB : B.IsPerverse)

include hT hA hB

/-- A perverse subobject with inclusion zero is zero. -/
theorem isZero_of_mor₁_eq_zero (hf : f = 0) : IsZero A := by
  obtain ⟨t, ht⟩ : ∃ t : A⟦(1 : ℤ)⟧ ⟶ B, 𝟙 _ = t ≫ h := Triangle.coyoneda_exact₁ _ hT _
    ((Category.id_comp _).trans
      ((congrArg (shiftFunctor _ (1 : ℤ)).map hf).trans (Functor.map_zero ..)))
  rw [hB.eq_zero _ t (isConstructible_shift hA.isConstructible 1)
    (supportLE_shift_iff.2 hA.supportLE), zero_comp] at ht
  refine (IsZero.iff_id_eq_zero _).2 ((shiftFunctor (AdicComplex ℓ X) (1 : ℤ)).map_injective ?_)
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact ht

/-- A perverse quotient with projection zero is zero. -/
theorem isZero_of_mor₂_eq_zero (hg : g = 0) : IsZero B := by
  obtain ⟨t, ht⟩ : ∃ t : A⟦(1 : ℤ)⟧ ⟶ B, 𝟙 B = h ≫ t := Triangle.yoneda_exact₃ _ hT (𝟙 B)
    ((Category.comp_id _).trans hg)
  rw [hB.eq_zero _ t (isConstructible_shift hA.isConstructible 1)
    (supportLE_shift_iff.2 hA.supportLE), comp_zero] at ht
  exact (IsZero.iff_id_eq_zero _).2 ht

end Triangle

/-- A constructible sheaf on an irreducible scheme is zero at the generic point if and only if its
support is not the whole scheme. -/
theorem isZero_pullback_iff_support_ne_univ [IrreducibleSpace X] [NoetherianSpace X]
    {K : Type u} [Field K] {η : Spec (.of K) ⟶ X} (hη : η default = genericPoint X)
    {F : AdicSheaf ℓ X} (hF : F.IsConstructible) :
    IsZero ((AdicSheaf.pullback ℓ η).obj F) ↔ F.support ≠ Set.univ := by
  have : Surjective ((Spec (.of K)).fromSpecResidueField default) :=
    ⟨fun x ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have h₁ : IsZero ((AdicSheaf.pullback ℓ η).obj F) ↔
      IsZero ((AdicSheaf.pullback ℓ (X.fromSpecResidueField (genericPoint X))).obj F) := by
    rw [← hη, ← isZero_pullback_pullback_iff]
    exact ⟨Functor.map_isZero _, isZero_of_isZero_pullback ℓ⟩
  refine h₁.trans ⟨fun h h' ↦ ?_, fun h ↦ isZero_pullback_fromSpecResidueField fun h' ↦ h ?_⟩
  · obtain ⟨y, hy, h₂⟩ := (mem_support_iff hF).1 (h' ▸ Set.mem_univ (genericPoint X))
    obtain rfl := (hy.antisymm (genericPoint_specializes y)).eq
    exact h₂ h
  · exact Set.eq_univ_of_forall fun x ↦ (genericPoint_specializes x).mem_closed isClosed_support h'

section Curve

variable [IrreducibleSpace X] [NoetherianSpace X]
  (hd : topologicalKrullDim X = (1 : ℕ)) {A B : AdicComplex ℓ X}
  {f : A ⟶ (AdicComplex.constant ℓ X)⟦(1 : ℤ)⟧} {g : (AdicComplex.constant ℓ X)⟦(1 : ℤ)⟧ ⟶ B}
  {h : B ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang (AdicComplex ℓ X))

include hd hT

/-- The constant sheaf on a normal curve, placed in degree `-1`, has no proper perverse
subobjects. -/
theorem isZero_or_isZero_of_curve {K : Type u} [Field K] {η : Spec (.of K) ⟶ X}
    (hη : η default = genericPoint X)
    [IsIso ((AdicSheaf.pullbackPushforwardAdjunction ℓ η).unit.app (SheafOfModules.unit _))]
    (hA : A.IsPerverse) (hB : B.IsPerverse) : IsZero A ∨ IsZero B := by
  let P := (AdicComplex.constant ℓ X)⟦(1 : ℤ)⟧
  let H (i : ℤ) := Plus.homologyFunctor (AdicSheaf ℓ X) i
  have hP : P.IsGE (-1) := Plus.TStructure.t.isGE_shift ((Plus.singleFunctor _ 0).obj _) 0 1 (-1)
  have hP' : P.IsLE (-1) := Plus.TStructure.t.isLE_shift ((Plus.singleFunctor _ 0).obj _) 0 1 (-1)
  have hA₁ : A.IsGE (-1) := isGE_of_isPerverse (d := 1) hd.le hA
  have hB₁ : B.IsGE (-1) := isGE_of_isPerverse (d := 1) hd.le hB
  have hA₂ : A.IsLE 0 := isLE_of_supportLE hA.supportLE
  have hB₂ : B.IsLE 0 := isLE_of_supportLE hB.supportLE
  have hf : Mono ((H (-1)).map f) :=
    ((H 0).homologySequence_mono_shift_map_mor₁_iff _ hT (-2) (-1) (by lia)).2
      (((plus_isGE_iff B (-1)).1 hB₁ (-2) (by lia)).eq_of_src _ _)
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ η
  have hξ : ξ default = genericPoint X := by
    rw [← hη]
    exact congrArg η (Subsingleton.elim _ _)
  have hA₀ : AdicSheaf.support ((H 0).obj A) ≠ Set.univ := fun h' ↦ by
    have := hA.supportLE 0 1 (by
      rw [h', ← hd]
      exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph).ge)
    simp at this
  have hξA : IsZero ((AdicSheaf.pullback ℓ ξ).obj ((H 0).obj A)) :=
    (isZero_pullback_iff_support_ne_univ hξ (hA.isConstructible.2 0)).2 hA₀
  have hg : Epi ((AdicSheaf.pullback ℓ ξ).map ((H (-1)).map g)) := by
    have := ((H 0).homologySequence_exact₃ _ hT (-1) 0 (by lia)).map (AdicSheaf.pullback ℓ ξ)
    exact this.epi_f (hξA.eq_of_tgt _ _)
  obtain ⟨J, hJ, ⟨e⟩⟩ := exists_iso_free_of_isLisse
    (isLisse_of_isConstructible ((hB.isConstructible.2 (-1)).pullback ξ))
  obtain hJ' | hJ' := isEmpty_or_nonempty J
  · right
    have hB₀ : AdicSheaf.support ((H (-1)).obj B) ≠ Set.univ :=
      (isZero_pullback_iff_support_ne_univ hξ (hB.isConstructible.2 (-1))).1
        ((isZero_free J).of_iso e)
    have hB₃ : IsZero ((H 0).obj B) := by
      have : Epi ((H 0).map g) :=
        ((H 0).homologySequence_epi_shift_map_mor₂_iff _ hT 0 1 (by lia)).2
          (((plus_isLE_iff A 0).1 hA₂ 1 (by lia)).eq_of_tgt _ _)
      exact IsZero.of_epi ((H 0).map g) ((plus_isLE_iff P (-1)).1 hP' 0 (by lia))
    refine (IsZero.iff_id_eq_zero _).2 (hB.eq_zero _ _ hB.isConstructible fun i d hd' ↦ ?_)
    by_cases hi : IsZero ((H i).obj B)
    · rw [support_eq_empty_iff.2 hi, topologicalKrullDim_of_isEmpty] at hd'
      simp at hd'
    · obtain rfl : i = -1 := by
        by_contra hi'
        obtain h' | rfl | h' : i < -1 ∨ i = 0 ∨ 0 < i := by lia
        exacts [hi ((plus_isGE_iff B (-1)).1 hB₁ i h'), hi hB₃, hi ((plus_isLE_iff B 0).1 hB₂ i h')]
      have := natCast_add_one_le_topologicalKrullDim (Set.subset_univ _) isClosed_support
        (IrreducibleSpace.isIrreducible_univ X) hB₀ hd'
      rw [IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph, hd] at this
      have : d + 1 ≤ 1 := by exact_mod_cast this
      lia
  · left
    have hg' : Mono ((AdicSheaf.pullback ℓ ξ).map ((H (-1)).map g)) :=
      mono_of_iso_free ((AdicSheaf.pullback ℓ ξ).mapIso (homologyConstantIso 1) ≪≫
        AdicSheaf.pullbackUnitIso ℓ ξ) e _
    have hf' : (AdicSheaf.pullback ℓ ξ).map ((H (-1)).map f) = 0 := by
      have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
      rw [← cancel_mono ((AdicSheaf.pullback ℓ ξ).map ((H (-1)).map g)), zero_comp,
        ← Functor.map_comp, ← Functor.map_comp, hfg, Functor.map_zero, Functor.map_zero]
    have hA₃ : AdicSheaf.support ((H (-1)).obj A) ≠ Set.univ :=
      (isZero_pullback_iff_support_ne_univ hξ (hA.isConstructible.2 (-1))).1
        (IsZero.of_mono_eq_zero _ hf')
    have hηA : IsZero ((AdicComplex.pullback ℓ η).obj A) := (plus_isZero_iff _).2 fun n ↦ by
      refine IsZero.of_iso ?_ ((AdicComplex.pullbackHomologyIso ℓ η n).app A)
      obtain h' | rfl | rfl | h' : n < -1 ∨ n = -1 ∨ n = 0 ∨ 0 < n := by lia
      exacts [(AdicSheaf.pullback ℓ η).map_isZero ((plus_isGE_iff A (-1)).1 hA₁ n h'),
        (isZero_pullback_iff_support_ne_univ hη (hA.isConstructible.2 _)).2 hA₃,
        (isZero_pullback_iff_support_ne_univ hη (hA.isConstructible.2 _)).2 hA₀,
        (AdicSheaf.pullback ℓ η).map_isZero ((plus_isLE_iff A 0).1 hA₂ n h')]
    have : A.IsLE (-1 + 1) := hA₂
    have : IsIso ((AdicSheaf.pullbackPushforwardAdjunction ℓ η).unit.app ((H (-1)).obj P)) :=
      (NatTrans.isIso_app_iff_of_iso _ (homologyConstantIso 1)).2 ‹_›
    have hf₀ : f = 0 := eq_zero_of_map_eq_zero (AdicSheaf.pullbackPushforwardAdjunction ℓ η)
      (AdicComplex.pullbackHomologyIso ℓ η) (-1) (hηA.eq_of_src _ _)
    exact isZero_of_mor₁_eq_zero hT hA hB hf₀

end Curve

/-- On a normal affine curve the constant sheaf, placed in degree `-1`, is a simple perverse
sheaf. -/
theorem isSimplePerverse_constant_curve (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (hA : ringKrullDim A = 1) :
    AdicComplex.IsSimplePerverse ((AdicComplex.constant ℓ (Spec (.of A)))⟦(1 : ℤ)⟧) := by
  have hd : topologicalKrullDim (Spec (.of A)) = (1 : ℕ) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans hA
  have := (isIntegrallyClosed_iff_isIntegrallyClosedIn (FractionRing A)).1 ‹_›
  have := isIso_unit_app_unit (ℓ := ℓ) A (FractionRing A)
  have hη : Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) default =
      genericPoint (Spec (.of A)) := by
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ (IsFractionRing.injective A _))
  exact
    { isPerverse := isPerverse_constant_curve hd le_rfl
      not_isZero := not_isZero_constant_shift 1
      isZero_or_isZero := fun _ _ _ hT ↦ isZero_or_isZero_of_curve hd hT hη }

end ComparisonTheorems.GeometricCanonicalBasis
