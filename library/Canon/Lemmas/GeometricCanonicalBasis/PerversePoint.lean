import Canon.Lemmas.GeometricCanonicalBasis.PointFree
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardIso
import Canon.Lemmas.GeometricCanonicalBasis.Truncation

/-!
# Perverse sheaves on a geometric point

Over an algebraically closed field the perverse sheaves are the free sheaves of finite rank, in
degree zero, and the constant sheaf `ℚ̄_ℓ` is the only simple one.

## Main results

* `isPerverse_point_iff_exists_iso_free`: the perverse sheaves on a point.
* `isSimplePerverse_point_iff`: the simple perverse sheaves on a point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime]

section Scheme

variable {X : Scheme.{u}}

open DerivedCategory in
/-- The truncations of a constructible complex are constructible. -/
theorem isConstructible_truncLT {K : AdicComplex ℓ X} (hK : K.IsConstructible) (n : ℤ) :
    AdicComplex.IsConstructible ((Plus.TStructure.t.truncLT n).obj K) := by
  refine ⟨⟨n - 1, inferInstance⟩, fun i ↦ ?_⟩
  obtain h | h := lt_or_ge i n
  · have := isIso_homologyMap_truncLTι K h
    exact isConstructible_of_iso (asIso ((Plus.homologyFunctor _ i).map
      ((Plus.TStructure.t.truncLTι n).app K))).symm (hK.2 i)
  · exact isConstructible_of_isZero ((plus_isLE_iff _ (n - 1)).1 inferInstance i (by lia))

/-- A one-sheaf complex is zero only if the sheaf is zero. -/
theorem isZero_of_isZero_single {F : AdicSheaf ℓ X} {n : ℤ}
    (h : IsZero ((DerivedCategory.Plus.singleFunctor _ n).obj F)) : IsZero F :=
  (Functor.map_isZero (DerivedCategory.Plus.homologyFunctor _ n) h).of_iso
    (homologySingleIso F n).symm

variable [Nonempty X]

/-- A free sheaf on a nonempty scheme is zero only if its rank is zero. -/
theorem isEmpty_of_isZero_free {I : Type (u + 1)}
    (h : IsZero (SheafOfModules.free I : AdicSheaf ℓ X)) : IsEmpty I :=
  ⟨fun i ↦ not_isZero_unit (ℓ := ℓ) (X := X)
    (h.of_mono (Sigma.ι (fun _ : I ↦ SheafOfModules.unit (coefficientSheaf ℓ X)) i))⟩

end Scheme

/-- A surjective immersion to a reduced scheme is an isomorphism. -/
theorem isIso_of_isImmersion_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [IsImmersion f]
    [Surjective f] [IsReduced Y] : IsIso f := by
  have : IsClosedImmersion f :=
    .of_isPreimmersion f (by rw [f.surjective.range_eq]; exact isClosed_univ)
  exact isIso_of_isClosedImmersion_of_surjective f

variable {k : Type u} [Field k]

/-- On a point the condition on the supports says that the complex lies in small degrees. -/
theorem supportLE_point_iff {K : AdicComplex ℓ (Spec (.of k))} {n : ℤ} :
    K.SupportLE n ↔ K.IsLE n := by
  refine ⟨isLE_of_supportLE, fun h i d hd ↦ ?_⟩
  have hd₀ : (d : WithBot ℕ∞) ≤ 0 := hd.trans ((topologicalKrullDim_subspace_le _ _).trans
    (topologicalKrullDim_zero_of_discreteTopology _))
  obtain rfl : d = 0 := by simpa using hd₀
  by_contra hi
  have := Set.isEmpty_coe_sort.2
    (support_eq_empty_iff.2 ((plus_isLE_iff K n).1 h i (by simpa using hi)))
  rw [topologicalKrullDim_of_isEmpty] at hd
  simp at hd

/-- The perverse sheaves on a point are the constructible complexes in degree zero. -/
theorem isPerverse_point_iff {K : AdicComplex ℓ (Spec (.of k))} :
    K.IsPerverse ↔ K.IsConstructible ∧ K.IsLE 0 ∧ K.IsGE 0 := by
  let t := DerivedCategory.Plus.TStructure.t (C := AdicSheaf ℓ (Spec (.of k)))
  refine ⟨fun h ↦ ⟨h.isConstructible, supportLE_point_iff.1 h.supportLE,
    isGE_of_truncLTι_eq_zero t (h.eq_zero _ ((t.truncLTι 0).app K)
      (isConstructible_truncLT h.isConstructible 0)
      (supportLE_point_iff.2 (t.isLE_truncLT_obj K 0 (-1))))⟩, fun h ↦
    ⟨h.1, supportLE_point_iff.2 h.2.1, fun L f _ hL ↦ ?_⟩⟩
  have := supportLE_point_iff.1 hL
  have := h.2.2
  exact t.zero f (-1) 0

/-- A constructible sheaf on a point is lisse. -/
theorem isLisse_of_isConstructible {F : AdicSheaf ℓ (Spec (.of k))} (hF : F.IsConstructible) :
    F.IsLisse := by
  obtain ⟨n, Z, i, hi, h, h'⟩ := hF
  obtain ⟨j, z, -⟩ := h default
  have : Surjective (i j) := ⟨fun x ↦ ⟨z, Subsingleton.elim _ _⟩⟩
  have := hi j
  have := isIso_of_isImmersion_of_surjective (i j)
  exact isLisse_of_isLisse_pullback (i j) (h' j)

variable [IsAlgClosed k]

/-- The perverse sheaves on an algebraically closed field are the free sheaves of finite rank. -/
theorem isPerverse_point_iff_exists_iso_free {K : AdicComplex ℓ (Spec (.of k))} :
    K.IsPerverse ↔ ∃ (I : Type (u + 1)) (_ : Finite I), Nonempty (K ≅
      (DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ _) 0).obj (SheafOfModules.free I)) := by
  refine ⟨fun h ↦ ?_, fun ⟨I, hI, ⟨e⟩⟩ ↦ isPerverse_of_iso e.symm (isPerverse_point_iff.2
    ⟨isConstructible_single (isConstructible_free I) 0, inferInstance, inferInstance⟩)⟩
  obtain ⟨⟨-, hK⟩, _, _⟩ := isPerverse_point_iff.1 h
  obtain ⟨F, ⟨e⟩⟩ := exists_iso_plusSingleFunctor_obj K 0
  obtain ⟨I, hI, ⟨e'⟩⟩ := exists_iso_free_of_isLisse (isLisse_of_isConstructible
    (isConstructible_of_iso ((DerivedCategory.Plus.homologyFunctor _ 0).mapIso e ≪≫
      homologySingleIso F 0) (hK 0)))
  exact ⟨I, hI, ⟨e ≪≫ (DerivedCategory.Plus.singleFunctor _ 0).mapIso e'⟩⟩

omit [IsAlgClosed k] in
/-- A quotient of the constant sheaf on a point that is free of positive rank is the sheaf. -/
theorem mono_of_iso_free {F G : AdicSheaf ℓ (Spec (.of k))} (e : F ≅ SheafOfModules.unit _)
    {J : Type (u + 1)} [Nonempty J] (e' : G ≅ SheafOfModules.free J) (g : F ⟶ G) [Epi g] :
    Mono g := by
  classical
  obtain ⟨j⟩ := ‹Nonempty J›
  let π : SheafOfModules.free J ⟶ SheafOfModules.unit (coefficientSheaf ℓ (Spec (.of k))) :=
    Sigma.π _ j
  have : Epi π := inferInstanceAs (Epi (Sigma.π _ j))
  have : IsIso ((e.inv ≫ g) ≫ e'.hom ≫ π) := isIso_of_ne_zero fun h ↦
    not_isZero_unit (ℓ := ℓ) (X := Spec (.of k)) (IsZero.of_epi_eq_zero _ h)
  have := mono_of_mono (e.inv ≫ g) (e'.hom ≫ π)
  exact (e.hom_inv_id_assoc g) ▸ mono_comp e.hom (e.inv ≫ g)

/-- The constant sheaf on an algebraically closed field is a simple perverse sheaf. -/
theorem isSimplePerverse_constant : (AdicComplex.constant ℓ (Spec (.of k))).IsSimplePerverse where
  isPerverse := isPerverse_point_iff_exists_iso_free.2
    ⟨PUnit, inferInstance, ⟨(DerivedCategory.Plus.singleFunctor _ 0).mapIso unitIsoFree⟩⟩
  not_isZero h := not_isZero_unit (isZero_of_isZero_single h)
  isZero_or_isZero {A B} f g h hT hA hB := by
    obtain ⟨I, hI, ⟨a⟩⟩ := isPerverse_point_iff_exists_iso_free.1 hA
    obtain ⟨J, hJ, ⟨b⟩⟩ := isPerverse_point_iff_exists_iso_free.1 hB
    let S := DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ (Spec (.of k))) 0
    let H := DerivedCategory.Plus.homologyFunctor (AdicSheaf ℓ (Spec (.of k)))
    obtain hJ' | hJ' := isEmpty_or_nonempty J
    · exact Or.inr ((S.map_isZero (isZero_free J)).of_iso b)
    have hf : Mono ((H 0).map f) :=
      ((H 0).homologySequence_mono_shift_map_mor₁_iff _ hT (-1) 0 (by lia)).2
        (((isZero_homology_single _ (by lia)).of_iso ((H (-1)).mapIso b)).eq_of_src _ _)
    have hg : Epi ((H 0).map g) :=
      ((H 0).homologySequence_epi_shift_map_mor₂_iff _ hT 0 1 (by lia)).2
        (((isZero_homology_single _ (by lia)).of_iso ((H 1).mapIso a)).eq_of_tgt _ _)
    have hg' : Mono ((H 0).map g) := mono_of_iso_free (F := (H 0).obj (AdicComplex.constant ℓ _))
      (homologySingleIso _ 0) ((H 0).mapIso b ≪≫ homologySingleIso _ 0) _
    have hfg : (H 0).map f = 0 := by
      rw [← cancel_mono ((H 0).map g), ← Functor.map_comp, zero_comp]
      exact (congrArg (H 0).map (comp_distTriang_mor_zero₁₂ _ hT)).trans (Functor.map_zero _ _ _)
    exact Or.inl ((S.map_isZero ((IsZero.of_mono_eq_zero _ hfg).of_iso
      ((homologySingleIso _ 0).symm ≪≫ (H 0).mapIso a.symm))).of_iso a)

/-- The constant sheaf is the only simple perverse sheaf on an algebraically closed field. -/
theorem isSimplePerverse_point_iff {P : AdicComplex ℓ (Spec (.of k))} :
    P.IsSimplePerverse ↔ Nonempty (P ≅ AdicComplex.constant ℓ _) := by
  classical
  refine ⟨fun hP ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨I, hI, ⟨e⟩⟩ := isPerverse_point_iff_exists_iso_free.1 hP.isPerverse
    let F := DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ (Spec (.of k))) 0
    obtain ⟨i⟩ : Nonempty I := by
      by_contra hI'
      rw [not_nonempty_iff] at hI'
      exact hP.not_isZero ((F.map_isZero (isZero_free I)).of_iso e)
    let A : AdicSheaf ℓ (Spec (.of k)) := SheafOfModules.free {a // a = i}
    let B : AdicSheaf ℓ (Spec (.of k)) := SheafOfModules.free {a // ¬ a = i}
    let e₁ : SheafOfModules.free I ≅ A ⊞ B :=
      (SheafOfModules.freeFunctor.mapIso (Equiv.sumCompl (· = i)).toIso).symm ≪≫
        (SheafOfModules.freeSumIso _ _).symm ≪≫ (biprod.isoCoprod A B).symm
    have := preservesBinaryBiproducts_of_preservesBiproducts F
    have h := hP.isZero_or_isZero _ _ _
      (mk_mem_distTriang_of_iso (e ≪≫ F.mapIso e₁ ≪≫ F.mapBiprod A B)
        (binaryBiproductTriangle_distinguished _ _))
      (isPerverse_point_iff_exists_iso_free.2 ⟨_, inferInstance, ⟨.refl _⟩⟩)
      (isPerverse_point_iff_exists_iso_free.2 ⟨_, inferInstance, ⟨.refl _⟩⟩)
    have h' : IsEmpty {a // ¬ a = i} := h.elim
      (fun h ↦ ((isEmpty_of_isZero_free (isZero_of_isZero_single h)).false ⟨i, rfl⟩).elim)
      fun h ↦ isEmpty_of_isZero_free (isZero_of_isZero_single h)
    have : Unique I := ⟨⟨i⟩, fun a ↦ by_contra fun h ↦ h'.false ⟨a, h⟩⟩
    exact ⟨e ≪≫ F.mapIso (coproductUniqueIso _)⟩
  · exact isSimplePerverse_of_iso e.symm isSimplePerverse_constant

end ComparisonTheorems.GeometricCanonicalBasis
