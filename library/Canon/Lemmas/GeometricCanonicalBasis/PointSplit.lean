import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleComplex
import Canon.Lemmas.GeometricCanonicalBasis.Line.SingleTarget
import Canon.Lemmas.GeometricCanonicalBasis.OccursUpToShift
import Canon.Lemmas.GeometricCanonicalBasis.PerversePoint
import Canon.Lemmas.GeometricCanonicalBasis.PointAdic

/-!
# Constructible complexes on a geometric point

Over an algebraically closed field the constructible complexes are the finite direct sums of shifts
of the constant sheaf `ℚ̄_ℓ`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k]

/-- A free sheaf of finite rank on a point, as a complex in degree zero, is a sum of constant
sheaves. -/
theorem shiftSums_free (I : Type (u + 1)) [Finite I] :
    shiftSums (fun P ↦ Nonempty (P ≅ AdicComplex.constant ℓ (Spec (.of k))))
      ((Plus.singleFunctor (AdicSheaf ℓ (Spec (.of k))) 0).obj (SheafOfModules.free I)) := by
  have : HasFiniteBiproducts (AdicSheaf ℓ (Spec (.of k))) := Abelian.hasFiniteBiproducts
  let S := Plus.singleFunctor (AdicSheaf ℓ (Spec (.of k))) 0
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let f : Fin n → AdicSheaf ℓ (Spec (.of k)) := fun _ ↦ SheafOfModules.unit _
  exact ⟨n, fun _ ↦ AdicComplex.constant ℓ _, fun _ ↦ 0, fun _ ↦ ⟨Iso.refl _⟩,
    ⟨S.mapIso (Sigma.whiskerEquiv (g := f) e (fun _ ↦ Iso.refl _) ≪≫
      (biproduct.isoCoproduct f).symm) ≪≫
      S.mapBiproduct f ≪≫ biproduct.mapIso fun _ ↦ ((shiftFunctorZero _ ℤ).app _).symm⟩⟩

variable [IsAlgClosed k]

/-- A constructible complex on a point that lies in degrees at most zero is the sum of its
truncation and of a free sheaf of finite rank. -/
theorem exists_iso_truncLT_biprod {K : AdicComplex ℓ (Spec (.of k))} (hK : K.IsConstructible)
    [K.IsLE 0] : ∃ (I : Type (u + 1)) (_ : Finite I), Nonempty (K ≅
      (Plus.TStructure.t.truncLT 0).obj K ⊞
        (Plus.singleFunctor _ 0).obj (SheafOfModules.free I)) := by
  let t := Plus.TStructure.t (C := AdicSheaf ℓ (Spec (.of k)))
  have hR : ((t.truncGE 0).obj K).IsLE 0 := (plus_isLE_iff _ _).2 fun i hi ↦
    have := isIso_homologyMap_truncGEπ K hi.le
    ((plus_isLE_iff K 0).1 inferInstance i hi).of_iso
      (asIso ((Plus.homologyFunctor _ i).map ((t.truncGEπ 0).app K))).symm
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_plusSingleFunctor_obj ((t.truncGE 0).obj K) 0
  have := isIso_homologyMap_truncGEπ K (le_refl 0)
  obtain ⟨I, _, ⟨f⟩⟩ := exists_iso_free_of_isLisse (isLisse_of_isConstructible
    (isConstructible_of_iso (asIso ((Plus.homologyFunctor _ 0).map ((t.truncGEπ 0).app K)) ≪≫
      (Plus.homologyFunctor _ 0).mapIso e ≪≫ homologySingleIso A 0) (hK.2 0)))
  let g := e ≪≫ (Plus.singleFunctor _ 0).mapIso f
  have h₀ : (t.truncGEδLT 0).app K = 0 := by
    have : Projective (SheafOfModules.free I : AdicSheaf ℓ (Spec (.of k))) :=
      inferInstanceAs (Projective (∐ fun _ : I ↦ SheafOfModules.unit _))
    have : t.IsLE ((t.truncLT 0).obj K) (-1) := t.isLE_truncLT_obj K 0 (-1)
    have : (((t.truncLT 0).obj K)⟦(1 : ℤ)⟧).IsLE (-2) := t.isLE_shift _ (-1) 1 (-2)
    exact (cancel_epi g.inv).1 ((eq_zero_of_projective_of_isLE (X := ((t.truncLT 0).obj K)⟦(1 : ℤ)⟧)
      (-2) (by lia) (g.inv ≫ (t.truncGEδLT 0).app K)).trans comp_zero.symm)
  obtain ⟨h, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ (t.triangleLTGE_distinguished 0 K) h₀
  exact ⟨I, inferInstance, ⟨h ≪≫ biprod.mapIso (Iso.refl _) g⟩⟩

/-- A constructible complex on an algebraically closed field with cohomology in the degrees from
`1 - n` to `0` only is a finite direct sum of shifts of the constant sheaf. -/
theorem shiftSums_of_isGE (n : ℕ) {K : AdicComplex ℓ (Spec (.of k))} (hK : K.IsConstructible)
    [K.IsLE 0] [K.IsGE (1 - n)] :
    shiftSums (fun P ↦ Nonempty (P ≅ AdicComplex.constant ℓ _)) K := by
  let t := Plus.TStructure.t (C := AdicSheaf ℓ (Spec (.of k)))
  induction n generalizing K with
  | zero => exact ObjectProperty.prop_of_isZero _ (t.isZero K 0 (1 - (0 : ℕ)) (by lia))
  | succ n ih =>
    obtain ⟨I, _, ⟨e⟩⟩ := exists_iso_truncLT_biprod hK
    have : t.IsLE ((t.truncLT 0).obj K) (-1) := t.isLE_truncLT_obj K 0 (-1)
    have : t.IsGE ((t.truncLT 0).obj K) (-n) := (plus_isGE_iff _ _).2 fun i hi ↦
      have := isIso_homologyMap_truncLTι K (show i < 0 by lia)
      ((plus_isGE_iff K (1 - (n + 1 : ℕ))).1 inferInstance i (by lia)).of_iso
        (asIso ((Plus.homologyFunctor _ i).map ((t.truncLTι 0).app K)))
    have : (((t.truncLT 0).obj K)⟦(-1 : ℤ)⟧).IsLE 0 := t.isLE_shift _ (-1) (-1) 0
    have : (((t.truncLT 0).obj K)⟦(-1 : ℤ)⟧).IsGE (1 - n) := t.isGE_shift _ (-n) (-1) (1 - n)
    exact ObjectProperty.prop_of_iso _ e.symm (shiftSums_biprod _
      (ObjectProperty.prop_of_iso _ (shiftNegShift _ 1) (ObjectProperty.le_shift _ 1 _
        (ih (isConstructible_shift (isConstructible_truncLT hK 0) _)))) (shiftSums_free I))

/-- The constructible complexes on an algebraically closed field are the finite direct sums of
shifts of the constant sheaf. -/
theorem isConstructible_point_iff {K : AdicComplex ℓ (Spec (.of k))} :
    K.IsConstructible ↔ shiftSums (fun P ↦ Nonempty (P ≅ AdicComplex.constant ℓ _)) K := by
  refine ⟨fun hK ↦ ?_, shiftSums_le _ (fun _ ⟨e⟩ ↦ isConstructible_complex_of_iso e.symm
    (isConstructible_single (isConstructible_of_iso unitIsoFree.symm
      (isConstructible_free _)) 0)) K⟩
  let t := Plus.TStructure.t (C := AdicSheaf ℓ (Spec (.of k)))
  obtain ⟨n, hn⟩ := hK.1
  obtain ⟨m, hm⟩ := K.property
  have : t.IsGE K m := (Plus.isGE_ι_obj_iff K m).1 hm
  have : (K⟦n⟧).IsLE 0 := t.isLE_shift K n n 0
  have : t.IsGE (K⟦n⟧) (m - n) := t.isGE_shift K m n (m - n)
  have : (K⟦n⟧).IsGE (1 - (1 + n - m).toNat) := t.isGE_of_ge (K⟦n⟧) _ (m - n)
  exact ObjectProperty.prop_of_iso _ (shiftShiftNeg K n) (ObjectProperty.le_shift _ (-n) _
    (shiftSums_of_isGE (1 + n - m).toNat (isConstructible_shift hK n)))

end ComparisonTheorems.GeometricCanonicalBasis
