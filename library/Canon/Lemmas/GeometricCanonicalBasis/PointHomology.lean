import Canon.Lemmas.GeometricCanonicalBasis.Line.PointHoms
import Canon.Lemmas.GeometricCanonicalBasis.Line.SingleTarget
import Canon.Lemmas.GeometricCanonicalBasis.PerversePoint
import Canon.Lemmas.GeometricCanonicalBasis.PointAdic

/-!
# The cohomology of complexes on a geometric point

The morphisms from a projective object to a complex are the morphisms to its cohomology. On a
geometric point this gives the ranks of the cohomology sheaves of constructible complexes.

## Main results

* `nonempty_hom_projective_equiv`: the morphisms from a projective object.
* `exists_homology_iso_free`: the cohomology of constructible complexes on a geometric point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section Projective

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

open Plus.TStructure in
/-- The morphisms from a projective object to a complex are determined by their effect on cohomology
and every morphism to the cohomology occurs. -/
theorem bijective_homologyMap_of_projective {P : A} [Projective P] (L : Plus A) :
    Function.Bijective fun f : (Plus.singleFunctor A 0).obj P ⟶ L =>
      (Plus.homologyFunctor A 0).map f := by
  let H := Plus.homologyFunctor A 0
  let π : L ⟶ (t.truncGE 0).obj L := (t.truncGEπ 0).app L
  have hT : Triangle.mk ((t.truncLTι 0).app L) π _ ∈ distTriang _ :=
    t.triangleLTGE_distinguished 0 L
  have : IsIso (H.map π) := isIso_homologyMap_truncGEπ L (le_refl 0)
  have h₀ : ((t.truncLT 0).obj L).IsLE (-1) := t.isLE_truncLT_obj L 0 (-1)
  constructor
  · refine (injective_iff_map_eq_zero (H.mapAddHom (X := (Plus.singleFunctor A 0).obj P))).2
      fun f (hf : H.map f = 0) => ?_
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ hT f
      (plus_eq_zero_of_homologyMap_eq_zero 0 (f ≫ π) (by rw [Functor.map_comp, hf, zero_comp]))
    exact (congrArg (· ≫ _) (eq_zero_of_projective_of_isLE (X := (t.truncLT 0).obj L) (-1)
      (by lia) g)).trans zero_comp
  · intro g
    let ι : (t.truncLT 1).obj ((t.truncGE 0).obj L) ⟶ (t.truncGE 0).obj L := (t.truncLTι 1).app _
    have hι {i : ℤ} (hi : i < 1) : IsIso ((Plus.homologyFunctor A i).map ι) :=
      isIso_homologyMap_truncLTι _ hi
    have := hι one_pos
    have : ((t.truncLT 1).obj ((t.truncGE 0).obj L)).IsLE 0 := t.isLE_truncLT_obj _ 1 0
    have : ((t.truncLT 1).obj ((t.truncGE 0).obj L)).IsGE 0 := (plus_isGE_iff _ 0).2 fun i hi =>
      have := hι (hi.trans one_pos)
      ((plus_isGE_iff ((t.truncGE 0).obj L) 0).1 inferInstance i hi).of_iso
        (asIso ((Plus.homologyFunctor A i).map ι))
    obtain ⟨f, hf⟩ := exists_homologyMap_eq 0 (g ≫ H.map π ≫ inv (H.map ι))
    have : (((t.truncLT 0).obj L)⟦(1 : ℤ)⟧).IsLE (-2) := t.isLE_shift _ (-1) 1 (-2)
    obtain ⟨f', hf'⟩ := Triangle.coyoneda_exact₃ _ hT (f ≫ ι)
      (eq_zero_of_projective_of_isLE (X := ((t.truncLT 0).obj L)⟦(1 : ℤ)⟧) (-2) (by lia) _)
    refine ⟨f', (cancel_mono (H.map π)).1 ((H.map_comp f' π).symm.trans
      ((congrArg H.map hf'.symm).trans ((H.map_comp f ι).trans ?_)))⟩
    exact (congrArg (· ≫ H.map ι) hf).trans (by simp)

/-- The morphisms from a projective object to a complex are the morphisms to its cohomology. -/
theorem nonempty_hom_projective_equiv (R : Type*) [CommRing R] [Linear R A] (P : A) [Projective P]
    (L : Plus A) : Nonempty (((Plus.singleFunctor A 0).obj P ⟶ L) ≃ₗ[R]
      (P ⟶ (Plus.homologyFunctor A 0).obj L)) := by
  let S := Plus.singleFunctor A 0
  let H := Plus.homologyFunctor A 0
  let σ : S ⋙ H ≅ 𝟭 A := singleFunctorCompHomologyFunctorIso A 0
  have h (a : R) : S.map (a • 𝟙 P) = a • 𝟙 (S.obj P) := by
    have : (S ⋙ Plus.ι).Linear R := inferInstanceAs ((singleFunctor A 0).Linear R)
    exact Plus.ι.map_injective (((S ⋙ Plus.ι).map_smul _ _).trans
      (congrArg (a • ·) ((S ⋙ Plus.ι).map_id _)))
  refine ⟨.ofBijective ⟨⟨fun f => σ.inv.app P ≫ H.map f, fun f g => ?_⟩, fun a f => ?_⟩ ?_⟩
  · rw [H.map_add, Preadditive.comp_add]
  · have : a • f = S.map (a • 𝟙 P) ≫ f := by rw [h, Linear.smul_comp, Category.id_comp]
    rw [RingHom.id_apply, this]
    refine (congrArg (σ.inv.app P ≫ ·) (H.map_comp _ _)).trans
      ((σ.inv.naturality_assoc (a • 𝟙 P) (H.map f)).symm.trans ?_)
    exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (a • ·) (Category.id_comp _))
  · exact (Iso.homFromEquiv (σ.app P)).bijective.comp (bijective_homologyMap_of_projective L)

end Projective

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k]

/-- The morphisms from the constant sheaf to a free sheaf of finite rank on a point. -/
theorem finrank_hom_unit_free (J : Type (u + 1)) [Finite J] :
    Module.finrank (PadicAlgCl ℓ) (SheafOfModules.unit (coefficientSheaf ℓ (Spec (.of k))) ⟶
      SheafOfModules.free J) = Nat.card J := by
  have := Fintype.ofFinite J
  have : HasFiniteBiproducts (AdicSheaf ℓ (Spec (.of k))) := Abelian.hasFiniteBiproducts
  let U := SheafOfModules.unit (coefficientSheaf ℓ (Spec (.of k)))
  let e : (U ⟶ ⨁ fun _ : J => U) ≃ₗ[PadicAlgCl ℓ] J → (U ⟶ U) :=
    { toFun f j := f ≫ biproduct.π _ j
      invFun := biproduct.lift
      map_add' _ _ := funext fun _ => Preadditive.add_comp ..
      map_smul' _ _ := funext fun _ => Linear.smul_comp ..
      left_inv _ := biproduct.hom_ext _ _ fun _ => biproduct.lift_π _ _
      right_inv _ := funext fun _ => biproduct.lift_π _ _ }
  have h : Module.finrank (PadicAlgCl ℓ) (U ⟶ U) = 1 := finrank_eq_one (𝟙 U)
    (fun h => not_isZero_unit ((IsZero.iff_id_eq_zero _).2 h)) exists_smul_id_eq
  have := Module.finite_of_finrank_eq_succ h
  refine ((Linear.homCongr _ (Iso.refl U) (biproduct.isoCoproduct fun _ : J => U).symm).trans
    e).finrank_eq.trans ((Module.finrank_pi_fintype _).trans ?_)
  simp [h]

/-- **The cohomology of a constructible complex on a geometric point** is free. Its rank is the
dimension of a space of morphisms from the constant sheaf. -/
theorem exists_homology_iso_free [IsAlgClosed k] {K : AdicComplex ℓ (Spec (.of k))}
    (hK : K.IsConstructible) (n : ℤ) :
    ∃ (J : Type (u + 1)) (_ : Finite J),
      Nonempty ((Plus.homologyFunctor _ n).obj K ≅ SheafOfModules.free J) ∧
        Module.finrank (PadicAlgCl ℓ) (AdicComplex.constant ℓ _ ⟶ K⟦n⟧) = Nat.card J := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := exists_iso_free_of_isLisse (isLisse_of_isConstructible (hK.2 n))
  obtain ⟨f⟩ := nonempty_hom_projective_equiv (PadicAlgCl ℓ)
    (SheafOfModules.unit (coefficientSheaf ℓ (Spec (.of k)))) (K⟦n⟧)
  refine ⟨J, hJ, ⟨e⟩, ?_⟩
  rw [← finrank_hom_unit_free (ℓ := ℓ) (k := k)]
  exact (f.trans (Linear.homCongr _ (Iso.refl _)
    (homologyShiftIso K n 0 n (add_zero n) ≪≫ e))).finrank_eq

end ComparisonTheorems.GeometricCanonicalBasis
