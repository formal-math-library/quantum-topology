import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SupportedMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.TorsionObjects
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Cohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Torsion

/-!
# Complexes and maps up to torsion

A bounded complex is torsion if its cohomology is. So a map from a complex in degrees at most `e` to
a complex in degrees at least `e` is torsion if it is zero in the cohomology of degree `e`, even if
the complexes lie in these degrees only up to torsion.

## Main results

* `FurtherNotions.WebsterWilliamson.isTorsion_of_homology`: complexes with torsion cohomology.
* `FurtherNotions.WebsterWilliamson.exists_smul_eq_zero_of_isZero`: maps to a complex that vanishes on
  an open part.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated Triangulated WebsterWilliamson
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Let the restriction of an object to a closed part be torsion on another open part. Then so is
the restriction of the extension by zero from this open part. -/
theorem isTorsion_cokernel_extension {A B B' : Type*} [Category* A] [Category* B] [Category* B']
    [Abelian A] [Abelian B] [Abelian B'] {E R : B ⥤ A} {L : A ⥤ B} (adj : E ⊣ L) (adj' : L ⊣ R)
    [E.Additive] [L.Additive] [∀ Y, Mono (adj.counit.app Y)] [IsIso adj'.counit] {E' : B' ⥤ A}
    {L' : A ⥤ B'} (adjV : E' ⊣ L') [L'.Additive] [∀ Y, Mono (adjV.counit.app Y)] {ℓ : ℕ} {M : A}
    (h : IsTorsion ℓ (L'.obj ((cokernel adj.counit).obj M))) :
    IsTorsion ℓ ((cokernel adj.counit).obj ((L' ⋙ E').obj M)) := by
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  have := adjV.rightAdjoint_preservesLimits
  let π : E'.obj (L'.obj M) ⟶ (cokernel adj.counit).obj ((L' ⋙ E').obj M) :=
    (cokernel.π adj.counit).app _
  have : Epi π := epi_of_isColimit_cofork (isColimitCokernelApp adj.counit _)
  refine (h.of_mono (L'.map ((cokernel adj.counit).map (adjV.counit.app M)))).imp fun n hn ↦ ?_
  rw [← cancel_epi π, comp_zero]
  refine (adjV.homEquiv _ _).injective ?_
  rw [adjV.homEquiv_unit, adjV.homEquiv_unit, L'.map_comp, L'.map_nsmul, L'.map_id, hn, comp_zero,
    comp_zero, L'.map_zero, comp_zero]

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E] {A : Type*} [Category* A] [Abelian A] [Linear (IntegerRing E) A]
  [HasDerivedCategory A] {X Y : Plus A} {b e : ℤ}

include E

/-- A bounded complex is torsion if its cohomology is. -/
theorem isTorsion_of_homology (hb : X.IsLE b)
    (h : ∀ j, IsTorsion ℓ ((Plus.homologyFunctor A j).obj X)) : IsTorsion ℓ X :=
  (ScalarExtension.isZero_iff (E := E)).1 (ScalarExtension.isZero_of_isZero_homology hb (.refl _)
    fun j ↦ ((ScalarExtension.isZero_iff (E := E)).2 (h j)).of_iso
      ((ScalarExtension.ofKaroubiIso _ (Plus.homologyFunctor A j)).app X))

/-- Up to torsion let a bounded complex `X` lie in degrees at most `e`, and let a complex `Y` lie in
degrees at least `e`. Then a map from `X` to `Y` is torsion, if it is zero in the cohomology of
degree `e`. -/
theorem exists_smul_eq_zero_of_homology (hb : X.IsLE b)
    (hX : ∀ j > e, IsTorsion ℓ ((Plus.homologyFunctor A j).obj X))
    (hY : ∀ j < e, IsTorsion ℓ ((Plus.homologyFunctor A j).obj Y)) {f : X ⟶ Y}
    (hf : (Plus.homologyFunctor A e).map f = 0) : ∃ n : ℕ, ℓ ^ n • f = 0 := by
  let t : TStructure (Plus A) := Plus.TStructure.t
  have hTX := t.triangleLEGT_distinguished e X
  have hTY := t.triangleLEGT_distinguished (e - 1) Y
  have h₁ : ((t.truncLE e).obj X).IsLE e := inferInstanceAs (t.IsLE _ _)
  have h₂ : ((t.truncGT e).obj X).IsGE (e + 1) := inferInstanceAs (t.IsGE _ _)
  have h₃ : ((t.truncLE (e - 1)).obj Y).IsLE (e - 1) := inferInstanceAs (t.IsLE _ _)
  have h₄ : ((t.truncGT (e - 1)).obj Y).IsGE (e - 1 + 1) := inferInstanceAs (t.IsGE _ _)
  obtain ⟨m, hm⟩ : IsTorsion ℓ ((t.truncGT e).obj X) := by
    refine isTorsion_of_homology E (b := b) (inferInstanceAs (t.IsLE _ _)) fun j ↦ ?_
    obtain hj | hj := le_or_gt j e
    · exact .of_isZero (Plus.isZero_homology_of_isGE _ (e + 1) j (by lia))
    · have : Epi ((Plus.homologyFunctor A j).map ((t.truncGTπ e).app X)) :=
        (HomologySequence.epi_homologyMap_mor₂_iff _ (Plus.ι.map_distinguished _ hTX) j (j + 1)).2
          ((Plus.isZero_homology_of_isLE ((t.truncLE e).obj X) e (j + 1) (by lia)).eq_of_tgt _ _)
      exact (hX j hj).of_epi ((Plus.homologyFunctor A j).map ((t.truncGTπ e).app X))
  obtain ⟨n, hn⟩ : IsTorsion ℓ ((t.truncLE (e - 1)).obj Y) := by
    refine isTorsion_of_homology E h₃ fun j ↦ ?_
    obtain hj | hj := lt_or_ge j e
    · have : Mono ((Plus.homologyFunctor A j).map ((t.truncLEι (e - 1)).app Y)) :=
        (HomologySequence.mono_homologyMap_mor₁_iff _ (Plus.ι.map_distinguished _ hTY) (j - 1) j).2
          ((Plus.isZero_homology_of_isGE ((t.truncGT (e - 1)).obj Y) (e - 1 + 1) (j - 1)
            (by lia)).eq_of_src _ _)
      exact (hY j hj).of_mono ((Plus.homologyFunctor A j).map ((t.truncLEι (e - 1)).app Y))
    · exact .of_isZero (Plus.isZero_homology_of_isLE _ (e - 1) j (by lia))
  have h₅ : (t.truncLEι e).app X ≫ f ≫ (t.truncGTπ (e - 1)).app Y = 0 := by
    have := (Plus.isLE_ι_obj_iff _ _).2 h₁
    have := (Plus.isGE_ι_obj_iff _ _).2 (sub_add_cancel e 1 ▸ h₄)
    refine Plus.ι.map_injective ((eq_zero_of_homology_map e ?_).trans (Plus.ι.map_zero _ _).symm)
    have hf' : (Plus.homologyFunctor A e).map (f ≫ (t.truncGTπ (e - 1)).app Y) = 0 :=
      ((Plus.homologyFunctor A e).map_comp _ _).trans ((congrArg (· ≫ _) hf).trans zero_comp)
    exact ((Plus.homologyFunctor A e).map_comp _ _).trans ((congrArg (_ ≫ ·) hf').trans comp_zero)
  obtain ⟨g, hg⟩ : ∃ g, (t.truncLEι e).app X ≫ f = g ≫ (t.truncLEι (e - 1)).app Y :=
    Triangle.coyoneda_exact₂ _ hTY _ ((Category.assoc _ _ _).trans h₅)
  have h₆ : (t.truncLEι e).app X ≫ (ℓ ^ n • f) = 0 := by
    rw [Preadditive.comp_nsmul, hg, ← Category.comp_id g, ← Preadditive.nsmul_comp,
      ← Preadditive.comp_nsmul, hn, comp_zero, zero_comp]
  obtain ⟨g', hg'⟩ : ∃ g, ℓ ^ n • f = (t.truncGTπ e).app X ≫ g :=
    Triangle.yoneda_exact₂ _ hTX _ h₆
  refine ⟨m + n, ?_⟩
  rw [pow_add, mul_smul, hg', ← Category.id_comp g', ← Preadditive.comp_nsmul,
    ← Preadditive.nsmul_comp, hm, zero_comp, comp_zero]

/-- Up to torsion let the cohomology of a bounded complex `X` in the degrees above `e` be generated
on an open part, and let a complex `Y` in degrees at least `e` vanish there. Then a map from `X` to
`Y` is torsion, if it is zero in the cohomology of degree `e`. -/
theorem exists_smul_eq_zero_of_isZero {B : Type*} [Category* B] [Abelian B] {F R : B ⥤ A}
    {L : A ⥤ B} (adj : F ⊣ L) (adj' : L ⊣ R) [F.Additive] [L.Additive]
    [∀ Y, Mono (adj.counit.app Y)] [IsIso adj'.counit] [EnoughInjectives A] (hb : X.IsLE b)
    (hX : ∀ j > e, IsTorsion ℓ ((cokernel adj.counit).obj ((Plus.homologyFunctor A j).obj X)))
    (hY : IsZero ((L ⋙ F).rightDerivedFunctorPlus.obj Y))
    (hY' : ∀ j < e, IsTorsion ℓ ((Plus.homologyFunctor A j).obj Y)) {f : X ⟶ Y}
    (hf : (Plus.homologyFunctor A e).map f = 0) : ∃ n : ℕ, ℓ ^ n • f = 0 := by
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  let C := (cokernel adj.counit).rightDerivedFunctorPlus
  let i := homologyRightDerivedIso (cokernel adj.counit)
  obtain ⟨δ, hδ⟩ := (isLocalisation_extension adj adj').1 Y
  let η : 𝟭 (Plus A) ⟶ C := (rightDerivedIdIso A).inv ≫ derivedMap (cokernel.π adj.counit)
  have : IsIso (η.app Y) := (Triangle.isZero₁_iff_isIso₂ _ hδ).1 hY
  have hb' : (C.obj X).IsLE b := by
    rw [← Plus.isLE_ι_obj_iff, isLE_iff]
    exact fun j hj ↦ ((cokernel adj.counit).map_isZero
      (Plus.isZero_homology_of_isLE X b j hj)).of_iso ((i j).app X)
  obtain ⟨n, hn⟩ := exists_smul_eq_zero_of_homology E (f := C.map f) hb'
    (fun j hj ↦ (hX j hj).of_iso ((i j).app X))
    (fun j hj ↦ ((hY' j hj).map (cokernel adj.counit)).of_iso ((i j).app Y)) (by
      rw [← cancel_mono ((i e).hom.app Y), zero_comp]
      refine ((i e).hom.naturality f).trans ?_
      rw [Functor.comp_map, hf, Functor.map_zero, comp_zero])
  refine ⟨n, ?_⟩
  have h := η.naturality (ℓ ^ n • f)
  rw [C.map_nsmul, hn, comp_zero] at h
  rwa [← cancel_mono (η.app Y), zero_comp]

end FurtherNotions.WebsterWilliamson
