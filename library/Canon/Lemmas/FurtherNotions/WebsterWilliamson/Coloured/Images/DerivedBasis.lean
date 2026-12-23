import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ImageBasis
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ShiftedExtensions
import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtBasis
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedVanishing
import Mathlib.CategoryTheory.ObjectProperty.EpiMono

/-!
# Bases of extensions in derived categories

Let `U` be an exact functor with a right adjoint. Classes of extensions of images under `U` may be a
basis, for the extensions of every object in every degree. Then they are a basis of the maps from
the images in the bounded below derived category.

## Main definitions

* `FurtherNotions.WebsterWilliamson.extBasis`: the maps that the classes give.

## Main results

* `FurtherNotions.WebsterWilliamson.isZero_of_homology`: a complex is zero, if it has no maps from
  shifts of single objects.
* `FurtherNotions.WebsterWilliamson.isIso_of_bijective_single`: a map is an isomorphism, if it is
  bijective on the maps from shifts of single objects.
* `FurtherNotions.WebsterWilliamson.existsUnique_extBasis`: the maps are a basis for one object.
* `FurtherNotions.WebsterWilliamson.isImageBasis_extBasis`: the maps are a basis.
-/

open CategoryTheory Limits Abelian DerivedCategory Pretriangulated
open StatementNotions.WebsterWilliamson StatementNotions.EtaleCohomology

universe w w'

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Triangles

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- If a map is bijective on the maps from all shifts of an object, then its cone has no maps from
them. -/
theorem eq_zero_of_bijective_comp {K L C : D} {f : K ⟶ L} {p : L ⟶ C} {δ : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f p δ ∈ distTriang D) {X : D}
    (h : ∀ n : ℤ, Function.Bijective fun g : X⟦n⟧ ⟶ K ↦ g ≫ f) {n : ℤ} (g : X⟦n⟧ ⟶ C) : g = 0 := by
  have h₁ : f ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h₂ : δ ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have h₃ : g ≫ δ = 0 := by
    let e := (shiftFunctorAdd' D (n - 1) 1 n (by lia)).app X
    obtain ⟨a, ha⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (e.inv ≫ g ≫ δ)
    have h₄ : a ≫ f = 0 := (shiftFunctor D (1 : ℤ)).map_injective (by
      rw [Functor.map_comp, ha, Functor.map_zero, Category.assoc, Category.assoc, h₂, comp_zero,
        comp_zero])
    rw [(h (n - 1)).1 (h₄.trans zero_comp.symm), Functor.map_zero] at ha
    exact (cancel_epi e.inv).1 (ha.symm.trans comp_zero.symm)
  obtain ⟨g', hg'⟩ := Triangle.coyoneda_exact₃ _ hT g h₃
  obtain ⟨a, rfl⟩ := (h n).2 g'
  exact hg'.trans ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) h₁).trans comp_zero))

end Triangles

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- A bounded below complex is zero, if it has no maps from the shifts of objects in a class that is
closed under subobjects and contains its cohomology. -/
theorem isZero_of_homology {K : Plus A} (P : ObjectProperty A) [P.IsClosedUnderSubobjects]
    (hK : ∀ n, P ((Plus.homologyFunctor A n).obj K))
    (h : ∀ V, P V → ∀ (n : ℤ) (g : ((Plus.singleFunctor A 0).obj V)⟦n⟧ ⟶ K), g = 0) :
    IsZero K := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  have step {d : ℤ} (hd : K.IsGE d) : K.IsGE (d + 1) := by
    have : Plus.IsLE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsLE _ _)
    have : Plus.IsGE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsGE _ _)
    obtain ⟨W, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE
      (Plus.ι.obj ((t.truncLE d).obj K)) d
    let i : (t.truncLE d).obj K ≅ ((Plus.singleFunctor A 0).obj W)⟦-d⟧ :=
      Plus.ι.preimageIso (Y := (Plus.singleFunctor _ d).obj W) e ≪≫
        ((Plus.singleFunctors _).shiftIso (-d) d 0 (by lia)).symm.app W
    have hT := t.triangleLEGT_distinguished d K
    have : t.IsGE ((t.triangleLEGT d).obj K).obj₃ (d + 1) := t.isGE_truncGT_obj K d (d + 1)
    let f := (Plus.homologyFunctor A d).map ((t.triangleLEGT d).obj K).mor₁
    have : Mono f := (HomologySequence.mono_homologyMap_mor₁_iff _ (Plus.ι.map_distinguished _ hT)
      (d - 1) d (by lia)).2 (IsZero.eq_of_src
        (Plus.isZero_homology_of_isGE ((t.triangleLEGT d).obj K).obj₃ (d + 1) (d - 1) (by lia)) _ _)
    let j : W ≅ (Plus.homologyFunctor A d).obj ((t.triangleLEGT d).obj K).obj₁ :=
      ((singleFunctorCompHomologyFunctorIso A d).symm.app W ≪≫
        (homologyFunctor A d).mapIso e.symm :)
    have h₁ : ((t.triangleLEGT d).obj K).mor₁ = 0 := (cancel_epi i.inv).1
      ((h W (P.prop_of_mono (j.hom ≫ f) (hK d)) (-d) _).trans comp_zero.symm)
    obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₁ _ hT (𝟙 _) (by rw [h₁, Functor.map_zero, comp_zero])
    have : t.IsLE (((t.triangleLEGT d).obj K).obj₁⟦(1 : ℤ)⟧) (d - 1) :=
      t.isLE_shift ((t.truncLE d).obj K) d 1 (d - 1) (by lia)
    have h₂ : s = 0 := t.zero s (d - 1) (d + 1) (by lia)
    have h₃ : IsZero (((t.truncLE d).obj K)⟦(1 : ℤ)⟧) :=
      (IsZero.iff_id_eq_zero _).2 (hs.trans ((congrArg (· ≫ _) h₂).trans zero_comp))
    have h₄ : IsIso ((t.triangleLEGT d).obj K).mor₂ := (Triangle.isZero₁_iff_isIso₂ _ hT).1
      (((shiftFunctor _ (-1 : ℤ)).map_isZero h₃).of_iso
        ((shiftEquiv (Plus A) (1 : ℤ)).unitIso.app _))
    exact t.isGE_of_iso (asIso ((t.triangleLEGT d).obj K).mor₂).symm _
  obtain ⟨d, hd⟩ := K.property
  have key (n : ℕ) : K.IsGE (d + n) := by
    induction n with
    | zero => simpa using (K.isGE_ι_obj_iff d).1 hd
    | succ n ih => simpa [add_assoc] using step ih
  refine (IsZero.iff_id_eq_zero _).2 (isIsoZeroSelfEquiv _ ((Plus.isIso_iff _).2 fun i ↦ ?_))
  have := key (i + 1 - d).toNat
  have h := Plus.isZero_homology_of_isGE K (d + (i + 1 - d).toNat) i (by lia)
  exact ⟨0, h.eq_of_src _ _, h.eq_of_src _ _⟩

/-- A map of bounded below complexes is an isomorphism, if it is bijective on the maps from shifts
of single objects. -/
theorem isIso_of_bijective_single {X Y : Plus A} (f : X ⟶ Y) (h : ∀ (V : A) (n : ℤ),
    Function.Bijective fun g : ((Plus.singleFunctor A 0).obj V)⟦n⟧ ⟶ X ↦ g ≫ f) : IsIso f := by
  obtain ⟨C, p, δ, hT⟩ := distinguished_cocone_triangle f
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_homology ⊤ (fun _ ↦ trivial)
    fun V _ n g ↦ eq_zero_of_bijective_comp hT (h V) g)

variable [HasExt.{w} A] {B : Type*} [Category* B] [Abelian B] [HasExt.{w'} B] [HasDerivedCategory B]
  [EnoughInjectives B] {U : A ⥤ B} [U.Additive] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] {G : B ⥤ A} [G.Additive] (adj : U ⊣ G) {ι : Type} [Fintype ι]
  {M : ι → A} {N : B} {d : ι → ℕ} (x : ∀ i, Ext (U.obj (M i)) N (d i)) {s : ι → ℤ} {s' : ℤ}
  (hs : ∀ i, s i + d i = s')

/-- Classes of extensions as maps from images in the derived category. -/
def extBasis (i : ι) : U.mapDerivedPlus.obj (((Plus.singleFunctor A 0).obj (M i))⟦s i⟧) ⟶
    ((Plus.singleFunctor B 0).obj N)⟦s'⟧ :=
  (shiftSingleIso U (s i) (M i)).hom ≫ extShift (x i) (hs i)

omit [EnoughInjectives B] in
/-- A basis of the extensions of the image of one object is a basis of the maps from its shifts in
the derived category. -/
theorem existsUnique_extBasis {V : A} (h : ∀ n : ℕ, IsExtBasis U x V n) (n : ℤ)
    (z : U.mapDerivedPlus.obj (((Plus.singleFunctor A 0).obj V)⟦n⟧) ⟶
      ((Plus.singleFunctor B 0).obj N)⟦s'⟧) :
    ∃! y : ∀ i, ((Plus.singleFunctor A 0).obj V)⟦n⟧ ⟶ ((Plus.singleFunctor A 0).obj (M i))⟦s i⟧,
      ∑ i, U.mapDerivedPlus.map (y i) ≫ extBasis x hs i = z := by
  obtain ⟨z, rfl⟩ := (shiftSingleIso U n V).symm.homFromEquiv.surjective z
  obtain hn | hn := lt_or_ge s' n
  · have hy (i : ι) (y : ((Plus.singleFunctor A 0).obj V)⟦n⟧ ⟶
        ((Plus.singleFunctor A 0).obj (M i))⟦s i⟧) : y = 0 :=
      eq_zero_of_single_shift_lt (by have := hs i; lia) y
    refine ⟨0, ?_, fun y _ ↦ funext fun i ↦ hy i (y i)⟩
    rw [eq_zero_of_single_shift_lt hn z]
    simp
  obtain ⟨p, rfl⟩ := Int.le.dest hn
  obtain ⟨w, rfl⟩ := (bijective_extShift rfl).2 z
  have hs' {i : ι} (hi : d i ≤ p) : n + (p - d i : ℕ) = s i := by have := hs i; lia
  let E (y : ∀ i, d i ≤ p → Ext V (M i) (p - d i)) (i : ι) : ((Plus.singleFunctor A 0).obj V)⟦n⟧ ⟶
      ((Plus.singleFunctor A 0).obj (M i))⟦s i⟧ :=
    if hi : d i ≤ p then extShift (y i hi) (hs' hi) else 0
  have hE (y) : ∑ i, U.mapDerivedPlus.map (E y i) ≫ extBasis x hs i =
      (shiftSingleIso U n V).hom ≫ extShift (∑ i, extTerm U x i (y i)) rfl := by
    rw [extShift_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : d i ≤ p
    · rw [extTerm, dif_pos hi, show E y i = extShift (y i hi) (hs' hi) from dif_pos hi, extBasis,
        ← Category.assoc, map_extShift, Category.assoc, extShift_comp]
    · rw [extTerm, dif_neg hi, show E y i = 0 from dif_neg hi, extShift_zero, Functor.map_zero,
        zero_comp, comp_zero]
  have hS (y') : ∃ y, E y = y' := by
    refine ⟨fun i hi ↦ ((bijective_extShift (hs' hi)).2 (y' i)).choose, funext fun i ↦ ?_⟩
    by_cases hi : d i ≤ p
    · exact (dif_pos hi).trans ((bijective_extShift (hs' hi)).2 (y' i)).choose_spec
    · exact (dif_neg hi).trans (eq_zero_of_single_shift_lt (by have := hs i; lia) _).symm
  obtain ⟨y, hy, hu⟩ := h p w
  refine ⟨E y, (hE y).trans (by rw [hy]; rfl), fun y' hy' ↦ ?_⟩
  obtain ⟨y', rfl⟩ := hS y'
  exact congrArg E (hu y' ((bijective_extShift rfl).1
    ((cancel_epi (shiftSingleIso U n V).hom).1 ((hE y').symm.trans hy'))))

include adj in
/-- A basis of the extensions is a basis of the maps in the derived category. -/
theorem isImageBasis_extBasis (h : ∀ (X : A) (n : ℕ), IsExtBasis U x X n) :
    IsImageBasis U.mapDerivedPlus (extBasis x hs) :=
  (isImageBasis_iff_isIso adj.derivedPlus _).2 (isIso_of_bijective_single _ fun V n ↦
    (existsUnique_iff_bijective adj.derivedPlus _ _).1 (existsUnique_extBasis x hs (h V) n))

end FurtherNotions.WebsterWilliamson
