/-
The contraction of the resolved conifold and the complete curves in it.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.ZeroSection

/-!
# The contraction of the resolved conifold

A point of the total space of `O(-1)^n` over the projective line is a point of the line with `n`
vectors in the tautological line over it.  The coordinates of these vectors are functions on the
total space.  They map it to an affine space, and contract only the zero section.

## Main results

* `FurtherNotions.ConifoldContraction.exists_comp_zeroSection_iff`: the zero section is the locus where
  these functions vanish.
* `FurtherNotions.ConifoldContraction.exists_comp_or_exists_comp_zeroSection`: a map from a connected
  complete variety to the total space is constant or goes to the zero section.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits GromovWitten StatementNotions.GromovWitten
open ClassicalLanglands (restrictFun restrictFun_restrictFun restrictFun_self cocycleFormValue
  cocycleFormValue_spec cocycleSections)

namespace FurtherNotions.ConifoldContraction

open tautologicalSpace

variable (k : Type) [Field k] {n : Type}

/-- The coordinate `j` of the vector `l` at the points of the total space. -/
def vectorCoordinate (j : Fin 2) (l : n) : Γ((tautologicalSpace k n).left, ⊤) :=
  cocycleFormValue (iSup_preimage_standardChart (tautologicalSpace k n).hom)
    (isFormValues_coordinateValue (tautologicalSpace k n).hom j)
    (fibreSection (𝟙 (tautologicalSpace k n)) l)

/-- Over a standard chart it is a ratio of homogeneous coordinates times a fibre coordinate. -/
theorem restrictFun_vectorCoordinate (i j : Fin 2) (l : n) :
    restrictFun (le_top : (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i ≤ ⊤)
      (vectorCoordinate k j l) =
        (tautologicalSpace k n).hom.app _ (coordinateRatio k i j) * fibreCoordinate k n i l := by
  let p := (tautologicalSpace k n).hom
  have h := congrArg (restrictFun (le_inf le_top le_rfl : p ⁻¹ᵁ standardChart k i ≤
    ⊤ ⊓ p ⁻¹ᵁ standardChart k i)) (cocycleFormValue_spec (iSup_preimage_standardChart p)
      (isFormValues_coordinateValue p j) (fibreSection (𝟙 (tautologicalSpace k n)) l) i)
  rw [restrictFun_restrictFun, map_mul, restrictFun_restrictFun, restrictFun_self] at h
  refine h.trans ((mul_comm _ _).trans (congrArg (_ * ·) ?_))
  exact (congrArg (restrictFun (le_inf le_top le_rfl : p ⁻¹ᵁ standardChart k i ≤
    ⊤ ⊓ p ⁻¹ᵁ standardChart k i)) (component_fibreSection_id k n i l)).trans
      ((restrictFun_restrictFun _ _ _).trans (restrictFun_self _))

variable {k}

/-- The pulled back coordinates over a standard chart. -/
theorem restrictFun_appTop_vectorCoordinate {S : Scheme.{0}}
    (ψ : S ⟶ (tautologicalSpace k n).left) (i j : Fin 2) (l : n) :
    restrictFun (le_top : ψ ⁻¹ᵁ (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i ≤ ⊤)
      (ψ.appTop (vectorCoordinate k j l)) =
        ψ.app _ ((tautologicalSpace k n).hom.app _ (coordinateRatio k i j)) *
          ψ.app _ (fibreCoordinate k n i l) := by
  rw [← map_mul, ← restrictFun_vectorCoordinate]
  exact (ConcreteCategory.congr_hom (ψ.naturality (homOfLE le_top).op) _).symm

/-- The coordinates vanish on the zero section. -/
theorem zeroSection_vectorCoordinate (j : Fin 2) (l : n) :
    (zeroSection k n).appTop (vectorCoordinate k j l) = 0 := by
  refine Scheme.zero_of_zero_cover _ ((projectiveLine k).left.openCoverOfIsOpenCover
    (standardChart k) (.mk (iSup_standardChart_eq_top k))) fun (i : Fin 2) => ?_
  have h : (standardChart k i).ι.appTop ((zeroSection k n).appTop (vectorCoordinate k j l)) =
      (AffineSpace.homOfVector (𝟙 (standardChart k i).toScheme) 0).appTop
        ((chart k n i).appTop (vectorCoordinate k j l)) := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, ι_zeroSection]
  refine h.trans ?_
  have h1 : (chart k n i).appTop (vectorCoordinate k j l) =
      (chart k n i).appLE _ ⊤ (top_le_preimage k n i)
        ((tautologicalSpace k n).hom.app _ (coordinateRatio k i j)) * AffineSpace.coord _ l := by
    rw [← chart_fibreCoordinate, ← map_mul, ← restrictFun_vectorCoordinate, appLE_restrictFun]
    exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app (chart k n i) (U := ⊤)) _).symm
  rw [h1, map_mul, AffineSpace.homOfVector_appTop_coord, Pi.zero_apply, mul_zero]
  rfl

/-- A map for which the coordinates vanish has no vectors. -/
theorem fibreSection_eq_zero {T : Over (projectiveLine k).left} (ψ : T ⟶ tautologicalSpace k n)
    (h : ∀ (j : Fin 2) (l : n), ψ.left.appTop (vectorCoordinate k j l) = 0) (l : n) :
    fibreSection ψ l = 0 := by
  refine (Subtype.ext (funext fun i => ?_) : (show cocycleSections (fun i => T.hom ⁻¹ᵁ
    standardChart k i) (tautologicalTransition T.hom) ⊤ from fibreSection ψ l) = 0)
  have h0 : ψ.left.app _ (fibreCoordinate k n i l) = 0 := by
    have h1 := restrictFun_appTop_vectorCoordinate ψ.left i i l
    rwa [h, map_zero, coordinateRatio_self_eq_one, map_one, map_one, one_mul, eq_comm] at h1
  show ψ.left.appLE _ _ _ (fibreCoordinate k n i l) = 0
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, h0, map_zero]

/-- **The zero section is the fibre of the contraction**: a map to the total space factors through
it exactly when all coordinates of its vectors vanish. -/
theorem exists_comp_zeroSection_iff {S : Scheme.{0}} (ψ : S ⟶ (tautologicalSpace k n).left) :
    (∃ φ : S ⟶ (projectiveLine k).left, φ ≫ zeroSection k n = ψ) ↔
      ∀ (j : Fin 2) (l : n), ψ.appTop (vectorCoordinate k j l) = 0 := by
  have h0 (φ : S ⟶ (projectiveLine k).left) (j : Fin 2) (l : n) :
      (φ ≫ zeroSection k n).appTop (vectorCoordinate k j l) = 0 := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, zeroSection_vectorCoordinate, map_zero]
  refine ⟨?_, fun h => ⟨ψ ≫ (tautologicalSpace k n).hom, ?_⟩⟩
  · rintro ⟨φ, rfl⟩
    exact h0 φ
  · let T := Over.mk (ψ ≫ (tautologicalSpace k n).hom)
    let a : T ⟶ tautologicalSpace k n := Over.homMk ψ rfl
    let b : T ⟶ tautologicalSpace k n :=
      Over.homMk ((ψ ≫ (tautologicalSpace k n).hom) ≫ zeroSection k n) (by simp [T])
    exact congrArg (fun f => f.left) (tautologicalSpace.hom_ext fun l =>
      (fibreSection_eq_zero b (h0 _) l).trans (fibreSection_eq_zero a h l).symm : b = a)

/-- **The zero section is the only complete curve**: a map to the total space from a connected
reduced scheme that is proper over the field is constant or factors through the zero section. -/
theorem exists_comp_or_exists_comp_zeroSection [IsAlgClosed k] {C : Scheme.{0}}
    (ψ : C ⟶ (tautologicalSpace k n).left)
    [IsProper (ψ ≫ (tautologicalSpace k n).hom ≫ (projectiveLine k).hom)] [IsReduced C]
    [ConnectedSpace C] :
    (∃ x : Spec (CommRingCat.of k) ⟶ (tautologicalSpace k n).left,
      (ψ ≫ (tautologicalSpace k n).hom ≫ (projectiveLine k).hom) ≫ x = ψ) ∨
      ∃ φ : C ⟶ (projectiveLine k).left, φ ≫ zeroSection k n = ψ := by
  have hc : ∀ (j : Fin 2) (l : n), ∃ c : k, Scheme.Modules.baseToSections
      (ψ ≫ (tautologicalSpace k n).hom ≫ (projectiveLine k).hom) ⊤ c =
        ψ.appTop (vectorCoordinate k j l) := fun j l => Scheme.Modules.exists_baseToSections_eq _ _
  choose c hc using hc
  by_cases h : ∀ j l, c j l = 0
  · exact .inr ((exists_comp_zeroSection_iff ψ).2 fun j l => by rw [← hc, h, map_zero])
  left
  push Not at h
  obtain ⟨j, l, h⟩ := h
  -- the image lies in an affine chart
  have hj : Set.range ψ ⊆ Set.range (chart k n j) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_preimage_standardChart
      (ψ ≫ (tautologicalSpace k n).hom)).ge (TopologicalSpace.Opens.mem_top y))
    have hu : IsUnit (ψ.app _ ((tautologicalSpace k n).hom.app _ (coordinateRatio k i j))) := by
      refine isUnit_of_mul_isUnit_left (y := ψ.app _ (fibreCoordinate k n i l)) ?_
      rw [← restrictFun_appTop_vectorCoordinate, ← hc]
      have h1 := (IsUnit.mk0 _ h).map (Scheme.Modules.baseToSections
        (ψ ≫ (tautologicalSpace k n).hom ≫ (projectiveLine k).hom) ⊤).hom
      exact h1.map (restrictFun le_top)
    have hy : ψ y ∈ (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k j := by
      have h1 : y ∈ C.basicOpen (ψ.app _ ((tautologicalSpace k n).hom.app _
        (coordinateRatio k i j))) := (C.basicOpen_of_isUnit hu).ge hi
      rw [← Scheme.preimage_basicOpen, ← Scheme.preimage_basicOpen,
        basicOpen_coordinateRatio_eq] at h1
      exact h1.2
    rwa [preimage_standardChart] at hy
  let f := ψ ≫ (tautologicalSpace k n).hom ≫ (projectiveLine k).hom
  let a := IsOpenImmersion.lift (chart k n j) ψ hj
  have ha : a ≫ chart k n j = ψ := IsOpenImmersion.lift_fac _ _ _
  have : IsAffine (standardChart k j) := isAffineOpen_standardChart k j
  -- the functions on the curve are the constants
  have : IsIso f.appTop := by
    have : Nonempty (⊤ : C.Opens) := ⟨⟨Classical.arbitrary C, trivial⟩⟩
    have h1 : Function.Bijective (Scheme.Modules.baseToSections f ⊤).hom :=
      ⟨(Scheme.Modules.baseToSections f ⊤).hom.injective,
        fun x => Scheme.Modules.exists_baseToSections_eq f x⟩
    have h2 : Scheme.Modules.baseToSections f ⊤ = (Scheme.ΓSpecIso _).inv ≫ f.appTop := by
      rw [Scheme.Modules.baseToSections]
      exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (C.presheaf.map_id _)).trans (Category.comp_id _))
    have := (ConcreteCategory.isIso_iff_bijective _).2 h1
    rw [h2] at this
    exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (CommRingCat.of k)).inv f.appTop
  refine ⟨(Spec (CommRingCat.of k)).toSpecΓ ≫ Spec.map (a.appTop ≫ inv f.appTop) ≫
    inv (𝔸(n; standardChart k j)).toSpecΓ ≫ chart k n j, ?_⟩
  show f ≫ _ = _
  rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp_assoc, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, ← Scheme.toSpecΓ_naturality_assoc, IsIso.hom_inv_id_assoc, ha]

end FurtherNotions.ConifoldContraction
