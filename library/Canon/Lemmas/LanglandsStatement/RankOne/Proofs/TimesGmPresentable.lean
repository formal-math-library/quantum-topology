import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionSlice
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.LanglandsStatement.RankOne.DegreePieceSplit
import Canon.Lemmas.LanglandsStatement.RankOne.PicardPoints.CurveCharts
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.DeRhamPresentable

/-!
# Presentable categories of D-modules on `J × B𝔾ₘ`

Along an injective map of algebras the degree of a line bundle on a curve does not change, so the
points of one degree descend to subalgebras of finite type as those of the Picard stack do.  So
D-modules on the part of one degree, and on `J × B𝔾ₘ` for the Jacobian `J`, are presentable.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.1.

## Main results

* `LanglandsStatement.RankOne.hasFibreDegree_of_injective`
* `LanglandsStatement.RankOne.exists_isPresentable_qcoh_deRham_degreePiece`
* `LanglandsStatement.RankOne.exists_isPresentable_qcoh_deRham_schemeTimesGm`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry AlgebraicGeometry ClassicalLanglands
open ClassicalLanglands.Picard AlgebraicGeometry.LineBundleTensor
open MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

/-- Let a fully faithful morphism reach all points with an injective map to the image of a point
`y`.  If the image descends to subalgebras of finite type, uniquely, then the descended points of
`y` form a filtered category. -/
theorem isFiltered_indexedOver_of_bijective {k : Type u} [CommRing k] {N M : ClassicalPrestack k}
    (ι : N.toBasedCategory ⥤ᵇ M.toBasedCategory)
    (hι : ∀ a b : N.obj, Function.Bijective (ι.map : (a ⟶ b) → (ι.obj a ⟶ ι.obj b)))
    (y : N.obj) [_root_.IsReduced (N.p.obj y)]
    (hlift : ∀ {b : M.obj} (φ : b ⟶ ι.obj y),
      Function.Injective (M.p.map φ) → ∃ a, ι.obj a = b)
    (hD : ∃ (b : M.obj) (φ : b ⟶ ι.obj y),
      Algebra.FiniteType k (M.p.obj b) ∧ Function.Injective (M.p.map φ))
    (hH : ∀ {a c : M.obj} (φ : a ⟶ ι.obj y) (ψ : c ⟶ ι.obj y),
      Algebra.FiniteType k (M.p.obj a) → Algebra.FiniteType k (M.p.obj c) →
        ∃ (d : M.obj) (χ : d ⟶ ι.obj y) (g : a ⟶ d) (h : c ⟶ d),
          Algebra.FiniteType k (M.p.obj d) ∧ Function.Injective (M.p.map χ) ∧
            g ≫ χ = φ ∧ h ≫ χ = ψ)
    (hE : ∀ {a d : M.obj} (χ : d ⟶ ι.obj y) (g g' : a ⟶ d),
      Function.Injective (M.p.map χ) → g ≫ χ = g' ≫ χ → g = g') :
    IsFiltered (ReducedPoints.IndexedOver N.p y) := by
  have hp : ∀ a : N.obj, M.p.obj (ι.obj a) = N.p.obj a := fun a => ι.w_obj a
  have hft : ∀ a : N.obj,
      Algebra.FiniteType k (M.p.obj (ι.obj a)) ↔ Algebra.FiniteType k (N.p.obj a) := fun a => by
    rw [hp]
  have hinj : ∀ {a b : N.obj} (φ : a ⟶ b),
      Function.Injective (M.p.map (ι.map φ)) ↔ Function.Injective (N.p.map φ) := fun {a b} φ => by
    have : M.p.IsHomLift (M.p.map (ι.map φ)) (ι.map φ) := IsHomLift.map _ _
    exact ⟨fun h => @ReducedPoints.injective_map_of_isHomLift _ _ N _ _ _ _ _ φ
        ((ι.isHomLift_iff _ _).1 this) h,
      fun h => @ReducedPoints.injective_map_of_isHomLift _ _ M _ _ _ _ _ (ι.map φ)
        ((ι.isHomLift_iff _ _).2 (IsHomLift.map N.p φ)) h⟩
  refine ReducedPoints.isFiltered_indexedOver _ ?_ (fun {a c} φ ψ ha hc _ _ => ?_)
    fun {a w} χ g g' hχ h => ?_
  · obtain ⟨b, φ, hb, hφ⟩ := hD
    obtain ⟨a, rfl⟩ := hlift φ hφ
    obtain ⟨φ, rfl⟩ := (hι a y).2 φ
    exact ⟨a, φ, (hft a).1 hb, (hinj φ).1 hφ⟩
  · obtain ⟨w, χ, g, h, hw, hχ, hg, hh⟩ := hH (ι.map φ) (ι.map ψ) ((hft a).2 ha) ((hft c).2 hc)
    obtain ⟨w, rfl⟩ := hlift χ hχ
    obtain ⟨χ, rfl⟩ := (hι w y).2 χ
    obtain ⟨g, rfl⟩ := (hι a w).2 g
    obtain ⟨h, rfl⟩ := (hι c w).2 h
    exact ⟨w, χ, g, h, (hft w).1 hw, (hinj χ).1 hχ,
      (hι a y).1 ((ι.map_comp g χ).trans hg), (hι c y).1 ((ι.map_comp h χ).trans hh)⟩
  · refine (hι a w).1 (hE (ι.map χ) _ _ ((hinj χ).2 hχ) ?_)
    rw [← ι.map_comp, h, ι.map_comp]

end DerivedGeometry.ClassicalPrestack

namespace AlgebraicGeometry.LineBundleTensor.ChartFamily

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] {F : E ⥤ Scheme.{u}}
  {H : CommAlgCat.{u} k ⥤ Eᵒᵖ} {C : TwoChartCurve k} (T : ChartFamily F H C)
  (hΦ : ∀ R, IsGroupoid ((points F H).obj R))

include T in
/-- The descended points of a fully faithful part of a stack of line bundles on two charts that
contains the descents of its points form filtered categories over reduced algebras. -/
theorem isFiltered_indexedOver_of_bijective {N : ClassicalPrestack k}
    (ι : N.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofPseudofunctor (points F H) hΦ).toBasedCategory)
    (hι : ∀ a b : N.obj, Function.Bijective (ι.map : (a ⟶ b) → (ι.obj a ⟶ ι.obj b)))
    (y : N.obj) [_root_.IsReduced (N.p.obj y)]
    (hlift : ∀ {b : (ClassicalPrestack.ofPseudofunctor (points F H) hΦ).obj} (φ : b ⟶ ι.obj y),
      Function.Injective ((ClassicalPrestack.ofPseudofunctor (points F H) hΦ).p.map φ) →
        ∃ a, ι.obj a = b) :
    IsFiltered (ReducedPoints.IndexedOver N.p y) :=
  ClassicalPrestack.isFiltered_indexedOver_of_bijective ι hι y hlift (T.exists_descend _)
    (fun φ ψ => T.exists_common_descend φ ψ) fun χ g g' => T.eq_of_comp_eq χ g g'

end AlgebraicGeometry.LineBundleTensor.ChartFamily

namespace LanglandsStatement.RankOne

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **A line bundle whose inverse image along an injective map of algebras has degree `d` has
degree `d`.** -/
theorem hasFibreDegree_of_injective {d : ℤ} {a b : (picardPrestack X).obj} (φ : a ⟶ b)
    (hφ : Function.Injective φ.base)
    (h : HasFibreDegree (X := X) (S := (algSpec _).obj (op b.base)) b.fiber.of.obj d) :
    HasFibreDegree (X := X) (S := (algSpec _).obj (op a.base)) a.fiber.of.obj d := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨n, e, deg, he, hd⟩ := C.exists_degree_idempotents (R := a.base) a.fiber.of
  have heq : ∀ (c : (picardPrestack X).obj) (_ : Nontrivial c.base) (ψ : a ⟶ c) (l : Fin n),
      ψ.base.hom (e l) = 1 →
        HasFibreDegree (X := X) (S := (algSpec _).obj (op c.base)) c.fiber.of.obj d → deg l = d :=
    fun c _ ψ l h1 hc => eq_of_hasFibreDegree
      ((hd l c.base ψ.base.hom h1).of_iso ((ObjectProperty.ι _).mapIso ψ.fiber.iso)) hc
  have key : ∀ l, e l ≠ 0 → deg l = d := fun l hl => by
    let t : b.base := φ.base.hom (e l)
    have ht : IsIdempotentElem t := (he.idem l).map φ.base.hom
    have : Nontrivial (Localization.Away t) := by
      rw [← not_subsingleton_iff_nontrivial,
        _root_.IsLocalization.subsingleton_iff (M := Submonoid.powers t)]
      rintro ⟨m, hm : t ^ m = 0⟩
      exact hl (hφ ((ht.eq_zero_of_isNilpotent ⟨m, hm⟩).trans (map_zero φ.base.hom).symm))
    have h1 : algebraMap b.base (Localization.Away t) t = 1 :=
      (IsIdempotentElem.iff_eq_one_of_isUnit
        (_root_.IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t)).1
          (ht.map (algebraMap b.base (Localization.Away t)))
    let f : b.base ⟶ CommAlgCat.of k (Localization.Away t) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k b.base (Localization.Away t))
    let c : (picardPrestack X).obj :=
      ⟨CommAlgCat.of k (Localization.Away t), ((picardPoints X).map f.toLoc).toFunctor.obj b.fiber⟩
    let m : b ⟶ c := { base := f, fiber := 𝟙 _ }
    refine heq c (inferInstanceAs (Nontrivial (Localization.Away t))) (φ ≫ m) l ?_
      (hasFibreDegree_of_hom m h)
    rw [show (φ ≫ m).base = φ.base ≫ f from rfl]
    exact h1
  refine (C.hasFibreDegree_iff a.fiber.of d).2 fun K _ _ _ _ => ?_
  have hsum : ∑ l, algebraMap a.base K (e l) = 1 := by rw [← map_sum, he.complete, map_one]
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hl1 : algebraMap a.base K (e l) = 1 :=
    (IsIdempotentElem.iff_eq_zero_or_one.1 ((he.idem l).map (algebraMap a.base K))).resolve_left hl
  have := (C.hasFibreDegree_iff _ _).1 (hd l K (IsScalarTower.toAlgHom k a.base K) hl1) K
  rw [key l fun h0 => hl (by rw [h0, map_zero])] at this
  refine Eq.trans (congrArg TwoChartCurve.BundleClass.euler ?_) this
  exact ((congrArg _ (C.bundleClass_pullback K a.fiber.of)).trans
    (TwoChartCurve.BundleClass.baseChange_baseChange K K _)).symm

variable (X)

/-- The points of one degree over an algebra form an essentially small groupoid. -/
theorem essentiallySmall_fiber_degreePiece (d : ℤ) (R : CommAlgCat.{u} k) :
    EssentiallySmall.{u} ((degreePiece X d).p.Fiber R) := by
  have := essentiallySmall_fiber_picardPrestack X R
  let I := Functor.Fiber.inducedFunctor
    (ClassicalPrestack.fiberInclusion_comp_eq (degreePieceι X d) R)
  have : I.Faithful := ⟨fun {a b} f g h =>
    Functor.Fiber.hom_ext ((bijective_degreePieceι_map d a.1 b.1).1 (congrArg (·.1) h))⟩
  have : I.Full := ⟨fun {a b} m => by
    obtain ⟨χ, hχ⟩ := (bijective_degreePieceι_map d a.1 b.1).2 m.1
    have : (degreePiece X d).p.IsHomLift (𝟙 R) χ := by
      rw [← (degreePieceι X d).isHomLift_iff, hχ]
      exact m.2
    exact ⟨⟨χ, this⟩, Functor.Fiber.hom_ext hχ⟩⟩
  exact essentiallySmall_of_fully_faithful I

/-- The descended points of a point of one degree over a reduced algebra form a filtered
category. -/
theorem isFiltered_indexedOver_degreePiece (d : ℤ) (y : (degreePiece X d).obj)
    [_root_.IsReduced ((degreePiece X d).p.obj y)] :
    IsFiltered (ReducedPoints.IndexedOver (degreePiece X d).p y) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let T := curveChartFamily C
  exact @ChartFamily.isFiltered_indexedOver_of_bijective _ _ _ _ _ _ _ T
    (isGroupoid_picardPoints X) _ (degreePieceι X d) (bijective_degreePieceι_map d) y ‹_›
    fun {b} φ hφ =>
      ⟨⟨b.base, ⟨b.fiber, hasFibreDegree_of_injective φ hφ y.fiber.property⟩⟩, rfl⟩

variable [CharZero k]

/-- **D-modules on the part of one degree of the Picard stack of a curve form a presentable
infinity-category.** -/
theorem exists_isPresentable_qcoh_deRham_degreePiece (d : ℤ) :
    ∃ h : Quasicategory (Prestack.QCoh (degreePiece X d).deRham : SSet.{u + 1}),
      @IsPresentable.{u} (Prestack.QCoh (degreePiece X d).deRham : SSet.{u + 1}) h :=
  (degreePiece X d).exists_isPresentable_qcoh_deRham (essentiallySmall_fiber_degreePiece X d)
    fun S _ hy => ReducedPoints.isContractible_conePoints_pointsProjection _
      (fun z hz => @isFiltered_indexedOver_degreePiece _ _ _ X _ d z hz)
      (ReducedPoints.sliceTarget S) hy

/-- **D-modules on `J × B𝔾ₘ` form a presentable infinity-category**, for a scheme `J`
representing the line bundles of degree zero on a curve up to those from the base. -/
theorem exists_isPresentable_qcoh_deRham_schemeTimesGm
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {J : Over (Spec (CommRingCat.of k))}
    (r : (picardDegreeFunctor x 0).RepresentableBy J) :
    ∃ h : Quasicategory (Prestack.QCoh (schemeTimesGm J).deRham : SSet.{u + 1}),
      @IsPresentable.{u} (Prestack.QCoh (schemeTimesGm J).deRham : SSet.{u + 1}) h := by
  obtain ⟨_, hP⟩ := exists_isPresentable_qcoh_deRham_degreePiece X 0
  obtain ⟨G, hG⟩ := exists_isEquivalence_dmodPullback_jacobian k X x r 0
  have := hG.1
  exact ⟨_, hG.isPresentable_iff.2 hP⟩

end LanglandsStatement.RankOne

end
