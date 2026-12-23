import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.LanglandsStatement.StackLine.Operations
import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceUniversal
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SquareRootGerbe

/-!
# D-modules fixed by `-1` descend from the gerbe of square roots

The trivialisations of a line at the points of a prestack form a prestack over it, reached Zariski
locally by every point, on which the line is trivial, and the gerbe of square roots pulls back to
the gerbe of that trivial line.  Universal arrows to pullback from the prestack are kept by this
base change, and pullback to the base change detects isomorphisms.  So an arrow out of a D-module
fixed by `-1` universal to pullback from the prestack is an isomorphism, and universal arrows
further down factor through it.

## Main results

* `LanglandsTheory.isIso_of_isUniversalArrowTo_squareRootGerbeProj`: **descent**;
* `LanglandsTheory.exists_descended_universalArrow`: universal arrows to a composite.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat LanglandsStatement
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo)

namespace LanglandsTheory

section Trivialisations

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} (L : StackLine X)

/-- The trivialisations of a line at points: the vectors whose multiples are all vectors. -/
def trivialisations : X.obj ⥤ Type u where
  obj a := {v : L.module a // Submodule.span (X.p.obj a) {v} = ⊤}
  map {a b} φ := TypeCat.ofHom fun v => (⟨L.map φ v.1, top_unique (L.span_range_map φ ▸
    Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (v.2 ▸ Submodule.mem_top (x := x))
      exact Submodule.mem_span_singleton.2 ⟨_, (L.map_smul φ r v.1).symm⟩))⟩ :
    {v : L.module b // Submodule.span (X.p.obj b) {v} = ⊤})
  map_id a := ConcreteCategory.hom_ext _ _ fun v => Subtype.ext (L.map_id a v.1)
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun v => Subtype.ext (L.map_comp φ ψ v.1)

/-- The prestack of trivialisations of a line. -/
abbrev trivialisationPrestack : ClassicalPrestack k := elementsPrestack X (trivialisations L)

/-- The line on the prestack of its trivialisations. -/
abbrev trivialisedLine : StackLine (trivialisationPrestack L) :=
  L.pullback (elementsProj X (trivialisations L))

/-- It is trivial, by the universal trivialisation. -/
def universalTrivialisation :
    StackLine.Iso (StackLine.trivial (trivialisationPrestack L)) (trivialisedLine L) where
  app a :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton (X.p.obj a.1) (L.module a.1) a.2.1)
      ⟨fun r s h => smul_left_injective_of_span_eq_top a.2.2 h,
        fun y => Submodule.mem_span_singleton.1
          ((show Submodule.span (X.p.obj a.1) {a.2.1} = ⊤ from a.2.2).ge Submodule.mem_top)⟩ :
      X.p.obj a.1 ≃ₗ[X.p.obj a.1] L.module a.1)
  naturality {a b} φ r := by
    change (X.p.map φ.1).hom (show X.p.obj a.1 from r) • b.2.1 =
      L.map φ.1 ((show X.p.obj a.1 from r) • a.2.1)
    rw [L.map_smul]
    exact congrArg (_ • ·) (congrArg Subtype.val φ.2).symm

/-- The gerbe of the trivialised line, in the gerbe of the line. -/
abbrev trivialisedGerbeMap :
    (squareRootGerbe (trivialisedLine L)).toBasedCategory ⥤ᵇ
      (squareRootGerbe L).toBasedCategory :=
  squareRootGerbeMap (elementsProj X (trivialisations L)) (StackLine.Iso.refl _)

/-- A root of the trivialised line is a root of the line at a point with a trivialisation. -/
def trivialisedRoots : SquareRootPoint (trivialisedLine L) ⥤
    ((squareRootGerbeProj L).toFunctor ⋙ trivialisations L).Elements where
  obj P := ⟨(trivialisedGerbeMap L).obj P, P.point.2⟩
  map m := CategoryOfElements.homMk _ _ ((trivialisedGerbeMap L).map m) m.point.2
  map_id _ := CategoryOfElements.ext _ _ _ ((trivialisedGerbeMap L).map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ ((trivialisedGerbeMap L).map_comp _ _)

/-- A root of the line at a point with a trivialisation, as a root of the trivialised line. -/
def rootsWithTrivialisation : ((squareRootGerbeProj L).toFunctor ⋙ trivialisations L).Elements ⥤
    SquareRootPoint (trivialisedLine L) where
  obj Q :=
    let P : SquareRootPoint L := Q.1
    { point := ⟨P.point, Q.2⟩
      root := P.root
      invertible := P.invertible
      square := P.square
      square_surjective := P.square_surjective }
  map {Q Q'} m :=
    let μ : SquareRootPoint.Hom Q.1 Q'.1 := m.1
    { point := CategoryOfElements.homMk _ _ μ.point m.2
      root := μ.root
      root_smul := μ.root_smul
      span_range_root := μ.span_range_root
      map_square := μ.map_square }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The gerbe pulled back to the trivialisations is that of the trivialised line. -/
theorem isPullback_pointsMap_trivialisedGerbeMap :
    IsPullback (pointsMap (trivialisedGerbeMap L))
      (pointsMap (squareRootGerbeProj (trivialisedLine L))) (pointsMap (squareRootGerbeProj L))
      (pointsMap (elementsProj X (trivialisations L))) := by
  have h₁ : trivialisedRoots L ⋙ rootsWithTrivialisation L = 𝟭 _ :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
      heq_of_eq (SquareRootPoint.Hom.ext rfl rfl)
  have h₂ : rootsWithTrivialisation L ⋙ trivialisedRoots L = 𝟭 _ :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl
  let i : (nerve (SquareRootPoint (trivialisedLine L)) : SSet.{u + 1}) ≅
      nerve ((squareRootGerbeProj L).toFunctor ⋙ trivialisations L).Elements :=
    { hom := nerveMap (trivialisedRoots L)
      inv := nerveMap (rootsWithTrivialisation L)
      hom_inv_id := congrArg nerveMap h₁
      inv_hom_id := congrArg nerveMap h₂ }
  exact (InfinityCat.isPullback_nerve_elementsBaseMap (squareRootGerbeProj L).toFunctor
    (trivialisations L)).of_iso i.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (Iso.inv_hom_id_assoc i _).symm)
      ((Category.comp_id _).trans (Iso.inv_hom_id_assoc i _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Zariski locally every square root is one at a point with a trivialisation. -/
theorem exists_smooth_reach_trivialisedGerbeMap (Q : (squareRootGerbe L).obj)
    (q : PrimeSpectrum ((squareRootGerbe L).p.obj Q)) :
    ∃ (z : (squareRootGerbe (trivialisedLine L)).obj) (b : (squareRootGerbe L).obj) (m : Q ⟶ b),
      Nonempty ((trivialisedGerbeMap L).obj z ⟶ b) ∧
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
      q ∈ Set.range (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) := by
  change SquareRootPoint L at Q
  change PrimeSpectrum (X.p.obj Q.point) at q
  obtain ⟨y, ψ, hψ⟩ := exists_dual_apply_notMem (M := L.module Q.point) q
  obtain ⟨Q₁, μ, e₁, hμ⟩ := Q.exists_lift_iso (CommAlgCat.ofHom (IsScalarTower.toAlgHom k
    (X.p.obj Q.point) (Localization.Away (ψ y))))
  have hu : IsUnit ((X.p.map μ.point).hom (ψ y)) := by
    rw [hμ]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (ψ y)) (ψ y)).map
      e₁.hom.hom.toRingHom
  let v : (trivialisations L).obj Q₁.point := ⟨L.map μ.point y,
    span_singleton_eq_top (σ := (X.p.map μ.point).hom.toRingHom) _ (L.map_smul μ.point)
      (L.span_range_map μ.point) y ψ hu⟩
  let r := (CommAlgCat.algEquivOfIso e₁).toRingEquiv
  refine ⟨(rootsWithTrivialisation L).obj ⟨Q₁, v⟩, Q₁, μ, ⟨𝟙 Q₁⟩, ?_, ?_⟩
  · change (X.p.map μ.point).hom.toRingHom.Smooth
    rw [hμ]
    exact ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
      (RingHom.Etale.respectsIso.1 (algebraMap _ _) r
        (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (ψ y))))).2
  · obtain ⟨q', hq'⟩ : q ∈ Set.range
        (PrimeSpectrum.comap (algebraMap (X.p.obj Q.point) (Localization.Away (ψ y)))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ (ψ y)]
      exact hψ
    refine ⟨PrimeSpectrum.comap r.symm.toRingHom q', ?_⟩
    change PrimeSpectrum.comap (X.p.map μ.point).hom.toRingHom _ = q
    rw [hμ]
    refine Eq.trans ?_ hq'
    exact (PrimeSpectrum.comap_comp_apply _ _ _).symm.trans (congrArg
      (fun f => PrimeSpectrum.comap f q') (RingHom.ext fun x => r.symm_apply_apply _))

end Trivialisations

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  [Quasicategory (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})]
  (hX : ∀ x : X.obj, IsReduced (X.p.obj x) → ∃ v : X.obj, Nonempty (v ⟶ x) ∧
    Algebra.FiniteType k (X.p.obj v) ∧ IsReduced (X.p.obj v))

include hX in
/-- **D-modules fixed by `-1` descend**: an arrow out of one universal to pullback from the
prestack is an isomorphism. -/
theorem isIso_of_isUniversalArrowTo_squareRootGerbeProj
    {M : qcohHo.obj (op (squareRootGerbe L).deRham)}
    (hM : ((squareRootGerbe L).hoCentre (gerbeCentre L)).app M = 𝟙 M)
    {N : qcohHo.obj (op X.deRham)}
    {η : M ⟶ (sheafPullback (deRhamMap (squareRootGerbeProj L))).obj N}
    (hη : (sheafPullback (deRhamMap (squareRootGerbeProj L))).IsUniversalArrowTo η) : IsIso η := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := Prestack.quasicategory_qcoh (squareRootGerbe (trivialisedLine L)).deRham
  let G := trivialisedGerbeMap L
  let s := elementsProj X (trivialisations L)
  let p' := squareRootGerbeProj (trivialisedLine L)
  have w : deRhamMap G ≫ deRhamMap (squareRootGerbeProj L) = deRhamMap p' ≫ deRhamMap s :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
  have hsq := isPullback_points_deRhamMap (isPullback_pointsMap_trivialisedGerbeMap L) w
  have hk : (sheafPullback (deRhamMap p')).IsUniversalArrowTo _ :=
    isKeptUniversal_of_isPullback_right
      (LanglandsSpectral.isUniversallyLeftAdjointable_deRhamMap_squareRootGerbeProj L hX)
      (leftFibrations_points_deRhamMap s (leftFibrations_pointsMap_elementsProj _ _)) hsq w hη
  have hM' : ((squareRootGerbe (trivialisedLine L)).hoCentre
      (gerbeCentre (trivialisedLine L))).app ((sheafPullback (deRhamMap G)).obj M) = 𝟙 _ := by
    rw [← sheafPullback_map_hoCentre_app G (gerbeCentre (trivialisedLine L)) (gerbeCentre L)
      (fun P => SquareRootPoint.Hom.ext rfl rfl) M, hM]
    exact CategoryTheory.Functor.map_id _ _
  have := isIso_of_isUniversalArrowTo_of_trivialisation (universalTrivialisation L) hM' hk
  have : IsIso ((sheafPullback (deRhamMap G)).map η) :=
    IsIso.of_isIso_comp_right _ (eqToHom (CategoryTheory.Functor.congr_obj
      (Prestack.sheafPullback_square w) N))
  have : (sheafPullback (deRhamMap G)).ReflectsIsomorphisms :=
    (isConservative_dmodPullback_of_reached G
      fun Q _ q => exists_smooth_reach_trivialisedGerbeMap L Q q).reflectsIsomorphisms_hoFunctor
  exact isIso_of_reflects_iso η (sheafPullback (deRhamMap G))

include hX in
/-- **Universal arrows out of fixed D-modules factor through the prestack**: such a D-module is
pulled back from the prestack, and an arrow universal to pullback along a composite is pulled
back from a universal one. -/
theorem exists_descended_universalArrow {B : Prestack k} (π₀ : X.deRham ⟶ B)
    {M : qcohHo.obj (op (squareRootGerbe L).deRham)} {N : qcohHo.obj (op B)}
    {η : M ⟶ (sheafPullback (deRhamMap (squareRootGerbeProj L) ≫ π₀)).obj N}
    (hη : (sheafPullback (deRhamMap (squareRootGerbeProj L) ≫ π₀)).IsUniversalArrowTo η)
    (hM : ((squareRootGerbe L).hoCentre (gerbeCentre L)).app M = 𝟙 M) :
    ∃ (M₀ : qcohHo.obj (op X.deRham))
      (i : M ≅ (sheafPullback (deRhamMap (squareRootGerbeProj L))).obj M₀)
      (η₀ : M₀ ⟶ (sheafPullback π₀).obj N), (sheafPullback π₀).IsUniversalArrowTo η₀ ∧
        η = i.hom ≫ (sheafPullback (deRhamMap (squareRootGerbeProj L))).map η₀ ≫
          eqToHom (CategoryTheory.Functor.congr_obj
            (sheafPullback_comp (deRhamMap (squareRootGerbeProj L)) π₀) N).symm := by
  let p := deRhamMap (squareRootGerbeProj L)
  have hc := sheafPullback_comp p π₀
  obtain ⟨M₀, σ, hσ, -⟩ :=
    (LanglandsSpectral.isUniversallyLeftAdjointable_deRhamMap_squareRootGerbeProj L
      hX).exists_isKeptUniversal (isEquivalence_toAnimated k) M
  have := isIso_of_isUniversalArrowTo_squareRootGerbeProj hX hM hσ
  obtain ⟨η₀, hη₀ : σ ≫ (sheafPullback p).map η₀ =
    η ≫ eqToHom (CategoryTheory.Functor.congr_obj hc N)⟩ :=
      (hσ _).2 (η ≫ eqToHom (CategoryTheory.Functor.congr_obj hc N))
  refine ⟨M₀, asIso σ, η₀, ?_, ?_⟩
  · refine (Functor.IsUniversalArrowTo.comp_iff hσ η₀).1 ?_
    rw [hη₀]
    simpa using (Functor.IsUniversalArrowTo.comp_iso_iff (eqToIso hc) η).2 hη
  · rw [asIso_hom, ← Category.assoc, hη₀]
    simp

end LanglandsTheory

end
