import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartDescent
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Stack.Fibred
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexedPointsFiltered
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Points of `Bun_{N,F}` descend to subalgebras of finite type

When `F` has sections on two charts the points of `Bun_{N,F}` over an algebra are double cosets
of points of the radical on the charts.  These form an essentially small groupoid, and the points
and arrows inject along injective maps of algebras and come from subalgebras of finite type.  So
the points with a morphism to a given point over a reduced algebra form a filtered category.

## Main results

* `LanglandsStatement.BunUnipotentPoint.essentiallySmall_fiber`: small groupoids of points.
* `LanglandsStatement.BunUnipotentPoint.isFiltered_indexedOver`: filtered descended points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
open BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra

namespace LanglandsStatement.BunUnipotentPoint

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} [CharZero k]
  [Algebra.FiniteType k H] [DecidableEq X] {deg : X →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts X C F R₀ R₁ R a₀ a₁)
  (π : Presentation (BunFixedTorus.toBase (P := P) (C := C) (F := F))
    (P.radicalCospan a₀ a₁ c.point))

omit [Algebra.FiniteType k H] [CharZero k] [DecidableEq X] in
/-- Every point is a point of the presentation, over the identity. -/
theorem exists_obj_iso (a : BunUnipotentPoint P C F) :
    ∃ (g : (P.radicalCospan a₀ a₁ c.point).M.obj a.borel.algebra)
      (φ : π.obj a.borel.algebra g ≅ fixedBundle a),
      φ.hom.bundle.base = eqToHom (π.obj_base a.borel.algebra g) := by
  obtain ⟨g, φ, hφ, _⟩ := π.exists_point (x := fixedBundle a)
    (Iso.refl (affineBase a.borel.algebra))
  exact ⟨g, asIso φ, hφ.trans (Category.comp_id _)⟩

omit [CharZero k] [DecidableEq X] in
/-- The subalgebras of finite type over which an arrow and a map of algebras are defined. -/
theorem exists_subalgebra_descend {A A' : CommAlgCat.{u} k} [Algebra.FiniteType k A'] (f : A' ⟶ A)
    (q : (P.radicalCospan a₀ a₁ c.point).L.obj A × (P.radicalCospan a₀ a₁ c.point).R.obj A) :
    ∃ S₀ : ReducedPoints.FGSubalgebra A, ∀ S : Subalgebra k A, S₀.1 ≤ S →
      ∃ (f' : A' ⟶ CommAlgCat.of k S)
        (q' : (P.radicalCospan a₀ a₁ c.point).L.obj (CommAlgCat.of k S) ×
          (P.radicalCospan a₀ a₁ c.point).R.obj (CommAlgCat.of k S)),
        f' ≫ CommAlgCat.ofHom S.val = f ∧
          (P.radicalCospan a₀ a₁ c.point).mapArrow (CommAlgCat.ofHom S.val) q' = q := by
  have : Algebra.FiniteType k (H ⧸ P.radical) :=
    .of_surjective (Ideal.Quotient.mkₐ k P.radical) (Ideal.Quotient.mkₐ_surjective k P.radical)
  obtain ⟨⟨S₁, h₁⟩, d₁⟩ := exists_chartPoints_descend (H ⧸ P.radical) R₀ q.1
  obtain ⟨⟨S₂, h₂⟩, d₂⟩ := exists_chartPoints_descend (H ⧸ P.radical) R₁ q.2
  have h₃ : f.hom.range.FG := (Subalgebra.fg_iff_finiteType _).mpr
    (Algebra.FiniteType.of_surjective f.hom.rangeRestrict f.hom.rangeRestrict_surjective)
  refine ⟨⟨f.hom.range ⊔ (S₁ ⊔ S₂), h₃.sup (h₁.sup h₂)⟩, fun S hS => ?_⟩
  obtain ⟨l, hl⟩ := d₁ S ((le_sup_left.trans le_sup_right).trans hS)
  obtain ⟨m, hm⟩ := d₂ S ((le_sup_right.trans le_sup_right).trans hS)
  exact ⟨CommAlgCat.ofHom (f.hom.codRestrict S fun x => hS (le_sup_left (a := f.hom.range) ⟨x, rfl⟩)),
    (l, m), CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl), Prod.ext hl hm⟩

include hA hinj hr π in
/-- **The points over an algebra form an essentially small groupoid.** -/
theorem essentiallySmall_fiber (A : CommAlgCat.{u} k) :
    EssentiallySmall.{u} ((bunUnipotentStack P C F).p.Fiber A) := by
  choose T v hv E w hw φ hφ using exists_presented hA hinj hr c π A
  let a : (P.radicalCospan a₀ a₁ c.point).M.obj A → BunUnipotentPoint P C F := fun g =>
    ⟨⟨A, T g⟩, v g, hv g, E g, w g, hw g⟩
  let pt : (P.radicalCospan a₀ a₁ c.point).M.obj A →
      Skeleton ((bunUnipotentStack P C F).p.Fiber A) :=
    fun g => toSkeleton (Functor.Fiber.mk (p := (bunUnipotentStack P C F).p) (a := a g) rfl)
  refine (essentiallySmall_iff _).mpr ⟨small_of_surjective (f := pt) fun x => ?_, inferInstance⟩
  obtain ⟨⟨b, hb⟩, rfl⟩ := Quotient.exists_rep x
  change (BunUnipotentPoint.borel b).algebra = A at hb
  subst hb
  obtain ⟨g, ψ, hψ⟩ := exists_obj_iso c π b
  obtain ⟨m, hm, -⟩ := exists_hom_of_arrow hA hinj hr c π (y := a g) (y' := b) (φ g) ψ (hφ g) hψ
    (𝟙 _) 1 (by rw [map_id_apply]; exact carries_one g)
  have h₁ : (BunUnipotentPoint.toAlgebra P C F).IsHomLift (𝟙 b.borel.algebra) m := by
    rw [← hm]
    exact IsHomLift.map (toAlgebra P C F) m
  have : IsIso ((toAlgebra P C F).map m) := by
    change IsIso m.borel.map
    rw [hm]
    infer_instance
  have : IsIso m :=
    have := isStronglyCocartesian m
    Functor.IsStronglyCocartesian.isIso_of_base_isIso (toAlgebra P C F) ((toAlgebra P C F).map m) m
  have h₁' : (BunUnipotentPoint.toAlgebra P C F).IsHomLift (𝟙 b.borel.algebra) (asIso m).hom := h₁
  have h₂ := IsHomLift.lift_id_inv (BunUnipotentPoint.toAlgebra P C F) b.borel.algebra (asIso m)
  exact ⟨g, Quotient.sound ⟨⟨⟨m, h₁⟩, ⟨(asIso m).inv, h₂⟩,
    Functor.Fiber.hom_ext (asIso m).hom_inv_id, Functor.Fiber.hom_ext (asIso m).inv_hom_id⟩⟩⟩

include hA hinj hr in
/-- A descended point of the presentation maps to the point, over the inclusion. -/
theorem exists_hom_of_descend {y : BunUnipotentPoint P C F}
    {gy : (P.radicalCospan a₀ a₁ c.point).M.obj y.borel.algebra}
    {ψy : π.obj y.borel.algebra gy ≅ fixedBundle y}
    (hy : ψy.hom.bundle.base = eqToHom (π.obj_base y.borel.algebra gy))
    (S : Subalgebra k y.borel.algebra)
    (g' : (P.radicalCospan a₀ a₁ c.point).M.obj (CommAlgCat.of k S))
    (h : (P.radicalCospan a₀ a₁ c.point).M.map (CommAlgCat.ofHom S.val) g' = gy) :
    ∃ (T : SchemeTorsor P.borelGroup (C ⊗ affineBase (CommAlgCat.of k S))) (v : T.tot ⟶ F.tot)
      (hv : InducesTorusTorsor (fst C _) T F v)
      (E : SchemeTorsor P.ambientGroup (C ⊗ affineBase (CommAlgCat.of k S))) (w : T.tot ⟶ E.tot)
      (hw : InducesGroupTorsor (𝟙 _) T E w)
      (χ : (⟨⟨CommAlgCat.of k S, T⟩, v, hv, E, w, hw⟩ : BunUnipotentPoint P C F) ⟶ y)
      (θ : π.obj _ g' ≅ fixedBundle ⟨⟨CommAlgCat.of k S, T⟩, v, hv, E, w, hw⟩)
      (h₁ : (P.radicalCospan a₀ a₁ c.point).Carries gy
        ((P.radicalCospan a₀ a₁ c.point).M.map (CommAlgCat.ofHom S.val) g') 1),
      θ.hom.bundle.base = eqToHom (π.obj_base _ g') ∧ χ.borel.map = CommAlgCat.ofHom S.val ∧
        bundleMap χ = ψy.inv ≫ π.arrow (CommAlgCat.ofHom S.val) 1 h₁ ≫ θ.hom := by
  have h₁ : (P.radicalCospan a₀ a₁ c.point).Carries gy
      ((P.radicalCospan a₀ a₁ c.point).M.map (CommAlgCat.ofHom S.val) g') 1 :=
    h.symm ▸ carries_one gy
  obtain ⟨T, v, hv, E, w, hw, θ, hθ⟩ := exists_presented hA hinj hr c π (CommAlgCat.of k S) g'
  obtain ⟨χ, hχ, eχ⟩ := exists_hom_of_arrow hA hinj hr c π
    (y := ⟨⟨CommAlgCat.of k S, T⟩, v, hv, E, w, hw⟩) (y' := y) θ ψy hθ hy
    (CommAlgCat.ofHom S.val) 1 h₁
  exact ⟨T, v, hv, E, w, hw, χ, θ, h₁, hθ, hχ, eχ⟩

include hA hinj hr π in
/-- Two points over algebras of finite type with morphisms to `y` map to a third one over a
subalgebra of finite type. -/
theorem exists_common_descend {y a b : BunUnipotentPoint P C F} (φ : a ⟶ y) (ψ : b ⟶ y)
    [Algebra.FiniteType k a.borel.algebra] [Algebra.FiniteType k b.borel.algebra] :
    ∃ (e : BunUnipotentPoint P C F) (χ : e ⟶ y) (la : a ⟶ e) (lb : b ⟶ e),
      Algebra.FiniteType k e.borel.algebra ∧ Function.Injective χ.borel.map ∧
        la ≫ χ = φ ∧ lb ≫ χ = ψ := by
  have : Algebra.FiniteType k (H ⧸ P.radical) :=
    .of_surjective (Ideal.Quotient.mkₐ k P.radical) (Ideal.Quotient.mkₐ_surjective k P.radical)
  obtain ⟨gy, ψy, hy⟩ := exists_obj_iso c π y
  obtain ⟨S₁, hS₁⟩ := exists_chartPoints_descend (H ⧸ P.radical) R gy
  obtain ⟨ga, ψa, hψa⟩ := exists_obj_iso c π a
  obtain ⟨gb, ψb, hψb⟩ := exists_obj_iso c π b
  obtain ⟨qa, hqa, ea⟩ := exists_arrow_of_hom π ψa ψy hψa hy φ
  obtain ⟨qb, hqb, eb⟩ := exists_arrow_of_hom π ψb ψy hψb hy ψ
  obtain ⟨S₂, hS₂⟩ := exists_subalgebra_descend c φ.borel.map qa
  obtain ⟨S₃, hS₃⟩ := exists_subalgebra_descend c ψ.borel.map qb
  let S : Subalgebra k y.borel.algebra := S₁.1 ⊔ (S₂.1 ⊔ S₃.1)
  let j : CommAlgCat.of k S ⟶ y.borel.algebra := CommAlgCat.ofHom S.val
  obtain ⟨g', hg'⟩ := hS₁ S le_sup_left
  obtain ⟨fa, qa', efa, eqa⟩ := hS₂ S (le_sup_left.trans le_sup_right)
  obtain ⟨fb, qb', efb, eqb⟩ := hS₃ S (le_sup_right.trans le_sup_right)
  obtain ⟨T, v, hv, E, w, hw, χ, θ, h₁, hθ, hχ, eχ⟩ :=
    exists_hom_of_descend hA hinj hr c π hy S g' hg'
  have key : ∀ {z : BunUnipotentPoint P C F}
      {gz : (P.radicalCospan a₀ a₁ c.point).M.obj z.borel.algebra}
      {ψz : π.obj z.borel.algebra gz ≅ fixedBundle z}
      (_ : ψz.hom.bundle.base = eqToHom (π.obj_base z.borel.algebra gz)) (m : z ⟶ y)
      (f : z.borel.algebra ⟶ CommAlgCat.of k S)
      (q : (P.radicalCospan a₀ a₁ c.point).L.obj y.borel.algebra ×
        (P.radicalCospan a₀ a₁ c.point).R.obj y.borel.algebra)
      (q' : (P.radicalCospan a₀ a₁ c.point).L.obj (CommAlgCat.of k S) ×
        (P.radicalCospan a₀ a₁ c.point).R.obj (CommAlgCat.of k S))
      (hq : (P.radicalCospan a₀ a₁ c.point).Carries gy
        ((P.radicalCospan a₀ a₁ c.point).M.map m.borel.map gz) q),
      bundleMap m = ψy.inv ≫ π.arrow m.borel.map q hq ≫ ψz.hom →
      f ≫ j = m.borel.map → (P.radicalCospan a₀ a₁ c.point).mapArrow j q' = q →
      ∃ l : z ⟶ ⟨⟨CommAlgCat.of k S, T⟩, v, hv, E, w, hw⟩, l ≫ χ = m := by
    intro z gz ψz hψz m f q q' hq em ef eq'
    have hinj' : Function.Injective ((P.radicalCospan a₀ a₁ c.point).M.map j) :=
      chartPoints_map_injective (H ⧸ P.radical) R j Subtype.val_injective
    have hc : (P.radicalCospan a₀ a₁ c.point).Carries g'
        ((P.radicalCospan a₀ a₁ c.point).M.map f gz) q' := by
      refine hinj' ?_
      subst eq'
      refine ((map_mul _ _ _).trans (congrArg₂ (· * ·) (app_map _ j _).symm hg')).trans
        (Eq.trans hq ?_)
      refine Eq.symm ((map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (app_map _ j _).symm))
      exact (map_map _ f j gz).trans
        (congrArg (fun v => (P.radicalCospan a₀ a₁ c.point).M.map v gz) ef)
    obtain ⟨l, -, hl⟩ := exists_hom_of_arrow hA hinj hr c π (y := z)
      (y' := ⟨⟨CommAlgCat.of k S, T⟩, v, hv, E, w, hw⟩) ψz θ hψz hθ f q' hc
    refine ⟨l, bundleMap_injective hA hinj hr c ?_⟩
    have he₂ := π.arrow_comp f j q' 1 hc h₁ (hc.mul_mapArrow h₁)
    rw [π.arrow_congr (hc.mul_mapArrow h₁) hq ef ((mul_one _).trans eq')] at he₂
    rw [bundleMap_comp, hl, eχ, em, Category.assoc, Category.assoc, θ.hom_inv_id_assoc,
      reassoc_of% he₂]
  obtain ⟨la, hla⟩ := key hψa φ fa qa qa' hqa ea efa eqa
  obtain ⟨lb, hlb⟩ := key hψb ψ fb qb qb' hqb eb efb eqb
  refine ⟨_, χ, la, lb, (Subalgebra.fg_iff_finiteType _).mp (S₁.2.sup (S₂.2.sup S₃.2)), ?_,
    hla, hlb⟩
  rw [hχ]
  exact Subtype.val_injective

include hA hinj hr π in
/-- Every point has a morphism from a point over a subalgebra of finite type. -/
theorem exists_descend (y : BunUnipotentPoint P C F) :
    ∃ (a : BunUnipotentPoint P C F) (χ : a ⟶ y),
      Algebra.FiniteType k a.borel.algebra ∧ Function.Injective χ.borel.map := by
  have : Algebra.FiniteType k (H ⧸ P.radical) :=
    .of_surjective (Ideal.Quotient.mkₐ k P.radical) (Ideal.Quotient.mkₐ_surjective k P.radical)
  obtain ⟨gy, ψy, hy⟩ := exists_obj_iso c π y
  obtain ⟨S₁, hS₁⟩ := exists_chartPoints_descend (H ⧸ P.radical) R gy
  obtain ⟨g', hg'⟩ := hS₁ S₁.1 le_rfl
  obtain ⟨T, v, hv, E, w, hw, χ, -, -, -, hχ, -⟩ :=
    exists_hom_of_descend hA hinj hr c π hy S₁.1 g' hg'
  refine ⟨_, χ, (Subalgebra.fg_iff_finiteType _).mp S₁.2, ?_⟩
  rw [hχ]
  exact Subtype.val_injective

include hA hinj hr π in
/-- Morphisms into a point over a subalgebra are determined by their composites. -/
theorem eq_of_comp_eq {a e y : BunUnipotentPoint P C F} (χ : e ⟶ y) (g g' : a ⟶ e)
    (hχ : Function.Injective χ.borel.map) (h : g ≫ χ = g' ≫ χ) : g = g' := by
  obtain ⟨gy, ψy, hy⟩ := exists_obj_iso c π y
  obtain ⟨ga, ψa, hψa⟩ := exists_obj_iso c π a
  obtain ⟨ge, ψe, hψe⟩ := exists_obj_iso c π e
  obtain ⟨q, hq, eq⟩ := exists_arrow_of_hom π ψa ψe hψa hψe g
  obtain ⟨q', hq', eq'⟩ := exists_arrow_of_hom π ψa ψe hψa hψe g'
  obtain ⟨q₀, hq₀, eq₀⟩ := exists_arrow_of_hom π ψe ψy hψe hy χ
  have he := congrArg bundleMap h
  rw [bundleMap_comp, bundleMap_comp, eq, eq', eq₀] at he
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at he
  rw [← Category.assoc (π.arrow _ q₀ hq₀), ← Category.assoc (π.arrow _ q₀ hq₀),
    π.arrow_comp _ _ _ _ hq hq₀ (hq.mul_mapArrow hq₀),
    π.arrow_comp _ _ _ _ hq' hq₀ (hq'.mul_mapArrow hq₀), Iso.cancel_iso_inv_left,
    cancel_mono] at he
  obtain ⟨hf, hqq⟩ := π.arrow_inj he
  have hf' : g.borel.map = g'.borel.map :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => hχ (DFunLike.congr_fun (congrArg (·.hom) hf) x))
  have hq'' : q = q' := by
    have := mul_right_cancel hqq
    exact Prod.ext (chartPoints_map_injective (H ⧸ P.radical) R₀ _ hχ (congrArg Prod.fst this))
      (chartPoints_map_injective (H ⧸ P.radical) R₁ _ hχ (congrArg Prod.snd this))
  refine bundleMap_injective hA hinj hr c ?_
  rw [eq, eq']
  exact congrArg (ψe.inv ≫ · ≫ ψa.hom) (π.arrow_congr _ _ hf' hq'')

include hA hinj hr π in
/-- **The points with a morphism to a point over a reduced algebra form a filtered category.** -/
theorem isFiltered_indexedOver (y : (bunUnipotentStack P C F).obj)
    [IsReduced ((bunUnipotentStack P C F).p.obj y)] :
    IsFiltered (ReducedPoints.IndexedOver (bunUnipotentStack P C F).p y) :=
  ReducedPoints.isFiltered_indexedOver _ (exists_descend hA hinj hr c π y)
    (fun {a b} φ ψ ha hb _ _ =>
      haveI : Algebra.FiniteType k (BunUnipotentPoint.borel a).algebra := ha
      haveI : Algebra.FiniteType k (BunUnipotentPoint.borel b).algebra := hb
      exists_common_descend hA hinj hr c π φ ψ)
    (fun χ g g' => eq_of_comp_eq hA hinj hr c π χ g g')

end LanglandsStatement.BunUnipotentPoint

end
