import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.BundleSections
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.DiagramPoints
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleShifts
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorLifts
import Canon.Lemmas.LanglandsSpectral.ICN.ScaledCechSurjective

/-!
# The legs into the dual numbers of a diagram on the lifted vertices

A diagram of torsors on the vertices of connections with poles other than the second copy of the
second chart has, over the family of its bundle, legs into the dual numbers and a retraction.  An
automorphism over the dual numbers of the overlap that is the identity after the retraction and
over a quotient of the parameters comes from the charts when the scaled Čech map is surjective.

## Main definitions

* `LanglandsSpectral.PoleChart.IsLiftedVertex`, `IsSecondPrimedVertex`: the two parts.

## Main results

* `LanglandsSpectral.PoleChart.exists_chartMaps`: the families of the bundles.
* `LanglandsSpectral.PoleChart.exists_chart_endomorphisms`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry TrivSqZeroExt
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open LanglandsSpectral.LocallyTrivialTorsor (exists_hom_comp_eq)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped TensorProduct

namespace LanglandsSpectral

namespace PoleChart

/-- The vertices other than the second copy of the second chart. -/
abbrev IsLiftedVertex : ObjectProperty PoleVertex.{u} := fun v => v ≠ .chart₁'

/-- The vertices under the second copy of the second chart. -/
abbrev IsSecondPrimedVertex : ObjectProperty PoleVertex.{u} := fun v =>
  v = .chart₁' ∨ v = .overlap' ∨ v = .dual₁ ∨ v = .dual

instance : Small.{u} PoleVertex.{u} :=
  small_of_surjective (f := fun i : ULift.{u} (Fin 10) =>
    ![PoleVertex.chart₀, .chart₀', .chart₁, .chart₁', .overlap, .overlap', .dual₀, .dual₁, .dual,
      .polar] i.down) fun v => by
    cases v
    exacts [⟨⟨0⟩, rfl⟩, ⟨⟨1⟩, rfl⟩, ⟨⟨2⟩, rfl⟩, ⟨⟨3⟩, rfl⟩, ⟨⟨4⟩, rfl⟩, ⟨⟨5⟩, rfl⟩, ⟨⟨6⟩, rfl⟩,
      ⟨⟨7⟩, rfl⟩, ⟨⟨8⟩, rfl⟩, ⟨⟨9⟩, rfl⟩]

instance (W : ObjectProperty PoleVertex.{u}) : Small.{u} W.FullSubcategory :=
  small_of_injective (f := ObjectProperty.FullSubcategory.obj) fun _ _ h =>
    ObjectProperty.FullSubcategory.ext h

/-- A bundle vertex is lifted. -/
theorem isBundleVertex_le_lifted : IsBundleVertex.{u} ≤ IsLiftedVertex := by
  rintro v (rfl | rfl | rfl | rfl) <;> simp

/-- The inclusion of the bundle vertices. -/
abbrev bundleToLifted :
    IsBundleVertex.{u}.FullSubcategory ⥤ IsLiftedVertex.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE isBundleVertex_le_lifted

/-- The common vertices, among the lifted ones. -/
abbrev secondToLifted :
    (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory ⥤
      IsLiftedVertex.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE inf_le_left

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X) {n : ℕ} {d : Fin n → Fin n → H}
  {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The algebras of the lifted vertices. -/
abbrev liftedAlgebras : IsLiftedVertex.{u}.FullSubcategory ⥤ CommAlgCat.{u} k :=
  (IsLiftedVertex.ι ⋙ P.poleDiagram) ⋙ ReductionPoint.forget X

/-- The algebras of the common vertices. -/
abbrev commonAlgebras :
    (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory ⥤
      CommAlgCat.{u} k :=
  (secondToLifted ⋙ IsLiftedVertex.ι ⋙ P.poleDiagram) ⋙ ReductionPoint.forget X

open DiagramPoint in
/-- The torsors of the bundle of a diagram of torsors on the lifted vertices. -/
abbrev bundleValues (a : DiagramPoint H (liftedAlgebras P)) :
    IsBundleVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H :=
  bundleToLifted ⋙ (Functor.curry.obj (values H (liftedAlgebras P))).obj a

omit [CharZero k] [Algebra.Smooth k H] in
/-- They lie over the products with the bundle diagram. -/
theorem bundleValues_forget (a : DiagramPoint H (liftedAlgebras P)) :
    bundleValues P a ⋙ LocallyTrivialTorsor.forget k H =
      valuesAt (P.bundleDiagram ⋙ ReductionPoint.forget X) a.base :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg (tensor (CommAlgCat.{u} k)).map
      (Prod.ext ((DiagramPoint.algebra H (liftedAlgebras P)).map_id a) rfl)

/-- The components at one object of a transformation out of an uncurried functor. -/
def curriedApp {C J J' E : Type*} [Category C] [Category J] [Category J'] [Category E]
    {S : C ⥤ J ⥤ E} {V : J ⥤ J'} {B : C × J' ⥤ E}
    (e : Functor.uncurry.obj S ⟶ (𝟭 C).prod V ⋙ B) (c : C) :
    S.obj c ⟶ V ⋙ (Functor.curry.obj B).obj c where
  app z := e.app (c, z)
  naturality z z' f := by simpa using e.naturality ((𝟙 c, f) : (c, z) ⟶ (c, z'))

/-- They are natural in the object. -/
theorem curriedApp_naturality {C J J' E : Type*} [Category C] [Category J] [Category J']
    [Category E] {S : C ⥤ J ⥤ E} {V : J ⥤ J'} {B : C × J' ⥤ E}
    (e : Functor.uncurry.obj S ⟶ (𝟭 C).prod V ⋙ B) {c c' : C} (p : c ⟶ c') :
    curriedApp e c ≫ Functor.whiskerLeft V ((Functor.curry.obj B).map p) =
      S.map p ≫ curriedApp e c' := by
  ext z
  simpa [curriedApp] using (e.naturality ((p, 𝟙 z) : (c, z) ⟶ (c', z))).symm

/-- The torsors of a family at the charts map to those of its diagram. -/
abbrev toChartVertices (c : ChartFamily H P.C) :
    (spanTorsors H P.C).obj c ⟶ spanVertices ⋙ bundleDiagramTorsors P c :=
  curriedApp (spanBundleIso H P).hom c

/-- The maps of torsors of a family to those of a diagram at the charts lie over the identity. -/
def IsChartMap (a : DiagramPoint H (liftedAlgebras P)) (T : TwoChartTorsor H P.C a.base)
    (e : (spanTorsors H P.C).obj ⟨a.base, T⟩ ⟶ spanVertices ⋙ bundleValues P a) : Prop :=
  ∀ z, (e.app z).base = (spanAlgebras (H := H) P).inv.app (⟨a.base, T⟩, z)

/-- **Families of the bundles of a deformation and of its reduction**, with maps of families
both ways and surjective scaled Čech map. -/
theorem exists_chartMaps {a b₀ : DiagramPoint H (liftedAlgebras P)} (β₀ : b₀ ⟶ a) (σd : a ⟶ b₀)
    (hσd : σd ≫ β₀ = 𝟙 a) (c₀ : ChartFamily H P.C) (χ₀ : c₀.base ⟶ a.base)
    (θ₀ : bundleDiagramTorsors P c₀ ⟶ bundleValues P a)
    (hθ₀ : ∀ v, (θ₀.app v).base = (tensor (CommAlgCat.{u} k)).map
      ((χ₀, 𝟙 ((P.bundleDiagram ⋙ ReductionPoint.forget X).obj v)) :
        (c₀.base, _) ⟶ (a.base, _)))
    (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (hsurj : Function.Surjective (c₀.family.scaledCech (fun i l ↦ antipode k (d l i)) P.F.g)) :
    ∃ (T₁ : TwoChartTorsor H P.C b₀.base) (T₀ : TwoChartTorsor H P.C a.base)
      (p : (⟨b₀.base, T₁⟩ : ChartFamily H P.C) ⟶ ⟨a.base, T₀⟩)
      (σ : (⟨a.base, T₀⟩ : ChartFamily H P.C) ⟶ ⟨b₀.base, T₁⟩),
      p.base = (DiagramPoint.toMap β₀).base ∧ σ ≫ p = 𝟙 _ ∧
      Function.Surjective (T₁.scaledCech (fun i l ↦ antipode k (d l i)) P.F.g) ∧
      ∃ (e₁ : (spanTorsors H P.C).obj ⟨b₀.base, T₁⟩ ⟶ spanVertices ⋙ bundleValues P b₀)
        (eA : (spanTorsors H P.C).obj ⟨a.base, T₀⟩ ⟶ spanVertices ⋙ bundleValues P a),
        IsChartMap P b₀ T₁ e₁ ∧ IsChartMap P a T₀ eA ∧
        e₁ ≫ Functor.whiskerLeft (spanVertices ⋙ bundleToLifted)
            ((Functor.curry.obj (DiagramPoint.values H (liftedAlgebras P))).map β₀) =
          (spanTorsors H P.C).map p ≫ eA := by
  let V := Functor.curry.obj (DiagramPoint.values H (liftedAlgebras P))
  have hV : ∀ {x y : DiagramPoint H (liftedAlgebras P)} (f : x ⟶ y) (v), ((V.map f).app v).base =
      (tensor (CommAlgCat.{u} k)).map
        (((DiagramPoint.toMap f).base, 𝟙 _) :
          (x.base, (liftedAlgebras P).obj v) ⟶ (y.base, _)) := fun f v ↦
    congrArg (tensor (CommAlgCat.{u} k)).map (Prod.ext rfl ((liftedAlgebras P).map_id v))
  have hσb : (DiagramPoint.toMap σd).base ≫ (DiagramPoint.toMap β₀).base = 𝟙 a.base := by
    rw [← (DiagramPoint.toMap_comp σd β₀).1, hσd, (DiagramPoint.toMap_id a).1]
  obtain ⟨T₁, η₁, hη₁⟩ := exists_bundleTorsors_iso P b₀.base (bundleValues P b₀)
    (bundleValues_forget P b₀)
  obtain ⟨T₀, η₀, hη₀⟩ := exists_bundleTorsors_iso P a.base (bundleValues P a)
    (bundleValues_forget P a)
  have hinv : ∀ {B : CommAlgCat.{u} k} {T : TwoChartTorsor H P.C B}
      {S : IsBundleVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H}
      (η : bundleDiagramTorsors P ⟨B, T⟩ ≅ S) (v) (e : _ = _),
      (η.hom.app v).base = eqToHom e → (η.inv.app v).base = eqToHom e.symm := by
    intro B T S η v e he
    have h := congrArg LocallyTrivialTorsor.Hom.base (η.hom_inv_id_app v)
    change (η.hom.app v).base ≫ (η.inv.app v).base = 𝟙 _ at h
    rw [he, eqToHom_comp_iff, Category.comp_id] at h
    exact h
  obtain ⟨p, hp, hpθ⟩ := exists_map_bundleTorsors P (a := ⟨b₀.base, T₁⟩) (b := ⟨a.base, T₀⟩)
    (DiagramPoint.toMap β₀).base
    (η₁.hom ≫ Functor.whiskerLeft bundleToLifted (V.map β₀) ≫ η₀.inv) fun v ↦ by
      change (η₁.hom.app v).base ≫ ((V.map β₀).app (bundleToLifted.obj v)).base ≫
        (η₀.inv.app v).base = _
      rw [hη₁, hinv η₀ v _ (hη₀ v), hV]
      exact (Category.id_comp _).trans (Category.comp_id _)
  obtain ⟨σ, hσ, hσθ⟩ := exists_map_bundleTorsors P (a := ⟨a.base, T₀⟩) (b := ⟨b₀.base, T₁⟩)
    (DiagramPoint.toMap σd).base
    (η₀.hom ≫ Functor.whiskerLeft bundleToLifted (V.map σd) ≫ η₁.inv) fun v ↦ by
      change (η₀.hom.app v).base ≫ ((V.map σd).app (bundleToLifted.obj v)).base ≫
        (η₁.inv.app v).base = _
      rw [hη₀, hinv η₁ v _ (hη₁ v), hV]
      exact (Category.id_comp _).trans (Category.comp_id _)
  obtain ⟨f₀, -, -⟩ := exists_map_bundleTorsors P (a := c₀) (b := ⟨b₀.base, T₁⟩)
    (χ₀ ≫ (DiagramPoint.toMap σd).base)
    (θ₀ ≫ Functor.whiskerLeft bundleToLifted (V.map σd) ≫ η₁.inv) fun v ↦ by
      change (θ₀.app v).base ≫ ((V.map σd).app (bundleToLifted.obj v)).base ≫
        (η₁.inv.app v).base = _
      rw [hθ₀, hinv η₁ v _ (hη₁ v), hV]
      refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
      exact ((tensor (CommAlgCat.{u} k)).map_comp _ _).symm.trans
        (congrArg (tensor (CommAlgCat.{u} k)).map (Prod.ext rfl (Category.id_comp _)))
  have hσp : σ ≫ p = 𝟙 _ := by
    refine ext_of_bundleTorsors P ?_ ?_
    · change σ.base ≫ p.base = 𝟙 _
      rw [hσ, hp, hσb]
    · rw [Functor.map_comp, hpθ, hσθ, CategoryTheory.Functor.map_id]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Functor.whiskerLeft_comp_assoc, ← Functor.map_comp, hσd,
        CategoryTheory.Functor.map_id, Functor.whiskerLeft_id', Category.id_comp, Iso.hom_inv_id]
  refine ⟨T₁, T₀, p, σ, hp, hσp, ?_, toChartVertices P _ ≫ Functor.whiskerLeft spanVertices η₁.hom,
    toChartVertices P _ ≫ Functor.whiskerLeft spanVertices η₀.hom, fun z ↦ ?_, fun z ↦ ?_, ?_⟩
  · let _ : Algebra c₀.base b₀.base := f₀.base.hom.toRingHom.toAlgebra
    have : IsScalarTower k c₀.base b₀.base :=
      .of_algebraMap_eq fun x ↦ (f₀.base.hom.commutes x).symm
    exact surjective_scaledCech_of_hom (T' := T₁) f₀.map hc hsurj
  · change ((spanBundleIso H P).hom.app (_, z)).base ≫ (η₁.hom.app (spanVertices.obj z)).base = _
    rw [spanBundleIso_base, hη₁]
    exact Category.comp_id _
  · change ((spanBundleIso H P).hom.app (_, z)).base ≫ (η₀.hom.app (spanVertices.obj z)).base = _
    rw [spanBundleIso_base, hη₀]
    exact Category.comp_id _
  · have e : η₁.hom ≫ Functor.whiskerLeft bundleToLifted (V.map β₀) =
        (Functor.curry.obj (bundleTorsors H P)).map p ≫ η₀.hom := by
      rw [hpθ, Category.assoc, Category.assoc, η₀.inv_hom_id, Category.comp_id]
    refine NatTrans.ext (funext fun z ↦ ?_)
    have h₁ := congr_app (curriedApp_naturality (spanBundleIso H P).hom p) z
    have h₂ := congr_app e (spanVertices.obj z)
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h₁ h₂ ⊢
    rw [Category.assoc]
    exact (congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))

section Deformation

open DiagramPoint

variable {P} {a b₀ : DiagramPoint H (liftedAlgebras P)}

/-- The torsors of a diagram on the lifted vertices, over the products. -/
abbrev liftedValues : DiagramPoint H (liftedAlgebras P) ⥤
    IsLiftedVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H :=
  Functor.curry.obj (values H (liftedAlgebras P))

/-- The torsors of a diagram on the common vertices, over the products. -/
abbrev commonValues : DiagramPoint H (commonAlgebras P) ⥤
    (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory ⥤
      LocallyTrivialTorsor k H :=
  Functor.curry.obj (values H (commonAlgebras P))

omit [CharZero k] [Algebra.Smooth k H] in
/-- The maps of values lie over the map of algebras. -/
theorem liftedValues_map_base {x y : DiagramPoint H (liftedAlgebras P)} (f : x ⟶ y)
    (v : IsLiftedVertex.{u}.FullSubcategory) :
    ((liftedValues.map f).app v).base =
      (tensor (CommAlgCat.{u} k)).map
        (((toMap f).base, 𝟙 ((liftedAlgebras P).obj v)) :
          (x.base, (liftedAlgebras P).obj v) ⟶ (y.base, (liftedAlgebras P).obj v)) :=
  congrArg (tensor (CommAlgCat.{u} k)).map
    (Prod.ext (rfl : _ = (toMap f).base) ((liftedAlgebras P).map_id v))

omit [CharZero k] [Algebra.Smooth k H] in
/-- The arrows of values lie over those of the diagram. -/
theorem liftedValues_obj_map_base (x : DiagramPoint H (liftedAlgebras P))
    {v w : IsLiftedVertex.{u}.FullSubcategory} (f : v ⟶ w) :
    ((liftedValues.obj x).map f).base = (tensor (CommAlgCat.{u} k)).map
      ((𝟙 x.base, (liftedAlgebras P).map f) :
        (x.base, (liftedAlgebras P).obj v) ⟶ (x.base, (liftedAlgebras P).obj w)) :=
  congrArg (tensor (CommAlgCat.{u} k)).map
    (Prod.ext ((algebra H (liftedAlgebras P)).map_id x) rfl)

/-- The torsor of an object, over the algebra of its base with the structures of that algebra. -/
abbrev baseTorsor (t : LocallyTrivialTorsor k H) :
    @AffineTorsor k H _ _ _ t.base t.base.commRing t.base.algebra :=
  t.torsor

section

attribute [local instance high] CommAlgCat.commRing CommAlgCat.algebra

/-- The map of these torsors of a map over a given map of algebras. -/
def mapOverBase {x y : LocallyTrivialTorsor k H} (f : x ⟶ y) {ψ : x.base →ₐ[k] y.base}
    (h : f.base.hom = ψ) : AffineTorsor.Hom ψ (baseTorsor x) (baseTorsor y) :=
  homOfBase f h

end

omit [CharZero k] in
/-- The inclusion of a ring into dual numbers over a parameter ring is split by the constant
term. -/
theorem map_fst_map_inl (R A : Type u) [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    (x : R ⊗[k] A) : Algebra.TensorProduct.map (AlgHom.id k R) (fstHom k A A)
      (Algebra.TensorProduct.map (AlgHom.id k R) (inlAlgHom k A A) x) = x :=
  DFunLike.congr_fun (Algebra.TensorProduct.ext' fun r a ↦ congrArg (r ⊗ₜ[k] ·) (fst_inl A a) :
    (Algebra.TensorProduct.map (AlgHom.id k R) (fstHom k A A)).comp
      (Algebra.TensorProduct.map (AlgHom.id k R) (inlAlgHom k A A)) = AlgHom.id k (R ⊗[k] A)) x

/-- The composite of the map of a chart with an arrow lies over the arrow. -/
theorem leg_base {x : DiagramPoint H (liftedAlgebras P)} {T : TwoChartTorsor H P.C x.base}
    {e : (spanTorsors H P.C).obj ⟨x.base, T⟩ ⟶ spanVertices ⋙ bundleValues P x}
    (he : IsChartMap P x T e) (z : Limits.WalkingCospan) {w : IsLiftedVertex.{u}.FullSubcategory}
    (m : bundleToLifted.obj (spanVertices.obj z) ⟶ w) :
    (e.app z ≫ (liftedValues.obj x).map m).base =
      (spanAlgebras (H := H) P).inv.app (⟨x.base, T⟩, z) ≫
        (tensor (CommAlgCat.{u} k)).map
          ((𝟙 x.base, (liftedAlgebras P).map m) :
            (x.base, (liftedAlgebras P).obj (bundleToLifted.obj (spanVertices.obj z))) ⟶
              (x.base, (liftedAlgebras P).obj w)) :=
  congrArg₂ (· ≫ ·) (he z) (liftedValues_obj_map_base x m)

/-- The leg into the dual numbers of the overlap is the inclusion. -/
theorem leg_base_dual {x : DiagramPoint H (liftedAlgebras P)} {T : TwoChartTorsor H P.C x.base}
    {e : (spanTorsors H P.C).obj ⟨x.base, T⟩ ⟶ spanVertices ⋙ bundleValues P x}
    (he : IsChartMap P x T e) (hw : IsLiftedVertex.{u} .dual)
    (m : bundleToLifted.obj (spanVertices.obj .one) ⟶
      (⟨.dual, hw⟩ : IsLiftedVertex.{u}.FullSubcategory)) :
    (e.app .one ≫ (liftedValues.obj x).map m).base.hom =
      Algebra.TensorProduct.map (AlgHom.id k x.base) (inlAlgHom k P.C.A P.C.A) := by
  rw [leg_base he]
  obtain rfl : m = ObjectProperty.homMk PoleArrow.overlap_dual :=
    ObjectProperty.hom_ext _ (Subsingleton.elim (α := PoleArrow _ _) _ _)
  exact Algebra.TensorProduct.ext' fun _ _ ↦ rfl

/-- The leg into the dual numbers of the first chart is the inclusion. -/
theorem leg_base_dual₀ {x : DiagramPoint H (liftedAlgebras P)} {T : TwoChartTorsor H P.C x.base}
    {e : (spanTorsors H P.C).obj ⟨x.base, T⟩ ⟶ spanVertices ⋙ bundleValues P x}
    (he : IsChartMap P x T e) (hw : IsLiftedVertex.{u} .dual₀)
    (m : bundleToLifted.obj (spanVertices.obj .left) ⟶
      (⟨.dual₀, hw⟩ : IsLiftedVertex.{u}.FullSubcategory)) :
    (e.app .left ≫ (liftedValues.obj x).map m).base.hom =
      Algebra.TensorProduct.map (AlgHom.id k x.base) (inlAlgHom k P.C.A₀ P.C.A₀) := by
  rw [leg_base he]
  obtain rfl : m = ObjectProperty.homMk PoleArrow.chart₀_dual₀ :=
    ObjectProperty.hom_ext _ (Subsingleton.elim (α := PoleArrow _ _) _ _)
  exact Algebra.TensorProduct.ext' fun _ _ ↦ rfl

/-- The leg into the dual numbers of the second chart is the inclusion. -/
theorem leg_base_dual₁ {x : DiagramPoint H (liftedAlgebras P)} {T : TwoChartTorsor H P.C x.base}
    {e : (spanTorsors H P.C).obj ⟨x.base, T⟩ ⟶ spanVertices ⋙ bundleValues P x}
    (he : IsChartMap P x T e) (hw : IsLiftedVertex.{u} .dual₁)
    (m : bundleToLifted.obj (spanVertices.obj .right) ⟶
      (⟨.dual₁, hw⟩ : IsLiftedVertex.{u}.FullSubcategory)) :
    (e.app .right ≫ (liftedValues.obj x).map m).base.hom =
      Algebra.TensorProduct.map (AlgHom.id k x.base) (inlAlgHom k P.C.A₁ P.C.A₁) := by
  rw [leg_base he]
  obtain rfl : m = ObjectProperty.homMk PoleArrow.chart₁_dual₁ :=
    ObjectProperty.hom_ext _ (Subsingleton.elim (α := PoleArrow _ _) _ _)
  exact Algebra.TensorProduct.ext' fun _ _ ↦ rfl

/-- **The retraction of the dual numbers of the overlap**, also a left inverse of the second
arrow into them, up to an isomorphism. -/
theorem exists_leg_retraction {x : DiagramPoint H (liftedAlgebras P)}
    {T : TwoChartTorsor H P.C x.base}
    {e : (spanTorsors H P.C).obj ⟨x.base, T⟩ ⟶ spanVertices ⋙ bundleValues P x}
    (he : IsChartMap P x T e) (hw : IsLiftedVertex.{u} .dual) (ho : IsLiftedVertex.{u} .overlap')
    (m : bundleToLifted.obj (spanVertices.obj .one) ⟶
      (⟨.dual, hw⟩ : IsLiftedVertex.{u}.FullSubcategory))
    (f : (⟨.overlap', ho⟩ : IsLiftedVertex.{u}.FullSubcategory) ⟶ ⟨.dual, hw⟩) :
    ∃ Q : (liftedValues.obj x).obj ⟨.dual, hw⟩ ⟶
        ((spanTorsors H P.C).obj ⟨x.base, T⟩).obj .one,
      Q.base.hom = Algebra.TensorProduct.map (AlgHom.id k x.base) (fstHom k P.C.A P.C.A) ∧
      (e.app .one ≫ (liftedValues.obj x).map m) ≫ Q = 𝟙 _ ∧
      IsIso ((liftedValues.obj x).map f ≫ Q).base := by
  obtain ⟨Q, hQb, hQ⟩ := exists_hom_comp_eq (e.app .one ≫ (liftedValues.obj x).map m) (𝟙 _)
    (CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k x.base) (fstHom k P.C.A P.C.A)))
    (CommAlgCat.hom_ext ((congrArg ((Algebra.TensorProduct.map (AlgHom.id k x.base)
      (fstHom k P.C.A P.C.A)).comp ·) (leg_base_dual he hw m)).trans
        (AlgHom.ext (map_fst_map_inl x.base P.C.A))))
  refine ⟨Q, congrArg CommAlgCat.Hom.hom hQb, hQ, ?_⟩
  change IsIso (((liftedValues.obj x).map f).base ≫ Q.base)
  rw [hQb, liftedValues_obj_map_base]
  obtain rfl : f = ObjectProperty.homMk PoleArrow.overlap'_dual :=
    ObjectProperty.hom_ext _ (Subsingleton.elim (α := PoleArrow _ _) _ _)
  refine (congrArg (fun q ↦ IsIso q) (?_ : _ = 𝟙 (CommAlgCat.of k (x.base ⊗[k] P.C.A)))).mpr
    inferInstance
  exact CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun r a ↦
    congrArg (r ⊗ₜ[k] ·) (add_zero a))

omit [CharZero k] [Algebra.Smooth k H] in
/-- The arrow from the dual numbers of the first chart scales by the ratio of the fields. -/
theorem map_base_dual₀_dual (x : DiagramPoint H (liftedAlgebras P))
    (h₀ : IsLiftedVertex.{u} .dual₀) (hw : IsLiftedVertex.{u} .dual)
    (j : (⟨.dual₀, h₀⟩ : IsLiftedVertex.{u}.FullSubcategory) ⟶ ⟨.dual, hw⟩) :
    ((liftedValues.obj x).map j).base.hom =
      Algebra.TensorProduct.map (AlgHom.id k x.base) (scaledHom P.C.i₀ (P.F.g : P.C.A)) := by
  rw [liftedValues_obj_map_base]
  obtain rfl : j = ObjectProperty.homMk PoleArrow.dual₀_dual :=
    ObjectProperty.hom_ext _ (Subsingleton.elim (α := PoleArrow _ _) _ _)
  exact Algebra.TensorProduct.ext' fun _ _ ↦ rfl

omit [CharZero k] [Algebra.Smooth k H] in
/-- The arrow from the dual numbers of the second chart keeps the infinitesimal. -/
theorem map_base_dual₁_dual (x : DiagramPoint H (liftedAlgebras P))
    (h₁ : IsLiftedVertex.{u} .dual₁) (hw : IsLiftedVertex.{u} .dual)
    (j : (⟨.dual₁, h₁⟩ : IsLiftedVertex.{u}.FullSubcategory) ⟶ ⟨.dual, hw⟩) :
    ((liftedValues.obj x).map j).base.hom =
      Algebra.TensorProduct.map (AlgHom.id k x.base) (scaledHom P.C.i₁ (1 : P.C.A)) := by
  rw [liftedValues_obj_map_base]
  obtain rfl : j = ObjectProperty.homMk PoleArrow.dual₁_dual :=
    ObjectProperty.hom_ext _ (Subsingleton.elim (α := PoleArrow _ _) _ _)
  exact Algebra.TensorProduct.ext' fun _ _ ↦ rfl

include hb in
/-- **An automorphism of the dual numbers of the overlap over the reductions** comes from the
charts. -/
theorem exists_chart_endomorphisms {β₀ : b₀ ⟶ a} (hs : Function.Surjective (toMap β₀).base.hom)
    {T₁ : TwoChartTorsor H P.C b₀.base} {T₀ : TwoChartTorsor H P.C a.base}
    (p : (⟨b₀.base, T₁⟩ : ChartFamily H P.C) ⟶ ⟨a.base, T₀⟩)
    (σ : (⟨a.base, T₀⟩ : ChartFamily H P.C) ⟶ ⟨b₀.base, T₁⟩)
    (hp : p.base = (toMap β₀).base) (hσp : σ ≫ p = 𝟙 _)
    (hT₁ : Function.Surjective (T₁.scaledCech (fun i l ↦ antipode k (d l i)) P.F.g))
    {e₁ : (spanTorsors H P.C).obj ⟨b₀.base, T₁⟩ ⟶ spanVertices ⋙ bundleValues P b₀}
    {eA : (spanTorsors H P.C).obj ⟨a.base, T₀⟩ ⟶ spanVertices ⋙ bundleValues P a}
    (he₁ : IsChartMap P b₀ T₁ e₁) (heA : IsChartMap P a T₀ eA)
    (hS : ∀ z, e₁.app z ≫
        (liftedValues.map β₀).app (bundleToLifted.obj (spanVertices.obj z)) =
      ((spanTorsors H P.C).map p).app z ≫ eA.app z)
    (h₀ : IsLiftedVertex.{u} .dual₀) (h₁ : IsLiftedVertex.{u} .dual₁)
    (hd : IsLiftedVertex.{u} .dual)
    (a₀ : bundleToLifted.obj (spanVertices.obj .left) ⟶
      (⟨.dual₀, h₀⟩ : IsLiftedVertex.{u}.FullSubcategory))
    (a₁ : bundleToLifted.obj (spanVertices.obj .right) ⟶
      (⟨.dual₁, h₁⟩ : IsLiftedVertex.{u}.FullSubcategory))
    (ao : bundleToLifted.obj (spanVertices.obj .one) ⟶
      (⟨.dual, hd⟩ : IsLiftedVertex.{u}.FullSubcategory))
    (j₀ : (⟨.dual₀, h₀⟩ : IsLiftedVertex.{u}.FullSubcategory) ⟶ ⟨.dual, hd⟩)
    (j₁ : (⟨.dual₁, h₁⟩ : IsLiftedVertex.{u}.FullSubcategory) ⟶ ⟨.dual, hd⟩)
    {Q : (liftedValues.obj b₀).obj ⟨.dual, hd⟩ ⟶
      ((spanTorsors H P.C).obj ⟨b₀.base, T₁⟩).obj .one}
    (hQb : Q.base.hom = Algebra.TensorProduct.map (AlgHom.id k b₀.base) (fstHom k P.C.A P.C.A))
    (hQ : (e₁.app .one ≫ (liftedValues.obj b₀).map ao) ≫ Q = 𝟙 _)
    {γ : (liftedValues.obj b₀).obj ⟨.dual, hd⟩ ⟶ (liftedValues.obj b₀).obj ⟨.dual, hd⟩}
    (hγb : γ.base = 𝟙 _) (hγQ : γ ≫ Q = Q)
    (hγρ : γ ≫ (liftedValues.map β₀).app ⟨.dual, hd⟩ = (liftedValues.map β₀).app ⟨.dual, hd⟩) :
    ∃ (η₀ : (liftedValues.obj b₀).obj ⟨.dual₀, h₀⟩ ⟶ (liftedValues.obj b₀).obj ⟨.dual₀, h₀⟩)
      (μ₁ : (liftedValues.obj b₀).obj ⟨.dual₁, h₁⟩ ⟶ (liftedValues.obj b₀).obj ⟨.dual₁, h₁⟩)
      (η μ : (liftedValues.obj b₀).obj ⟨.dual, hd⟩ ⟶ (liftedValues.obj b₀).obj ⟨.dual, hd⟩),
      (η₀.base = 𝟙 _ ∧ μ₁.base = 𝟙 _ ∧ η.base = 𝟙 _ ∧ μ.base = 𝟙 _) ∧
      (η₀ ≫ (liftedValues.map β₀).app ⟨.dual₀, h₀⟩ = (liftedValues.map β₀).app ⟨.dual₀, h₀⟩ ∧
        μ₁ ≫ (liftedValues.map β₀).app ⟨.dual₁, h₁⟩ = (liftedValues.map β₀).app ⟨.dual₁, h₁⟩ ∧
        η ≫ (liftedValues.map β₀).app ⟨.dual, hd⟩ = (liftedValues.map β₀).app ⟨.dual, hd⟩ ∧
        μ ≫ (liftedValues.map β₀).app ⟨.dual, hd⟩ = (liftedValues.map β₀).app ⟨.dual, hd⟩) ∧
      (liftedValues.obj b₀).map j₀ ≫ η = η₀ ≫ (liftedValues.obj b₀).map j₀ ∧
      (liftedValues.obj b₀).map j₁ ≫ μ = μ₁ ≫ (liftedValues.obj b₀).map j₁ ∧
      η ≫ μ = γ := by
  let G := liftedValues.obj b₀
  let A := liftedValues.obj a
  let ρ : G ⟶ A := liftedValues.map β₀
  have hρb : ∀ v, (ρ.app v).base.hom = Algebra.TensorProduct.map p.base.hom
      (AlgHom.id k ((liftedAlgebras P).obj v)) := fun v ↦ by
    rw [hp, liftedValues_map_base]
    exact Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  -- the inclusions and the retraction
  let Z₀ : AffineTorsor k H (b₀.base ⊗[k] DualNumber P.C.A₀) := baseTorsor (G.obj ⟨.dual₀, h₀⟩)
  let Z₁ : AffineTorsor k H (b₀.base ⊗[k] DualNumber P.C.A₁) := baseTorsor (G.obj ⟨.dual₁, h₁⟩)
  let Z : AffineTorsor k H (b₀.base ⊗[k] DualNumber P.C.A) := baseTorsor (G.obj ⟨.dual, hd⟩)
  let Y₀ : AffineTorsor k H (a.base ⊗[k] DualNumber P.C.A₀) := baseTorsor (A.obj ⟨.dual₀, h₀⟩)
  let Y₁ : AffineTorsor k H (a.base ⊗[k] DualNumber P.C.A₁) := baseTorsor (A.obj ⟨.dual₁, h₁⟩)
  let Y : AffineTorsor k H (a.base ⊗[k] DualNumber P.C.A) := baseTorsor (A.obj ⟨.dual, hd⟩)
  let I₀ : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k b₀.base)
      (inlAlgHom k P.C.A₀ P.C.A₀)) T₁.P₀ Z₀ :=
    mapOverBase (e₁.app .left ≫ G.map a₀) (leg_base_dual₀ he₁ h₀ a₀)
  let I₁ : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k b₀.base)
      (inlAlgHom k P.C.A₁ P.C.A₁)) T₁.P₁ Z₁ :=
    mapOverBase (e₁.app .right ≫ G.map a₁) (leg_base_dual₁ he₁ h₁ a₁)
  let I : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k b₀.base)
      (inlAlgHom k P.C.A P.C.A)) T₁.P Z :=
    mapOverBase (e₁.app .one ≫ G.map ao) (leg_base_dual he₁ hd ao)
  let I₀' : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k a.base)
      (inlAlgHom k P.C.A₀ P.C.A₀)) T₀.P₀ Y₀ :=
    mapOverBase (eA.app .left ≫ A.map a₀) (leg_base_dual₀ heA h₀ a₀)
  let I₁' : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k a.base)
      (inlAlgHom k P.C.A₁ P.C.A₁)) T₀.P₁ Y₁ :=
    mapOverBase (eA.app .right ≫ A.map a₁) (leg_base_dual₁ heA h₁ a₁)
  let I' : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k a.base)
      (inlAlgHom k P.C.A P.C.A)) T₀.P Y :=
    mapOverBase (eA.app .one ≫ A.map ao) (leg_base_dual heA hd ao)
  let ρ₀ : AffineTorsor.Hom (Algebra.TensorProduct.map p.base.hom
      (AlgHom.id k (DualNumber P.C.A₀))) Z₀ Y₀ := mapOverBase (ρ.app _) (hρb ⟨.dual₀, h₀⟩)
  let ρ₁ : AffineTorsor.Hom (Algebra.TensorProduct.map p.base.hom
      (AlgHom.id k (DualNumber P.C.A₁))) Z₁ Y₁ := mapOverBase (ρ.app _) (hρb ⟨.dual₁, h₁⟩)
  let ρd : AffineTorsor.Hom (Algebra.TensorProduct.map p.base.hom
      (AlgHom.id k (DualNumber P.C.A))) Z Y := mapOverBase (ρ.app _) (hρb ⟨.dual, hd⟩)
  let s₀ : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k b₀.base)
      (scaledHom P.C.i₀ (P.F.g : P.C.A))) Z₀ Z :=
    mapOverBase (G.map j₀) (map_base_dual₀_dual b₀ h₀ hd j₀)
  let s₁ : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k b₀.base)
      (scaledHom P.C.i₁ (1 : P.C.A))) Z₁ Z :=
    mapOverBase (G.map j₁) (map_base_dual₁_dual b₀ h₁ hd j₁)
  let Q' : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k b₀.base)
      (fstHom k P.C.A P.C.A)) Z T₁.P := mapOverBase Q hQb
  let γ' : AffineTorsor.Hom (AlgHom.id k (b₀.base ⊗[k] DualNumber P.C.A)) Z Z :=
    mapOverBase γ (congrArg CommAlgCat.Hom.hom hγb)
  have hIρ : ∀ {z} {w} (m : bundleToLifted.obj (spanVertices.obj z) ⟶ w) (x),
      (ρ.app w).map.toAlgHom ((e₁.app z ≫ G.map m).map.toAlgHom x) =
        (eA.app z ≫ A.map m).map.toAlgHom (((spanTorsors H P.C).map p |>.app z).map.toAlgHom x) :=
    fun {z w} m x ↦ DFunLike.congr_fun (congrArg (fun f ↦ f.map.toAlgHom)
      (show (e₁.app z ≫ G.map m) ≫ ρ.app w =
          ((spanTorsors H P.C).map p).app z ≫ eA.app z ≫ A.map m by
        rw [Category.assoc, ρ.naturality, reassoc_of% hS])) x
  have hIj : ∀ {z} {z' : Limits.WalkingCospan} (f : z ⟶ z') {w w'}
      (m : bundleToLifted.obj (spanVertices.obj z) ⟶ w) (j : w ⟶ w')
      (m' : bundleToLifted.obj (spanVertices.obj z') ⟶ w') (x),
      (G.map j).map.toAlgHom ((e₁.app z ≫ G.map m).map.toAlgHom x) =
        (e₁.app z' ≫ G.map m').map.toAlgHom
          (((spanTorsors H P.C).obj ⟨b₀.base, T₁⟩ |>.map f).map.toAlgHom x) :=
    fun {z z'} f {w w'} m j m' x ↦ DFunLike.congr_fun (congrArg (fun f ↦ f.map.toAlgHom)
      (show (e₁.app z ≫ G.map m) ≫ G.map j =
          ((spanTorsors H P.C).obj ⟨b₀.base, T₁⟩).map f ≫ e₁.app z' ≫ G.map m' by
        rw [Category.assoc, ← G.map_comp, ← Category.assoc, e₁.naturality, Category.assoc]
        refine congrArg (e₁.app z ≫ ·) (Eq.trans (congrArg G.map
          (ObjectProperty.hom_ext _ (Subsingleton.elim (α := PoleArrow _ _) _ _)))
            (G.map_comp (bundleToLifted.map (spanVertices.map f)) m')))) x
  -- the shift of the automorphism
  obtain ⟨v, hv⟩ := DualShift.exists_isShift_of_retract (s := DualShift.dualRefl k P.C.A)
    (fun _ ↦ rfl) hb I
    (ρ := Algebra.TensorProduct.map (AlgHom.id k b₀.base) (fstHom k P.C.A P.C.A))
    (map_fst_map_inl _ _)
    (by simp [dualEps, -DualNumber.inr_eq_smul_eps])
    Q' (fun x ↦ DFunLike.congr_fun (congrArg (fun f ↦ f.map.toAlgHom) hQ) x)
    γ'
    (fun x ↦ DFunLike.congr_fun (congrArg (fun f ↦ f.map.toAlgHom) hγQ) x)
  have hσx : ∀ x : T₀.P₀.rows (fun i l ↦ antipode k (d l i)) ×
      T₀.P₁.rows (fun i l ↦ antipode k (d l i)), p.map.mapPair (σ.map.mapPair x) = x := fun x ↦
    (show p.map.mapPair (σ.map.mapPair x) = (σ ≫ p).map.mapPair x from
      Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)).trans
      ((congrArg (fun m ↦ m.map.mapPair x) hσp).trans
        (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)))
  obtain ⟨η₀, μ₁, η, μ, hj₀, hj₁, hημ, hη₀, hμ₁, hη, hμ⟩ :=
    DualShift.exists_shifts_of_surjective (G₀ := I₀) (G₁ := I₁) (G := I) (G₀' := I₀')
      (G₁' := I₁') (G' := I') hb p.map σ.map
      ρ₀ ρ₁ ρd s₀ s₁
      (fun x ↦ by rw [hp]; exact hs x) hσx hT₁ (hIρ a₀) (hIρ a₁) (hIρ ao)
      (hIj Limits.WalkingCospan.Hom.inl a₀ j₀ ao) (hIj Limits.WalkingCospan.Hom.inr a₁ j₁ ao)
      hv (congrArg (fun f ↦ f.map.toAlgHom) hγρ)
  refine ⟨⟨𝟙 _, η₀⟩, ⟨𝟙 _, μ₁⟩, ⟨𝟙 _, η⟩, ⟨𝟙 _, μ⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨LocallyTrivialTorsor.Hom.ext (Category.id_comp _) hη₀,
      LocallyTrivialTorsor.Hom.ext (Category.id_comp _) hμ₁,
      LocallyTrivialTorsor.Hom.ext (Category.id_comp _) hη,
      LocallyTrivialTorsor.Hom.ext (Category.id_comp _) hμ⟩,
    LocallyTrivialTorsor.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) hj₀.symm,
    LocallyTrivialTorsor.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) hj₁.symm,
    LocallyTrivialTorsor.Hom.ext ((Category.id_comp _).trans hγb.symm) hημ⟩

end Deformation

end PoleChart

end LanglandsSpectral

end
