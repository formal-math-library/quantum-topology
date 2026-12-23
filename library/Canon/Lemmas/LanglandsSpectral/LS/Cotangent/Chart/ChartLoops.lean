import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartTwists
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ClassifiedTensor

/-!
# Loops of deformations on an affine curve with a coordinate

In the chart the automorphisms over the identity of a deformation with row zero are the horizontal
rows tensored with its vector space, naturally.  So when a left fibration is classified by the
deformations, the loops at every section of it have these as their components.

## Main definitions

* `LanglandsSpectral.Internal.IsRowLoops`

## Main results

* `LanglandsSpectral.Internal.exists_isRowLoops`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  Simplicial InfinityCat
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open ClassicalLanglands
open ClassicalLanglands.LocalSystemPoint (toAlgebra)
open HigherCat (hoVertex)
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SSet (leftFibrations)
open scoped TensorProduct

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

namespace LanglandsSpectral.Internal

section Tensor

variable {R M V : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  (f : M →ₗ[R] M)

/-- Over a field, the kernel of a map tensored with a module is that of the tensored map. -/
theorem injective_and_exact_rTensor_ker (hR : IsField R) :
    Function.Injective ((LinearMap.ker f).subtype.rTensor V) ∧
      Function.Exact ((LinearMap.ker f).subtype.rTensor V) (f.rTensor V) := by
  let _ := hR.toField
  have : Module.Flat R V := Module.Flat.of_free
  exact ⟨Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective,
    Module.Flat.rTensor_exact V (LinearMap.exact_subtype_ker_map f)⟩

/-- Tensored linear maps of the two factors commute. -/
theorem lTensor_rTensor_apply {N V' : Type u} [AddCommGroup N] [Module R N] [AddCommGroup V']
    [Module R V'] (g : N →ₗ[R] M) (h : V →ₗ[R] V') (t : N ⊗[R] V) :
    h.lTensor M (g.rTensor V t) = g.rTensor V' (h.lTensor N t) :=
  (LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor (f := g) (g := h)) t).trans
    (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor (f := g) (g := h)) t).symm

end Tensor

section Section

variable {M C 𝔇 : Type (u + 1)} [Category.{u} M] [Category.{u} C] [Category.{u} 𝔇]
  [HasZeroMorphisms M] {p : 𝔇 ⥤ M} {T : M ⥤ C} {D : Over (nerve C : SSet.{u + 1})}
  (Ψ : nerve 𝔇 ⟶ D.left) (hΨ : Ψ ≫ D.hom = nerveMap p ≫ nerveMap T)

/-- A section takes the component of an object that receives every object by an arrow over
zero. -/
theorem π₀_mk_sectionValue_eq_classifiedPoint (hp : leftFibrations (nerveMap p))
    (hD : leftFibrations D.hom)
    (hfib : ∀ a, HigherCat.IsWeakEquivalence
      (mapOver.fibrePushforward (P := Over.mk (nerveMap p)) Ψ hΨ
        (rfl : (nerveMap T).app _ a = _)))
    (s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D) {V : M} (o : p.Fiber V)
    (ho : ∀ x : p.Fiber V, ∃ φ : x.1 ⟶ o.1, p.IsHomLift (0 : V ⟶ V) φ) :
    SSet.π₀.mk (sectionValue s (objectVertex (T.obj V))) =
      SSet.π₀.mk (classifiedPoint Ψ hΨ o) := by
  obtain ⟨x, hx⟩ := exists_π₀_mk_classifiedPoint_eq Ψ hΨ hp hD hfib
    (SSet.π₀.mk (sectionValue s (objectVertex (T.obj V))))
  obtain ⟨φ, hφ⟩ := ho x
  obtain ⟨y, hy⟩ := Transports.exists_right (leftFibrations_id (nerve C : SSet.{u + 1}))
    (arrowClass (T.map (0 : V ⟶ V))) (identityFibrePoint (objectVertex (T.obj V)))
  rw [eq_identityFibrePoint y] at hy
  exact ((hy.map s).congr hD hx.symm rfl).π₀_mk_eq hD
    (transports_classifiedPoint Ψ hΨ (f := (0 : V ⟶ V)) φ)

end Section

/-- Predicates of two variables respect equalities of both. -/
theorem holds_of_eq_of_eq {α β : Sort*} {p : α → β → Prop} {a a' : α} {c c' : β} (h : p a c)
    (ha : a = a') (hc : c = c') : p a' c' :=
  hc ▸ ha ▸ h

/-- Conjugate endomorphisms, moved by a functor along a morphism. -/
theorem exists_conj_map {A E : Type*} [Category A] [Category E] (R : A ⥤ E) {a a' : A} {Y : E}
    {l : Y ⟶ Y} {m : a ⟶ a} {m' : a' ⟶ a'} (φ : a ⟶ a') (h : m ≫ φ = φ ≫ m')
    (hl : ∃ c : Y ⟶ R.obj a, l ≫ c = c ≫ R.map m) :
    ∃ c : Y ⟶ R.obj a', l ≫ c = c ≫ R.map m' := by
  obtain ⟨c, hc⟩ := hl
  exact ⟨c ≫ R.map φ, by rw [reassoc_of% hc, ← R.map_comp, h, R.map_comp, Category.assoc]⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  {S : Type u} [CommRing S] [Algebra k S]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U}
  {D : Derivation k S S} {A : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
  {r : AffineRestriction A.toBunPoint.torsor (prodChart j A.toBunPoint.algebra)}
  {δ : Derivation k r.torsor.A r.torsor.A} {n : ℕ} [Algebra.FiniteType k H]
  {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  [IsIso j] [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S]
  (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
  (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)

variable {C : Type (u + 1)} [Category.{u} C] {T : ModuleCat.{u} A.toBunPoint.algebra ⥤ C}
  {P : Over (nerve C : SSet.{u + 1})} (Ψ : nerve (SystemDeformation A) ⟶ P.left)
  (hΨ : Ψ ≫ P.hom =
    nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A) ≫ nerveMap T)

omit [Algebra.FiniteType k H] [IsIso j] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S] in
/-- A map of deformations lies over its linear map. -/
theorem isHomLift_linear {x y : SystemDeformation A} (φ : x ⟶ y) {f : x.module ⟶ y.module}
    (h : φ.linear = f) :
    (ObjectDeformation.forget _ (toAlgebra U _) A).IsHomLift f φ :=
  IsHomLift.of_fac' (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A) f φ rfl rfl
    (h.trans ((Category.comp_id f).symm.trans (Category.id_comp _).symm))

include hD in
/-- **Maps of deformations with row zero carry twists along linear maps.** -/
private theorem IsRowDeformation.exists_map_comm {x y : SystemDeformation A}
    (f : x.module ⟶ y.module)
    (hx : IsRowDeformation D r δ hb x 0) (hy : IsRowDeformation D r δ hb y 0) :
    ∃ φ : x ⟶ y, φ.linear = f ∧
      ∀ (ε : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module)
        (u : x ⟶ x) (v : y ⟶ y), IsRowTwist r hb x ε u →
          IsRowTwist r hb y (f.hom.lTensor _ ε) v → u ≫ φ = φ ≫ v :=
  Exists.elim (hx.exists_map hb hD f
      (Eq.mpr (congrArg (IsRowDeformation D r δ hb y) (map_zero _)) hy)) fun φ hφ ↦
    ⟨φ, hφ, fun _ _ _ hu hv ↦ hu.comm hb φ (by rw [hφ]; exact hv)⟩

omit [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S] in
/-- A tensor has at most one automorphism. -/
theorem IsRowTwist.unique {x : SystemDeformation A}
    {ε : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    {u v : x ⟶ x} (hu : IsRowTwist r hb x ε u) (hv : IsRowTwist r hb x ε v) : u = v :=
  (Category.comp_id u).symm.trans
    ((hu.comm hb (𝟙 x) (holds_of_eq_of_eq hv (LinearMap.lTensor_id_apply _ _ ε).symm rfl)).trans
      (Category.id_comp v))

/-- The bijections send a horizontal row to the loops conjugate to its automorphism. -/
def IsRowLoops (s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ P)
    (φm : ∀ V : ModuleCat.{u} A.toBunPoint.algebra,
      ModuleCat.of A.toBunPoint.algebra
          (LinearMap.ker (rowsDerivativeLinear (m := fun i l ↦ antipode k (d l i)) hδ))
        ⊗[A.toBunPoint.algebra] V ≃ SSet.π₀ (objectFibre (pathFibreProduct s s) (T.obj V))) :
    Prop :=
  ∀ (x : SystemDeformation A), IsRowDeformation D r δ hb x 0 →
  ∀ (t : ModuleCat.of A.toBunPoint.algebra
      (LinearMap.ker (rowsDerivativeLinear (m := fun i l ↦ antipode k (d l i)) hδ))
        ⊗[A.toBunPoint.algebra] x.module) (u : x ⟶ x)
    (_ : (ObjectDeformation.forget _ (toAlgebra U _) A).IsHomLift (𝟙 x.module) u),
    IsRowTwist r hb x
      ((LinearMap.ker (rowsDerivativeLinear (m := fun i l ↦ antipode k (d l i)) hδ)).subtype.rTensor
        x.module t) u →
    ∀ z : (objectFibre (pathFibreProduct s s) (T.obj x.module)) _⦋0⦌,
      SSet.π₀.mk z = φm x.module t ↔
        ∃ c : hoVertex (sectionValue s (objectVertex (T.obj x.module))) ⟶
            (classifiedFunctor Ψ hΨ x.module).obj ⟨x, rfl⟩,
          loopAtSection s z ≫ c =
            c ≫ (classifiedFunctor Ψ hΨ x.module).map (Functor.Fiber.homMk _ _ u)

variable (hA : A.connection.HasDerivation r δ) (hd : FDComod.IsComatrix (k := k) d)
  (hK : IsField A.toBunPoint.algebra)
  (hp : leftFibrations
    (nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A)))
  (hP : leftFibrations P.hom)
  (hfib : ∀ a, HigherCat.IsWeakEquivalence (mapOver.fibrePushforward
    (P := Over.mk (nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A)))
      Ψ hΨ (rfl : (nerveMap T).app _ a = _)))

include hb hD hδ hA hd in
/-- A deformation with row zero receives every deformation of its module by a map over zero. -/
theorem IsRowDeformation.exists_map_zero [Algebra.Smooth k H] {o x : SystemDeformation A}
    (ho : IsRowDeformation D r δ hb o 0) : ∃ φ : x ⟶ o, φ.linear = 0 := by
  refine Exists.elim (exists_isRowDeformation hb hδ hA hd x) fun t ht ↦ ?_
  refine ht.exists_map hb hD (0 : x.module ⟶ o.module) ?_
  have e : (0 : x.module ⟶ o.module).hom.lTensor
      (r.torsor.rows (fun i l ↦ antipode k (d l i))) t = 0 :=
    (LinearMap.congr_fun (LinearMap.lTensor_zero _) t)
  exact Eq.mpr (congrArg (IsRowDeformation D r δ hb o) e) ho

set_option linter.unusedSectionVars false in -- slow on this statement
include hD hδ hd hK in
/-- **Horizontal tensors are the automorphisms over the identity** of a deformation with row
zero, composed by adding. -/
private theorem IsRowDeformation.exists_fiberTwists {x : SystemDeformation A}
    (hx : IsRowDeformation D r δ hb x 0) :
    ∃ tw : LinearMap.ker (rowsDerivativeLinear (m := fun i l ↦ antipode k (d l i)) hδ)
        ⊗[A.toBunPoint.algebra] x.module →
          ((Functor.Fiber.mk (p := ObjectDeformation.forget _ (toAlgebra U _) A) (a := x) rfl) ⟶
            Functor.Fiber.mk (p := ObjectDeformation.forget _ (toAlgebra U _) A) (a := x) rfl),
      Function.Bijective tw ∧ (∀ t t', tw (t + t') = tw t ≫ tw t') ∧
        ∀ t, IsRowTwist r hb x ((Submodule.subtype _).rTensor x.module t) (tw t).1 := by
  have hker := injective_and_exact_rTensor_ker
    (rowsDerivativeLinear (m := fun i l ↦ antipode k (d l i)) hδ) (V := x.module) hK
  choose u hu using fun t ↦ hx.exists_isRowTwist hb hδ hD hd ((hker.2 _).2 ⟨t, rfl⟩)
  refine ⟨fun t ↦ ⟨u t, isHomLift_linear _ (hu t).1⟩, ⟨fun t t' h ↦ ?_, fun v ↦ ?_⟩,
    fun t t' ↦ ?_, hu⟩
  · exact hker.1 ((hu t).injective hb hd
      (holds_of_eq_of_eq (hu t') rfl (congrArg Subtype.val h).symm))
  · have hl : v.1.linear = 𝟙 x.module :=
      (@IsHomLift.fac' _ _ _ _ (ObjectDeformation.forget _ (toAlgebra U _) A) _ _ _ _
        (𝟙 x.module) v.1 v.2).trans ((Category.id_comp _).trans (Category.id_comp _))
    refine Exists.elim (hx.exists_of_automorphism hb hδ hd hl) fun ε hε ↦ ?_
    refine Exists.elim ((hker.2 ε).1 hε.1) fun t ht ↦ ⟨t, Subtype.ext ?_⟩
    exact (hu t).unique hb (holds_of_eq_of_eq hε.2 ht.symm rfl)
  · exact Subtype.ext ((hu (t + t')).unique hb
      (holds_of_eq_of_eq ((hu t).add hb (hu t')) (map_add _ t t').symm rfl))

set_option linter.unusedSectionVars false in -- slow on this statement
include hb hD hδ hA hd hK hp hP hfib in
/-- **The loops at a section of the deformations on a chart** are the horizontal rows. -/
theorem exists_isRowLoops [Algebra.Smooth k H] (s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ P) :
    ∃ φm : ∀ V : ModuleCat.{u} A.toBunPoint.algebra, ModuleCat.of A.toBunPoint.algebra
          (LinearMap.ker (rowsDerivativeLinear (m := fun i l ↦ antipode k (d l i)) hδ))
        ⊗[A.toBunPoint.algebra] V ≃ SSet.π₀ (objectFibre (pathFibreProduct s s) (T.obj V)),
      IsTensorComponents T _ φm ∧ IsRowLoops hb hδ Ψ hΨ s φm := by
  choose X h hl ho using fun V ↦ exists_deformation_of_row hb hδ hA hD V 0
  let o (V : ModuleCat.{u} A.toBunPoint.algebra) :
      (ObjectDeformation.forget _ (toAlgebra U _) A).Fiber V := ⟨⟨V, X V, h V, hl V⟩, rfl⟩
  have hzero (V : ModuleCat.{u} A.toBunPoint.algebra)
      (x : (ObjectDeformation.forget _ (toAlgebra U _) A).Fiber V) :
      ∃ φ : x.1 ⟶ (o V).1,
        (ObjectDeformation.forget _ (toAlgebra U _) A).IsHomLift (0 : V ⟶ V) φ := by
    obtain ⟨x, rfl⟩ := x
    exact Exists.elim ((ho x.module).exists_map_zero (x := x) hb hD hδ hA hd) fun φ hφ ↦
      ⟨φ, isHomLift_linear φ hφ⟩
  choose tw htw hadd hrow using fun V ↦ (ho V).exists_fiberTwists hb hD hδ hd hK
  have hmap {V V' : ModuleCat.{u} A.toBunPoint.algebra} (f : V ⟶ V') :
      ∃ φ : (o V).1 ⟶ (o V').1, (ObjectDeformation.forget _ (toAlgebra U _) A).IsHomLift f φ ∧
        ∀ t, (tw V t).1 ≫ φ = φ ≫ (tw V' (f.hom.lTensor _ t)).1 :=
    Exists.elim ((ho V).exists_map_comm hb hD f (ho V')) fun φ hφ ↦
      ⟨φ, isHomLift_linear φ hφ.1, fun t ↦ hφ.2 _ _ _ (hrow V t)
          (Eq.mpr (congrArg (fun w ↦ IsRowTwist r hb (o V').1 w (tw V' (f.hom.lTensor _ t)).1)
            (lTensor_rTensor_apply (Submodule.subtype _) f.hom t)) (hrow V' (f.hom.lTensor _ t)))⟩
  have hsec (V : ModuleCat.{u} A.toBunPoint.algebra) :=
    π₀_mk_sectionValue_eq_classifiedPoint Ψ hΨ hp hP hfib s (o V) (hzero V)
  refine Exists.elim (exists_isClassifiedLoops Ψ hΨ hp hP hfib s
    (L := ModuleCat.of A.toBunPoint.algebra
      (LinearMap.ker (rowsDerivativeLinear (m := fun i l ↦ antipode k (d l i)) hδ)))
    o hsec tw htw hadd hmap) fun φm hφm ↦ ?_
  refine ⟨φm, hφm.1, fun x hx t u hu hut z ↦ (hφm.2 x.module t z).trans ?_⟩
  refine Exists.elim (hx.exists_map_comm hb hD (y := (o x.module).1) (𝟙 x.module)
    (ho x.module)) fun a ha ↦ ?_
  refine Exists.elim (IsRowDeformation.exists_map_comm hb hD (x := (o x.module).1) (y := x)
      (𝟙 x.module)
    (ho x.module) hx) fun a' ha' ↦ ?_
  have := isHomLift_linear a ha.1
  have := isHomLift_linear a' ha'.1
  have e : ∀ ε : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module,
      (𝟙 x.module : x.module ⟶ _).hom.lTensor _ ε = ε :=
    fun ε ↦ LinearMap.lTensor_id_apply _ _ ε
  exact ⟨exists_conj_map _ (a := o x.module) (a' := ⟨x, rfl⟩) ⟨a', inferInstance⟩
      (Subtype.ext (ha'.2 _ _ u (hrow _ t) (holds_of_eq_of_eq hut (e _).symm rfl))),
    exists_conj_map _ (a := ⟨x, rfl⟩) (a' := o x.module) ⟨a, inferInstance⟩
      (Subtype.ext (ha.2 _ u _ hut (holds_of_eq_of_eq (hrow _ t) (e _).symm rfl)))⟩

end LanglandsSpectral.Internal

end
