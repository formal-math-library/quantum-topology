import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.DeformationFromForms
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartComponents
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowReductions
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.FormClassesPush

/-!
# Squares of classified deformations of a reduction

Let a homotopy of families on the reductions on an affine curve with a coordinate join the images
of the points of the smaller bundles to the points of the bundles.  Then over every class of rows
of the smaller bundle there is a square of points: its sides are the paths of deformations whose
classes are this class and its image by the differential, and its end is the value of the homotopy.

## Main results

* `LanglandsSpectral.Internal.exists_pathSquare_of_rowClass`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct
open InfinityCat SSet
open LocalSystemPoint (toAlgebra)

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

namespace LanglandsSpectral.Internal

section Classes

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {n n' : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d' : Fin n' → Fin n' → H'} {b' : Module.Basis (Fin n') k (PointDerivation k H')}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  (hb' : ∀ j, adjointCoact k H' (b' j) = ∑ i, b' i ⊗ₜ d' i j)
  (hd : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
  {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {D : Derivation k S S}
  {T : AffineTorsor k H (R ⊗[k] S)} {T' : AffineTorsor k H' (R ⊗[k] S)}
  (f : HomAlong π (AlgHom.id k (R ⊗[k] S)) T T') {δ : Derivation k T.A T.A}
  (hδ : T.IsConnectionOver (baseDerivation R D) δ) {δ' : Derivation k T'.A T'.A}
  (hδ' : T'.IsConnectionOver (baseDerivation R D) δ')
  (hf : ∀ a, f.toAlgHom (δ a) = δ' (f.toAlgHom a)) (V : Type u) [AddCommGroup V] [Module R V]

/-- The differential on classes of rows sends the class of a tensor to that of its image. -/
theorem differentialRowClasses_rTensor_rowClass
    (t : T'.rows (fun i l ↦ antipode k (d' l i)) ⊗[R] V) :
    (f.differentialRowClasses hb hb' hd hδ hδ' hf).rTensor V
        (rowClass hδ' (fun i l ↦ antipode k (d' l i)) V t) =
      rowClass hδ (fun i l ↦ antipode k (d l i)) V
        ((f.differentialRowsLinear hb hb' hd).rTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x v => rfl

end Classes

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  {S : Type u} [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U} [IsIso j] {D : Derivation k S S}
  (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
  {n n' : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d' : Fin n' → Fin n' → H'} {b' : Module.Basis (Fin n') k (PointDerivation k H')}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  (hb' : ∀ j, adjointCoact k H' (b' j) = ∑ i, b' i ⊗ₜ d' i j)
  (hd : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
  {a : Reduction π U}
  {r : AffineRestriction a.bundle.toBunPoint.torsor (prodChart j a.bundle.toBunPoint.algebra)}
  {r' : AffineRestriction a.torsor (prodChart j a.bundle.toBunPoint.algebra)}
  {δ : Derivation k r.torsor.A r.torsor.A} {δ' : Derivation k r'.torsor.A r'.torsor.A}
  (hδ : r.torsor.IsConnectionOver (baseDerivation a.bundle.toBunPoint.algebra D) δ)
  (hA : a.bundle.connection.HasDerivation r δ)
  (hδ' : r'.torsor.IsConnectionOver (baseDerivation a.bundle.toBunPoint.algebra D) δ')
  (hA' : a.connection.HasDerivation r' δ')
  {f : HomAlong π (AlgHom.id k (a.bundle.toBunPoint.algebra ⊗[k] S)) r.torsor r'.torsor}
  (hfp : algHomEquivSpec f.toAlgHom ≫ r.point = r'.point ≫ a.map.hom)
  (hf : ∀ x, f.toAlgHom (δ x) = δ' (f.toAlgHom x))
  {Y Y' : Prestack k} (F : Y'.obj ⟶ Y.obj)
  {g : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    Y.points}
  {g' : (nerve (LocalSystemPoint U ((Spec (.of H')).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    Y'.points}
  (hg : g ≫ Y.proj = nerveMap (toAlgebra U _ ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k)
  (hg' : g' ≫ Y'.proj = nerveMap (toAlgebra U _ ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k)
  {σ : Y.points _⦋0⦌} {σ' : Y'.points _⦋0⦌}
  (hσ : g.app (op ⦋0⦌) (nerveEquiv.symm a.bundle) = σ)
  (hσ' : g'.app (op ⦋0⦌) (nerveEquiv.symm a.small) = σ')

omit [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S] [IsIso j]
  [Algebra.FiniteType k H] [Algebra.FiniteType k H'] in
/-- A homotopy of families gives over a map of reductions a square on the paths of the two maps. -/
theorem arrowSquare_spec {M : SimplicialObject (ModuleCat.{u} a.bundle.toBunPoint.algebra)}
    {Hh : (nerve (Reduction π U) : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y.points}
    {α : (nerve (Reduction π U) : SSet.{u + 1}) ⟶ animatedAlgebras k}
    (hHh : Hh ≫ Y.proj = fst _ _ ≫ α)
    (hHh₀ : ι₀ ≫ Hh = nerveMap (Reduction.toSmall π U) ≫ g' ≫ F.left)
    (hHh₁ : ι₁ ≫ Hh = nerveMap (Reduction.toBundle π U) ≫ g)
    {e : Reduction π U} (m : e ⟶ a)
    {w' : (moduleFibre (deformationsOver a.bundle.toBunPoint.algebra Y' σ') M) _⦋0⦌}
    {w : (moduleFibre (deformationsOver a.bundle.toBunPoint.algebra Y σ) M) _⦋0⦌}
    (hw' : deformationPath w' = InfinityCat.arrowMap m.small ≫ g')
    (hw : deformationPath w = InfinityCat.arrowMap m.bundle ≫ g) :
    (arrowMap m ▷ Δ[1] ≫ Hh) ≫ Y.proj = fst _ _ ≫ augmentationPath M ∧
      ι₀ ≫ arrowMap m ▷ Δ[1] ≫ Hh = deformationPath w' ≫ F.left ∧
      ι₁ ≫ arrowMap m ▷ Δ[1] ≫ Hh = deformationPath w ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫
          arrowMap m ▷ Δ[1] ≫ Hh =
        lift (SSet.const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫ Hh := by
  have hs₁ : ι₁ ≫ arrowMap m ▷ Δ[1] ≫ Hh = deformationPath w := by
    rw [hw, ι₁_comp_assoc, hHh₁, reassoc_of% InfinityCat.arrowMap_nerveMap]
    rfl
  refine ⟨?_, ?_, hs₁, ?_⟩
  · have hp : arrowMap m ▷ Δ[1] ≫ Hh ≫ Y.proj = fst _ _ ≫ arrowMap m ≫ α := by
      rw [hHh, whiskerRight_fst_assoc]
    rw [Category.assoc, hp]
    refine congrArg _ (Eq.trans ?_ ((congrArg (· ≫ Y.proj) hs₁).trans (deformationPath_proj _)))
    rw [Category.assoc, Category.assoc, hp, ι₁_fst_assoc]
  · rw [hw', ι₀_comp_assoc, hHh₀, reassoc_of% InfinityCat.arrowMap_nerveMap]
    rfl
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact congrArg (fun v => lift (SSet.const v) (𝟙 _) ≫ Hh) (InfinityCat.arrowMap_app_one m)

-- The linter of unused section variables traverses the proof term without sharing.
set_option linter.unusedSectionVars false in
include hD hA hA' hfp in
/-- **Over every class of rows of the smaller bundle a homotopy of families gives a square of the
paths of deformations**, the classes of whose sides correspond by the differential. -/
theorem exists_pathSquare_of_rowClass [Algebra.FinitePresentation k H]
    [Algebra.FinitePresentation k H']
    {φ : ∀ V : ModuleCat.{u} a.bundle.toBunPoint.algebra,
      rowClassesModule d hδ ⊗[a.bundle.toBunPoint.algebra] V ≃
        SSet.π₀ (objectFibre (deformationsOver a.bundle.toBunPoint.algebra Y σ)
          ((constModules a.bundle.toBunPoint.algebra).obj V))}
    {φ' : ∀ V : ModuleCat.{u} a.bundle.toBunPoint.algebra,
      rowClassesModule (A := a.small) d' hδ' ⊗[a.bundle.toBunPoint.algebra] V ≃
        SSet.π₀ (objectFibre (deformationsOver a.bundle.toBunPoint.algebra Y' σ')
          ((constModules a.bundle.toBunPoint.algebra).obj V))}
    (hφ : IsRowComponents D δ hb hδ
      (ObjectDeformation.classify a.bundle.toBunPoint.algebra (toAlgebra U _) a.bundle hg hσ rfl)
      (ObjectDeformation.classify_comp a.bundle.toBunPoint.algebra (toAlgebra U _) a.bundle hg hσ
        rfl) φ)
    (hφ' : IsRowComponents (A := a.small) D δ' hb' hδ'
      (ObjectDeformation.classify a.bundle.toBunPoint.algebra (toAlgebra U _) a.small hg' hσ' rfl)
      (ObjectDeformation.classify_comp a.bundle.toBunPoint.algebra (toAlgebra U _) a.small hg' hσ'
        rfl) φ')
    {Hh : (nerve (Reduction π U) : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y.points}
    {α : (nerve (Reduction π U) : SSet.{u + 1}) ⟶ animatedAlgebras k}
    (hHh : Hh ≫ Y.proj = fst _ _ ≫ α)
    (hHh₀ : ι₀ ≫ Hh = nerveMap (Reduction.toSmall π U) ≫ g' ≫ F.left)
    (hHh₁ : ι₁ ≫ Hh = nerveMap (Reduction.toBundle π U) ≫ g)
    (V : ModuleCat.{u} a.bundle.toBunPoint.algebra)
    (c' : rowClassesModule (A := a.small) d' hδ' ⊗[a.bundle.toBunPoint.algebra] V) :
    ∃ (w' : (moduleFibre (deformationsOver a.bundle.toBunPoint.algebra Y' σ')
        ((constModules a.bundle.toBunPoint.algebra).obj V)) _⦋0⦌)
      (w : (moduleFibre (deformationsOver a.bundle.toBunPoint.algebra Y σ)
        ((constModules a.bundle.toBunPoint.algebra).obj V)) _⦋0⦌)
      (P : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y.points),
      φ' V c' = SSet.π₀.mk w' ∧
      φ V ((f.differentialRowClasses hb hb' hd hδ hδ' hf).rTensor V c') = SSet.π₀.mk w ∧
      P ≫ Y.proj = fst _ _ ≫
        augmentationPath ((constModules a.bundle.toBunPoint.algebra).obj V) ∧
      ι₀ ≫ P = deformationPath w' ≫ F.left ∧ ι₁ ≫ P = deformationPath w ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫ P =
        lift (SSet.const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫ Hh := by
  refine (LinearMap.rTensor_surjective V (Submodule.mkQ_surjective
    (LinearMap.range (rowsDerivativeLinear (m := fun i l ↦ antipode k (d' l i)) hδ'))) c').elim
    fun t' ht' => ?_
  refine (exists_deformation_of_row (A := a.small) hb' hδ' hA' hD V t').elim fun X' e' =>
    e'.elim fun h' e' => e'.elim fun hl' hx' => ?_
  let x' : SystemDeformation a.small := ⟨V, X', h', hl'⟩
  refine (IsRowDeformation.exists_reduction (x' := x') hD hb hb' hd hδ hA hfp hf hx').elim
    fun Q e => e.elim fun C e => e.elim fun w e => e.elim fun h e => e.elim fun hl e => ?_
  have hw := e.1
  have hmap := e.2.1
  have hcomm := e.2.2.1
  have hx := e.2.2.2
  let x : SystemDeformation a.bundle := ⟨V, _, h, hl⟩
  let b₀ : Reduction π U :=
    ⟨⟨⟨X'.toBunPoint.algebra, Q⟩, C⟩, X'.toBunPoint.torsor, X'.connection, w, hw⟩
  let m : b₀ ⟶ a := ⟨h, h', hmap, hcomm⟩
  refine ⟨classifiedPoint
      (ObjectDeformation.classify a.bundle.toBunPoint.algebra (toAlgebra U _) a.small hg' hσ' rfl)
      (ObjectDeformation.classify_comp a.bundle.toBunPoint.algebra (toAlgebra U _) a.small hg' hσ'
        rfl) (Functor.Fiber.mk (rfl : (ObjectDeformation.forget a.bundle.toBunPoint.algebra
          (toAlgebra U _) a.small).obj x' = V)), classifiedPoint
      (ObjectDeformation.classify a.bundle.toBunPoint.algebra (toAlgebra U _) a.bundle hg hσ rfl)
      (ObjectDeformation.classify_comp a.bundle.toBunPoint.algebra (toAlgebra U _) a.bundle hg hσ
        rfl) (Functor.Fiber.mk (rfl : (ObjectDeformation.forget a.bundle.toBunPoint.algebra
          (toAlgebra U _) a.bundle).obj x = V)), arrowMap m ▷ Δ[1] ≫ Hh,
    (congrArg (φ' V) ht'.symm).trans (hφ' x' t' hx'), ?_, arrowSquare_spec F hHh hHh₀ hHh₁ m
      (deformationPath_classifiedPoint a.bundle.toBunPoint.algebra (toAlgebra U _) a.small g' hg'
        hσ' rfl _)
      (deformationPath_classifiedPoint a.bundle.toBunPoint.algebra (toAlgebra U _) a.bundle g hg
        hσ rfl _)⟩
  refine Eq.trans (congrArg (φ V) ?_) (hφ x _ hx)
  rw [← ht']
  exact differentialRowClasses_rTensor_rowClass hb hb' hd f hδ hδ' hf V t'

end LanglandsSpectral.Internal

end
