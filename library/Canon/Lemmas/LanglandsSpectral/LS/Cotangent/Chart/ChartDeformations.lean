import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartSystems
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.DeformationExtensions
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowClasses

/-!
# Deformations of a local system on an affine curve with a coordinate

In the chart a deformation of a local system over `K` is a lift of its torsor with connection, so
it has rows tensored with its module, up to derivatives.

What serves only the proofs about local systems is in the namespace `Internal`, here and in the
files built on this one; so its long statements stay out of the library search.

## Main definitions

* `LanglandsSpectral.Internal.IsRowDeformation`

## Main results

* `LanglandsSpectral.Internal.exists_isRowDeformation`
* `LanglandsSpectral.Internal.exists_deformation_of_row`
* `LanglandsSpectral.Internal.IsRowDeformation.exists_map`
* `LanglandsSpectral.Internal.IsRowDeformation.exists_add_eq_of_map`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open DerivedGeometry (squareZeroOfModule squareZeroFst)
open ClassicalLanglands
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

namespace LanglandsSpectral.Internal

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  {S : Type u} [CommRing S] [Algebra k S]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U}
  {D : Derivation k S S} {A : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
  (r : AffineRestriction A.toBunPoint.torsor (prodChart j A.toBunPoint.algebra))
  {δ : Derivation k r.torsor.A r.torsor.A} {n : ℕ} [Algebra.FiniteType k H]
  {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

variable (D δ) in
/-- The deformation has the row `t` in some chart of it. -/
def IsRowDeformation (x : SystemDeformation A)
    (t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module) : Prop :=
  ∃ (E : AffineRestriction x.obj.toBunPoint.torsor (prodChart j x.obj.toBunPoint.algebra))
    (δE : Derivation k E.torsor.A E.torsor.A)
    (q : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr x) (AlgHom.id k S))
      E.torsor r.torsor),
    E.torsor.IsConnectionOver (baseDerivation x.obj.toBunPoint.algebra D) δE ∧
      x.obj.connection.HasDerivation E δE ∧
      algHomEquivSpec q.toAlgHom ≫ E.point = r.point ≫ x.hom.toBunHom.torsor.hom ∧
      IsRowOfLift (isSplitExtension_deformation x) q hb δ δE t

variable {r} (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
  (hA : A.connection.HasDerivation r δ)
include hA hδ

omit [Algebra.FiniteType k H] in
/-- The chart of a deformation with its map to the torsor. -/
theorem exists_deformationChart (x : SystemDeformation A) :
    ∃ (E : AffineRestriction x.obj.toBunPoint.torsor (prodChart j x.obj.toBunPoint.algebra))
      (δE : Derivation k E.torsor.A E.torsor.A)
      (q : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr x) (AlgHom.id k S))
        E.torsor r.torsor),
      E.torsor.IsConnectionOver (baseDerivation x.obj.toBunPoint.algebra D) δE ∧
        x.obj.connection.HasDerivation E δE ∧
        algHomEquivSpec q.toAlgHom ≫ E.point = r.point ≫ x.hom.toBunHom.torsor.hom ∧
        q.IsRestriction 1 δE δ := by
  obtain ⟨E, δE, hE, hxE⟩ := LocalSystemPoint.exists_chartConnection j D x.obj
  obtain ⟨q, hq, hqr⟩ := LocalSystemPoint.exists_hom_isRestriction x.hom hE hxE hδ hA
  exact ⟨E, δE, q, hE, hxE, hq, hqr⟩

/-- **Every deformation has a row.** -/
theorem exists_isRowDeformation [Algebra.Smooth k H] (hd : FDComod.IsComatrix (k := k) d)
    (x : SystemDeformation A) : ∃ t, IsRowDeformation D r δ hb x t := by
  obtain ⟨E, δE, q, hE, hxE, hq, hqr⟩ := exists_deformationChart hδ hA x
  obtain ⟨t, ht⟩ := exists_isRowOfLift (isSplitExtension_deformation x) q hb hd.transpose_antipode
    hδ hE hqr
  exact ⟨t, E, δE, q, hE, hxE, hq, ht⟩

omit hA hδ in
/-- **The row is carried along maps of deformations** to every chart of the target. -/
private theorem IsRowDeformation.isRowOfLift {x y : SystemDeformation A}
    {t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    (h : IsRowDeformation D r δ hb x t) (φ : x ⟶ y)
    {E' : AffineRestriction y.obj.toBunPoint.torsor (prodChart j y.obj.toBunPoint.algebra)}
    {δ' : Derivation k E'.torsor.A E'.torsor.A}
    (hE' : E'.torsor.IsConnectionOver (baseDerivation y.obj.toBunPoint.algebra D) δ')
    (hyE : y.obj.connection.HasDerivation E' δ')
    {q' : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr y) (AlgHom.id k S))
      E'.torsor r.torsor}
    (hq' : algHomEquivSpec q'.toAlgHom ≫ E'.point = r.point ≫ y.hom.toBunHom.torsor.hom) :
    IsRowOfLift (isSplitExtension_deformation y) q' hb δ δ'
      (φ.linear.hom.lTensor (r.torsor.rows (fun i l ↦ antipode k (d l i))) t) := by
  obtain ⟨E, δE, q, hE, hxE, hq, ht⟩ := h
  obtain ⟨f, hf, hfr⟩ := LocalSystemPoint.exists_hom_isRestriction φ.map hE hxE hE' hyE
  refine ht.map (g := φ.map.toBunHom.map.hom) (isSplitExtension_deformation x) q hb
    (map_deformationIncl φ) φ.linear.hom
    (map_deformationInr φ) f ?_ hfr
  have hx : algHomEquivSpec q.toAlgHom ≫ E.point =
      r.point ≫ (φ.map ≫ y.hom).toBunHom.torsor.hom := by rw [φ.comm]; exact hq
  intro a
  let q₁ : AffineTorsor.Hom
      (Algebra.TensorProduct.map (φ.map ≫ y.hom).toBunHom.map.hom (AlgHom.id k S))
      E.torsor r.torsor :=
    ⟨q.toAlgHom, q.isEquivariant, fun c ↦ by rw [φ.comm]; exact q.map_algebraMap c⟩
  exact LocalSystemPoint.hom_comp_apply φ.map y.hom hf hq' (p := q₁) hx a

/-- **Maps of deformations carry rows.** -/
theorem IsRowDeformation.map {x y : SystemDeformation A}
    {t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    (h : IsRowDeformation D r δ hb x t) (φ : x ⟶ y) :
    IsRowDeformation D r δ hb y
      (φ.linear.hom.lTensor (r.torsor.rows (fun i l ↦ antipode k (d l i))) t) := by
  obtain ⟨E', δ', q', hE', hyE, hq', -⟩ := exists_deformationChart hδ hA y
  exact ⟨E', δ', q', hE', hyE, hq', h.isRowOfLift hb φ hE' hyE hq'⟩

omit hA in
/-- **Changing a row by a derivative.** -/
theorem IsRowDeformation.add {x : SystemDeformation A}
    {t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    (h : IsRowDeformation D r δ hb x t)
    (ε : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module) :
    IsRowDeformation D r δ hb x (t + (rowsDerivativeLinear hδ).rTensor x.module ε) := by
  obtain ⟨E, δE, q, hE, hxE, hq, ht⟩ := h
  exact ⟨E, δE, q, hE, hxE, hq, ht.add (isSplitExtension_deformation x) q hb hδ hE ε⟩

omit hA in
/-- **A map carries rows to rows up to a derivative.** -/
theorem IsRowDeformation.exists_add_eq_of_map (hd : FDComod.IsComatrix (k := k) d)
    {x y : SystemDeformation A}
    {t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    {t' : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] y.module}
    (h : IsRowDeformation D r δ hb x t) (h' : IsRowDeformation D r δ hb y t') (φ : x ⟶ y) :
    ∃ ε, φ.linear.hom.lTensor (r.torsor.rows (fun i l ↦ antipode k (d l i))) t +
      (rowsDerivativeLinear hδ).rTensor y.module ε = t' := by
  obtain ⟨E', δ', q', hE', hyE, hq', ht'⟩ := h'
  exact (h.isRowOfLift hb φ hE' hyE hq').exists_add_eq
    (isSplitExtension_deformation y) q' hb hd.transpose_antipode hδ hE' ht'

/-- **Every row is that of a deformation.** -/
theorem exists_deformation_of_row [IsIso j] [Algebra (Polynomial k) S]
    [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
    [Algebra.FinitePresentation k H] (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
    (V : ModuleCat.{u} A.toBunPoint.algebra)
    (t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] V) :
    ∃ (X : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) (h : X ⟶ A)
      (hl : (LocalSystemPoint.toAlgebra U _).IsHomLift
        ((squareZeroFst A.toBunPoint.algebra).app V) h),
      IsRowDeformation D r δ hb ⟨V, X, h, hl⟩ t := by
  let R := (squareZeroOfModule A.toBunPoint.algebra).obj V
  let p : R →ₐ[k] A.toBunPoint.algebra := ((squareZeroFst A.toBunPoint.algebra).app V).hom
  let ι : A.toBunPoint.algebra →ₐ[k] R :=
    { TrivSqZeroExt.inlHom A.toBunPoint.algebra V with commutes' := fun _ ↦ rfl }
  let z : V →+ R := (TrivSqZeroExt.inrHom A.toBunPoint.algebra V).toAddMonoidHom
  have hz : IsSplitExtension ι p z :=
    { retract := fun _ ↦ rfl
      map_zero := fun _ ↦ rfl
      map_smul := fun a v ↦ (TrivSqZeroExt.inl_mul_inr a v).symm
      mul_eq_zero := fun v w ↦ TrivSqZeroExt.inr_mul_inr _ v w
      exists_eq := fun y ↦ ⟨(y : TrivSqZeroExt A.toBunPoint.algebra V).snd,
        (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm⟩
      injective := TrivSqZeroExt.inr_injective }
  obtain ⟨E₀, q₀, δ₀, h₀, hq₀, ht₀⟩ := exists_lift_isRowOfLift (T := r.torsor) hz hb hδ t
  obtain ⟨P, E, δE, C, rfl, hδE, hE, hC⟩ :=
    exists_chartSystem_of_derivation (j := j) hD (R := R) E₀ h₀
  obtain rfl := eq_of_heq hδE
  let X : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))) := ⟨⟨R, P⟩, C⟩
  obtain ⟨h, hh, hpt⟩ := exists_hom_of_isRestriction (P := X) (Q := A) (r := E) (r' := r) hD hC hδ
    hA ((squareZeroFst A.toBunPoint.algebra).app V) q₀ hq₀
  have hl : (LocalSystemPoint.toAlgebra U _).IsHomLift
      ((squareZeroFst A.toBunPoint.algebra).app V) h :=
    IsHomLift.of_fac' _ _ _ rfl rfl
      (hh.trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  let q : AffineTorsor.Hom (Algebra.TensorProduct.map h.toBunHom.map.hom (AlgHom.id k S))
      E.torsor r.torsor :=
    ⟨q₀.toAlgHom, q₀.isEquivariant, fun c ↦ by rw [hh]; exact q₀.map_algebraMap c⟩
  obtain ⟨c, hqc, hc⟩ := ht₀
  exact ⟨X, h, hl, E, δE, q, hE, hC, hpt, c, hqc, hc⟩

omit hA hδ in
/-- **Rows that correspond give a map of deformations.** -/
theorem IsRowDeformation.exists_map [IsIso j] [Algebra (Polynomial k) S]
    [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
    (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1) {x y : SystemDeformation A}
    {t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    (f : x.module ⟶ y.module) (h : IsRowDeformation D r δ hb x t)
    (h' : IsRowDeformation D r δ hb y
      (f.hom.lTensor (r.torsor.rows (fun i l ↦ antipode k (d l i))) t)) :
    ∃ φ : x ⟶ y, φ.linear = f := by
  obtain ⟨E, δE, q, hE, hxE, hq, ht⟩ := h
  obtain ⟨E', δ', q', hE', hyE, hq', ht'⟩ := h'
  let ψ : x.obj.toBunPoint.algebra ⟶ y.obj.toBunPoint.algebra :=
    eqToHom (ObjectDeformation.obj_algebra x) ≫ (squareZeroOfModule A.toBunPoint.algebra).map f ≫
      eqToHom (ObjectDeformation.obj_algebra y).symm
  have hι : ∀ a, ψ.hom (deformationIncl x a) = deformationIncl y a := fun a ↦
    (congrArg (fun e ↦ (eqToHom (ObjectDeformation.obj_algebra y).symm).hom
      (((squareZeroOfModule A.toBunPoint.algebra).map f).hom e))
      (hom_eqToHom_symm_apply (ObjectDeformation.obj_algebra x) _)).trans
      (congrArg _ (TrivSqZeroExt.map_inl f.hom a))
  have hg : ∀ v, ψ.hom (deformationInr x v) = deformationInr y (f v) := fun v ↦
    (congrArg (fun e ↦ (eqToHom (ObjectDeformation.obj_algebra y).symm).hom
      (((squareZeroOfModule A.toBunPoint.algebra).map f).hom e))
      (hom_eqToHom_symm_apply (ObjectDeformation.obj_algebra x) _)).trans
      (congrArg _ (TrivSqZeroExt.map_inr f.hom v))
  have hp : ∀ a, deformationRetr y (ψ.hom a) = deformationRetr x a := fun a ↦ by
    obtain ⟨v, hv⟩ := (isSplitExtension_deformation x).exists_eq a
    rw [hv, map_add, map_add, map_add, hι, hg, (isSplitExtension_deformation y).retract,
      (isSplitExtension_deformation y).map_zero, (isSplitExtension_deformation x).retract,
      (isSplitExtension_deformation x).map_zero]
  obtain ⟨F, hF, hFr⟩ := ht.exists_hom (isSplitExtension_deformation x) q hb hι hp f.hom hg hE
    hE' ht'
  obtain ⟨m, hm, hmpt⟩ := exists_hom_of_isRestriction hD hxE hE' hyE ψ F hFr
  have hlift : (LocalSystemPoint.toAlgebra U _).IsHomLift
      ((squareZeroOfModule A.toBunPoint.algebra).map f) m :=
    IsHomLift.of_fac' _ _ _ (ObjectDeformation.obj_algebra x) (ObjectDeformation.obj_algebra y) hm
  refine ⟨⟨f, m, hlift, localSystem_hom_ext (j := j) r ?_ ?_⟩, rfl⟩
  · show m.toBunHom.map ≫ y.hom.toBunHom.map = x.hom.toBunHom.map
    refine CommAlgCat.hom_ext (AlgHom.ext fun a ↦ ?_)
    rw [hm]
    exact hp a
  · show r.point ≫ y.hom.toBunHom.torsor.hom ≫ m.toBunHom.torsor.hom =
      r.point ≫ x.hom.toBunHom.torsor.hom
    rw [← Category.assoc, ← hq', Category.assoc, ← hmpt, ← Category.assoc,
      ← algHomEquivSpec_comp, ← hq]
    exact congrArg (algHomEquivSpec · ≫ E.point) (AlgHom.ext hF)

end LanglandsSpectral.Internal

end
