import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartDeformations
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowsAlong
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ChartAlong
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies

/-!
# Deformations over deformations of reductions

On an affine curve with a coordinate every deformation of the smaller bundle of a reduction is
that of a deformation of the reduction, and the row of the larger bundle is the image by the
differential of that of the smaller one.

## Main results

* `LanglandsSpectral.Internal.exists_system_over_of_row`
* `LanglandsSpectral.Internal.exists_torsorMapAlong_of_isRowOfLift`
* `LanglandsSpectral.Internal.IsRowDeformation.exists_reduction`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open DerivedGeometry (squareZeroFst)
open ClassicalLanglands
open DeRhamCrystal (parameters)
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

namespace LanglandsSpectral.Internal

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  {S : Type u} [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U} [IsIso j] {D : Derivation k S S}
  (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
  {n : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hD in
/-- **Every row over a split extension is that of a bundle with connection over the extension.** -/
theorem exists_system_over_of_row [Algebra.FinitePresentation k H]
    {A : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
    {r : AffineRestriction A.toBunPoint.torsor (prodChart j A.toBunPoint.algebra)}
    {δ : Derivation k r.torsor.A r.torsor.A}
    (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
    (hA : A.connection.HasDerivation r δ) {R : CommAlgCat.{u} k} (ψ : R ⟶ A.toBunPoint.algebra)
    {V : Type u} [AddCommGroup V] [Module A.toBunPoint.algebra V]
    {ι : A.toBunPoint.algebra →ₐ[k] R} {z : V →+ R} (hz : IsSplitExtension ι ψ.hom z)
    (t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] V) :
    ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (U ⊗ parameters R))
      (C : P.ConnectionAlongFst)
      (h : (⟨⟨R, P⟩, C⟩ : LocalSystemPoint U _) ⟶ A) (hh : h.toBunHom.map = ψ)
      (E : AffineRestriction P (prodChart j R)) (δE : Derivation k E.torsor.A E.torsor.A)
      (q : AffineTorsor.Hom (Algebra.TensorProduct.map h.toBunHom.map.hom (AlgHom.id k S))
        E.torsor r.torsor),
      E.torsor.IsConnectionOver (baseDerivation R D) δE ∧ C.HasDerivation E δE ∧
        algHomEquivSpec q.toAlgHom ≫ E.point = r.point ≫ h.toBunHom.torsor.hom ∧
        IsRowOfLift (p := h.toBunHom.map.hom) (ι := ι) (hh.symm ▸ hz) q hb δ δE t := by
  obtain ⟨E₀, q₀, δ₀, h₀, hq₀, ht₀⟩ := exists_lift_isRowOfLift (T := r.torsor) hz hb hδ t
  obtain ⟨P, E, δE, C, rfl, hδE, hE, hC⟩ :=
    exists_chartSystem_of_derivation (j := j) hD (R := R) E₀ h₀
  obtain rfl := eq_of_heq hδE
  obtain ⟨h, hh, hpt⟩ := exists_hom_of_isRestriction (P := ⟨⟨R, P⟩, C⟩) (Q := A) (r := E) (r' := r)
    hD hC hδ hA ψ q₀ hq₀
  subst hh
  exact ⟨P, C, h, rfl, E, δE, q₀, hE, hC, hpt, ht₀⟩

variable {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {n' : ℕ} {d' : Fin n' → Fin n' → H'} {b' : Module.Basis (Fin n') k (PointDerivation k H')}
  (hb' : ∀ j, adjointCoact k H' (b' j) = ∑ i, b' i ⊗ₜ d' i j)
  (hd : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))

section Lifts

variable {R₀ R : CommAlgCat.{u} k}
  {P₀' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (U ⊗ parameters R₀)}
  {P₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (U ⊗ parameters R₀)}
  {w₀ : TorsorMapAlong π P₀' P₀}
  {r : AffineRestriction P₀ (prodChart j R₀)} {r' : AffineRestriction P₀' (prodChart j R₀)}
  {δ : Derivation k r.torsor.A r.torsor.A} {δ' : Derivation k r'.torsor.A r'.torsor.A}
  {f : HomAlong π (AlgHom.id k (R₀ ⊗[k] S)) r.torsor r'.torsor}
  {P' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (U ⊗ parameters R)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (U ⊗ parameters R)}
  {E : AffineRestriction P (prodChart j R)} {E' : AffineRestriction P' (prodChart j R)}
  {δE : Derivation k E.torsor.A E.torsor.A} {δE' : Derivation k E'.torsor.A E'.torsor.A}
  {p : R →ₐ[k] R₀} {ι : R₀ →ₐ[k] R} {V : Type u} [AddCommGroup V] [Module R₀ V] {z : V →+ R}
  {q : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k S)) E.torsor r.torsor}
  {q' : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k S)) E'.torsor r'.torsor}

include hD hb hb' hd in
omit [SmoothOfRelativeDimension 1 U.hom] in
/-- **Systems whose rows correspond by the differential correspond by a compatible map along the
map of groups**, commuting with the maps to the given ones. -/
theorem exists_torsorMapAlong_of_isRowOfLift (hz : IsSplitExtension ι p z)
    (hfp : algHomEquivSpec f.toAlgHom ≫ r.point = r'.point ≫ w₀.hom)
    (hf : ∀ x, f.toAlgHom (δ x) = δ' (f.toAlgHom x))
    (hE : E.torsor.IsConnectionOver (baseDerivation R D) δE)
    (hE' : E'.torsor.IsConnectionOver (baseDerivation R D) δE')
    {C : P.ConnectionAlongFst} {C' : P'.ConnectionAlongFst}
    (hC : C.HasDerivation E δE) (hC' : C'.HasDerivation E' δE')
    {t' : r'.torsor.rows (fun i l ↦ antipode k (d' l i)) ⊗[R₀] V}
    (ht' : IsRowOfLift hz q' hb' δ' δE' t')
    (ht : IsRowOfLift hz q hb δ δE ((f.differentialRowsLinear hb hb' hd).rTensor V t'))
    {m : P₀.tot ⟶ P.tot} {m' : P₀'.tot ⟶ P'.tot}
    (hm : algHomEquivSpec q.toAlgHom ≫ E.point = r.point ≫ m)
    (hm' : algHomEquivSpec q'.toAlgHom ≫ E'.point = r'.point ≫ m') :
    ∃ w : TorsorMapAlong π P' P, w.IsCompatible C' C ∧ m' ≫ w.hom = w₀.hom ≫ m := by
  obtain ⟨g, hgq, hgδ⟩ := exists_homAlong_of_isRowOfLift hb hb' hd f hz hf hE hE' ht' ht
  have : IsIso (prodChart j R) := isIso_prodChart (j := j) R
  have : IsIso (prodChart j R₀) := isIso_prodChart (j := j) R₀
  obtain ⟨w, hw⟩ := exists_torsorMapAlong_of_homAlong (r := E) (r' := E') g
  refine ⟨w, isCompatible_of_homAlong hD hE' hC hC' hgδ w hw, ?_⟩
  have := r'.isIso_point
  refine (cancel_epi r'.point).1 ?_
  rw [← reassoc_of% hm', ← hw, ← reassoc_of% hfp, ← hm, ← algHomEquivSpec_comp_assoc,
    ← algHomEquivSpec_comp_assoc]
  exact congrArg (algHomEquivSpec · ≫ E.point) (AlgHom.ext hgq)

end Lifts


variable {a : Reduction π U}
  {r : AffineRestriction a.bundle.toBunPoint.torsor (prodChart j a.bundle.toBunPoint.algebra)}
  {r' : AffineRestriction a.torsor (prodChart j a.bundle.toBunPoint.algebra)}
  {δ : Derivation k r.torsor.A r.torsor.A} {δ' : Derivation k r'.torsor.A r'.torsor.A}
  {f : HomAlong π (AlgHom.id k (a.bundle.toBunPoint.algebra ⊗[k] S)) r.torsor r'.torsor}

-- The algebras of the two bundles of the reduction are unified up to the structure projections.
set_option maxHeartbeats 400000 in
include hD in
/-- **A deformation of the smaller bundle of a reduction is that of a deformation of the
reduction**, over the map of algebras of the first and compatibly with the maps to the reduction,
the row of the larger bundle being the image by the differential of that of the smaller. -/
theorem IsRowDeformation.exists_reduction [Algebra.FinitePresentation k H]
    (hδ : r.torsor.IsConnectionOver (baseDerivation a.bundle.toBunPoint.algebra D) δ)
    (hA : a.bundle.connection.HasDerivation r δ)
    (hfp : algHomEquivSpec f.toAlgHom ≫ r.point = r'.point ≫ a.map.hom)
    (hf : ∀ x, f.toAlgHom (δ x) = δ' (f.toAlgHom x))
    {x' : SystemDeformation a.small}
    {t' : r'.torsor.rows (fun i l ↦ antipode k (d' l i))
      ⊗[a.bundle.toBunPoint.algebra] x'.module}
    (h' : IsRowDeformation (A := a.small) D r' δ' hb' x' t') :
    ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (U ⊗ parameters x'.obj.toBunPoint.algebra))
      (C : P.ConnectionAlongFst) (w : TorsorMapAlong π x'.obj.toBunPoint.torsor P)
      (h : (⟨⟨x'.obj.toBunPoint.algebra, P⟩, C⟩ : LocalSystemPoint U _) ⟶ a.bundle)
      (hl : (LocalSystemPoint.toAlgebra U _).IsHomLift
        ((squareZeroFst a.bundle.toBunPoint.algebra).app x'.module) h),
      w.IsCompatible x'.obj.connection C ∧ x'.hom.toBunHom.map = h.toBunHom.map ∧
        x'.hom.toBunHom.torsor.hom ≫ w.hom = a.map.hom ≫ h.toBunHom.torsor.hom ∧
        IsRowDeformation D r δ hb ⟨x'.module, _, h, hl⟩
          ((f.differentialRowsLinear hb hb' hd).rTensor x'.module t') := by
  obtain ⟨E', δE', q', hE', hxE', hq', ht'⟩ := h'
  obtain ⟨P, C, h, hh, E, δE, q, hE, hC, hpt, ht⟩ := exists_system_over_of_row hD hb hδ hA
    x'.hom.toBunHom.map (isSplitExtension_deformation x')
    ((f.differentialRowsLinear hb hb' hd).rTensor x'.module t')
  have hl : (LocalSystemPoint.toAlgebra U _).IsHomLift
      ((squareZeroFst a.bundle.toBunPoint.algebra).app x'.module) h :=
    IsHomLift.of_fac' _ _ _ (ObjectDeformation.obj_algebra x') rfl
      (hh.trans (@IsHomLift.fac' _ _ _ _ (LocalSystemPoint.toAlgebra U _) _ _ _ _
        ((squareZeroFst a.small.toBunPoint.algebra).app x'.module) x'.hom x'.isHomLift))
  obtain ⟨w, hw, hcomm⟩ := exists_torsorMapAlong_of_isRowOfLift (w₀ := a.map)
    (q := ⟨q.toAlgHom, q.isEquivariant, fun c ↦ (q.map_algebraMap c).trans (by rw [hh])⟩)
    hD hb hb' hd
    (isSplitExtension_deformation x') hfp hf hE hE' hC hxE' ht'
    (by obtain ⟨c, hc₁, hc₂⟩ := ht; exact ⟨c, hc₁, hc₂⟩) hpt hq'
  refine ⟨P, C, w, h, hl, hw, hh.symm, hcomm, ?_⟩
  obtain ⟨c, hc₁, hc₂⟩ := ht
  exact ⟨E, δE, q, hE, hC, hpt, c, hc₁, hc₂⟩

end LanglandsSpectral.Internal

end
