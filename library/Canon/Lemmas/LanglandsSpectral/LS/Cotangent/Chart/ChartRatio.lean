import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.PointCharts
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.Kaehler

/-!
# Restriction between charts with coordinates

For a map of charts with coordinates the vector field of the target is the image of that of the
source times its value at the coordinate, and the torsors with derivation of a bundle with
connection on the two charts are related by a map that scales the derivation by this ratio.

## Main results

* `LanglandsSpectral.derivation_map_eq_mul`: the ratio.
* `LanglandsSpectral.exists_chartRestriction`: the map of the two torsors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Polynomial
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst MapOver)
open ClassicalLanglands (LocalSystemPoint)
open HopfAlgebra (AffineTorsor)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace LanglandsSpectral

/-- **The ratio of two vector fields**: along a map out of a ring with an étale coordinate a
derivation is determined by its value at the coordinate. -/
theorem derivation_map_eq_mul {k S S' : Type u} [CommRing k] [CommRing S] [Algebra k S]
    [CommRing S'] [Algebra k S'] [Algebra k[X] S] [IsScalarTower k k[X] S]
    [Algebra.FormallyUnramified k[X] S] {D : Derivation k S S}
    (hD : D (algebraMap k[X] S X) = 1) (D' : Derivation k S' S') (φ : S →ₐ[k] S') (a : S) :
    D' (φ a) = D' (φ (algebraMap k[X] S X)) * φ (D a) := by
  let _ : Module S S' := Module.compHom S' φ.toRingHom
  have : IsScalarTower k S S' := IsScalarTower.of_algebraMap_smul fun r x => by
    show φ (algebraMap k S r) * x = r • x
    rw [AlgHom.commutes, Algebra.smul_def]
  let e := D' (φ (algebraMap k[X] S X))
  let E : Derivation k S S' := Derivation.mk'
    { toFun := fun b => D' (φ b) - e * φ (D b)
      map_add' := fun b c => by simp [mul_add]; abel
      map_smul' := fun r b => by simp [smul_sub] }
    fun b c => by
      show D' (φ (b * c)) - e * φ (D (b * c)) =
        φ b * (D' (φ c) - e * φ (D c)) + φ c * (D' (φ b) - e * φ (D b))
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
      ring
  have hX : ∀ p : k[X], E (algebraMap k[X] S p) = 0 := fun p => by
    induction p using Polynomial.induction_on with
    | C r =>
      rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | monomial n r _ =>
      have h : E (algebraMap k[X] S X) = 0 := by
        show D' (φ (algebraMap k[X] S X)) - e * φ (D (algebraMap k[X] S X)) = 0
        rw [hD, map_one, mul_one, sub_self]
      rw [map_mul, Derivation.leibniz, map_pow, Derivation.leibniz_pow, h,
        Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap]
      simp
  let _ : Module k[X] S' := Module.compHom S' (φ.toRingHom.comp (algebraMap k[X] S))
  have : IsScalarTower k[X] S S' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let E' : Derivation k[X] S S' := Derivation.mk'
    { toFun := E
      map_add' := map_add E
      map_smul' := fun p b => by
        rw [Algebra.smul_def, Derivation.leibniz, hX, smul_zero, add_zero, algebraMap_smul]
        rfl }
    (Derivation.leibniz E)
  have h := congrArg (fun f : Derivation k[X] S S' => f a)
    ((KaehlerDifferential.linearMapEquivDerivation k[X] S).symm.injective
      (Subsingleton.elim _ _) : E' = 0)
  exact sub_eq_zero.1 h

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ X}
  {D : Derivation k S S} {D' : Derivation k S' S'} {R : Type u} [CommRing R] [Algebra k R]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {C : P.ConnectionAlongFst} {r : AffineRestriction P (prodChart j R)}
  {r' : AffineRestriction P (prodChart j' R)}
  {δ : Derivation k r.torsor.A r.torsor.A} {δ' : Derivation k r'.torsor.A r'.torsor.A}

/-- **Restriction from a chart to a smaller one scales the derivation by the ratio of the
fields.** -/
theorem exists_chartRestriction {φ : S →ₐ[k] S'} (w : algHomEquivSpec φ ≫ j = j') {f : S'}
    (hf : ∀ a, D' (φ a) = f * φ (D a))
    (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ) (hC : C.HasDerivation r δ)
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation R D') δ') (hC' : C.HasDerivation r' δ') :
    ∃ F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) φ) r.torsor r'.torsor,
      algHomEquivSpec F.toAlgHom ≫ r.point = r'.point ∧
        F.IsRestriction ((1 : R) ⊗ₜ[k] f) δ δ' := by
  have w' : algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k R) φ) ≫ prodChart j R =
      prodChart j' R ≫ 𝟙 _ := by
    rw [algHomEquivSpec_map_prodChart (AlgHom.id k R) (g := φ) w, algHomEquivSpec_id,
      MonoidalCategory.whiskerLeft_id]
  obtain ⟨F, hF⟩ := r.exists_hom r' (MapOver.idMap P rfl) w'
  refine ⟨F, hF.trans (Category.comp_id _), fun a => ?_⟩
  exact ConnectionAlongFst.HasDerivation.map_eq (MapOver.idMap P rfl)
    (MapOver.commutes_idMap P rfl (g := 𝟙 _) rfl (by simp) (by simp) C.iso)
    F.toAlgHom hF _ F.map_algebraMap hδ.apply_algebraMap (fun s => by simp)
    hδ'.apply_algebraMap _ (LocalSystemPoint.baseDerivation_map_chart R hf) hC hC' a

end LanglandsSpectral

end
