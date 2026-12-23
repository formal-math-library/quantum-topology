import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Field points of a curve

A point of a smooth projective curve over an algebraically closed field with values in a field
either comes from a rational point or lies over the generic point.  So two that do not come from
rational points become one point in a common extension of their fields.

## Main results

* `LanglandsTheory.eq_genericPoint_of_not_constant`: non-constant field points lie at the generic
  point;
* `LanglandsTheory.exists_extension_testHom_eq`: the common extension.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open ClassicalLanglands.CurveBridge

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **A field point of a curve that comes from no rational point lies at the generic point.** -/
theorem eq_genericPoint_of_not_constant [IsIntegral X.left] {K : Type u} [Field K]
    [Algebra k K] (p : testScheme (CommAlgCat.of k K) ⟶ X)
    (hp : ∀ x : testScheme (CommAlgCat.of k k) ⟶ X,
      p ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k K)) ≫ x)
    (z : ↑(testScheme (CommAlgCat.of k K)).left) : p.left z = genericPoint X.left := by
  let f : Spec (.of K) ⟶ X.left := p.left
  refine (eq_genericPoint_or_isClosed X.hom (p.left z)).resolve_right fun hz => ?_
  have hz' : IsClosed ({f (IsLocalRing.closedPoint K)} : Set X.left) := by
    rwa [show IsLocalRing.closedPoint K = z from Subsingleton.elim (α := PrimeSpectrum K) _ _]
  let r : Spec (.of k) ⟶ X.left := pointOfClosedPoint X.hom _ hz'
  have hfr : ∃ φ, f = Spec.map φ ≫ r := ⟨(residueFieldIsoBase X.hom _ hz').inv ≫
    X.left.descResidueField (Scheme.stalkClosedPointTo f), by
      simp only [r, pointOfClosedPoint, Spec.map_comp, Category.assoc]
      rw [← Category.assoc (Spec.map (residueFieldIsoBase X.hom _ hz').inv), ← Spec.map_comp,
        Iso.hom_inv_id, Spec.map_id, Category.id_comp]
      exact (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X.left f).symm⟩
  obtain ⟨φ, hφ⟩ := hfr
  have hbase : (testScheme (CommAlgCat.of k K)).hom = Spec.map φ :=
    (Over.w p).symm.trans ((congrArg (· ≫ X.hom) hφ).trans ((Category.assoc _ _ _).trans
      ((congrArg (Spec.map φ ≫ ·) (pointOfClosedPoint_comp X.hom _ hz')).trans
        (Category.comp_id _))))
  let x : testScheme (CommAlgCat.of k k) ⟶ X :=
    Over.homMk ((testScheme (CommAlgCat.of k k)).hom ≫ r)
      (by rw [Category.assoc, pointOfClosedPoint_comp]; exact Category.comp_id _)
  refine hp x (Over.OverMorphism.ext (hφ.trans (Eq.trans ?_ (Category.assoc _ _ _))))
  exact congrArg (· ≫ r) (hbase.symm.trans (Over.w (testHom _)).symm)

/-- **Two field points of a curve that come from no rational points become one in a common
extension.** -/
theorem exists_extension_testHom_eq {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]
    (p : testScheme (CommAlgCat.of k K) ⟶ X) (q : testScheme (CommAlgCat.of k L) ⟶ X)
    (hp : ∀ x : testScheme (CommAlgCat.of k k) ⟶ X,
      p ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k K)) ≫ x)
    (hq : ∀ x : testScheme (CommAlgCat.of k k) ⟶ X,
      q ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k L)) ≫ x) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (f : K →ₐ[k] Ω)
      (g : L →ₐ[k] Ω), testHom (CommAlgCat.ofHom f) ≫ p = testHom (CommAlgCat.ofHom g) ≫ q := by
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  have := isIntegral_of_connected X.hom
  let p' : Spec (.of K) ⟶ X.left := p.left
  let q' : Spec (.of L) ⟶ X.left := q.left
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := p') (g := q') (IsLocalRing.closedPoint K) (IsLocalRing.closedPoint L)
    ((eq_genericPoint_of_not_constant p hp _).trans (eq_genericPoint_of_not_constant q hq _).symm)
  let κ := (pullback p' q').residueField z
  let ι : Spec κ ⟶ pullback p' q' := (pullback p' q').fromSpecResidueField z
  let a := Spec.preimage (ι ≫ pullback.fst p' q')
  let b := Spec.preimage (ι ≫ pullback.snd p' q')
  have hab : Spec.map a ≫ p' = Spec.map b ≫ q' := by
    simp [a, b, pullback.condition]
  let Ω := AlgebraicClosure κ
  let i : κ →+* Ω := algebraMap κ Ω
  let : Algebra k Ω := (i.comp (a.hom.comp (algebraMap k K))).toAlgebra
  have hstr : a.hom.comp (algebraMap k K) = b.hom.comp (algebraMap k L) := by
    have h : Spec.map a ≫ (testScheme (CommAlgCat.of k K)).hom =
        Spec.map b ≫ (testScheme (CommAlgCat.of k L)).hom :=
      (congrArg (Spec.map a ≫ ·) (Over.w p).symm).trans (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ X.hom) hab)).trans ((Category.assoc _ _ _).trans
          (congrArg (Spec.map b ≫ ·) (Over.w q))))
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective
      (a₁ := CommRingCat.ofHom (algebraMap k K) ≫ a)
      (a₂ := CommRingCat.ofHom (algebraMap k L) ≫ b) ?_)
    exact (Spec.map_comp _ a).trans (h.trans (Spec.map_comp _ b).symm)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance,
    { toRingHom := i.comp a.hom, commutes' := fun _ => rfl },
    { toRingHom := i.comp b.hom, commutes' := fun c =>
        congrArg i (RingHom.congr_fun hstr c).symm }, Over.OverMorphism.ext ?_⟩
  let i' : κ ⟶ CommRingCat.of Ω := CommRingCat.ofHom i
  exact (congrArg (· ≫ p') (Spec.map_comp a i')).trans ((Category.assoc _ _ _).trans
    ((congrArg (Spec.map i' ≫ ·) hab).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ q') (Spec.map_comp b i')).symm)))

/-- The common extension, for algebras that are fields. -/
theorem exists_extension_of_isField {A B : CommAlgCat.{u} k} (hA : IsField A) (hB : IsField B)
    (p : testScheme A ⟶ X) (q : testScheme B ⟶ X)
    (hp : ∀ x : testScheme (CommAlgCat.of k k) ⟶ X,
      p ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k A)) ≫ x)
    (hq : ∀ x : testScheme (CommAlgCat.of k k) ⟶ X,
      q ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k B)) ≫ x) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (f : A →ₐ[k] Ω)
      (g : B →ₐ[k] Ω), testHom (CommAlgCat.ofHom f) ≫ p = testHom (CommAlgCat.ofHom g) ≫ q := by
  let _ : Field A := hA.toField
  let _ : Field B := hB.toField
  exact exists_extension_testHom_eq p q hp hq

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A map out of a field into a non-zero algebra can be cancelled from points of the curve. -/
theorem eq_of_testHom_comp_eq {A B : CommAlgCat.{u} k} (hA : IsField A) [Nontrivial B] (m : A ⟶ B)
    {p q : testScheme A ⟶ X} (h : testHom m ≫ p = testHom m ≫ q) : p = q := by
  let _ : Field A := hA.toField
  let f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom m.hom.toRingHom)
  have hflat : Flat f := by
    refine (HasRingHomProperty.Spec_iff (P := @Flat)).2 ?_
    let := m.hom.toRingHom.toAlgebra
    exact (inferInstance : Module.Flat A B)
  have hsurj : Surjective f := ⟨fun z => by
    obtain ⟨w⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
    exact ⟨w, Subsingleton.elim (α := PrimeSpectrum A) _ _⟩⟩
  have : Epi f := Flat.epi_of_flat_of_surjective f
  exact Over.OverMorphism.ext ((cancel_epi f).1 (congrArg (fun φ => φ.left) h))

end LanglandsTheory

end
