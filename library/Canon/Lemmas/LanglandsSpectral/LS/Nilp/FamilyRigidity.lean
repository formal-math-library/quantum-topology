import Canon.Lemmas.LanglandsSpectral.LS.Nilp.FamilyRings
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.FieldRigidity
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FieldsAssembly
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ParameterTransport

/-!
# Natural identifications of the fields under bundles with connection are unique

Bundles with connection over fields have inverse images along all extensions of fields, and these
are unique, so natural identifications of the fields under them with one functor of the fields
agree on any two bundles over one field, also for two groups.

## Main results

* `LanglandsSpectral.fieldIso_hom_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands DerivedGeometry
open DeRhamCrystal LanglandsStatement

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- The identifications of fields under bundles that are natural in maps of bundles. -/
def IsNaturalFieldIso (u : ∀ A : (fieldBundles X H).FullSubcategory,
    A.1.toBunPoint.algebra ≅ discreteRing A.1.toBunPoint.algebra) : Prop :=
  ∀ ⦃A A' : (fieldBundles X H).FullSubcategory⦄ (m : A ⟶ A'),
    m.hom.toBunHom.map ≫ (u A').hom = (u A).hom ≫ discreteRingMap m.hom.toBunHom.map

omit [CharZero k] in
/-- Natural identifications commute with endomorphisms of an extension over the field. -/
theorem IsNaturalFieldIso.exists_extension {u : ∀ A : (fieldBundles X H).FullSubcategory,
      A.1.toBunPoint.algebra ≅ discreteRing A.1.toBunPoint.algebra}
    (hu : IsNaturalFieldIso u) (A : (fieldBundles X H).FullSubcategory) {L : CommAlgCat.{u} k}
    (hL : IsField L) (γ : A.1.toBunPoint.algebra ⟶ L) :
    ∃ v : L ≅ discreteRing L, γ ≫ v.hom = (u A).hom ≫ discreteRingMap γ ∧
      ∀ s : L ⟶ L, γ ≫ s = γ → s ≫ v.hom = v.hom ≫ discreteRingMap s := by
  obtain ⟨C, m, hm⟩ := A.1.exists_lift γ
  have hC : C.toBunPoint.algebra = L :=
    IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) γ m
  subst hC
  have hγ : m.toBunHom.map = γ :=
    (IsHomLift.fac' (LocalSystemPoint.toAlgebra X _) γ m).trans
      ((Category.id_comp _).trans (Category.comp_id γ))
  subst hγ
  let B : (fieldBundles X H).FullSubcategory := ⟨C, hL⟩
  refine ⟨u B, hu (ObjectProperty.homMk m : A ⟶ B), fun s hs => ?_⟩
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := LocalSystemPoint.existsUnique_factor m m s hs
  have h := hu (ObjectProperty.homMk χ : B ⟶ B)
  rwa [show (ObjectProperty.homMk χ : B ⟶ B).hom.toBunHom.map = s from hχ] at h

omit [CharZero k] in
/-- A bundle of the second group over the field under a bundle of the first. -/
def fieldBundleOver (A : (fieldBundles X H).FullSubcategory)
    (Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ parameters A.1.toBunPoint.algebra)) (c : Q.ConnectionAlongFst) :
    (fieldBundles X H').FullSubcategory :=
  { obj := { toBunPoint := { algebra := A.1.toBunPoint.algebra, torsor := Q }, connection := c }
    property := A.property }

/-- **Natural identifications agree on two bundles over one field.** -/
theorem fieldIso_hom_eq {u : ∀ A : (fieldBundles X H).FullSubcategory,
      A.1.toBunPoint.algebra ≅ discreteRing A.1.toBunPoint.algebra} (hu : IsNaturalFieldIso u)
    {u' : ∀ A : (fieldBundles X H').FullSubcategory,
      A.1.toBunPoint.algebra ≅ discreteRing A.1.toBunPoint.algebra} (hu' : IsNaturalFieldIso u')
    (A : (fieldBundles X H).FullSubcategory)
    (Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ parameters A.1.toBunPoint.algebra)) (c : Q.ConnectionAlongFst) :
    (u' (fieldBundleOver A Q c)).hom = (u A).hom := by
  let K := A.1.toBunPoint.algebra
  let A' := fieldBundleOver A Q c
  let _ : Field K := A.2.toField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let L : CommAlgCat.{u} k := CommAlgCat.of k (RatFunc K)
  let γ : K ⟶ L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k K (RatFunc K))
  obtain ⟨v, hv, hvs⟩ := hu.exists_extension A (L := L) (Field.toIsField (RatFunc K)) γ
  obtain ⟨v', hv', hvs'⟩ := hu'.exists_extension A' (L := L) (Field.toIsField (RatFunc K)) γ
  let θ : K ⟶ K := (u' A').hom ≫ (u A).inv
  let θ' : L ⟶ L := v'.hom ≫ v.inv
  have hinv : discreteRingMap γ ≫ v.inv = (u A).inv ≫ γ := by
    rw [Iso.comp_inv_eq, Category.assoc, hv, Iso.inv_hom_id_assoc]
  have hθ : γ ≫ θ' = θ ≫ γ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v.inv) hv').trans
      ((Category.assoc _ _ _).trans ((congrArg ((u' A').hom ≫ ·) hinv).trans
        (Category.assoc _ _ _).symm)))
  have hs : ∀ s : L ⟶ L, γ ≫ s = γ → s ≫ θ' = θ' ≫ s := fun s h => by
    have e : discreteRingMap s ≫ v.inv = v.inv ≫ s := by
      rw [Iso.comp_inv_eq, Category.assoc, hvs s h, Iso.inv_hom_id_assoc]
    simp only [θ', reassoc_of% hvs' s h, e, Category.assoc]
  have key : θ = 𝟙 K := CommAlgCat.hom_ext (AlgHom.ext fun a =>
    apply_eq_self_of_commutes_ratFunc θ.hom.toRingHom θ'.hom.toRingHom
      (fun b => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hθ) b)
      (fun s z => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
        (hs (CommAlgCat.ofHom (s.restrictScalars k))
          (CommAlgCat.hom_ext (AlgHom.ext fun b => s.commutes b)))) z) a)
  exact (Iso.comp_inv_eq (u A)).1 key |>.trans (Category.id_comp _)

end LanglandsSpectral

end
