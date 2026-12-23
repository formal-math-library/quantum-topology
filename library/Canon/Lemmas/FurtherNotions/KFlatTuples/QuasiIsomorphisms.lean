/-
The quasi-isomorphisms of tuples over the identity of a scheme.
-/
import Canon.DerivedGeometry.DModuleTuples
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Fibre

/-!
# Quasi-isomorphisms of tuples over one scheme

A tuple of maps of complexes over the identity of a scheme is inverted in the family of derived
categories exactly when each of the maps is a quasi-isomorphism, with or without an action of
differential operators.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme DerivedGeometry

noncomputable section

namespace FurtherNotions.KFlatTuples

universe u

/-- A tuple of maps of complexes is a quasi-isomorphism of tuples exactly when each of the maps is
a quasi-isomorphism. -/
theorem quasiIso_ofHoms_iff {S : Scheme.{u}} {P : ObjectProperty (Over S)} {X : P.FullSubcategory}
    {n : ℕ} {K L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (φ : ∀ i, K i ⟶ L i) :
    KFlatTuple.quasiIso P (KFlatTuple.ofHoms φ) ↔ ∀ i, QuasiIso (φ i).hom := by
  refine ⟨?_, fun h => ⟨X, n, K, L, φ, h, ⟨Iso.refl _⟩⟩⟩
  rintro ⟨Y, m, K', L', ψ, hψ, ⟨e⟩⟩
  refine (KFlatTuple.verticalQuasiIso_ofHoms_iff φ).1 ?_
  let p := KFlatTuple.proj.{u} (P := P)
  let a : (⟨Y, m, K'⟩ : KFlatTuple P) ≅ ⟨X, n, K⟩ := (Arrow.leftFunc.mapIso e).symm
  let b : (⟨Y, m, L'⟩ : KFlatTuple P) ≅ ⟨X, n, L⟩ := (Arrow.rightFunc.mapIso e).symm
  have hab : a.hom ≫ KFlatTuple.ofHoms φ = KFlatTuple.ofHoms ψ ≫ b.hom := Arrow.w e.inv
  have hp : p.map a.hom = p.map b.hom := by
    have h := congrArg p.map hab
    rw [p.map_comp, p.map_comp] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
  have hb : p.IsHomLift (p.map a.hom) b.hom := hp ▸ IsHomLift.map p b.hom
  exact KFlatTuple.isStableVertical_verticalQuasiIso.transport (p.map a.hom) a.hom b.hom
    (KFlatTuple.ofHoms ψ) (KFlatTuple.ofHoms φ) inferInstance inferInstance
    (KFlatTuple.isHomLift_ofHoms φ) hab (.of_quasiIso _ _ _ _ ψ hψ)

variable {k : Type u} [CommRing k]

/-- The zero map of a complex that is not acyclic is no quasi-isomorphism. -/
theorem not_quasiIso_zero {C : Type*} [Category* C] [Preadditive C] [CategoryWithHomology C]
    {K : CochainComplex C ℤ} {n : ℤ} (h : ¬ Limits.IsZero (K.homology n)) :
    ¬ QuasiIso (0 : K ⟶ K) := fun h0 => h <| (Limits.IsZero.iff_id_eq_zero _).2 <| by
  have h' : IsIso (HomologicalComplex.homologyMap (0 : K ⟶ K) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 (h0.quasiIsoAt n)
  rw [HomologicalComplex.homologyMap_zero] at h'
  exact (IsIso.hom_inv_id (0 : K.homology n ⟶ K.homology n)).symm.trans Limits.zero_comp

/-- **A map of tuples over identities that is no quasi-isomorphism**: zero on the complexes of a
tuple that are not all acyclic. -/
theorem exists_not_quasiIso {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    (A : DModuleTuple P) (i : Fin A.arity) (n : ℤ)
    (h : ¬ Limits.IsZero (((forgetActionComplex A.base.obj).obj (A.complex i).obj).homology n)) :
    ∃ F : A ⟶ A, F.1.base = 𝟙 A.base.obj ∧ F.1.index = some ∧ ¬ DModuleTuple.quasiIso P F := by
  refine ⟨⟨KFlatTuple.ofHoms fun j => (underlyingKFlat A.base.obj).map
    (ObjectProperty.homMk 0 : A.complex j ⟶ A.complex j), fun j => ?_⟩, rfl, rfl, fun hF => ?_⟩
  · let := KFlatTuple.uniqueFiber j
    exact isHorizontalMultilinear_ofHom
      (K := fun i : {i : Fin A.arity // some i = some j} => (A.complex i.1).obj) 0
  · have h' : QuasiIso ((forgetActionComplex A.base.obj).map
        (0 : (A.complex i).obj ⟶ (A.complex i).obj)) := (quasiIso_ofHoms_iff _).1 hF i
    rw [Functor.map_zero] at h'
    exact not_quasiIso_zero h h'

end FurtherNotions.KFlatTuples

end
