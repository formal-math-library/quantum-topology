import Canon.Lemmas.LanglandsStatement.Hecke.ModificationChange
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationPoint
import Canon.Lemmas.LanglandsStatement.Hecke.QuotientChange

/-!
# Coordinates of the modifications of a bundle

Fix a faithful representation of the group and, over the parameters `R`, sections of the
associated bundle of the torsor on the disc.  A modification over an algebra under `R` that is
bounded by `m` has coordinates in their images, and these extend along maps of algebras.

## Main definitions

* `ClassicalLanglands.discFrame`: the images of the sections.
* `LanglandsStatement.Modification.IsCoords`: coordinates of a bounded modification.

## Main results

* `ClassicalLanglands.exists_sub_discFrame_mem`
* `LanglandsStatement.Modification.IsCoords.map`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra BeilinsonDrinfeldGrassmannian
open Grassmannian (extendSubmodule)
open scoped TensorProduct

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  (x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X))
  (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k))))
  {n : ℕ} (c : Fin n → Fin n → H) {ι : Type u}

/-- The sections of the bundle on the disc as a module over the parameters. -/
instance discRowsModule (f : R →ₐ[k] A) : Module A ((discTorsor x P f).rows c) :=
  Module.compHom _ (algebraMap A (discRing (paramTuple x f)))

instance (f : R →ₐ[k] A) :
    IsScalarTower A (discRing (paramTuple x f)) ((discTorsor x P f).rows c) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable {x P c}

/-- The images of sections over the parameters. -/
def discFrame (z : ι → (discTorsor x P (AlgHom.id k R)).rows c) (f : R →ₐ[k] A) :
    ι → (discTorsor x P f).rows c :=
  fun i => (discChange x P (AlgHom.comp_id f)).mapRows (z i)

/-- The images of sections are compatible. -/
theorem mapRows_discFrame (z : ι → (discTorsor x P (AlgHom.id k R)).rows c) {f : R →ₐ[k] A}
    {g : A →ₐ[k] B} {f' : R →ₐ[k] B} (hg : g.comp f = f') (i : ι) :
    (discChange x P hg).mapRows (discFrame z f i) = discFrame z f' i :=
  Subtype.ext (funext fun j => discChange_comp x P (AlgHom.comp_id f) hg (AlgHom.comp_id f') hg
    ((z i : Fin n → (discTorsor x P (AlgHom.id k R)).A) j))

variable (hc : FDComod.IsComatrix (k := k) c)

include hc in
/-- The sections on the disc change with the parameters by extension of scalars. -/
theorem exists_isQuotientChange_discChange [Algebra A B] [IsScalarTower k A B] {f : R →ₐ[k] A}
    {f' : R →ₐ[k] B} (hg : (IsScalarTower.toAlgHom k A B).comp f = f') (e : ℕ) :
    letI : Algebra A (discRing (paramTuple x f')) :=
      ((algebraMap B (discRing (paramTuple x f'))).comp (algebraMap A B)).toAlgebra
    letI : Algebra (discRing (paramTuple x f)) (discRing (paramTuple x f')) :=
      (discHom (paramTuple_comp hg)).toRingHom.toAlgebra
    letI : Module A ((discTorsor x P f').rows c) := Module.compHom _ (algebraMap A B)
    haveI : IsScalarTower A B ((discTorsor x P f').rows c) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    ∃ (φ : discRing (paramTuple x f) →ₐ[A] discRing (paramTuple x f'))
      (φE : (discTorsor x P f).rows c →ₗ[A] (discTorsor x P f').rows c),
      (∀ s, φ s = discHom (paramTuple_comp hg) s) ∧
      (∀ v, φE v = (discChange x P hg).mapRows v) ∧
      IsQuotientChange (B := B) (discKer (paramTuple x f) 0 ^ e)
        (discKer (paramTuple x f') 0 ^ e) φ φE := by
  let _ : Algebra A (discRing (paramTuple x f')) :=
    ((algebraMap B (discRing (paramTuple x f'))).comp (algebraMap A B)).toAlgebra
  let _ : Algebra (discRing (paramTuple x f)) (discRing (paramTuple x f')) :=
    (discHom (paramTuple_comp hg)).toRingHom.toAlgebra
  let _ : Module A ((discTorsor x P f').rows c) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B ((discTorsor x P f').rows c) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A (discRing (paramTuple x f)) (discRing (paramTuple x f')) :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (discHom_algebraMap (paramTuple_comp (x := x) hg) a).symm
  let _ : Algebra (discRing (paramTuple x f)) (discTorsor x P f').A :=
    ((algebraMap (discRing (paramTuple x f')) (discTorsor x P f').A).comp
      (algebraMap (discRing (paramTuple x f)) (discRing (paramTuple x f')))).toAlgebra
  have : IsScalarTower (discRing (paramTuple x f)) (discRing (paramTuple x f'))
      (discTorsor x P f').A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A (discRing (paramTuple x f)) ((discTorsor x P f').rows c) :=
    IsScalarTower.of_algebraMap_smul fun a v => by
      rw [← algebraMap_smul (discRing (paramTuple x f')) (algebraMap A (discRing _) a) v,
        ← IsScalarTower.algebraMap_apply A (discRing (paramTuple x f))
          (discRing (paramTuple x f'))]
      rfl
  have := (discTorsor x P f).isTorsor.projective_equivariantRows hc
  have := (discTorsor x P f).isTorsor.finite_equivariantRows hc
  have : Module.Projective (discRing (paramTuple x f)) ((discTorsor x P f).rows c) := ‹_›
  have : Module.Finite (discRing (paramTuple x f)) ((discTorsor x P f).rows c) := ‹_›
  let φE : (discTorsor x P f).rows c →ₗ[discRing (paramTuple x f)] (discTorsor x P f').rows c :=
    { toFun := (discChange x P hg).mapRows
      map_add' := map_add (discChange x P hg).mapRows
      map_smul' := fun b v => ((discChange x P hg).mapRows_smul b v).trans
        (algebraMap_smul (discRing (paramTuple x f')) b _) }
  have hθ' := exists_quotient_change_discHom (paramTuple_comp (x := x) hg) e
  rw [show (IsScalarTower.toAlgHom k A B).toRingHom.toAlgebra = ‹Algebra A B› from
    Algebra.algebra_ext _ _ fun _ => rfl] at hθ'
  obtain ⟨θ, hθ, hθe⟩ := hθ'
  have hbc := (discChange x P hg).bijective_liftBaseChange_rows (fun _ => rfl) hc φE fun _ => rfl
  have hJ : (discKer (paramTuple x f) 0 ^ e).map
      (algebraMap (discRing (paramTuple x f)) (discRing (paramTuple x f'))) =
        discKer (paramTuple x f') 0 ^ e := by
    rw [Ideal.map_pow]
    exact congrArg (· ^ e) (map_discKer_discHom _)
  exact ⟨IsScalarTower.toAlgHom A (discRing (paramTuple x f)) (discRing (paramTuple x f')),
    φE.restrictScalars A, fun _ => rfl, fun _ => rfl,
    IsQuotientChange.of_bijective φE hbc hJ θ hθ hθe⟩

variable [Fintype ι] {z : ι → (discTorsor x P (AlgHom.id k R)).rows c} {e : ℕ}

include hc in
/-- **Sections spanning modulo a power of the ideal over the parameters do so over every algebra
under them.** -/
theorem exists_sub_discFrame_mem
    (hz : ∀ v, ∃ r, v - Fintype.linearCombination R z r ∈
      discKer (paramTuple x (AlgHom.id k R)) 0 ^ e •
        (⊤ : Submodule (discRing (paramTuple x (AlgHom.id k R)))
          ((discTorsor x P (AlgHom.id k R)).rows c)))
    (f : R →ₐ[k] A) (v : (discTorsor x P f).rows c) :
    ∃ r, v - Fintype.linearCombination A (discFrame z f) r ∈
      discKer (paramTuple x f) 0 ^ e •
        (⊤ : Submodule (discRing (paramTuple x f)) ((discTorsor x P f).rows c)) := by
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun a => (f.commutes a).symm
  have hf : (IsScalarTower.toAlgHom k R A).comp (AlgHom.id k R) = f := AlgHom.ext fun _ => rfl
  let _ : Algebra R (discRing (paramTuple x f)) :=
    ((algebraMap A (discRing (paramTuple x f))).comp (algebraMap R A)).toAlgebra
  let _ : Module R ((discTorsor x P f).rows c) := Module.compHom _ (algebraMap R A)
  have : IsScalarTower R A ((discTorsor x P f).rows c) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φ, φE, -, hφE, hQC⟩ := exists_isQuotientChange_discChange (x := x) (P := P)
    (c := c) hc hf e
  have hframe : φE ∘ z = discFrame z f := funext fun i => hφE (z i)
  exact hframe ▸ hQC.exists_sub_mem hz v

end ClassicalLanglands

namespace LanglandsStatement.Modification

open ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {n : ℕ} {c : Fin n → Fin n → H} {ι : Type u} [Fintype ι]
  (z : ι → (discTorsor x P (AlgHom.id k R)).rows c)

/-- `N` are the coordinates in the images of `z` of the modification `M`, bounded by `m`. -/
def IsCoords (m : ℕ) (M : Modification A x P) (N : Submodule A (ι → A)) : Prop :=
  ∃ (r : AffineRestriction M.source (discι (paramTuple x M.map))) (g : AffineTorsor.Hom
      (IsScalarTower.toAlgHom k (discRing (paramTuple x M.map))
        (puncturedRing (paramTuple x M.map))) r.torsor (puncturedTorsor x P M.map)),
    IsAffineModel M.off r g ∧
    (discKer (paramTuple x M.map) 0 ^ m) • g.rowsImage c ≤
      (discToPunctured x P M.map).rowsImage c ∧
    (discKer (paramTuple x M.map) 0 ^ m) • (discToPunctured x P M.map).rowsImage c ≤
      g.rowsImage c ∧
    N = latticeCoords A (discFrame z M.map)
      (((discKer (paramTuple x M.map) 0 ^ m) • g.rowsImage c).comap
        (((discToPunctured x P M.map).toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp
          ((discTorsor x P M.map).rows c).subtype))

variable {z} {m : ℕ}

/-- Coordinates of a modification are those of an affine modification. -/
theorem IsCoords.isModificationCoords {M : Modification A x P} {N : Submodule A (ι → A)}
    (h : M.IsCoords z m N) : IsModificationCoords A (discKer (paramTuple x M.map) 0)
      (discToPunctured x P M.map) (discFrame z M.map) m N := by
  obtain ⟨r, g, -, h1, h2, hN⟩ := h
  exact ⟨r.torsor, g, h1, h2, hN⟩

/-- **Coordinates extend along maps of algebras.** -/
theorem IsCoords.map (hc : FDComod.IsComatrix (k := k) c)
    (hz : ∀ v, ∃ r, v - Fintype.linearCombination R z r ∈
      discKer (paramTuple x (AlgHom.id k R)) 0 ^ (2 * m) •
        (⊤ : Submodule (discRing (paramTuple x (AlgHom.id k R)))
          ((discTorsor x P (AlgHom.id k R)).rows c)))
    [Algebra A B] [IsScalarTower k A B] {M : Modification A x P} {M' : Modification B x P}
    (hp : IsPush (IsScalarTower.toAlgHom k A B) M M') {N : Submodule A (ι → A)}
    (h : M.IsCoords z m N) : M'.IsCoords z m (extendSubmodule B N) := by
  obtain ⟨hg, mp, hmp⟩ := hp
  obtain ⟨r, φ, hφ, h1, h2, rfl⟩ := h
  obtain ⟨r'⟩ := exists_affineRestriction M'.source (discι (paramTuple x M'.map))
  obtain ⟨φ', hφ'⟩ := exists_isAffineModel (P := P) M'.off r'
  obtain ⟨G₁, hG₁⟩ := hφ.exists_change hg mp hmp hφ'
  let _ : Algebra A (discRing (paramTuple x M'.map)) :=
    ((algebraMap B (discRing (paramTuple x M'.map))).comp (algebraMap A B)).toAlgebra
  let _ : Algebra (discRing (paramTuple x M.map)) (discRing (paramTuple x M'.map)) :=
    (discHom (paramTuple_comp hg)).toRingHom.toAlgebra
  let _ : Module A ((discTorsor x P M'.map).rows c) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B ((discTorsor x P M'.map).rows c) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φr, φE, -, hφE, hQC⟩ := exists_isQuotientChange_discChange (x := x) (P := P)
    (c := c) hc hg (2 * m)
  have hframe : φE ∘ discFrame z M.map = discFrame z M'.map := funext fun i =>
    (hφE _).trans (mapRows_discFrame z hg i)
  have key := latticeCoords_modification_change (z := discFrame z M.map) hc
    (isBandIdeal_discKer _).injective (discChange x P hg) (puncturedChange x P hg) φ φ' G₁
    (map_discKer_discHom _) (fun _ => rfl) (fun s => puncturedHom_algebraMap _ s)
    (puncturedChange_comm x P hg) hG₁ hφE hQC (exists_sub_discFrame_mem hc hz M.map) h1 h2
  rw [hframe] at key
  exact ⟨r', φ', hφ', key.1, key.2.1, key.2.2.symm⟩

end LanglandsStatement.Modification
